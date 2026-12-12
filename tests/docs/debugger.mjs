// Read the debugger exchange from the manual and run it against a live shell.
// The HTTP endpoint and WebSocket use a fresh loopback port for each test.
import assert from 'node:assert/strict'
import { spawn, execFileSync } from 'node:child_process'
import { once } from 'node:events'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'

const shell = resolve(process.argv[2])
const version = execFileSync(shell, ['--version'], { encoding: 'utf8' }).split(' ')[1]
const guide = readFileSync(new URL('../../doc/debugging.md', import.meta.url), 'utf8')
const script = [...guide.matchAll(/```jsonl\r?\n([^`]+)```/g)]
  .flatMap(([, block]) => block.trim().split(/\r?\n/).map(s => JSON.parse(s)))
assert.equal(script.length, 5)
const [enable, set, resume, inspect, finish] = script

async function check(args, { output, error, code = 0, detach = false, brk = true, breakpoint = false } = {}) {
  const flag = (brk ? '--inspect-brk=' : '--inspect=') + '127.0.0.1:0'
  const proc = spawn(shell, [flag, ...args], { stdio: ['ignore', 'pipe', 'pipe'] })
  const close = once(proc, 'close')
  const timer = setTimeout(() => proc.kill(), 20_000)
  let out = '', err = '', address, ws
  proc.stdout.setEncoding('utf8').on('data', chunk => { out += chunk })
  proc.stderr.setEncoding('utf8').on('data', chunk => { err += chunk })
  try {
    while (!(address = err.match(/ws:\/\/127\.0\.0\.1:\d+\/octavian-1/)?.[0])) {
      const [chunk] = await Promise.race([once(proc.stderr, 'data'), close])
      assert.equal(typeof chunk, 'string', err || 'Missing debugger address')
    }
    const get = async path => {
      const url = new URL(path, address.replace('ws:', 'http:'))
      const r = await fetch(url, { signal: AbortSignal.timeout(5000) })
      assert.equal(r.status, 200)
      return r.json()
    }
    assert.equal((await get('/json/version')).Browser, 'Octavian/' + version)
    assert.equal((await get('/json/list'))[0].webSocketDebuggerUrl, address)
    let pauses = 0, value, parsed = false
    const send = message => ws.send(JSON.stringify(message))
    ws = new WebSocket(address)
    ws.onopen = () => {
      if (detach) return ws.close()
      if (brk) send(enable)
    }
    ws.onmessage = event => {
      const msg = JSON.parse(event.data)
      assert.ok(!msg.error, event.data)
      if (msg.method === 'Debugger.scriptParsed' && !parsed) {
        parsed = true
        if (breakpoint) {
          assert.equal(msg.params.url, set.params.url)
          send(set)
        } else if (brk) send(resume)
      } else if (msg.id === set.id) {
        assert.ok(msg.result.locations.length)
        send(resume)
      } else if (msg.method === 'Debugger.paused') {
        pauses++
        send(breakpoint ? inspect : finish)
      } else if (msg.id === inspect.id) {
        value = msg.result.result.value
        send(finish)
      }
    }
    const [status] = await close
    assert.equal(status, code, err)
    if (output !== undefined) assert.equal(out.replace(/\r\n/g, '\n'), output)
    if (error) assert.match(err, error)
    if (breakpoint) {
      assert.equal(pauses, 1)
      assert.equal(value, '425')
    }
  } finally {
    clearTimeout(timer)
    if (proc.exitCode === null) proc.kill()
    ws?.close()
  }
}

await check(['price.js', '425', '3'], { output: '1275\n', breakpoint: true })
await check(['--module', '-e', 'debugger; print(await Promise.resolve(42))'], { output: '42\n' })
await check(['checkout.mjs'], { output: '{"currency":"GEL","cents":1425}\n' })
await check(['-e', 'print("abc🚀".repeat(2000))'], { output: 'abc🚀'.repeat(2000) + '\n', brk: false })
await check(['-e', 'console.log("ok"); throw new Error("receipt")'], { code: 1, error: /receipt/, output: 'ok\n' })
await check(['--module', '-e', 'await new Promise(()=>{})'], { code: 1, error: /top-level await/ })
await check(['--timeout=1500', '-e', 'for (;;) {}'], { code: 4 })
await check(['-e', 'print("bad")'], { code: 2, output: '', detach: true, error: /disconnected/ })
console.log('Debugger examples passed (8 live connections)')
