import { existsSync, readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { defineLoader } from 'vitepress'

interface Run {
  ms: number
  peak_bytes: number
}
interface RecordRow {
  case: string
  config?: string
  mode?: 'warm' | 'process'
  count?: number
  pairs: { runs: [Run, Run]; first: 0 | 1; other_pct: number }[]
  rejected: unknown[]
}

export type Group = 'warm' | 'libraries' | 'process' | 'windows' | 'prior' | 'history' | 'packages' | 'host' | 'policy'
export type Measure = 'time' | 'memory'
type Readings = [number[], number[]]
export interface Row {
  name: string
  group: Group
  file: string
  calls?: number
  rejected: number
  order: number[]
  background: number[]
  time: Readings
  memory: Readings
}

function group(row: RecordRow, peer: boolean): Group {
  if (row.mode === 'warm') return 'warm'
  if (row.case.startsWith('library-')) return peer ? 'libraries' : 'packages'
  if (row.case.startsWith('window-')) return 'windows'
  if (peer) return 'process'
  if (row.config !== 'default') return 'policy'
  return /^(embed-|module-|graph-|worker-)/.test(row.case) ? 'host' : 'history'
}

function program(row: RecordRow): string {
  if (row.mode === 'warm') return 'warm/' + row.case + '.js'
  if (row.case.startsWith('library-')) return 'programs/' + row.case + '.js'
  if (row.case.startsWith('window-')) return 'stream-window.js'
  if (row.case.startsWith('embed-')) return 'embed/main/main.mk'
  if (/^(module-|graph-|worker-)/.test(row.case)) return 'paired.py'
  return row.case + '.js'
}

function read(path: string, peer: boolean, section?: Group): Row[] {
  const lines = readFileSync(path, 'utf8').trim().split(/\r?\n/)
  if (peer) lines.shift() // Shell versions, CPU thresholds and build hashes.
  return lines.map(line => {
    const r: RecordRow = JSON.parse(line)
    // Put this release on the left in both tables. The release runner
    // stores the previous binary first and the d8 runner stores Octavian first.
    const current = peer ? 0 : 1
    const values = (key: keyof Run, scale = 1): Readings => {
      const column = (i: number) => r.pairs.map(p => p.runs[i][key] / scale)
      return [column(current), column(1 - current)]
    }
    const label = r.config && r.config !== 'default' ? r.case + ' · ' + r.config : r.case
    const file = program(r)
    if (!existsSync(resolve('../tests/bench', file))) throw new Error('Missing benchmark link ' + file)
    return {
      name: label.replace(/^library-/, ''), group: section ?? group(r, peer), file,
      calls: r.count, rejected: r.rejected.length,
      order: r.pairs.map(pair => pair.first === current ? 0 : 1),
      background: r.pairs.map(pair => pair.other_pct),
      time: values('ms'), memory: values('peak_bytes', 1024 * 1024),
    }
  })
}

// The full logs stay available as downloads. Only the measured values
// used in the charts are sent to a reader.
const results = resolve('results')
export declare const data: Row[]
export default defineLoader({
  watch: results.replaceAll('\\', '/') + '/*.jsonl',
  load() {
    return [...read(resolve(results, 'v8.jsonl'), true),
            ...read(resolve(results, 'windows.jsonl'), true),
            ...read(resolve(results, 'acorn.jsonl'), true, 'prior'),
            ...read(resolve(results, 'releases.jsonl'), false)]
  },
})
