// A project site lives under a path on GitHub Pages. Check the URLs a
// browser receives, including the landing page, diagrams and README links.
import { existsSync, readdirSync, readFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { parse } from 'parse5'

const site = new URL('https://zerodayokay.github.io/Octavian/')
const base = process.env.OCTAVIAN_BASE || site.pathname
const repository = 'https://github.com/zerodayokay/Octavian/'
const root = resolve('..')
const dist = resolve('.vitepress/dist')
const read = path => readFileSync(path, 'utf8')
const files = new Set(readdirSync(dist, { recursive: true, withFileTypes: true })
  .filter(entry => entry.isFile())
  .map(entry => join(entry.parentPath, entry.name).slice(dist.length + 1).replaceAll('\\', '/')))
const anchors = new Map()
const canonicals = new Map()
const links = []
const errors = new Set()
let checked = 0

function visit(node, file, ids) {
  const attrs = Object.fromEntries((node.attrs ?? []).map(({ name, value }) => [name, value]))
  if (attrs.id) {
    if (ids.has(attrs.id)) errors.add(file + ' has a duplicate id #' + attrs.id)
    ids.add(attrs.id)
  }
  if (node.tagName === 'img' && attrs.alt === undefined) errors.add(file + ' has an image without alt text')
  if (node.tagName === 'link' && attrs.rel === 'canonical') {
    if (canonicals.has(file)) errors.add(file + ' has more than one canonical URL')
    canonicals.set(file, attrs.href)
    return
  }
  for (const url of [attrs.href, attrs.src]) {
    if (url && !url.startsWith('data:')) links.push({ file, url })
  }
  for (const child of node.childNodes ?? []) visit(child, file, ids)
}

for (const file of files) {
  if (!file.endsWith('.html')) continue
  const ids = new Set()
  visit(parse(read(join(dist, file))), file, ids)
  anchors.set(file, ids)
}

const sitemap = read(join(dist, 'sitemap.xml'))
const pages = new Set([...sitemap.matchAll(/<loc>([^<]+)<\/loc>/g)].map(m => m[1]))
for (const name of readdirSync('.').filter(path => path.endsWith('.md'))) {
  const html = name === 'README.md' ? 'index.html' : name.replace(/\.md$/, '.html')
  if (!anchors.has(html)) errors.add('Unpublished page ' + name)
  const url = site.href + (html === 'index.html' ? '' : name.slice(0, -3))
  if (canonicals.get(html) !== url) errors.add(html + ' should declare ' + url + ' as canonical')
  if (!pages.delete(url)) errors.add('Missing sitemap entry for ' + url)
}
for (const url of pages) errors.add('Unexpected sitemap entry ' + url)

const readme = read('../README.md')
const version = read('../engine/api/version.mk').match(/^export const Version: str = "([^"]+)"$/m)?.[1]
if (!version || !readme.includes('releases/tag/v' + version) || !read('install.md').includes('releases/tag/v' + version)) {
  errors.add('README and installation instructions must point to the engine version')
}
for (const [, url] of readme.matchAll(/(?:href="|src="|\]\()([^\s")]+)/g)) {
  if (url.startsWith(site.href)) links.push({ file: 'README.md', url: base + url.slice(site.href.length) })
  else if (!url.includes('://') && !existsSync(join(root, url.split('#')[0]))) errors.add('README.md → ' + url)
}

for (const { file, url } of links) {
  if (url.startsWith(repository)) {
    const local = url.slice(repository.length).match(/^(?:blob|tree|edit|raw)\/main\/([^?#]+)/)?.[1]
    if (!local) continue
    if (!existsSync(join(root, decodeURIComponent(local)))) errors.add(file + ' → ' + url)
    checked++
    continue
  }
  const route = file.replace(/(?:index)?\.html$/, '')
  const target = new URL(url, site.origin + base + route)
  if (target.origin !== site.origin) continue
  const page = decodeURIComponent(target.pathname.slice(base.length))
  const html = page.endsWith('/') || !page ? page + 'index.html' : page + '.html'
  const dest = files.has(page) ? page : html
  if (!target.pathname.startsWith(base) || !files.has(dest) ||
      (target.hash && anchors.has(dest) && !anchors.get(dest).has(decodeURIComponent(target.hash.slice(1))))) {
    errors.add(file + ' → ' + url)
  }
  checked++
}

if (errors.size) {
  console.error([...errors].sort().join('\n'))
  process.exitCode = 1
} else {
  console.log('Verified %d references across %d HTML files and the project README.', checked, anchors.size)
}
