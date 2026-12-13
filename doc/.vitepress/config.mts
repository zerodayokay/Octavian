import { readFileSync, statSync } from 'node:fs'
import { resolve } from 'node:path'
import { defineConfig } from 'vitepress'
import { chapters } from './chapters.ts'
import type { LanguageRegistration } from 'shiki'

const mk: LanguageRegistration = JSON.parse(readFileSync('.vitepress/languages/mk/mk.tmLanguage.json', 'utf8'))
const repository = 'https://github.com/zerodayokay/Octavian'
const manual = 'https://zerodayokay.github.io/Octavian/'
const base = process.env.OCTAVIAN_BASE || '/Octavian/'
const icon = { rel: 'icon', type: 'image/svg+xml', href: base + 'octavian.svg' }
const source = readFileSync(resolve('../engine/api/version.mk'), 'utf8')
const version = source.match(/^export const Version: str = "([^"]+)"$/m)?.[1]
if (!version) throw new Error('Missing engine version')
if (!/^\/(?:[\w.-]+\/)*$/.test(base)) throw new Error('Expected a base path like /Octavian/')

export default defineConfig({
  lang: 'en-US',
  title: 'Octavian',
  titleTemplate: ':title · Octavian',
  description: 'Run JavaScript, TypeScript and WebAssembly with Octavian. A manual for shell users, Mk and C embedders, and engine contributors.',
  rewrites: { 'README.md': 'index.md' },
  base,
  cleanUrls: true,
  sitemap: { hostname: manual },
  transformHead({ page, pageData, siteData }) {
    const slug = page.replace(/\.(?:md|html)$/, '')
    if (slug === '404') return [['meta', { name: 'robots', content: 'noindex' }]]
    const path = slug === 'index' ? '' : slug
    const url = new URL(path, manual).href
    return [
      ['link', { rel: 'canonical', href: url }],
      ['meta', { property: 'og:url', content: url }],
      ['meta', { property: 'og:type', content: path ? 'article' : 'website' }],
      ['meta', { property: 'og:title', content: path ? pageData.title + ' · Octavian' : 'Octavian' }],
      ['meta', { property: 'og:description', content: pageData.description || siteData.description }],
    ]
  },
  useWebFonts: false,
  appearance: true,
  head: [
    ['link', icon],
    ['meta', { name: 'theme-color', content: '#171714' }],
    ['meta', { property: 'og:image', content: 'https://raw.githubusercontent.com/zerodayokay/Octavian/main/doc/assets/octavian-logo.jpg' }],
  ],
  vite: {
    define: { __OCTAVIAN_VERSION__: JSON.stringify(version) },
    // In dev the initial HTML arrives before the client's head tags.
    plugins: [{
      name: 'octavian-dev-icon',
      apply: 'serve',
      transformIndexHtml: () => [{ tag: 'link', attrs: icon }],
    }],
  },
  markdown: {
    languages: [{ ...mk, name: 'mk', aliases: ['Mk'] }],
    theme: { light: 'github-light', dark: 'github-dark-default' },
    lineNumbers: false,
    config(md) {
      // Links outside doc/ open the tracked file on GitHub. Relative
      // chapter and image links still work in a local Git checkout.
      const render = md.renderer.rules.link_open!
      md.renderer.rules.link_open = (tokens, index, options, env, self) => {
        const token = tokens[index]
        const href = token.attrGet('href')
        if (href?.startsWith('../')) {
          const path = decodeURIComponent(href.split('#')[0])
          const view = statSync(path).isDirectory() ? 'tree' : 'blob'
          token.attrSet('href', repository + '/' + view + '/main/' + href.slice(3))
        }
        if (href?.startsWith('./results/')) {
          token.attrSet('href', repository + '/raw/main/doc/' + href.replace(/^\.\//, ''))
        }
        return render ? render(tokens, index, options, env, self) : self.renderToken(tokens, index, options)
      }
    },
  },
  themeConfig: {
    logo: '/octavian.svg',
    siteTitle: 'Octavian',
    nav: [
      { text: 'Guide', link: '/start', activeMatch: '^/(start|install|modules|wasm|debugging)' },
      { text: 'Embed', items: chapters[1].items! },
      { text: 'Internals', items: chapters[2].items! },
      { text: 'Reference', items: [...chapters[3].items!, ...chapters[4].items!] },
      { text: 'Contribute', items: chapters[5].items! },
    ],
    sidebar: chapters,
    outline: { label: 'On this page', level: [2, 3] },
    search: { provider: 'local' },
    editLink: { pattern: repository + '/edit/main/doc/:path', text: 'Edit this page on GitHub' },
    socialLinks: [{ icon: 'github', link: repository }],
    footer: {
      message: '<a href="' + repository + '/blob/main/LICENSE">Apache 2.0</a> &nbsp; · &nbsp; <a href="' + repository + '/releases">Releases</a> &nbsp; · &nbsp; <a href="' + repository + '/security">Security</a>',
      copyright: 'Octavian ' + version,
    },
  },
})
