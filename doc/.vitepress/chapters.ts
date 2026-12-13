import type { DefaultTheme } from 'vitepress'

export const chapters = [
  { text: 'Start here', items: [
    { text: 'Your first program', link: '/start' },
    { text: 'Installation', link: '/install' },
    { text: 'Modules and TypeScript', link: '/modules' },
    { text: 'WebAssembly', link: '/wasm' },
    { text: 'Debugging', link: '/debugging' },
  ] },
  { text: 'Embedding', items: [
    { text: 'Mk hosts', link: '/embedding-mk' },
    { text: 'C hosts', link: '/embedding-c' },
    { text: 'Modules, jobs and deadlines', link: '/host' },
    { text: 'Caches and snapshots', link: '/snapshots' },
  ] },
  { text: 'Inside Octavian', items: [
    { text: 'From source to machine code', link: '/architecture' },
    { text: 'How collection works', link: '/memory' },
    { text: 'Realms, agents and clusters', link: '/concurrency' },
  ] },
  { text: 'Reference', items: [
    { text: 'Command line', link: '/cli' },
    { text: 'Language support', link: '/conformance' },
    { text: 'Security boundaries', link: '/security' },
  ] },
  { text: 'Measurements', items: [
    { text: 'Octavian and V8', link: '/benchmarks' },
    { text: 'Release comparison', link: '/changes' },
    { text: 'Run the benchmarks', link: '/measurement-guide' },
  ] },
  { text: 'Contributing', items: [
    { text: 'Build and test', link: '/building' },
    { text: 'Code style', link: '/style' },
    { text: 'Cut a release', link: '/releasing' },
  ] },
] satisfies DefaultTheme.SidebarItem[]
