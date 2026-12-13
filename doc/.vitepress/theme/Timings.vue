<script setup lang="ts">
import { computed, ref } from 'vue'
import { data, type Group, type Measure, type Row } from './results.data'

const props = defineProps<{ group: Group }>()
const metric = ref<Measure>('time')
const query = ref('')
const order = ref<'name' | 'wins' | 'losses'>('name')
const expanded = ref('')
const peer = computed(() => ['warm', 'libraries', 'process', 'windows'].includes(props.group))
const labels = computed(() => peer.value ? ['Octavian', 'V8'] : ['Pre-alpha 4', 'Pre-alpha 3'])
const short = computed(() => peer.value ? ['Octavian', 'V8'] : ['PA 4', 'PA 3'])
const unit = computed(() => metric.value === 'time' ? 'ms' : 'MiB')
const programs = computed(() => data.filter(row => row.group === props.group))
const source = 'https://github.com/zerodayokay/Octavian/blob/v' + __OCTAVIAN_VERSION__ + '/tests/bench/'
const names: Record<string, string> = {
  acorn: 'Acorn', babel: 'Babel', prettier: 'Prettier', esprima: 'Esprima', typescript: 'TypeScript',
  'module-768': '768 exports', 'graph-2048': '2,048 imports', 'worker-unicode': 'Test262 worker',
  'embed-luma': 'Cached bytecode', 'embed-source': 'Source', 'embed-syntax': 'Syntax errors',
}
const warm: Record<string, string> = {
  acorn: 'Acorn parser', call: 'Function calls', property: 'Property reads',
  pack: 'Pack Int16Array', map: 'Map updates', json: 'JSON round trip',
  regexp: 'RegExp routes', 'wasm-call': 'JS to Wasm', 'wasm-loop': 'Wasm loop',
}
const depth = (name: string) => Number(name.slice('window-'.length))
const title = (r: Row) => r.group === 'windows'
  ? depth(r.name).toLocaleString('en-US') + ' in flight'
  : (r.group === 'warm' ? warm[r.name] : names[r.name]) ?? r.name
const format = (n: number) => {
  const digits = n >= 10000 ? 0 : n >= 1000 ? 1 : 2
  return n.toLocaleString('en-US', { minimumFractionDigits: digits, maximumFractionDigits: digits })
}
const median = (values: number[]) => {
  const sorted = [...values].sort((a, b) => a - b)
  return (sorted[Math.floor((sorted.length - 1) / 2)] + sorted[Math.floor(sorted.length / 2)]) / 2
}

// Avoid calling a small difference a win. Apply the same threshold
// to either side, for both elapsed time and peak working set.
const closeRatio = 1.05
const rows = computed(() => {
  const q = query.value.trim().toLowerCase()
  return programs.value.filter(r => [r.name, title(r)].join(' ').toLowerCase().includes(q)).map(r => {
    const samples = r[metric.value]
    const values = samples.map(median)
    const gap = values[1] / values[0]
    const ratio = Math.max(gap, 1 / gap)
    const lower = samples.map((side, i) => side.filter((n, j) => n < samples[1 - i][j]).length)
    return {
      ...r, samples, values, gap, lower, ratio, close: ratio <= closeRatio,
      winner: gap > 1 ? 0 : 1, longest: Math.max(...values),
    }
  }).sort((a, b) => {
    if (order.value !== 'name') return order.value === 'wins' ? b.gap - a.gap : a.gap - b.gap
    if (props.group === 'windows') return depth(a.name) - depth(b.name)
    return title(a).localeCompare(title(b), 'en')
  })
})
const totals = computed(() => {
  const counts = [0, 0, 0]
  for (const row of rows.value) counts[row.close ? 2 : row.winner]++
  return counts
})
</script>

<template>
  <section class="timings" :aria-label="peer ? 'Octavian and V8' : 'Pre-alpha 4 and pre-alpha 3'">
    <div class="tools">
      <div role="group" aria-label="Measure" class="measure">
        <button type="button" :aria-pressed="metric === 'time'" @click="metric = 'time'">Time</button>
        <button type="button" :aria-pressed="metric === 'memory'" @click="metric = 'memory'">Peak memory</button>
      </div>
      <label v-if="programs.length > 9" class="filter">
        <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true">
          <circle cx="10" cy="10" r="7"/><path d="m15 15 6 6"/>
        </svg>
        <input v-model="query" type="search" placeholder="Filter" aria-label="Filter workloads">
      </label>
      <label v-if="programs.length > 1" class="sort">
        <select v-model="order" aria-label="Sort workloads">
          <option value="name">{{ group === 'windows' ? 'By depth' : 'By name' }}</option>
          <option value="wins">{{ short[0] }} leads</option>
          <option value="losses">{{ short[1] }} leads</option>
        </select>
        <svg width="15" height="15" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" aria-hidden="true">
          <path d="m3 6 5 5 5-5"/>
        </svg>
      </label>
    </div>
    <table v-if="rows.length">
      <caption aria-live="polite">
        <span>Median {{ metric === 'time' ? 'time' : 'peak working set' }} in {{ unit }}<template v-if="query"> · {{ rows.length }} of {{ programs.length }} workloads</template></span>
        <span v-if="programs.length > 1" class="counts">{{ totals[0] }} {{ short[0] }} · {{ totals[2] }} within 5% · {{ totals[1] }} {{ short[1] }}</span>
        <span v-else-if="programs[0].calls" class="counts">{{ programs[0].calls.toLocaleString('en-US') }} calls per batch</span>
      </caption>
      <thead>
        <tr>
          <th scope="col">Workload</th>
          <th v-for="(label, i) in labels" :key="label" scope="col">
            <span class="long">{{ label }}</span><span class="short">{{ short[i] }}</span>
          </th>
          <th scope="col">{{ metric === 'time' ? 'Faster' : 'Smaller' }}</th>
        </tr>
      </thead>
      <tbody v-for="row in rows" :key="row.name" :class="{ open: expanded === row.name }">
        <tr>
          <th scope="row">
            <button type="button" :aria-expanded="expanded === row.name" @click="expanded = expanded === row.name ? '' : row.name">
              <svg width="12" height="12" viewBox="0 0 12 12" aria-hidden="true" stroke="currentColor" stroke-width="1.5">
                <path d="M1 6h10"/><path v-if="expanded !== row.name" d="M6 1v10"/>
              </svg>
              {{ title(row) }}
            </button>
          </th>
          <td v-for="(value, side) in row.values" :key="side">
            {{ format(value) }}
            <span class="rail" aria-hidden="true">
              <i :class="{ current: !side }" :style="{ width: 100 * value / row.longest + '%' }"></i>
            </span>
          </td>
          <td class="ratio">
            <span v-if="row.close" class="close">Close</span>
            <span v-else :class="{ leader: !row.winner }">{{ short[row.winner] }}</span>
            {{ format(row.ratio) }}×
          </td>
        </tr>
        <tr v-if="expanded === row.name">
          <td colspan="4" class="details">
            <div class="detail-line">
              <a :href="source + row.file">{{ row.file }}</a>
              <span v-if="row.calls">{{ row.calls.toLocaleString('en-US') }} iterations per batch</span>
            </div>
            <div class="ranges" v-for="(values, i) in row.samples" :key="i">
              <strong>{{ labels[i] }}</strong>
              <span>{{ format(Math.min(...values)) }} – {{ format(Math.max(...values)) }} {{ unit }}</span>
              <span>Lower in {{ row.lower[i] }} of {{ values.length }} pairs</span>
            </div>
            <div class="note">Full range of accepted samples · {{ row.rejected }} {{ row.rejected === 1 ? 'pair' : 'pairs' }} dropped for background activity</div>
            <details class="samples">
              <summary>View all {{ row.samples[0].length }} pairs</summary>
              <table>
                <caption>{{ title(row) }} · {{ unit }} per sample · Background CPU</caption>
                <thead>
                  <tr>
                    <th scope="col">First</th>
                    <th v-for="label in short" :key="label" scope="col">{{ label }}</th>
                    <th scope="col">CPU</th>
                  </tr>
                </thead>
                <tbody>
                  <tr v-for="(first, i) in row.order" :key="i">
                    <th scope="row">{{ i + 1 }} · {{ short[first] }}</th>
                    <td>{{ format(row.samples[0][i]) }}</td>
                    <td>{{ format(row.samples[1][i]) }}</td>
                    <td>{{ row.background[i].toFixed(2) }}%</td>
                  </tr>
                </tbody>
              </table>
            </details>
          </td>
        </tr>
      </tbody>
    </table>
    <div v-else class="empty" role="status">No matching workload. <button type="button" @click="query = ''">Clear the filter</button></div>
  </section>
</template>

<style scoped>
.timings {
  container-type: inline-size;
  margin: 1.5rem 0 2.4rem;
  font-size: .94rem;
  line-height: 1.4;
  color: var(--vp-c-text-1);
  font-variant-numeric: tabular-nums;
}
.tools, .measure, .filter, .sort, .detail-line, .ranges {
  display: flex;
  align-items: center;
}
.tools {
  flex-wrap: wrap;
  gap: .65rem;
  justify-content: space-between;
}
.measure, .filter, .sort {
  border: 1px solid var(--vp-c-border);
  border-radius: .32rem;
  background: var(--vp-c-bg);
}
.measure { padding: .15rem; }
.tools :is(button, select, input) {
  font: inherit;
  min-height: 2.75rem;
  color: var(--vp-c-text-1);
  background: transparent;
}
.tools button { padding-inline: .95rem; border-radius: .2rem; font-weight: 500; }
.tools button[aria-pressed=true] { color: var(--vp-c-bg); background: var(--vp-c-text-1); }
.tools button[aria-pressed=false]:hover { background: var(--vp-c-bg-soft); }
.filter { position: relative; flex: 1; min-width: 8rem; max-width: 13.5rem; }
.filter input { width: 100%; padding-inline: 2.15rem .6rem; font-size: 1rem; }
.sort { position: relative; }
.sort select { appearance: none; cursor: pointer; padding: 0 2rem 0 .72rem; width: 100%; }
.tools svg { position: absolute; color: var(--vp-c-text-2); pointer-events: none; }
.sort svg { right: .6rem; }
.filter svg { left: .65rem; }
.timings :is(input, select, button):focus-visible { outline: 2px solid var(--vp-c-brand-1); outline-offset: .12rem; }
.timings table {
  display: table;
  table-layout: fixed;
  width: 100%;
  margin: .8rem 0 0;
  border-collapse: collapse;
  text-align: right;
  overflow: visible;
}
caption { text-align: left; padding-bottom: .65rem; font-size: .87rem; color: var(--vp-c-text-2); }
.counts { float: right; }
.samples { margin-top: .75rem; }
.samples summary { cursor: pointer; color: var(--vp-c-brand-1); width: fit-content; padding-block: .4rem; }
.samples summary:focus-visible { outline: 2px solid var(--vp-c-brand-1); }
.timings .samples table :is(th, td) { padding-block: .38rem; }
.timings .samples table th:first-child { width: 30%; }
.close { color: var(--vp-c-text-2); }
.timings table tr { border-top: 0; border-bottom: 1px solid var(--vp-c-divider); background: none; }
.timings table :is(th,td) {
  border: 0;
  font: inherit;
  text-align: right;
  background: none;
  padding: .72rem .58rem;
  line-height: 1.4;
}
.timings table th:first-child { text-align: left; padding-left: 0; width: 36%; }
.timings table thead th { padding-block: .59rem; font-weight: 600; }
.timings table :is(th,td):last-child { padding-right: 0; }
.timings table thead tr { border-block: 1px solid var(--vp-c-text-2); }
.timings table tbody th { padding-block: 0; }
.timings table tbody:hover, .timings table tbody.open { background: var(--vp-c-bg-soft); }
.timings tbody button {
  display: flex;
  align-items: center;
  min-height: 2.75rem;
  gap: .56rem;
  text-align: left;
  width: 100%;
  padding: .55rem 0;
  font-weight: 500;
  line-height: 1.3;
  overflow-wrap: anywhere;
}
.timings tbody svg { color: var(--vp-c-brand-1); flex-shrink: 0; }
.timings tbody button:hover, .leader { color: var(--vp-c-brand-1); }
.rail { margin-top: .35rem; display: flex; background: var(--vp-c-divider); height: .23rem; }
.rail i { display: block; min-width: 1px; background: var(--vp-c-text-2); }
.rail .current { background: var(--vp-c-brand-1); }
.ratio { font-weight: 500 !important; }
.ratio span { display: block; font-size: .85em; font-weight: 600; }
.timings table td.details {
  text-align: left;
  padding: .95rem 1.2rem;
  font-size: .88rem;
  font-variant-numeric: tabular-nums;
}
.detail-line, .ranges { flex-wrap: wrap; justify-content: space-between; gap: .25rem .6rem; }
.detail-line { margin-bottom: .7rem; }
.ranges + .ranges { margin-top: .45rem; }
.detail-line a { font-family: var(--vp-font-family-mono); font-size: .82rem; }
.note { margin-top: .55rem; color: var(--vp-c-text-2); }
.empty { padding: 1rem 0; }
.empty button { color: var(--vp-c-brand-1); text-decoration: underline; min-height: 2.75rem; }
.short { display: none; }
@container (max-width: 36rem) {
  .counts { float: none; display: block; margin-top: .28rem; }
  .filter { max-width: none; order: 3; flex-basis: 100%; }
  .timings table :is(th,td) { padding-inline: .36rem; font-size: .89rem; }
  .short { display: inline; }
  .long { display: none; }
  .ranges span:last-child { flex-basis: 100%; color: var(--vp-c-text-2); }
}
@container (max-width: 24rem) {
  .timings table :is(th,td) { padding-inline: .2rem; font-size: .83rem; }
  .timings table th:first-child { width: 34%; }
  .timings tbody button { gap: .28rem; }
  .timings tbody svg { width: .62rem; }
  .timings table td.details { padding: .8rem; }
  .measure, .sort { flex: 1 1 100%; }
  .tools button { flex-grow: 1; }
  .tools { gap: .4rem; }
}
</style>
