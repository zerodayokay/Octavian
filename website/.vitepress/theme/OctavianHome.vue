<script setup lang="ts">
import { computed, onBeforeUnmount, ref } from 'vue'
import { withBase } from 'vitepress'
import portrait from '../../../doc/assets/octavian-logo.jpg'

const version = __OCTAVIAN_VERSION__
const command = "octavian -e 'print(6 * 7)'"
const copied = ref<'idle' | 'success' | 'error'>('idle')
const caption = computed(() => copied.value === 'success' ? 'Copied' : copied.value === 'error' ? 'Select to copy' : 'Copy')
const line = ref<HTMLElement>()
let reset: ReturnType<typeof setTimeout>
async function copy() {
  clearTimeout(reset)
  try {
    await navigator.clipboard.writeText(command)
    copied.value = 'success'
  } catch {
    if (line.value) window.getSelection()?.selectAllChildren(line.value)
    copied.value = 'error'
  }
  reset = setTimeout(() => copied.value = 'idle', 2500)
}
onBeforeUnmount(() => clearTimeout(reset))
</script>

<template>
  <main class="atlas">
    <section class="mast" aria-labelledby="engine">
      <div class="sheet mast-inner">
        <div class="mast-lead">
          <a class="imprint" :href="`https://github.com/zerodayokay/Octavian/releases/tag/v${version}`">
            <span class="issue-dot"></span> {{ version.replace('-prealpha.', ' · Pre-alpha ') }}
          </a>
          <h1 id="engine">Octavian</h1>
          <p class="deck">An embeddable JavaScript, TypeScript and WebAssembly engine written in Mk.</p>
          <div class="actions">
            <a class="cta" :href="withBase('/start')">Get started
              <svg width="19" height="19" viewBox="0 0 24 24" aria-hidden="true"><path d="M3 12h17m-7-7 7 7-7 7"/></svg>
            </a>
            <a class="more" :href="withBase('/architecture')">How it works</a>
          </div>
        </div>
        <div class="portrait">
          <img :src="portrait" width="1024" height="1024" alt="" fetchpriority="high">
        </div>
        <div class="try">
          <span aria-hidden="true">$</span>
          <code ref="line">{{ command }}</code>
          <button type="button" @click="copy" aria-label="Copy command">
            <svg viewBox="0 0 24 24" width="17" height="17" aria-hidden="true">
              <path v-if="copied === 'success'" d="m4 12 5 5 11-11"/>
              <path v-else d="M8 8h13v13H8z M4 16H3V3h13v1"/>
            </svg>
            <span aria-live="polite">{{ caption }}</span>
          </button>
        </div>
      </div>
    </section>
    <Content class="sheet directory" />
  </main>
</template>
