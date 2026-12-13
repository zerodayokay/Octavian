<script setup lang="ts">
import { ref } from 'vue'

const frame = ref<HTMLButtonElement>()
const dialog = ref<HTMLDialogElement>()
const image = ref({ src: '', alt: '' })

function expand() {
  const original = frame.value?.querySelector('img')
  if (!original || !dialog.value) return
  image.value = { src: original.currentSrc || original.src, alt: original.alt }
  dialog.value.showModal()
  dialog.value.querySelector('.detail')?.scrollTo(0, 0)
}
</script>

<template>
  <figure class="plate">
    <button ref="frame" class="preview" type="button" aria-haspopup="dialog" @click="expand">
      <slot />
      <span>
        <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
          <path d="M4 10V4h6m4 0h6v6m0 4v6h-6m-4 0H4v-6" fill="none" stroke="currentColor" stroke-width="1.7"/>
        </svg>
        Enlarge diagram
      </span>
    </button>
    <dialog ref="dialog" :aria-label="image.alt" @click.self="dialog?.close()">
      <div class="controls">
        <button type="button" autofocus @click="dialog?.close()">Close
          <svg viewBox="0 0 24 24" width="20" height="20" aria-hidden="true">
            <path d="M5 5l14 14M5 19 19 5" fill="none" stroke="currentColor" stroke-width="1.6"/>
          </svg>
        </button>
      </div>
      <div class="detail" tabindex="0">
        <img v-if="image.src" :src="image.src" :alt="image.alt">
      </div>
    </dialog>
  </figure>
</template>

<style scoped>
.plate { margin: 2rem 0; }
.preview { cursor: zoom-in; display: block; width: 100%; color: var(--vp-c-text-2); }
.preview:hover, .controls button:hover { color: var(--vp-c-brand-1); }
.preview span, .controls button {
  display: flex;
  align-items: center;
  min-height: 2.75rem;
  gap: .5rem;
  justify-content: flex-end;
  font-size: .9rem;
  font-weight: 500;
}
.plate :deep(img) { margin: 0; width: 100%; height: auto; color-scheme: light; }

dialog {
  padding: 0;
  margin: auto;
  background: var(--vp-c-bg);
  color: var(--vp-c-text-1);
  border: 1px solid var(--vp-c-divider);
  max-width: min(96vw, 80rem);
  max-height: 94dvh;
  overflow: hidden;
}
dialog::backdrop { background: #10100edf; }
.controls { display: flex; justify-content: flex-end; padding: .2rem 1rem; }
.detail { max-height: calc(94dvh - 3.4rem); overflow: auto; overscroll-behavior: contain; }
.detail img { width: clamp(46rem, 90vw, 78rem); max-width: none; }
</style>
