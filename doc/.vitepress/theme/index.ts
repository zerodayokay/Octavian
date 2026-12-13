import { defineAsyncComponent } from 'vue'
import type { Theme } from 'vitepress'
import DefaultTheme from 'vitepress/theme-without-fonts'
import OctavianHome from './OctavianHome.vue'
import EngineFigure from './EngineFigure.vue'
import './theme.css'

export default {
  extends: DefaultTheme,
  enhanceApp({ app }) {
    app.component('OctavianHome', OctavianHome)
    app.component('EngineFigure', EngineFigure)
    app.component('Timings', defineAsyncComponent(() => import('./Timings.vue')))
  },
} satisfies Theme
