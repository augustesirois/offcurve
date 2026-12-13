import { defineConfig } from 'vite'
import { fileURLToPath } from 'node:url'

const root = fileURLToPath(new URL('.', import.meta.url))

export default defineConfig({
  build: {
    target: 'es2022',
    chunkSizeWarningLimit: 700,
    rollupOptions: {
      input: { main: root + 'index.html', app: root + 'app/index.html' },
    },
  },
  define: { 'process.env': {} },
  server: { port: 5195, strictPort: true },
})
