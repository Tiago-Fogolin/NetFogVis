import { defineConfig } from 'vite';
import { resolve } from 'path';

export default defineConfig({
  build: {
    lib: {
      entry: resolve(__dirname, 'src/index.js'),
      name: 'NetFogViewer',
      fileName: 'netfog-viewer',
    },
    rollupOptions: {
      external: []
    },
  },
});
