<script setup>
import { computed } from "vue";
import { useData, withBase } from "vitepress";
import { projects } from "../../projects.mjs";

const props = defineProps({ project: String });
const { page, lang } = useData();
const ja = lang.value === "ja";
const name = computed(() => props.project || page.value.relativePath.replace(/\.md$/, ""));
const file = computed(() => projects[name.value]);
const media = "/reference/previews/";
const report = media + "report-" + lang.value;
const output = computed(() => ({
  "first-document": [report + ".pdf", "PDF"],
  "first-game": [media + "target.png", "PNG"],
  "first-music": [media + "chord.wav", "WAV"],
  "first-video": [media + "scene.mp4", "MP4"],
})[name.value]);
</script>

<template>
  <figure class="project">
    <a v-if="name === 'first-document'" :href="output[0]" class="preview" target="_blank" rel="noopener">
      <img :src="report + '.png'" :alt="ja ? '夕暮れの灯台と、4、8、6 kmの区間を示す棒グラフ（PDF）'
        : 'Open the PDF showing the lighthouse and a bar chart of the 4, 8 and 6 km legs.'">
    </a>
    <a v-else-if="name === 'first-game'" :href="output[0]" class="preview" target="_blank" rel="noopener">
      <img :src="output[0]" :alt="ja ? '山の上で月が太陽に重なるゲーム画面を拡大'
        : 'Enlarge the game frame showing the moon crossing the sun above the mountains.'">
    </a>
    <div v-else-if="name === 'first-music'" class="preview sound">
      <div class="timbres"><span>keys</span><span>glass</span></div>
      <img :src="media + 'chord.png'" alt="">
      <audio controls preload="none" :src="output[0]"
        :aria-label="ja ? '同じ和音をkeys、glassの順に再生' : 'One chord on keys, then glass'"></audio>
    </div>
    <video v-else class="preview" controls playsinline preload="none" :poster="media + 'scene.jpg'"
      :src="output[0]" :aria-label="ja ? '蛍が湖の上で8の字を描く無音動画' : 'A firefly traces a figure eight over a lake, silent'"></video>
    <figcaption>
      <slot />
      <div class="files">
        <a :href="withBase('/examples/' + file)" :download="file">
          {{ ja ? '原稿を保存' : 'Download' }} <span>{{ file }}</span>
        </a>
        <a :href="output[0]" download>{{ ja ? '完成例' : 'Output' }} · {{ output[1] }}</a>
      </div>
    </figcaption>
  </figure>
</template>

<style scoped>
:global(.project-grid) {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(min(100%, 272px), 1fr));
  gap: 24px 18px;
  margin: 24px 0;
}
.project {
  display: flex;
  flex-direction: column;
  min-width: 0;
  margin: 0;
  border: 1px solid var(--vp-c-divider);
  border-radius: 14px;
  background: var(--vp-c-bg-elv);
  overflow: hidden;
}
.preview, .preview img { display: block; width: 100%; }
.preview { aspect-ratio: 16/9; background: #101627; }
a.preview:focus-visible { outline: 3px solid var(--vp-c-brand-1); outline-offset: -4px; }
.preview img { height: 100%; object-fit: contain; }
.sound {
  display: flex;
  flex-direction: column;
  justify-content: space-evenly;
  background: linear-gradient(125deg, #112d38, #195968);
  padding: 0 5%;
  container-type: inline-size;
}
.timbres {
  display: grid;
  grid-template-columns: 1fr 1fr;
  color: #fff3d5;
  text-align: center;
  font: 500 clamp(14px, 5cqw, 22px) var(--vp-font-family-mono);
}
.sound img { height: auto; }
audio { width: 100%; height: clamp(36px, 15cqw, 48px); }
figcaption { flex: 1; display: flex; flex-direction: column; padding: 0 16px; }
figcaption :slotted(p) { margin: 12px 0 0; font-size: 15px; line-height: 1.6; }
figcaption :slotted(p:first-child) { font-size: 17px; font-weight: 600; }
figcaption :slotted(p:last-of-type) { margin-bottom: 14px; }
.files {
  margin-top: auto;
  display: flex;
  justify-content: space-between;
  flex-wrap: wrap;
  gap: 0 8px;
  font-size: 13px;
  line-height: 44px;
}
.files a { text-decoration: none; }
.files a:hover { text-decoration: underline; }
.files span { font-family: var(--vp-font-family-mono); }
</style>
