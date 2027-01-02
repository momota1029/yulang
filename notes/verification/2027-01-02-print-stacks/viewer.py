"""Generate an offline, searchable view of the six CPU profiles."""
import json
from collections import Counter, defaultdict
from pathlib import Path
import sys
from report import samples

root, out = map(Path, sys.argv[1:])
index = {}
sets = defaultdict(Counter)
for case, mode, _, stack in samples(root):
    path = []
    for name, sites in stack:
        name = name.split("::<", 1)[0]
        if len(name) > 132:
            name = name[:129] + "…"
        site = next((s for s in sites if s.startswith(("branch/", "script/", "core/", "pdf/"))), sites[0])
        path.append(index.setdefault((name, site), len(index)))
    sets[case + "-" + mode][tuple(path)] += 1
data = [list(index), {k: list(v.items()) for k, v in sets.items()}]
payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
assert "/home/" not in payload and "/tmp/" not in payload
page = """<!doctype html>
<html lang="ja"><meta charset="utf-8"><title>Yuami · 組版の CPU プロファイル</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
*{box-sizing:border-box}body{background:#f2f5f9;color:#192b42;margin:0;font:15px system-ui,sans-serif}
main{max-width:1080px;margin:24px auto;padding:0 16px}h1{font-size:23px}
section{background:white;padding:20px;border-radius:13px}header{display:flex;flex-wrap:wrap;gap:12px;align-items:center}
button,select,input{font:inherit;color:inherit;background:white;border:1px solid #cbd5e1;padding:8px;border-radius:6px;max-width:100%}
input[type=search]{flex:1;min-width:160px}button,select{cursor:pointer}
button:hover,button:focus-visible{background:#e4effa;color:#104e92}
#path{display:flex;flex-wrap:wrap;gap:4px}#path button{font:13px monospace;overflow-wrap:anywhere}
#rows button{display:grid;width:100%;grid-template-columns:72px 62px minmax(0,1fr);text-align:left;position:relative;isolation:isolate;border:none;border-bottom:1px solid #ecf0f3;border-radius:0;font-variant-numeric:tabular-nums}
#rows button::before{position:absolute;content:"";inset:0 auto 0 0;width:var(--w);background:#d0ece6;z-index:-1}
#rows button code{overflow-wrap:anywhere}small{color:#46637c}p{line-height:1.6}
svg{width:100%;height:auto}summary{cursor:pointer;padding:6px 0}#caption{font-weight:600}
</style>
<main><h1>Yuami · 組版の CPU プロファイル</h1>
<details><summary>初回保存と再実行の全体図</summary>CHART</details>
<section><header><select id="case" aria-label="原稿"><option value="math">32 式</option><option value="paper">本文 163 段落</option></select>
<select id="mode" aria-label="区間"><option value="cold">初回保存</option><option value="same">同一原稿</option><option value="writer">文書生成のみ</option></select>
<select id="direction" aria-label="表示順"><option value="callee">実行位置から呼び出し元へ</option><option value="caller">呼び出し元から実行位置へ</option></select>
<label><input type=checkbox id="site">行別</label><input type=search placeholder="例　expand_call" id="filter" aria-label="スタック全体を検索"></header>
<p id="caption"></p><p id="path"></p><div id="rows"></div>
<p><small>行を選ぶと次のフレームへ進む。上の経路から戻れる。左から絞り込み後の全標本に対する割合、標本数、関数。検索は呼び出し列のどこかに一致する標本を残す。行別ではフレーム内のプロジェクトの行を優先する。</small></p>
</section><p><small>73b18eea7c · Linux task-clock:u · 3,001 Hz · スタック上限 127。初回には呼び出し元が途中で切れた標本がある。表示名は型引数などを省略。割合は実時間の比率とは異なる。</small></p></main>
<script>
const [frames,sets]=PAYLOAD;
const el=id=>document.getElementById(id);
let trail=[];
function add(parent,text,action){
  const b=document.createElement('button');b.textContent=text;b.onclick=action;el(parent).append(b);return b;
}
function draw(){
 const items=sets[el('case').value+'-'+el('mode').value], rev=el('direction').value==='caller', q=el('filter').value.toLowerCase();
 const labels=frames.map(([name,pos])=>name+(el('site').checked?'  ·  '+pos:''));
 const hit=frames.map(f=>f.join(' ').toLowerCase().includes(q));
 const totals=new Map();let all=0,filtered=0,current=0;
 for(const [path,n] of items) {
   all+=n;
   if(q && !path.some(i=>hit[i]))continue;
   filtered+=n;
   const at=i=>labels[path[rev?path.length-1-i:i]];
   if(!trail.every((s,i)=>s===at(i)))continue;
   current+=n;
   const key=at(trail.length)??'〈終端〉';
   totals.set(key,(totals.get(key)||0)+n);
 }
 el('caption').textContent='現在の経路 '+current+'　検索一致 '+filtered+'　全標本 '+all;
 el('path').replaceChildren();el('rows').replaceChildren();
 add('path','先頭',()=>reset());
 trail.forEach((s,i)=>add('path',s,()=>{trail.length=i+1;draw()}));
 for(const [s,n] of [...totals].sort((a,b)=>b[1]-a[1])){
   const b=add('rows','',()=>{if(s!=='〈終端〉'){trail.push(s);draw()}});
   b.style.setProperty('--w',100*n/current+'%');
   for(const [tag,val] of [['strong',(100*n/filtered).toFixed(1)+'%'],['span',n],['code',s]]){
     const cell=document.createElement(tag);cell.textContent=val;b.append(cell);
   }
 }
}
function reset(){trail=[];draw()}
for (const id of ['case','mode','direction','site','filter']) el(id).oninput=reset;
reset();
</script></html>"""
(out/"profile.html").write_text(page.replace("CHART", (out/"profile.svg").read_text()).replace("PAYLOAD", payload))
