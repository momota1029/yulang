"""Generate an inlineable report from measured values only."""
import csv
from pathlib import Path
import sys
from xml.etree import ElementTree as ET

p=Path(sys.argv[1])
def read(file):
    with (p/file).open() as f:
        return list(csv.DictReader(f))

ink="#192E40"
warm="#007668"
first="#4567A7"
grid="#DCE4EC"
root=ET.Element("svg",xmlns="http://www.w3.org/2000/svg",viewBox="0 0 880 632",
                width="880",height="632",role="img")
ET.SubElement(root,"title").text="初回と再検査での主な時間配分と、履歴を入れ替えた後の未解放要求量"
def put(tag,**attrs):
    return ET.SubElement(root,tag,{k.replace('_','-'):str(v) for k,v in attrs.items()})
def text(x,y,s,size=15,color=ink,anchor="start",weight=400):
    put("text",x=x,y=y,fill=color,font_family="Noto Sans, IPAexGothic, sans-serif",
        font_size=size,font_weight=weight,text_anchor=anchor).text=s
def line(x1,y1,x2,y2,color=grid,w=1):
    put("line",x1=x1,y1=y1,x2=x2,y2=y2,stroke=color,stroke_width=w)
def dot(x,y,c,r=4):
    put("circle",cx=x,cy=y,fill=c,r=r)
put("rect",width=880,height=632,fill="#FFFFFF")
text(28,37,"43 本の検査時間に占める割合",21,weight=700)
for x,label,c in [(458,"初回",first),(560,"再検査の中央値と範囲",warm)]:
    dot(x,31,c,6)
    text(x+14,36,label)
zones={(r["sample"],r["key"]):r for r in read("phases.csv") if r["axis"]=="zone"}
zones.update({(r["sample"],r["slice"]):r for r in read("slices.csv") if r["file"]==""})
def x(v):
    return round(208+float(v)*11.4,1)
for i in range(0,51,10):
    line(x(i),78,x(i),331)
    text(x(i),69,str(i)+"%",13,anchor="middle")
for i,(k,label) in enumerate([("Headers","ヘッダの検査・復元"),("binding-expr","束縛と式"),
        ("delayed","途中と末尾の再訪"),("Prepare","検査の準備"),("Inspection","文の事前検査"),
        ("Branch","区間グラフと命令"),("Final","最終の保存値検査")]):
    y=96+i*36
    text(28,y+5,label)
    a,b=[zones[s,k] for s in ("first","warm")]
    line(x(a["pct_median"]),y-4,x(b["pct_median"]),y+4,"#ADC1D0",2)
    line(x(b["pct_min"]),y+4,x(b["pct_max"]),y+4,warm,3)
    dot(x(a["pct_median"]),y-4,first,4.5)
    dot(x(b["pct_median"]),y+4,warm,5.5)
    text(845,y+5,f'{float(b["pct_median"]):.1f}%',15,warm,"end",600)
line(28,346,850,346)
text(28,381,"同じ 2 枠に 3 種類の入力を通したときの保持量",20,weight=700)
text(844,379,"MiB  ／  各検査の直後",14,anchor="end")
def y(v):
    return round(555-2.2*v,1)
for tick in range(0,61,20):
    line(70,y(tick),835,y(tick))
    text(55,y(tick)+4,str(tick),13,anchor="end")
rows=[r for r in read("threads.csv") if r["thread"]=="0" and r["phase"] not in ("before","start")]
assert len(rows)==23
for start,end,label in [(0,8,"2 種を反復"),(9,14,"3 種で入替"),(15,20,"最初の 2 種へ"),(21,22,"解放")]:
    if start:
        line(74+34*start,410,74+34*start,561,"#9CB2C5")
    text(91+17*(start+end),581,label,14,anchor="middle")
points=[(91+34*i,y(int(r["live"])/2**20)) for i,r in enumerate(rows)]
for i,(pos,level) in enumerate(points):
    if i:
        line(*points[i-1],pos,level,ink,2)
    dot(pos,level,warm if i<21 else "#BF530E",4)
text(28,614,"標準環境と入力を準備した後からの増分。最後の 2 点は両枠の消去後とスレッド終了後。",14)
ET.indent(root)
(p/"profile.svg").write_text(ET.tostring(root,encoding="unicode")+"\n")
