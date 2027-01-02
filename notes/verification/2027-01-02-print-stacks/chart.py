"""Render the phase summary from the checked-in tables with no dependencies."""
from pathlib import Path
from statistics import median
import csv
import sys

root = Path(sys.argv[1])
with (root/"wall.csv").open() as f:
    wall = list(csv.DictReader(f))
with (root/"groups.csv").open() as f:
    data = {(r["case"], r["group"], r["part"]): float(r["percent"]) for r in csv.DictReader(f)}
palette = {
    "inference": ("型推論", "#23538a"), "expansion": ("呼び出し展開", "#167974"),
    "archive": ("保存用データ作成", "#f5b741"), "compile-other": ("他のコンパイル", "#7b6bb4"),
    "restore": ("復元", "#775333"), "writer": ("文書生成", "#bb4d32"),
    "pdf": ("PDF 出力", "#436c12"), "other": ("その他", "#dce3eb"),
}
parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="496" viewBox="0 0 1000 496" role="img">',
         '<title>Yuami の初回と再実行でのユーザー CPU 標本の割合</title>',
         '<rect width="1000" height="496" fill="#fbfcfe" rx="14"/>',
         '<g font-family="system-ui, sans-serif" fill="#14273a" style="font-variant-numeric:tabular-nums">']


def text(x, y, label, size=15, anchor="start", color="#14273a", weight=500):
    parts.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" fill="{color}" font-weight="{weight}">{label}</text>')


text(30, 39, "Yuami  /  組版の CPU プロファイル", 23, weight=700)
text(970, 38, "73b18eea7c    ·    i7-12700    ·    release", 14, "end", "#455c73")
for group, title, y, labels in [
        ("cold", "初回保存", 86, ["inference", "expansion", "archive", "compile-other", "writer", "other"]),
        ("same", "同一原稿の再実行", 269, ["restore", "writer", "pdf", "other"])]:
    text(30, y, title, 19, weight=650)
    x = 234
    for label in labels:
        name, color = palette[label]
        parts.append(f'<rect x="{x}" y="{y-11}" width="12" height="12" rx="2" fill="{color}"/>')
        text(x+19, y, name, 14)
        x += len(name)*14+45
    for case, caption, top in [("math", "32 式", y+17), ("paper", "本文 163 段落", y+73)]:
        x = 161
        text(30, top+27, caption, 16)
        for label in labels:
            pct = data[case, group, label]
            if label == "other" and group == "cold":
                pct += data[case, group, "pdf"]
            name, color = palette[label]
            w = 6.9*pct
            parts.append(f'<rect x="{x:.2f}" y="{top}" width="{w:.2f}" height="42" fill="{color}"><title>{name} {pct:.2f}%</title></rect>')
            if w >= 44:
                ink = "#14273a" if label in ("other", "archive") else "white"
                text(round(x+w/2), top+26, f"{pct:.1f}%", 13 if w < 68 else 16, "middle", ink, 650)
            x += w
        assert abs(x-851) < .1
        ms = median(int(r["wall_ns"]) for r in wall
                    if r["case"] == case and r["mode"] == group and int(r["trial"])) / 1e6
        text(970, top+27, f"{ms:.1f} ms", 17, "end", weight=650)
text(30, 436, "棒は CPU 標本の割合。右は採取なしで CLI 起動から PDF 保存・終了までを測った中央値。", 15, color="#455c73")
text(30, 467, "初回のその他には PDF 出力を含む。実時間と CPU 標本はそれぞれ 3 回測定。", 14, color="#455c73")
parts.append("</g></svg>")
(root/"profile.svg").write_text("\n".join(parts)+"\n")
