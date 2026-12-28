# 添字を四つずつ検査して出力をまとめる

[計画](plan.md)。整数列を添字として別の列を読む。20 万個の添字
`i*131071 % 200000` は 0 から 199999 の並べ替えであり、連続区間の読み出しとは異なる。
`identity` では `xs[i]`、`scattered` では `xs[n+2-i]` を読む。
既存の直接読み出し `1dbe2e4921` も含む `joint` が基準。
`125b4b38f4` の変更を加えたものが `slots`。両方とも
[同じ版](versions.sh)の標準ライブラリと依存関係を使う。

## 読み出し順と失敗

添字の変換をループの外で選び、一つずつ範囲を検査する。出力の長さと同じだけ
空き領域を借り、四つ組と端数を順に初期化する。入力の型、位置の計算、負数、
上限、列の長さの検査を残す。全件成功時だけ `Vec::set_len` を呼ぶ。
途中の失敗で既存の要素や長さは変わらず、通常の処理で再実行できる。
[GroupedReads.ordered](Groups.lean) は部分関数の順次適用と四つ組が
失敗を含めて一致することを示す。`lake env lean --trust=0 -DwarningAsError=true`
で検査。依存は `propext`、`Quot.sound`。Rust の未初期化領域に関する証明は含まない。

長さ 0～32、重複、各位置の不正な添字、既存の先頭要素と容量不足を単体テストした。
四つ組と端数の失敗を VM からも確認した。先頭要素と容量の追加検査前に
長さ 0～32 のテストを Memcheck で実行してエラー 0。
[10 入力の全出力](joint-full.txt)は 3 版とも Python の期待値と一致した（10,568,292 バイト）。

## 結果

[単独ループ](loops.rs)で 4 通りの書き込みを巡回した。[結果](loops.csv)のうち
同じ並べ替えを使う `stride` で 8 回を除いた 128 回の中央値は、順次追加 486.9 µs、
4 個追加 396.2 µs、空き領域へ順次書き込み 418.0 µs、空き領域へ 4 個ずつ 372.6 µs。

実際の VM は準備済み入力、CPU 8、ABBA と BAAB を各 64 組。予熱 2 組を除き、
組内 2 回の平均の中央値を示す。区間は連続 4 組単位の再標本化 5,000 回の中央 95%。
出力要素の取り出しと照合は計時外。[全時間](slots.txt)と[命令数](ir.tsv)を分けた。

| 処理 | joint → slots (ms) | 変化 | 短縮 | 区間 (%) | Callgrind Ir |
|---|---:|---:|---:|---:|---:|
| identity | 1.426 → 1.037 | −27.26% | 112/128 | −32.27 ～ −22.22 | 3,408,201 → 1,758,237 |
| scattered | 1.270 → 0.958 | −24.53% | 107/128 | −29.17 ～ −19.89 | 3,609,843 → 2,159,889 |
| 直接の連続区間 | 0.174 → 0.177 | +1.73% | 63/128 | −6.14 ～ +6.29 | — |

[4 個ずつ通常の追加を使う案](four.patch)も[基準から短縮](four.txt)し、
順に −16.88%、−17.23%。負荷が変動したので別系列同士の時間比は採用しない。
[直接比較](commit.txt)では `four` から `slots` で −5.99%、−1.95%。
[順序を入れ替えた比較](reverse_order.txt)では `slots` から `four` で
+5.02%、+1.13%。後者の両区間と前者の 2 件目の区間は 0 を含む。
追加の短縮量には幅がある。両入力で命令数も少なく、出力を最後に一括して
公開できる `slots` を採用した。

[7 処理系の巡回](../2026-12-29-array-comparison/README.md)を同条件で行った。
14 回予熱、84 回本測定。`identity` の中央値（ms）は次の通り。

| 系列 | Yuami | NumPy | R | V8 | OCaml | Rust | C |
|---|---:|---:|---:|---:|---:|---:|---:|
| [joint](joint.txt) | 1.0250 | 1.1881 | 1.4434 | 1.8041 | 1.6065 | 0.9131 | 0.8063 |
| [slots](slots_cross.txt) | 0.5992 | 0.8469 | 1.0186 | 1.3055 | 1.2130 | 0.7005 | 0.6053 |

`slots` 系列で Yuami の四分位範囲は 0.5266～0.6981、C は 0.5689～0.6828。
同じ系列の中でも重なりがある。

## 再現

WSL2、Core i7-12700、Rust 1.100.1、release、`syntax,pdf`、JIT 無効。
[計時の内訳](meter.tsv)は 102 起動・277.03 秒。以下はリポジトリ直下から実行する。
[入力生成](../2026-12-29-offset-reads/windows.py)と
[計時器](../2026-12-29-column-scans/balance.py)を共用する。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-indexed-gather
p=$v/2026-12-29-offset-reads
b=$v/2026-12-29-column-scans
other=$v/2026-12-29-array-comparison
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$b/build.sh" "$w" joint four slots
cd "$w/joint"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
rustc --edition 2024 -O "$d/loops.rs" -o "$w/loops"
taskset -c 8 "$w/loops" > "$w/loops.csv"
bash "$p/full.sh" "$p" "$w"/{joint,four,slots}-rlib/yuami
for t in four slots; do
  taskset -c 6-8 nice -n9 python3 -B "$p/windows.py" 128 "$w/joint-rlib" "$w/$t-rlib" \
    identity scattered direct shift difference ends reverse selection > "$w/$t.csv"
  python3 -B "$p/windows.py" 128 "$w/$t.csv"
done
for t in joint slots; do
  taskset -c 6-8 nice -n9 python3 -B "$other/versus.py" "$w/$t-rlib" > "$w/$t-cross.csv"
  python3 -B "$other/versus.py" "$w/$t-cross.csv"
done
cases=(identity scattered difference ends shift)
for t in joint four slots; do
  mkdir "$w/$t-ir"
  python3 -B "$p/windows.py" --inputs "$w/$t-ir" 200000 "${cases[@]}"
  bash "$b/ir.sh" "$w/$t-rlib" "$w/$t-ir" "${cases[@]}"
done
python3 -B "$p/counts.py" "$w"/{joint,four,slots}-ir
```

[追加比較の記録](commit.csv)は `192 four-rlib slots-rlib`、
[逆順](reverse_order.csv)は `256 slots-rlib four-rlib` として
`identity scattered direct` に限定した。
