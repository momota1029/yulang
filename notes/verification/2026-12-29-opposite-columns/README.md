# 一方または両方を後ろから読む列演算

[計画](plan.md)と[他の処理系との比較](../2026-12-29-array-comparison/README.md)。
`702db023fe` では、範囲・長さ・入力の型を検査し、逆順の列を含む実数二列の
四則演算を左右の順序を保って直接出力する。向きは整列時に記録する。結果が
確定しない場合には従来どおり反転列を作って渡す。直接計算した場合は順方向用の
キャッシュに入れない。AVX2 対応の x86_64 では 4 個ずつ読み、逆向きの入力だけ
レジスタ内で並べ替える。NaN の正規化も行う。端数と他の CPU はスカラー処理。

[Facing.lean](Facing.lean) の `same` と `pair` は、正逆それぞれの添字の範囲と
両オペランドの順序を扱う。Lean 4.35.0 で `--trust=0`、警告のエラー化と
`#print axioms` を検査。公理は `propext` と `Quot.sound`。
命令選択やメモリの初期化を含む Rust 実装の証明ではない。

## 比較

[元の測定](../2026-12-29-offset-reads/README.md)と同じ用意済みの 20 万行。
`xs[i]-xs[n-1-i]` を各行に出力する。CPU 8 に固定し、予熱 2 組の後、
ABBA・BAAB 各 64 組。各組の同じ版 2 回の平均を取り、その中央値を ms で示す。
連続 4 組単位で組の対応を保った 5,000 回の再抽出の中央 95% を添えた。
[命令数](ir.tsv)は別に Callgrind で VM 呼び出しを囲った値。

| 比較元 | 候補 | 中央値の変化 (ms) | 短縮した組 | 変化率と再抽出区間 | 候補の命令数 |
| --- | --- | ---: | ---: | ---: | ---: |
| zero | [反転イテレータ](facing.txt) | 0.620 → 0.428 | 126/128 | −31.00% [−34.54, −28.99] | 3,011,398 |
| zero | [添字](indexed.txt) | 0.423 → 0.323 | 110/128 | −23.65% [−25.99, −19.85] | 5,211,359 |
| ends | [4 個組](chunks.txt) | 0.487 → 0.366 | 122/128 | −24.92% [−33.78, −19.53] | 3,961,532 |
| ends | [AVX2](simd.txt) | 0.368 → 0.204 | 127/128 | −44.67% [−48.55, −40.22] | 1,061,507 |
| ends | [演算の選択もループ外](dispatch.txt) | 0.303 → 0.165 | 127/128 | −45.59% [−48.66, −40.76] | 761,510 |

比較元の命令数は `zero` が 1,541,651、`ends` が 1,541,653。最初の二案では
近傍を順に加減する `neighbors` が +28.41%、+26.55% となった。後の三案は
[逐次更新](../2026-12-29-ordered-steps/README.md)を含む
[別の基準版](../2026-12-29-prepend-selection/README.md)と比較した。
基準版と負荷の異なる行どうしの時間差は効果とみなせない。最後の案では
`neighbors` は 0.273 → 0.269 ms [−4.47, +1.45]%。反転単独、隣接差分、
定数ずらし、条件選択、不規則な添字も区間が 0 を含む。反転単独の命令数は
1,209,907 → 609,980 だが、時間短縮を確認できる精度には届かなかった。

[10 ケースの全文](dispatch-full.txt) 10,568,292 バイトを Python の期待値と比較。
4 演算、3 通りの向き、NaN・符号付きゼロ・無限大と端数をテストした。
VM の該当テストと、先頭に 3 語置いた出力に対する長さ 0〜520 の
[独立検査](check.rs)で Memcheck のエラーは 0 件。
[計時回数](meter.tsv)は 100 起動、合計 208.37 秒。

## 再現

[列の走査](../2026-12-29-column-scans/README.md)と同じツール、Valgrind のヘッダ、
オフラインで利用可能な依存関係を使う。`versions.sh` は測定ごとのソースを復元する。
`ends` とその派生に `1dbe2e4921` は含めない。

```bash
set -euo pipefail
v=$(realpath notes/verification)
d=$v/2026-12-29-opposite-columns
p=$v/2026-12-29-offset-reads
r=$v/2026-12-29-column-scans
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$r/build.sh" "$w" zero facing indexed ends chunks simd dispatch
cd "$w/finish"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
for t in facing indexed chunks simd dispatch; do
    a=ends
    if [[ $t == facing || $t == indexed ]]; then a=zero; fi
    bash "$p/full.sh" "$p" "$w/$t-rlib/yuami" | cmp - "$d/dispatch-full.txt"
    nice -n9 taskset -c 6-8 python3 -B "$p/windows.py" 128 "$w/$a-rlib" "$w/$t-rlib" \
        ends reverse difference shift selection identity neighbors > "$w/$t.csv"
    python3 -B "$p/windows.py" 128 "$w/$t.csv"
done
for t in zero facing indexed ends chunks simd dispatch; do
    tasks=(ends reverse difference)
    case "$t" in zero|facing|indexed) ;; *) tasks+=(neighbors) ;; esac
    mkdir "$w/$t-ir"
    python3 -B "$p/windows.py" --inputs "$w/$t-ir" 200000 "${tasks[@]}"
    nice -n11 taskset -c 11-12 bash "$r/ir.sh" "$w/$t-rlib" "$w/$t-ir" "${tasks[@]}"
done
python3 -B "$p/counts.py" "$w/"{zero,facing,indexed,ends,chunks,simd,dispatch}-ir
cp "$d/check.rs" "$w/"
cp "$(find "$w/dispatch/crates/yu-core/src" -path '*/lanes/portable/packed/opposite.rs')" "$w/"
rustc --edition 2024 -O "$w/check.rs" -o "$w/check"
valgrind --tool=memcheck --error-exitcode=42 --leak-check=full "$w/check"
```
