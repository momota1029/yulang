# 引数と戻り値にリスト型を指定した折り畳み

[前段](../2026-12-29-prefix-types/README.md)で見つけた再現例を
[条件](plan.md)に沿って調べた。`3f48db17c8` は呼び出し元と別の引数の値を保ったまま、
不要になった変換前の値を使い切る。リストを前後に伸ばす、またはすでに処理した列の前に
`[x, ..a]` と展開するコードが対象となった。

```yu
my pick (column:list float) =
    my add(a:list float, i:int): list float =
        if std::int::mod(i,11)>0: a+[column[4999-i]] else: a
    my initial = (0..<1).map: \i -> column[4999-i]
    (1..<5000).fold initial add
```

## 最後の読み出し

- `move` では、正格なリスト引数の元のスロットから `Cast` へ所有権を渡す。
  新しいスロットにだけ名前が結び付く。これだけでは追加で行われるコピーは減らなかった。
  小さな実行例で命令と所有者数を調べると、2 回目の追加の直前に所有者は既に 1 つだった。
  引数を 1 つだけ受け取った一時的な関数による共有は残っていない。
- `chain` では、ジャンプ先が `Cast → Copy → Cast → Return` の場合にも、
  どの入力を後で使うか伝える。[直前の実装](../2026-12-29-branch-appends/README.md)は
  `Cast → Return` までだった。各命令が直前の結果を受け取る単一の列に限り、
  1 ジャンプ当たりの解析量を転送 8 命令までに制限する。再利用時に必要なのは
  最終使用の証拠であり、元の変換・複写・復帰はすべて実行する。
- `finish` では `[x, ..a]` の展開直前にも `Cast` が挟まるため、
  変換前の入力も、最後の使用と確定したときに移す。後から読む別名は保持する。
  最適化を行わないソースデバッガでは元の引数もそのまま残す。

[Arguments.lean](Arguments.lean) では、当該の引数を直接観察せず変換結果と他の入力から
決まる処理を扱う。[Chain.lean](Chain.lean) では、直前の結果を読む変換列の
先頭への入力と窓の長さが同じなら、最後の結果も一致することを扱う。
Lean 4.35.0、`--trust=0`、警告をエラーにして検査。4 補題とも `propext`、`Quot.sound` に依存。
Rust の全命令やレジスタ割り当てとの対応は未証明。部分適用と再開、同じ列を複数の引数に
渡す場合、引数を通常読み出しに戻して保存した場合と新しい形式の読み戻しを回帰テストで確認した。

## どの変更が必要だったか

[1,250 行の実行区間](interval.py)で初期値 1 個から 1,136 個を追加する。
[Callgrind の計数](ir.tsv)は入力作成後から戻り値を得るまで。
左側は `Sequence::materialize` が要素を読む回数、右側は総命令数（百万単位）。

| 処理 | scoped（前段） | move | chain | finish（採用） |
|---|---:|---:|---:|---:|
| 末尾 | 647,067 / 79.39 | 647,067 / 79.44 | 1,252 / 7.04 | 1,252 / 6.94 |
| 先頭 | 1,295,154 / 196.08 | 1,295,154 / 196.13 | 1,254 / 7.05 | 1,254 / 6.94 |
| 展開 | 647,067 / 79.56 | 647,067 / 79.63 | 647,067 / 79.63 | 1,252 / 6.69 |
| 有理数の末尾 | 647,067 / 82.65 | 647,067 / 82.70 | 1,252 / 7.07 | 1,252 / 6.97 |

[記録した追加のコピー](finish-typed.txt)は末尾追加で 5,000 行なら
10,330,785 → 1 個、10,000 行なら 41,318,595 → 1 個。
先頭追加では左の 1 要素だけを数えるため 4,545 個のまま、展開では両版とも 0 個だった。
その場合は上表のように右側の列を作り直すときの読み出しを別に調べた。

## 実行時間

コンパイル済みのプログラムを毎回新しい VM に渡し、入力の構築、折り畳み、
長さと両端の検査を含めた。[入力列](../2026-12-29-prefix-types/orders.py)と
[型指定](../2026-12-29-prefix-types/typed.py)は前段と同じ。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`、
mimalloc、JIT 無効。予熱 1 組の後 AB・BA・AB の 3 組。
[測定値](finish-typed.csv)はミリ秒の中央値と範囲で示す。
行数で指定した 2 例を除き 5,000 行。最初の要素と 11 の倍数以外の行を残す。

| 形 | 前段 | finish | 中央値比 |
|---|---:|---:|---:|
| 末尾 | 113.09（105.66〜116.65） | 2.14（2.13〜2.22） | 52.78 倍 |
| 先頭 | 338.53（319.65〜338.73） | 3.47（2.75〜4.27） | 97.61 倍 |
| 展開 | 109.82（108.40〜111.25） | 2.26（2.23〜2.27） | 48.66 倍 |
| 有理数の末尾 | 127.98（122.21〜134.56） | 3.17（2.93〜3.36） | 40.37 倍 |
| 有理数の先頭 | 856.47（828.53〜856.67） | 3.04（2.67〜3.22） | 281.32 倍 |
| 末尾 1,250 行 | 9.63（9.57〜9.68） | 1.09（0.66〜1.13） | 8.83 倍 |
| 末尾 10,000 行 | 448.63（434.30〜458.14） | 4.66（4.21〜4.82） | 96.22 倍 |

[試作 chain](chain-typed.csv)で展開は 94.34 → 94.39 ms。
[追加のコピー数](chain-typed.txt)が 0 でも、変換元と共有して展開時に複製していた。
[引数と結果の型を明記しない対照](../2026-12-29-prefix-types/stable.py)は
予熱 2 組の後 ABBA と BAAB 各 64 組、各版の 2 回の平均を用いた。
[chain](chain-stable.csv)と [finish](finish-stable.csv) をそれぞれ前段と比較した。
finish の 7 条件と前段の 257 行の変化は −5.47% 〜 +2.53%。
4 組ずつ 5,000 回再抽出した 95% 区間はすべてゼロを含む。

## 再現

[復元手順](versions.sh)で前段と[途中の版](chain.patch)も作る。各版の実験用ソース、
標準ライブラリ、計測器と照合した。`move` には今回新しく追加した回帰テストのうち
1 件が失敗する状態を残した。コピー数の期待が 1、実測は 28。
[計測記録](meter.tsv)は 80 起動、合計 135.39 秒。
このほかに 12 行の実行でレジスタを追跡した。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
c=$v/2026-12-29-column-scans
d=$v/2026-12-29-argument-casts
p=$v/2026-12-29-prefix-types
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" scoped move chain finish
cd "$w/scoped"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
for t in chain finish; do
    for name in typed stable; do
        nice -n10 taskset -c 6-8 python3 -B "$p/$name.py" "$w/scoped-rlib" "$w/$t-rlib" \
            >"$w/$t-$name.csv" 2>"$w/$t-$name.txt"
        python3 -B "$p/$name.py" "$w/$t-$name.csv"
    done
done
for t in scoped move chain finish; do
    mkdir "$w/$t-ir"
    python3 -B "$d/interval.py" "$w/$t-ir"
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" append front spread rational
done
python3 -B "$p/ir.py" "$w/"{scoped,move,chain,finish}"-ir"
```

## 統合検査

上記の `finish` までを単独で JIT 付きの既存テストにかけると、
`rectangular` の 6 件で行列の一括処理件数が不足した。
入れ子の反復を認識する箇所で、値を最後に読む `Take` も同じスロットの現在値を
読むことを反映した（`769888dde5`）。計時はこの追加修正を含めていない。

`f47a93fb2e` からの前段と本段を合わせ、追加修正後、期待値を変えずに
`syntax,pdf,jit` の列処理単体 45 件、`cps_runtime` 503 件、`script_rows` 1,146 件が通った。
非 JIT の対象テストは 3,722 件通過、15 件除外、別に `math_pdf` は
参照フォントと LuaLaTeX のログを用意して 5 + 262 件通過。
書式、依存関係、ワークスペース、最小構成、Playground と Yumark エディタの Wasm 検査も通過
（Wasm では既存の `letter` 未使用警告あり）。

その後の統合では `ba50c05a05` で `math_pdf` の 267 件と列・リスト等の
1,913 件が通過。リストの型検査の変更を取り込んだ `058162da43` では
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` と、
`syntax,pdf` の列処理単体 36、`cps_runtime` 503、`script_lists` 158、
`script_nested_columns` 75、`script_rows` 1,150 件が通過した。
載せ直し前後の `crates/yu-core` の変更差分は同一。計時は上記の固定した比較版で行った。
