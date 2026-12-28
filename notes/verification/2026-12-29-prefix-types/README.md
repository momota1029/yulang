# 確認済みの型を先頭と末尾の追加で維持する

[分岐からの復帰](../2026-12-29-branch-appends/README.md)を直した後も、
5,000 行の逆順の選択で数百ミリ秒を要した。
[調査](plan.md)で `a+[x]` が左側の記憶域を再利用できても、型変換のために
成長中の列を繰り返し走査し、別の記憶域に複製する経路が見つかった。

## 変換の条件

`Elements::Numbers(base)` はその型への変換を終えた印である。
たとえば `float` に変換した後のリストに `V::Float` を足すとき、
`V::widen` は追加要素のビット列を変えない。既存の印を引き継ぐ。
別の型や未確認の値は従来どおり保守的に扱う。数値に見える連続部分を探すことも、
新たに印を付けることもしない。先頭側は単一要素を追加して右側を再利用する場合に、
通常の要素 `Elements::Plain` だけを個別に検査する。
継続や混在した列は従来の要約の結合を使う。

[Fixed.lean](Fixed.lean) は変換で変わらないことが要素ごとに分かっているときに、
結合と両端への追加で条件を保存できること、再変換の結果が同じになることを扱う。
Lean 4.35.0、`--trust=0`、警告をエラーとして検査。
`combined` と `extend` は `propext`、`reuse` は `propext` と `Quot.sound` を使う。
Rust の全表現との対応は未証明。型の異なる新しい整数 2⁵³+1 の拡大、変換前の値を持つ
別名、大きな整数、有理数、真偽値、負のゼロと NaN のビットも単体テストで照合した。

## 判定の根拠

[入力](interval.py)では 1,200 行のうち 1,087 行を残す。最初の行から出発し、
2 列それぞれに 1,086 個を足す。入力構築後の関数呼び出しだけを
[Callgrind 3.26.0](../2026-12-29-column-scans/ir.sh) で数えた。
[集計](ir.py)は `V::widen` から再帰する呼び出し、
`Sequence::materialize` が `get` で読み出した回数と命令数を取り出す。

| 版 | 追加 | 要素の再変換 | 作り直すときの読み出し | 命令数 |
|---|---:|---:|---:|---:|
| jump（前段） | 2,172 | 1,182,656 | 1,182,658 | 252,358,169 |
| retain（試作） | 2,172 | 2 | 4 | 18,137,387 |
| scoped（採用） | 2,172 | 2 | 4 | 18,137,389 |

[分岐の反転](ir.tsv)でも同様の変化を確認した。要素の再変換は両列の初期値だけに残る。
`Report::copied_items` は追加時のコピーだけを数えるので、
この変化を区別できない。[コピー記録](scoped.txt)では前後とも 2 個である。

## 逆向きに読む 2 列

[前段の 5,000 行](../2026-12-29-branch-appends/pairs.py)をコンパイル後、
新しい VM で入力の生成から出力の検査まで実行した。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`、
mimalloc、JIT 無効。1 組予熱後に AB・BA・AB の 3 組。
[採用版の計時](scoped.csv)をミリ秒の中央値と最小〜最大で示す。

| 条件 | 前段 | 採用版 | 中央値比 |
|---|---:|---:|---:|
| 先に追加する枝 | 450.79（449.12〜471.50） | 5.48（5.38〜5.79） | 82.25 倍 |
| 分岐の反転 | 484.96（443.96〜498.48） | 5.91（5.53〜6.02） | 82.04 倍 |
| 初期値が空 | 515.38（470.32〜519.35） | 7.04（6.84〜9.77） | 73.18 倍 |
| 外側の関数に分離 | 506.84（502.55〜518.96） | 6.13（6.12〜6.82） | 82.65 倍 |
| 列ごとに別の関数 | 507.41（492.55〜520.78） | 5.82（5.82〜6.61） | 87.21 倍 |

## 試作の対照と適用限界

`af7bfbafa8` では、[試作](first.patch)よりも先頭に付ける値の範囲を狭めた。
試作は [逆順の 2 列](pairs.csv)が 658.67 → 8.96 ms、
[順方向の 2 列](sizes.csv)が 257 行で 1.367 → 0.671 ms だった。
[元から追加時のコピーがない 1 列](arms.csv)や
[累積値の引数に注釈のない 1 列](orders.csv)では 3 組のばらつきが大きかったため、
[追試](stable.py)で入力生成を含む ABBA と BAAB を各 64 組測定した。
予熱 2 組、同じ版の 2 回を平均、連続 4 組ずつを 5,000 回再抽出した。
[測定値](stable.csv)の 7 条件で中央値の変化は −1.07% から +0.97%。
いずれも 95% 区間はゼロを含む。257 行の型付き 2 列は
0.929 → 0.382 ms（−58.84%、区間 −59.75 〜 −57.54%、128/128 組で短縮）。

[引数と結果に型を明記](typed.py)した `fold` では別のコピーが残る。
試作の 5,000 行で、[末尾への追加](typed.csv)は 399.57 → 125.33 ms、
先頭への追加は 435.84 → 418.61 ms。
[追加時のコピー数](typed.txt)は前者が 10,330,785 個のままだった。
これを別に[引数の受け渡し](../2026-12-29-argument-casts/README.md)で扱う。
試作と採用版の計時はそれぞれ同じ比較元との対測定で、異なる時刻の絶対時間を直接比較しない。

## 再現

[復元](versions.sh)は前段の `jump` に `scoped` と `retain` を追加する。
すべての対測定で、[出力の確認](../2026-12-29-complete-pairs/copies.py)を含む共通の
実行器を使用した。計時後に `observe` で取得した [2 列](pairs.txt)、
[列の長さ](sizes.txt)、[条件の向き](arms.txt)、[追加方向](orders.txt) の生の計数も置く。
[計時](meter.tsv)は合計 97 起動、193.23 秒。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-prefix-types
b=$v/2026-12-29-branch-appends
c=$v/2026-12-29-column-scans
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" jump retain scoped
cd "$w/jump"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
for t in pairs orders arms sizes typed stable scoped; do
    variant=retain
    case $t in
        pairs|arms) p=$b/$t.py ;;
        sizes) p=$v/2026-12-29-complete-pairs/sizes.py ;;
        scoped) p=$b/pairs.py; variant=scoped ;;
        *) p=$d/$t.py ;;
    esac
    nice -n10 taskset -c 6-8 python3 -B "$p" "$w/jump-rlib" "$w/$variant-rlib" \
        >"$w/$t.csv" 2>"$w/$t.txt"
    python3 -B "$p" "$w/$t.csv"
done
for t in jump retain scoped; do
    mkdir "$w/$t-ir"
    python3 -B "$d/interval.py" "$w/$t-ir"
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" pick reversed
done
python3 -B "$d/ir.py" "$w/"{jump,retain,scoped}"-ir"
```
