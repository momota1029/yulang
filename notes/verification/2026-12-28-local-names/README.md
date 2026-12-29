# 字句スコープの名前と公開名の生成

## 観測と変更

[計画](plan.md)に沿い、標準ライブラリを含める通常のコンパイルで `Env` の
名前表の大きさを[計数](trace.py)した。[格子路](paths-probe.txt)では
36,641 回の登録のうち直前の要素数が 6 以下のものが 30,562 回。
8,727 回の複製のうち 7,793 回も 6 以下だった。
[花とグラフ](graphics-probe.txt)では順に 31,019 / 34,864、7,755 / 8,684。
ログの `lex` は先頭から順に表内の検索失敗、成功、登録、複製、
公開先と公開元の長さ、検索時の容量、登録時の上書き。添字 17 は 17 以上を含む。
表内の検索失敗でも、同じ再帰グループに属する別の定義が見つかりうる。

- `2e08b5d0ca` で [Locals](../../../crates/yu-core/src/effect/nominal/syntax/script/flow/locals.rs)
  に移行した。空の表は確保を伴わず、7 要素までは名前を順に比較する。上書きで
  個数は変わらない。8 個目の登録か大きな予約で標準のランダム化ハッシュ表に切り替える。
  以降の個別の削除では表を戻さない。従来も容量 7 以下では検索を線形にしていた。
- `syntax` 有効時に、既に依存グラフにあった `smol_str` を直接利用する。
  短い名前はキー内、長い名前は複製間でバイト列を共有する。比較には全体を使う。
  要素数 `n` の小さな表の複製には、空を除いて `min(7, max(4, n + 1))` 個分を用意する。
  名前の昇格と公開は値を移動する。捕捉した表は独立に書き換えられる。
- `f8995f778b` で並べ替えの前に全ての名前を `String` に戻す処理を省いた。
  フラットな公開名に限って変換する。モジュールごとの名前の生成は元の解決器が担当する。
  レコードや関数グループの共有表、名前解決と字句スコープの優先順位は変えていない。

## 対応を調べた範囲

[Locals.lean](Locals.lean) は、名前と値のリストと名前から値を引く関数を対応させる。
重複のないリストでは、登録、削除、表の移行、公開と外側の束縛の復元後の読み出しが
一致する。登録と削除が名前の一意性を保つことも検査した。使用公理は
`propext` と `Quot.sound` の範囲。Rust のハッシュ関数、割り当てや型推論全体の
正しさはこの主張の外にある。表の走査順に意味は仮定していない。

Rust では Unicode、空文字、長い共通接頭辞など 9 個のキーの 512 部分集合について、
上書き、取得、複製、容量予約、削除を標準の表と照合した。公開時の上書きと削除の後に
再帰グループの値に戻る例も含む。ハンドラの 756 例では各試作で受理 287、棄却 469、
型・結果・診断等の 95,744 バイトは変更前と一致した。

## 命令数と確保

基準は [VM の比較](../2026-12-28-vm-operands/README.md)の `pair`。
Rust 1.100.1、x86-64 Linux、mimalloc、`--release --features syntax,pdf`、
キャッシュ無効。各版各原稿 1 回の Valgrind 3.26.0 Callgrind の Ir で、単位は
変更前からの増減率。二つの数を格子路、花とグラフの順に示す。3 区間は
`surface_at`、`link_script`、`compile_linked`。全体には VM 実行と PDF 出力も含む。

| 試作 | コンパイル本体 | 3 区間合計 | 全体 | コンパイル時の確保回数 |
| --- | ---: | ---: | ---: | ---: |
| [小さな表](linear.jsonl) | −0.69 / −0.82 | −0.66 / −0.78 | −0.50 / −0.68 | +0.08 / +0.10 |
| [名前も変更](compact.jsonl) | −0.95 / −1.12 | −0.67 / −0.82 | −0.54 / −0.68 | −3.89 / −4.22 |
| [複製時に余裕を残す](room.jsonl) | −0.99 / −1.16 | −0.71 / −0.85 | −0.59 / −0.70 | −3.88 / −4.21 |
| [検索と昇格を整理](bounded.jsonl) | −1.01 / −1.18 | −0.71 / −0.86 | −0.52 / −0.70 | −3.90 / −4.21 |
| [公開名の変換を遅らせる](labels.jsonl) | −1.11 / −1.26 | −0.82 / −0.94 | −0.61 / −0.77 | −3.88 / −4.21 |

[採用版](labels.jsonl)では通常の確保が 1,471,871 → 1,414,703 回、
1,384,483 → 1,326,182 回。再確保は 57,412 → 59,046 回、
55,906 → 57,560 回に増えた。要求バイト数の合計は 0.61%、0.70% 減、
コンパイル後の保持量は同じ。実行区間の命令数は 0.28%、0.20% 増えた。
コンパイル時の表を決める計測であり、実時間について単独の結論は置かない。

## 短い入力と再現

[7、8、64 個の名前](bounded-controls.jsonl)を持つ関数で 320 回の読み出しを
行った。`bounded` ではコンパイルの命令数は 0.60〜0.76% 増えた。
[複製時に余裕を残す版](room-controls.jsonl)でも同傾向。
[文字列を変更しない版](linear-controls.jsonl)の 7、64 個では −0.10%、+0.11%。
`local7` では名前検索以外でも標準ライブラリの構文木復元の命令数が変化した。
リンクとインライン化、ハッシュ表の初期値が異なり、差の全てを名前表には帰属できない。
[同名を 320 回上書きする例](labels-controls.jsonl)の通常の確保は、基準 51,768、
`bounded` 52,086、`labels` 51,766 回。`labels` のコンパイルの命令数は
基準比 +0.23% だった。ほかの短い例では `labels` 単独の比較はしていない。

```bash
e=notes/verification/2026-12-28-local-names
m=notes/verification/2026-12-28-vm-operands
w=$(mktemp -d)
(
    cd lean
    lake env lean --trust=0 -DwarningAsError=true "../$e/Locals.lean"
)
for v in before bounded labels trace; do
    bash "$e/source.sh" "$v" "$w/$v"
done
bash "$m/compare.sh" "$w" bounded labels
bash "$e/controls.sh" "$w" bounded labels
(
    cd "$w/trace"
    export CARGO_TARGET_DIR="$w/probe" CARGO_PROFILE_DEV_DEBUG=0
    export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
    ulimit -s 65536
    timeout 1300 cargo build --offline --locked -j1 -p yu-core --features syntax,pdf --example math_pdf
    for t in paths graphics; do
        timeout 220 taskset -c 14 "$CARGO_TARGET_DIR/debug/examples/math_pdf" --flow \
            "examples/yumark_$t/main.yu" "$w/$t-probe.pdf" 2>"$w/$t-probe.txt"
        cmp "$w/$t-probe.pdf" "$w/$t-before.cg.pdf"
    done
)
```

[復元](source.sh)は基準・計数用・採用した 2 段階を対象とし、試作時のコピーと
照合した。未採用の中間試作は計数結果のみを残した。コードは `rustfmt` 後に比較した。
再現用コマンドは各工程をまとめたもの。記録では基準のライブラリ、原稿の
Callgrind と確保の計数は前の実験から引き継いだ。[計時](meter.tsv)は計数用 2 起動、
5 版の原稿比較で 20 起動、対照入力で 58 起動。計 80 起動、257.99 秒。
ビルドと正誤の検査は別に行った。

## 検証

- 局所表の[モデル](Locals.lean)は `lake env lean --trust=0 -DwarningAsError=true`
  で検査した。表示した定理の依存は `propext` と `Quot.sound` の範囲内。
  Rust の表現やソース全体との対応は仮定の外にある。
- 固定した版で関連テスト 253 件成功、13 件無視。`0d845a0d12` に
  `bounded` を組み合わせたときはコンパイラと VM、CLI、組版の選択した
  テストで 3,646 件成功、15 件無視。公開名の処理を変えた後は関連する
  ライブラリと CLI を再検査し、3,389 件成功、15 件無視。
- `b510be63b9` に載せ直した後、`syntax,pdf` 付きライブラリの対象範囲と
  統合テスト 38 本で 3,402 件成功、15 件無視。`cargo fmt --check`、
  `cargo xtask check-graph`、ワークスペースの `cargo check` と
  `yu-core` の既定機能なしの `cargo check` が通った。レジスタと
  コレクタの検査で出力した Lean のデータは変更前の記録と一致した。
  ワークスペース全テストの結果ではない。
