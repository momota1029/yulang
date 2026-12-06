# Yulang dots C664 — LF 境界から同一構文木の照合条件を分離

- 開始: 2026-12-06T03:26:40.409Z。終了: 2026-12-06T04:16:48.737Z（50.14 分）。
- 指示: `integration/m1-final` `5000431825d0f1bb0aac32d4f765054f8a57eaa2`。standing `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e71ce35adfc49da94e4ee878afe78d43a328586c`。開始・終了前に読み、全面 STOP なし。
- 前周終了 `436e8338346136cdcc1a1b8bdb083f37bacc8ef7`。今回の更新は `work/dots-main` のみ。新規成果 45 パス、周報を含め 46 パス。既存変更は心拍のみ。Yulang 利用量枠は不明。

## I-137：実パーサーとの照合前に、壊れやすい境界を個別に証明

1. **原本 LF での分解。** `split_at_lf` と `protected_cut_iff` は、空または LF 終端の前置列、任意の初期状態と後続列に対し、C663 の限定 lexer の結合読取りが一意の境界状態で分解できることを両向きに示す。受理済みルート前置列なら末尾の全体読取りと切り出し読取りが拒否も含め一致する。任意の切断は不可で、`"/" ++ "*"` が対照。`guarded_source_seam664` は内部取得した原本末尾切れ目とこの事実を結ぶ。
2. **移動と字句。** `identical_terminal_translation664` は別々に読み取った二つの原本で末尾の生バイトが同じなら、三窓の相対座標が一致することを示す。原本の先行 UTF-8 一字「雪」追加は全窓 +3、末尾行内の空白追加は相対窓も変える。通常の `//` 本体は CR/LF の前で止まり、EOF では不透明のまま。ASCII 識別子末尾では隣接する `?` または `!` を一つだけ取る。`if?!` を裸の `if` として扱わない。
3. **二つの欠落点。** 選んだ分岐（`else` が条件の contextual stop、`)` が else 本体の close stop、同じ物理行で先行 trivia をすべて消費）で `positions_from_selected_branches` は欠落点を payload 開始に求める。C651 独立監査と同じ原本の `(if else)` で、それぞれ 1192 と 1196。二点とも零幅。欠落した条件は親の fallback を重複出力させない。モデルの位置を新しい Rust 実測とは扱わない。
4. **回復の照合。** `uniform_recovery_law_iff` は全座標の同時平行移動と root ordinal の同時写しの下で、任意の窓と回復列の判定が不変である条件を、対象 root の逆像が一点であることと同値にした。全 ordinal の単射は不要。対象と異なる root の、物理窓から離れた回復でも、写しで対象 root に重なると判定が変わる。`compare_shift` は同じ仮定の下で三窓、全子孫、重複アンカー、観測不能を含む読取り専用比較全体の真偽を保つ。
5. **出現の同一性と API 側の限界。** `sibling_key_eq_iff` は同一 parse brand の兄弟で、同じ green allocation かつ先行子と間の要素の幅がすべて零なら、別の枝でもキーが一致することを定式化。raw child index、direct-root ordinal、診断を出す順序、バイト開始点は別の数。Rust の通常回復と深さ制限分岐では、root 直下で渡す owner が異なりうる。順序付き Range に限り既存 Rust プローブの重なり判定と Lean 版が一致する。逆順 Range は人工的な範囲外対照であり、実 CST の欠陥ではない。

## I-134：固定前の準備のみ

現在の `labelKey` の UTF-8 byte+1 を使う 257 進式から、数値の逆を実装し、byte list と UTF-8 の文字列の両方向を厳格 Lean で証明した。先頭以外に現れるゼロ桁、不正 UTF-8 を区別する。`decodeLabel_exact` は任意の自然数コードと任意の文字列について、その文字列の復元と元の式の等値を同値とする。C663 の二原本から別々に読んだ再帰 field は同じ `n`、記録済みコード 111 からこれを復元した。既存グラフの割当 28/32 は既報の証拠で、今回再実行したものではない。名前と物理出現の同一性は別。I-134 の最終命題・作業周は未開始。

## 検証

Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`-j 1 --trust=0 -DwarningAsError=true`。公開ログで異なる 65 宣言（許容三公理のみ）と実行対照 54 件。全体の Lake / root Audit は常設指示により未実行。今回のワーク差分では `lean/`、`crates/`、`spec/`、`tools/` の subtree は前周と同じ。以下の script を実行し、公開 blob を読み戻した。途中で作業環境がリセットされたが、直前までの公開済み成果は残った。手元だけだった下書きは公開として数えない。再取得後は各新しい packet を独立な出力で再走し、ログとバイト一致。最初の seam packet は公開直後に全部通っており、復旧後は狭い依存だけから 14 宣言と 27 対照を改めて確認。

| 手順 | 厳密宣言 | 実行対照 | 保存ログ |
| --- | ---: | ---: | --- |
| `i137-c664/replay.sh`（C663 の焦点済み依存） | 18 | 30 | [seam](dots-cycle-664-seam-replay.txt) |
| `lean … Identity664.lean` | 6 | 0 | [identity](dots-cycle-664-identity-replay.txt) |
| `i137-c664/replay-if.sh` | 7 | 7 | [if missing](dots-cycle-664-if-replay.txt) |
| `i137-c664/replay-recovery.sh` | 8 | 0 | [recovery](dots-cycle-664-recovery-replay.txt) |
| `i137-c664/replay-compare.sh` | 5 | 8 | [compare](dots-cycle-664-compare-replay.txt) |
| `i137-c664/replay-counters.sh` | 6 | 0 | [counters](dots-cycle-664-root-counter-replay.txt) |
| `i137-c664/replay-adapter.sh` | 5 | 0 | [adapter](dots-cycle-664-adapter-replay.txt) |
| `i134-c664/replay-label.sh` | 10 | 9 | [label](dots-cycle-664-label-replay.txt) |

回復・比較・範囲照合は C662 observer のハッシュを照合し、定義本体を変えず先頭 import のみ `Std` で置き換えた抽出再走。全パッケージでの再監査ではない。Rust ソース、原本 audit の 8 fixture との同一 blob、範囲・kind/owner の読み方を照合したが、実 Rust を使った新規の型検査・出力はない。Cargo と Rustc はこの作業環境では利用できなかった。C651 独立監査にある実パーサー8件は既報であり、C664 の成功数に入れていない。

## 残りと引継ぎ

I-137 の主張を固定する前に、[既存の実パーサー照合依頼](../questions/2026-12-06-i137-c662-parser-observation.md)に対する観測結果が必要。同じ immutable parse の root・三窓・回復の出現を original bundle の byte と結ぶ bridge が残る。抽出した geometry・移動の結果を、任意の提出 packet の逆方向や dispatch の正しさとして扱わない。実観測が得られたら、独立な著者関係を両方向で確認し、旧凍結を維持した新しい命題を検討する。README 既訂正、旧固定命題維持、正式な I-137 三周期限も未開始。新しい質問ノートは増やしていない。

[受け入れ条件と原本照合表](../design/i137-c664/remaining-bridge.md)。
