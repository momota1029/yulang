# C652 | I-134 固定前: 通常引数に一つの共変な戻り行

開始 2026-12-05 15:29:22 UTC。最新の inbox と常設指示を毎回の取得先
`integration/m1-final` の `1258475ea30ce155b49846f96b4a588a854902c7` で読んだ。
統合済み C650 監督役監査を確認して I-134 に着手。
**I-134 の最終命題はまだ固定していない。この周を期限の第1周には数えない。**
[設計・guard・次の証明](../design/i134-c652/README.md)。

## 今回証明した範囲

- `checked_receipt_origin_and_all_models`（健全性・局所全解）:
  任意の元ファイル束と呼び出し出現について、受理されたすべての行 receipt は、
  独立な直接読込条件、検査した実引数窓と直属子 head 窓、宣言された正の row kind、
  別々の物理キー、所定の辺、および行問題の全解対応を持つ。受理は role 選出の
  受理とは別。
- `source_computed_scheme_exact`（局所の健全性・完全性・全 instance）:
  任意の局所原本データと五端点の集合行割当てについて、元の effect 種・下界・
  二つの元同一性・引数→head の包含を満たすことと、種を同じ本文に固定した実
  `RowFlowSchemes` の instance であることが同値。impl head を actual の等号へ
  畳まない。有限の反向き対照は actual `{flip}` と head `{flip,other}`。
- `roster_model_exact` と `extend_actual_row_to_loaded_roster`（局所の全解）:
  任意の読込済み head 群で実引数の行を共有し、head binder は元ファイル・窓の
  別キーで扱う。任意の元下界付き actual row はすべての fresh head に同時に
  延長できる。二つの端点の同じ数字を同じ行とすることはない。
- `declared_shape_mode`（補助）: この単相の非再帰 field shape について、
  既存の宣言 variance の計算が row/covariant を返す。
  `no_new_strict_value_return` と `joint_rows_keep_every_value_model`（補助）:
  タグで分離した任意の値グラフ／既存の全値モデル対応に当該行フローを追加すると、
  値の strict return を変えず、両者の全解を保持。実 C640 配線の同定や実 K2 の
  完全性をこれで主張しない。

追加の `declaration_written`・`callback_written`・`construction_written`
（字句の順方向補助）は、狭い ASCII 名・単相戻り行・値構築の任意の
書かれた入力が読取で元の名前と本文に戻ることを示す。名と binder 間の
空白を struct field の区切りと取り違えない。元の字句断片4つに定理を適用し、
`821a894e752856f70a6f857d9f36aeb8d6c8baf2` の追加モジュールを読み戻した。
[追加厳格出力](../design/i134-c652/evidence/surface-replay.txt) の4宣言も標準3公理のみ。

## 実例と対照

`entry.yu` の `struct relay 'e { run: () -> ['e] bool }` と
`act flip:` の `coin` を読み、本文 `flip::coin()` を入れた `packet` を
既知 receiver の第2通常位置に渡す。呼び出しは ordinal 20、[1055,1104)、
引数 [1097,1103)、直接 operation [933,945)。子 `rowgood.yu` の
`(relay 'effect)` は別窓 [32,39)。純粋 `true` は空の lower seed となる。
kind・極性・端点・向き・辺削除・パスの差し替えおよび不正 ordinal を拒否。

本体を変えず child `our impl` を `my impl` へ替えると、ローカルの全読込には残り、
可視の view からだけ外れる。可視甲乙を両順で読む。shape-only 対照は選出なし・
両順の曖昧・K2 の優先・読み込んだ非公開子の静的 method fault を確認。
一時 atom 本体を本物の新 row/wire と解釈しない。旧 trace の静的・正常両方を
元バイト窓へ読み戻す試作は、改変したヘッダ長、同バイト幅の本文改変、
古い同名トークンの貼り替えと区別した。旧 C651 入口で原本の新構文を
直接受理するという主張ではない。

## 公開と検証

- [公開ソース](https://github.com/momota1029/yulang/tree/077c9fc6c70dca4d958d5a1d96b947bafeb7dc00) の
  24ファイルを別木に読み戻し Git blob を比較。
- [再生手順](../design/i134-c652/replay.sh) で公式 Lean 4.35.0
  (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)、`-j 1 --trust=0 -DwarningAsError=true`。
  C651 の厳格オブジェクトを土台に9モジュールと audit を作り直した。
  新36、C651 15、C650 監督役 54、C649 監督役 61、C640 12、
  旧 C650 の87・19・84束。26宣言は標準3公理のみ。
  [全 focused 出力](../design/i134-c652/evidence/focused-replay.txt)・
  [公理監査](../design/i134-c652/evidence/axioms.txt)・
  [新対照](../design/i134-c652/evidence/runtime.txt)。
- `tools/verify-lean.sh --no-build` PASS は**差分だけ**。C651/C650/C648 の
  10/28/47凍結 blob は不変。[全差分出力](../design/i134-c652/evidence/diff-gate.txt)
  の作業木の表示だけ短縮。全 Lake・Rust・今回の Yulang2 実機は未実施。
  参照した旧 Yulang2 X23 は implicit family effect を確認する資料で、
  この新しい class の全ファイルを旧実機が処理したという結果ではない。
- 実 fixture の全バイト読取は runtime で再生し、Lean では一般の元窓の
  健全性・行モデルと実データを明示した有限反向き例を別に監査した。
  元ファイル束の一括 kernel 還元の試行は上限超過または終了コード137で止め、
  成功数に含めない。最終 focused は正常終了。
- 成果は `work/dots-main` のみ、証跡5ファイルは
  `5c4b393a27b286c925c23c396713f7a59951deaa`。統合枝・spec・inbox・main を変更しない。
  意味の質問ノートなし。使用量の枠は不明。

追加の実行対照では、子 head 末尾の `(relay 'effect)` だけを `(relay 'a)` に換え、
第1の value pattern にある `'a` と同綴りにした。元 reader は binder の違いを
保持するが、shape-only 結果は同じになった。従って選出との接続前に、同名異種
の binder の検査または対象外の条件を原本側で扱う必要がある。言語全体の拒否規則を
新たに決めたわけではない。

## 次の証明

1. `OriginalRelaySliceWritten`（仮名）: scope の全 binding/全 loaded head と fresh
   binder を独立な元関係へ。構文と可視性で範囲を決め、適用・行の可解性を前提にしない。
2. `RelayShadowSeatExact`（仮名）: 独立な元選出・比較の shape 対応と
   original diagnostic の元位置。C645/C650/C651 が延期した扱いを保つ。
3. `RelayOriginalTypedWire`（仮名）: 実 C640 型/値側、実行グラフの row kind、
   C572 型の行 capture、独立な全解と主要な全ガードを同じ元位置に結ぶ。

実行時間: 31.32分（終端の公開リクエストまで）。公開先: 心拍を除く33パス。
