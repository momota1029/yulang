# dots cycle 533: G19 の元の合流先を読み、候補の曖昧さを出力矛盾より先に扱う

## 今回の結論

C443 の G19・spec §6.3 のうち、**元の where frame、入力の独立な根拠、既存の全候補の表と signed gate が供給される範囲**を Lean 化した。元の名前なし引数それぞれに根拠があり同じ入力を示すことと、関連型の出力に加える等式を分けた。端点の番号だけが一致しても実入力は同じとしない。出力を指定しない元の子も、合流先の読み戻しには残す。

- `fixed_G19_on_the_original_class_and_the_independent_old_roster533`：供給された任意の arity・元出力数について、合流クラスの元 clause 番号、要求の出現位置、引数、出力の名前と番号、報告する代表位置をそのまま照合する。親または実代表の元の raw K2 が先。既存の安定した G09 全候補・signed gate で二つ以上の実候補があれば、矛盾の有無に依らず同じ曖昧診断を出す。元の候補が一つで、同じ出力名の等式を足すと適合モデルがない場合にだけ、この範囲の合流先拒否となる。未取得の signed gate や未確定の元の候補は負の候補結果に変換しない。
- 元の where 構文の変数は、同じ字面の端点を読み直すのではなく、親の元の字句束縛が持つ実 capture 全体を取る。別の正しい代表から見ても同じ入力クラスだが、受理するレポートの代表の物理位置は供給された元の一箇所のまま。
- `two_original_compiler_outputs_with_the_same_name_exclude_any_fitting_extension533` は、旧 whereBatch が実際に生成した二つの非直接束縛の指定を元 clause と出力番号に戻し、各当事者の元の RHS を同一の適合モデルで解釈する。矛盾はこの型つき由来に対して独立に示す。逆に、元の制約と同じ名前の追加等式を満たすモデルが一つあれば、この合流先拒否は出せない。
- 全ペアの等式と、各名前の元行一個を使う等式基底は同じモデルを許す。これは元の子や出力を削る意味ではない。別入力のクラスでは等式を別々に作る。同じ関連型名を別クラスから連結してしまうと、本来ない矛盾が出うる。

## 実例

- 元の compiler に、三つの実入力を持つ where を三つ与えた。三つとも同じ元字句変数から9位置を読む。最初の二つだけが同じ出力名に `int` と `:tick int` を指定し、三つ目に出力指定はない。旧コンパイラが二行を実際に出し、三つの元要求を実位置で生成することを確認した。宣言原典の型構築子・署名・任意捕捉での局所降下も確認した。未合流の元の状態には実際の適合モデルがあるが、同じ名前の等式を足した全モデルは矛盾する。
- 同じ実出力指定で、視認可能な本物の候補が一つの場合と二つの場合を作った。元の三変数 head を型つきで照合した旧 G09 表はそれぞれ一候補と二候補になる。実の bare 変数に構造的 visit はなく、旧 pre-election 表から元の順序どおり `allSafe` を読める。一候補では合流先拒否、二候補では曖昧。別の元の三入力で、三つとも端点番号が一致しても第三入力の実中心が違い、どちらの区間にも適合する同じモデルで入力の値が違う対照も確認した。
- 元の子の複製・順序入替・出力なしの子の削除・代表位置の変更・元出力の移動や名前変更は受理しない。二候補の正しい表に、同じ出力矛盾を使った偽の拒否報告を添えても受理しない。実 raw 循環を与える対照では出力矛盾と二候補より先に K2 になる。旧 C439 の public checker の範囲はそのまま。

## 残る境界

任意の構文から、すべての独立な入力由来・候補の解決状態・signed gate・矛盾証明を生成する型検査器の全体ではない。literal where 森を短い merged report に置き換えず、この局所報告を別に扱う。既存 G09 の安定した段での前提は維持し、不安定な候補をどう処理するかの意味論を追加していない。次の G20 では、既に C440 が示した任意長の unary prefix と、別々の元の端点を読んだ実 source route を区別する。質問なし。

全体 Lake・`tools/verify-lean.sh`・旧 Yulang2 実機は未実行。監督側の統合はこれから。使用量の枠は不明。

## 検証と公開

- 開始 2026-11-30T08:27:37.400Z。integration ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時 work/dots-main 199841bbe3fa232bddfade5aaa683cab13cd7e79、standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 開始と10分ごとの確認: 0 分 2a9919a32e42754d53d7e9b49c3a97001652efab / 10 分 c06bfc82f666643a4a03b1ea957a7ddcfa57a5ce / 20 分 4650327832789f51a19aa9d5254061f0b5b6b930 / 30 分 a57f8c5328b66558ef7ab31b2457ed7dad7a6cd6 / 40 分 76ca52e0c66f1fa1019a82b6244e616e04ee093f / 50 分 99983d99affc7266dffbd8843bb9c56bb1435aad。
- 保護 73 blob を読み戻して不変を確認。追加対象と既存の import 追記・心拍以外の差分なし。開始枝に直接依存 10 件が存在することも確認。
- Lean 4.35.0。GitHub から読み戻した新規 17 モジュール、専用監査 6 本を、同一バイト列から別出力先に依存順で再コンパイル。厳格な集約と focused lake build --wfail は終了 0（7 jobs）。57 公理照会は標準公理のみ。
- 旧 C439、C440（二本）、G09 の三候補、G10 の signed 選出、G15 の元 source を元の blob のまま再監査し、全 6 本が終了 0。50 照会。Cycle439I74MergedOutputEndToEnd e57ee538b8cd0717a0bbee248bdf0b485bfae3ac (9) / Cycle440I74NestedInvariantEndToEnd ac1c2b5ce72b0fbe455e42fd31bd36018c7fc072 (8) / Cycle440I74NestedInvariantDepth afc229992dbe3174029993f9ee0af98b5534d045 (5) / Cycle522G09ThreeRealCandidates 2a6c322f71ae4944f9d58f753ba8960ac7939f88 (11) / Cycle524OriginalSignedElection 8bd9ba94d185ee9a9c83a53bf5015541e844872a (9) / GeneralI65G15ActualSource529 66fc1504c7fea38d15c9df6ec33e7a47ffd09b43 (8)。

### 中間公開

- input-origins-and-name-class-algebra: 8e7f84c4e163d82768d6b49fa7f8d6cdba50fa6d
- fixed-original-class-and-old-guard: 27e6649c2a08c74cb518ae8ee3c4aa7f20e51298
- actual-ternary-compiler-and-head-roster: 4130ac533b81083d4f047bf3515bc2fed8bbb6f7
- written-names-and-exact-report-controls: 3fe6e0c2317796cda208bdf81074ef578d42461b
- compiler-operands-and-actual-bare-gate: ecdbbab702e06138de60c24acf9b07bf593b208a
- compatible-models-and-independent-class-normal-form: 0c38403a665858f287b3aec326d057f424fb54ce

### 追加ファイル

- lean/Yulang/GeneralDeclarativeI65I74G19Input533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19ClassAtoms533.lean
- lean/Audit/Cycle533G19InputAndAtoms.lean
- notes/design/dots-cycle-533-g19-merged-child.md
- lean/Yulang/GeneralDeclarativeI65I74G19OriginalClass533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19Decision533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19Goal533.lean
- lean/Audit/Cycle533G19OriginalClassGoal.lean
- lean/Yulang/GeneralDeclarativeI65I74G19TernaryEmission533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19TernaryClass533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19TernaryRoster533.lean
- lean/Audit/Cycle533G19TernaryActual.lean
- lean/Yulang/GeneralDeclarativeI65I74G19LexicalOrigin533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19ClassCoherence533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19TernaryDeclaration533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19ReportControls533.lean
- lean/Audit/Cycle533G19GroundAndReportControls.lean
- lean/Yulang/GeneralDeclarativeI65I74G19CompilerOperands533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19TernaryOrigins533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19BareGate533.lean
- lean/Audit/Cycle533G19CompilerAndGate.lean
- lean/Yulang/GeneralDeclarativeI65I74G19ClassNormalForm533.lean
- lean/Yulang/GeneralDeclarativeI65I74G19SeparatedClasses533.lean
- lean/Audit/Cycle533G19ModelBoundaries.lean
- notes/design/dots-cycle-533-g20-boundary.md
