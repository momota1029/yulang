# Design documents

Navigation aid. Each document is authoritative only for its own text and scope; read its Status line.

- [ライブラリの公開時に作る検査用データ](2027-01-01-library-publication.md) — Draft。標準書式の事前生成、静的配布の構文木と利用側の検証、型の証拠の案。
- [受け手を省略したラムダ](2027-01-01-receiver-lambda.md) — Authoritative。受理条件、本体の終端と通常のラムダへの展開。
- [実行の根から型検査を分ける](2027-01-01-run-partition.md) — Draft。到達の向き、再帰の呼出規約、残りの検査と保存。
- [局所関数への捕捉引数を直接渡す](2027-01-01-local-prefix.md) — Draft。段の消去、複数の使用位置と共通の下限。
- [構造型の存在要求を集合のまま解く](2027-01-01-shared-requirements.md) — Draft。逆向きの伝搬、共有と遮蔽。
- [構造の展開前に私有の中継点を射影する](2027-01-01-structural-cut.md) — Draft。入口、出口、各具体化の独立性。
- [結果の到達集合と入力条件から直接一般化する](2027-01-01-direct-signatures.md) — Draft。閉じた要求、独立な実引数、直接合成。
- [式から型と残る条件を直接組み立てる](2027-01-01-symbolic-values.md) — Draft。私有中間変数の消去、未使用の引数、外部境界。
- [実引数の空の効果行を発行前に省く](2027-01-01-immediate-rows.md) — Draft。空の行の制約と観測。
- [連続する適用と射影の内部変数を消去する](2027-01-01-fused-application.md) — Draft。矢印列の解と観測、組の要求、操作族の値の辺。
- [型の供給と要求を、呼出しと戻りが対応する経路で解く](2027-01-01-matched-paths.md) — Draft。明示スタックと最小関係、解決済みの定義の合成。
- [型スキームの具体化手順を共有する](2027-01-01-shared-instance.md) — Draft。仮変数の初出、演算入力、効果行の順序。
- [内部変数の消去と未確定の呼び出し](2027-01-01-instance-quotient.md) — Draft。境界の完全不変量と最初の要求。
- [供給と要求の交差で制約を検査する](2027-01-01-signed-closure.md) — Draft。到達する要求、検査候補、既定値の辺。
- [関数本体の判定を入力への要求に射影する](2027-01-01-body-constraints.md) — Draft。解決済み演算と捕捉の具体化。
- [呼び出し先の式と引数の射影を共有する](2027-01-01-expression-sharing.md) — Draft。入力番号と組構築の合成、照合と再利用。
- [列の捕捉元を必要な葉で展開する](2027-01-01-delayed-origins.md) — Draft。束縛環境の遅延読み出しと優先順。
- [仮検査が参照するポートと元のグラフ](2027-01-01-bound-observations.md) — Draft。上限と注釈の被覆、決定前のグラフの共有。
- [条件が変わった要求だけを再判定する](2027-01-01-solve-sharing.md) — Draft。未解決要求の順序と制約の再検査。
- [親の判定と入れ子の宣言の自由参照を共有する](2026-12-31-syntax-walk.md) — Draft。構文位置の状態と自由参照の深さ。
- [未解決の演算子の到達範囲を合流後も使う](2026-12-31-operator-sharing.md) — Draft。入力の同値閉包と追加した辺からの伝播。
- [列の要素と探索順を一度ずつ持つ](2026-12-31-single-list-table.md) — Draft。リスト要素の直接参照と合流点の列挙。
- [関数の直接適用で省く値ポート](2026-12-31-direct-ports.md) — Draft。省略した外側の矢印と論理上の探索予算。
- [直接適用と構造探索順](2026-12-31-join-order.md) — Draft。論理番号、ハッシュ表と探索順。
- [値ポートの表現](2026-12-31-port-flags.md) — Draft。独立な真偽値の読み書きと保存。
- [使用位置で解き直す制約を減らす](2026-12-31-symbolic-opening.md) — Draft。昇格情報の記号的な伝播、入力と計算結果を含む組の具体化。
- [作用行の投影で共有する入力の範囲](2026-12-31-effect-projection.md) — Draft。可視操作、呼び出し経路と開いた行の投影。
- [本体の制約を一度ずつ扱うための条件](2026-12-31-main-inference.md) — Draft。通常の型検査での選択順、制約の解法と具体化の境界。
- [署名の投影中に名前が増えるときの共有範囲](2026-12-31-projection-support.md) — Draft。入力に名前を追加した後も再利用できるスカラーの投影。
- [選択のための仮検査で何を共有できるか](2026-12-31-probe-sharing.md) — Draft。受け手の下限、複数の追加辺の再生、値の検査と巻き戻し。
- [変数の和と検査順を必要な形で読む](2026-12-31-inference-sets.md) — Draft。変数集合の列挙、派生結果を経由する入力、自己辺と前方辺の検査順。
- [使用位置をまたいで制約の伝播を共有する](2026-12-31-propagation-sharing.md) — Draft。辞書選択での先行点の要約と再帰群の入力成分ごとの一括伝播。
- [未解決の型変数を共有し、直積を作らずに解く](2026-12-31-open-inference.md) — Draft。辺数の下界、必要な上下限、固定行の下での最小解、閉じた式の型付けの探索。
- [生成側と要求側の直積を作らずに比較する](2026-12-31-polar-inference.md) — Draft。式から導く極性、構成子ごとの一括比較、短絡と先読みの上界。
- [生成側の和と要求側の交わりをグラフ上で検査する](2026-12-31-inference-dag.md) — Draft。極性と入力の最小性、組と合流の共有、要求の展開回数の上界。
- [関数本体の型付け条件と最小の計算を使用位置の間で共有する](2026-12-31-symbolic-body.md) — Draft。型と効果行の記号式、単相と多相での量化、対象を変えたときの回路と訪問数。
- [複数の入力を記号化し、衝突する要求だけを一緒に解く](2026-12-31-inference-components.md) — Draft。必須の上下限、独立に解ける必要十分条件、カリー化と選択を含む型検査の費用。
- [共有する関数型を記号的な上下限から解く](2026-12-31-symbolic-bounds.md) — Draft。入力と出力の存在量化、二択を消す条件、相関のある要求の費用。
- [残余制約を分けて解き、未決の型選択から再開する](2026-12-31-residual-search.md) — Draft。多相な束縛の分配、型の選択、探索再開の同値性と訪問数。
- [使用位置の要求から多相な定義を検査する](2026-12-31-demand-inference.md) — Draft。結果型と残余制約、要求列の比較、let の検査数の下界と比較予算。
- [継続の引数として計算と効果を扱う](2026-12-30-continuation-arguments.md) — Draft。経路ごとの使用回数と、応答・状態の合流。
- [レジスタ実行の共通化と、組版の初回検査を減らす条件](2026-12-30-execution-and-print.md) — Draft。整数列の更新、分岐と出口の共有、原稿間で検査結果を照合する条件。
- [小数の演算と統計側の検査](2026-12-30-float-methods.md) — ユーザー決定。小数のメソッド、円周率、丸めと統計の診断。
- [ソース位置でレジスタ実行を止める](2026-12-26-debug-adapter.md) — Draft。デバッグ時の停止位置、変数の参照、再開と核の範囲。
- [端末と Playground で式と定義を試す](2026-12-26-cli-repl.md) — Draft。入力を残す条件、エディタの定義、出力の順序、再実行と核の範囲。
- [球を動かして、衝突の音を鳴らす](2026-12-26-window-physics.md) — Draft。円の衝突、音声出力、再描画と音の要求順。
- [描いた絵を表示し、クリックと次のフレームを待つ](2026-12-26-window.md) — Draft。GPUI の窓、入力と再描画の分離、有限のイベント列と核の範囲。
- [Yumark の原稿から会話動画を出力する](2026-12-26-yumark-movie.md) — Draft。標準ライブラリの命令、紙面と音声の同期、核の範囲。
- [ファイルから取り込む中置演算子](2026-12-26-imported-infix.md) — Draft。名前の選択と結合力、通常の適用と遅延引数への展開。
- [ホスト名で指定する配布元](2026-12-26-remote-realms.md) — Authoritative。GitHub と独自の配布元、原稿での指定と版の照合。
- [ローカルの配布単位と原稿ごとの依存関係](2026-12-26-local-realms.md) — Authoritative。band の境界、版とハッシュの照合、保存時点。
- [協調実行と並行処理の設計](2026-12-26-structured-tasks.md) — Draft。継続の順序、親子関係、取消し、資源解放、並列計算の提案。
- [パーサ値と反復の実行](2026-12-26-parser-values.md) — Draft。型と捕捉の対応、最短一致、再試行の効果と核の範囲。
- [band のルートから始める import](2026-12-24-band-lookup.md) — Draft。現在の band のルートと名前の探索、可視性の検査。
- [標準のテキスト処理と実行境界](2026-12-24-standard-text-codecs.md) — Draft。JSON の子の順序、数の字面、入出力の検査と核の範囲。
- [ホスト要求と外部状態の境界](2026-12-24-native-requests.md) — Draft。ネイティブ版の操作、TCP の再開、応答枠の寿命と核の範囲。

- [エディタでのライブラリの再検査と CLI との共有条件](2026-12-22-library-checkpoints.md) — Draft。宣言環境の照合と、保存済みの入力を LS と CLI で共有する条件。
- [ライブラリを含む全宣言の型推論費用](2026-12-22-inference-cost.md) — Draft。初期化と型の発行を保ったまま再検査を減らす条件。

- [直接変換する実行器の呼出規約](2026-12-22-cps-runtime.md) — Draft。選択的 CPS、操作ごとの候補列、再帰、再開時のレジスタ位置を扱う。
- [丸めを含む順序付き加算](2026-12-24-ordered-addition.md) — Draft。中間列を省いて組を更新し、丸めが一致する区間を判定する条件。

- [人間と AI が共同で作り、操作する Yulang アプリ](2026-12-19-yumark-app.md) — Draft。Yumark の画面、effect によるイベント、MCP、fuzukue と Toryo の分担。

- [ML 風の適用と省略可能な先頭レコード](2026-12-19-optional-application.md) — Draft。適用の区切りと、設定レコードを中継する関数の型推論の未決点。

- [グループ内の glob と明示名](2026-12-19-use-group-glob.md) — Authoritative。`use m::{*, x, y as z}` の構文、ヘッダー、名前解決。

- [Yumark の紙面編集を複数の画面で共有する](2026-12-19-yumark-editor.md) — Draft。文字の位置、仮の折り返し、確定版の扱い、画面と組版処理の分担を扱う。

- [Yumark エディタの通信手順](2026-12-19-yumark-editor-protocol.md) — Draft。ネイティブの接続、版と機能の確認、一時表示と操作番号を扱う。

- [Yumark の文書値と組版の境界](yumark-typesetting.md) — Draft。[文書値の仕様](../../spec/yumark.md)、描画の辞書、文書の評価と Rust の組版、ページ参照、改ページの検算、証明の範囲を扱う。[論文を書くまでの開発計画](../plan/yumark.md) と [決定記録](../questions/yumark-document-expression.md) を参照。

- [amsmath の組版比較と TeX 原稿の移行](2026-12-19-yumark-tex.md) — Draft。式の外寸から複数行の配置と採番へ進む検査手順、参照と原文を保つ変換の設計。

- [共著者の TeX 修正を編集中の Yumark に戻す](2026-12-19-yumark-returned-latex.md) — Draft。書き出し時の控え、原稿との対応表、手元での変更と競合しない修正の選択。

- [Yumark の伸縮する空きと証明末尾の配置](2026-12-19-yumark-glue.md) — Draft。伸縮の優先度・重み・上限、和文の字間、証明完了記号を収める改行候補を扱う。

- [型変数を先頭に置く型適用と、複数引数の部分適用](2026-12-24-type-constructors.md) — Authoritative。種の推論、先頭に与えた型引数の保持、role の解決範囲。
- [順序付きコレクションと一般の Fold](2026-12-24-ordered-collections.md) — Draft。比較の効果、木の永続性、走査順と核の対応。
- [再帰する構成子の複数のフィールドを格納する](2026-12-24-recursive-products.md) — Draft。子、子の列、値を同じ構成子で受け取り、共有する作業領域に安全に格納する条件。
- [閉じた再帰関数の呼び出し深さ](2026-12-18-scalar-depth.md) — Authoritative。型注釈の有無とスカラー VM の選択に共通の深さの数え方を扱う。

- [ネイティブ版のアロケータの選択](2026-12-18-native-allocator.md) — Authoritative。`yulang` と `math_pdf` の既定値、ライブラリ利用者と Wasm への適用範囲を扱う。

- [固定した描画先を要求する既定メソッド](2026-12-19-role-default-methods.md) — Draft。原稿の拡張メソッド、辞書の要求と描画の区別、記事情報と HTML の出力を扱う。

- [型推論中に role の要求を入れる](2026-12-18-role-at-use.md) — Draft。閉じた受け手での辞書選択と、開いた受け手での同名の要求を扱う。

- [型が決まった辞書の直接適用](2026-12-18-direct-dictionary.md) — Draft。文字列を扱う辞書の検査と特殊化、原稿の独立した数式を扱う。

- [スクリプトの実行と残りの型検査](2026-12-18-run-before-check.md) — Draft。単一ファイルの独立な関数群、実行済みの副作用、実行と検査の診断を扱う。

- [型と符号付き effect 行を一つの制約グラフで解く](2026-12-15-unified-inference.md) — Draft。Simple-sub の境界伝播、符号付き重みと残余、一般化と辞書解決、健全性の目標、解決済みメソッド参照からの要求、実装の前提と共通辞書位置、構造体と parser token の実装・核の照合。

- [要求駆動計算と B2/B3/B5 の今回の結果](../handoff/2026-11-07-common-demand-and-foundations-results.md) — 全量化した主要 theorem、元 §7 の未閉契約、B/C の到達、実根一覧、最終検証と次の着手。

- [共通 Core.infer の構文拡張](2026-11-07-core-common-coverage.md) — 部分言語を実装・証明。literal/structural data/strictApp/単一 bind case/leaf を公開 principal・全 parameter・拒否完全性へ接続し、旧 PresenceOnly 入口を保存。一般署名・B1〜B6 全体の残りを明示。

- [Common nominal head と ground cast の基礎](2026-11-07-common-nominal-head-ground-foundations.md) — 任意 Common 型/行引数の不変性、共有 slot の有限比較、外側の根の旧順序保存、明示した scalar/nominal ground 文法の実 compatibility。全 carrier・site・pure plan の残りを区別。

- [Common signed row 解釈の基礎](2026-11-07-common-signed-row-foundations.md) — 任意 scope 数で包含を保存・反映し protect/release/residual と可換。任意 Common row の可逆 transport と有限 row 式の一致を証明。全 effect 生成・solver は未完。

- [Common pattern の環境・実照合への橋](2026-11-07-common-pattern-environment.md) — 順序・共有・単相の環境拡張と default 入力の有限生成、実 lookup と構造 matcher の型保存。外部の default 成功契約と、全生成・部分正当性・行・coverage の未完を明示。

- [Common role と全公開 interface の残る境界](2026-11-07-common-role-canonical-boundaries.md) — 実 checker が受理する規則の regular goal 列が要求同値でも再訪しないことを証明。B4 の停止手続きと A2 の全 family canonicalizer の不足を元の量化で記録。

- [Common の有限 operation 宣言と request 生成](2026-11-07-common-effect-request-generation.md) — 有限 table、局所型変数、kind 検査と request 一段の生成 iff。再帰的 effect、全称 handler、見える effect、全 solver の未完を明示。

- [A1 の全旧 source 共有 witness に残る構成](2026-11-07-common-legacy-shared-witness-gap.md) — 全 supported source の元 statement と、共有 constructor・負位置・行・旧出力を同時回収する不足を記録。既存の envelope/erasure 反例を A1 の反証とは扱わない。

- [Common への effect・role・nominal 統合: 残る契約](2026-11-07-common-effect-role-nominal-contracts.md) — Draft。有限 verified declaration と任意の意味関数を分けた B3/B4/B5 の原契約。後続で閉じた signed row 解釈と request/nominal の独立基礎は各メモへリンクし、未完の公開統合契約は量化を維持。

- [共通推論の高速化と参照実装からの refinement](2026-11-07-common-inference-refinement.md) — Draft。実 clause の要求根と逆向き bound 計算、任意 snapshot の要求同値、全検査後の solveAll / Core.infer との一致を実装・証明。要求した成分の飽和、関数/SCC の実行前検査、memo と費用評価は未完。速度は未測定。

**2026-11-04:** the 2026-10 inference-proof sprint documents were removed from the working tree.
They remain in tag `archive/proof-sprint-2026-11-04`. For current inference work, start with
[the unified design](2026-12-15-unified-inference.md) §§6 and 8 and the
[Lean archive guide](../../lean/ARCHIVE.md). Historical cycle notes refer to the
proofs and individual audits in the pre-archive revision `972ef645e`.

- [Presence 型と required-field 主型推論の統合](2026-11-06-presence-inference-integration.md) — Draft。有限data型の意味と全parameterの一方向の橋、presence layer、旧regular graphの全有限data観測とblock closureの保存・反映を実装。関数/行意味、presence制約の飽和・coalescing、全source instance同値は残る。
- [M1 solver の内部契約と局所更新](2026-11-07-m1-solver-and-locality.md) — Draft。要求モデル・具体 tail/mask 解・全 contextual constructor 解・旧 supported source の主型性、SCC selection と増分 build、selection/具体化/簡約の費用上界、完全な標準形との未接続境界。
- [共通 presence carrier と全 source の M1 残契約](2026-11-07-m1-remaining-contracts.md) — Draft。exactEmpty/required/whole default、関数・行・同深さ tail/mask を統合した具体モデル、全入力 presence solver、統合 Core.infer と旧結果型の埋込みについて、未実装の定理を量化・前提つきで記録する。
- [M1 の具体共通 carrier と残る compiler 境界](2026-11-07-m1-common-model.md) — Draft。独立構文・要求意味・strict data image、guarded 子と同深さ record/default tail の regular 解、行との simultaneous family、全 source compiler と完全標準形の残契約。
- [Scoped pattern defaults と joint payload coverage](2026-11-06-scoped-pattern-defaults.md) — 解決済みkernelの設計。Q4の累積環境、Q5〜Q7の順序・名前検査、Q8と同じ具体evaluatorへの型付き網羅性契約、source接続の残る境界。
- [Rust AST oracle の段階的導入計画](2026-11-06-rust-oracle-plan.md) — Draft。Lean data evaluatorとの値・訪問列の差分試験から始め、関数・handler・辞書・cast・推論、Perceus/evidence passing/Craneliftの導入境界を分ける。§6はcache・let選言・疎な飽和・行判定・scheme共有、§7はarena/path intern・依存収集・module量化・SCC単位のselectionとrole索引・三つの初期benchmarkの設計。
- [Postfix `if` parser addendum](2026-11-08-postfix-if-addendum.md) — Authoritative semantics; proposed CST and recovery.
- [Parser gap closure: forms promised by `spec/` that yu-syntax does not yet read](2026-11-04-parser-gap-closure-addendum.md) — Authoritative (approved 2026-11-04)
- [Parser gap closure, part 2: lambda record parameter, brace spread, scrutinee-less `case:`](2026-11-07-parser-gap-closure-addendum-2.md) — Authoritative (approved 2026-11-07)
- [Phase 2 parser compatibility fixture schema](2026-08-20-phase2-parser-fixture-schema.md) — Authoritative。実 fixture case の投入と population 前の Open questions の解消は、次スライス以降で進める。
- [`yu-syntax` chasa-based parsing architecture](2026-08-20-yu-syntax-chasa-architecture.md) — Proposal。実装、dependency 追加、grammar の拡張はこの文書の scope 外とする。
- [Declaration companion Gate 2 semantic-work performance amendment](2026-08-30-declaration-companion-gate2-performance-amendment.md) — Authoritative
- [Declaration companion Gate 2 canonical recovery amendment](2026-08-30-declaration-companion-gate2-recovery-amendment.md) — Authoritative
- [Declaration companion `with:` grammar addendum](2026-08-30-declaration-companion-with-addendum.md) — Authoritative
- [`declaration.rs` production code のモジュール分割計画](2026-08-30-declaration-module-split-plan.md) — Authoritative（ユーザ承認済み、2026-08-30）。open question 1〜3・5はユーザ選択によりそれぞれ
- [Declaration companion Gate 3 speculative NUD sink amendment](2026-08-31-declaration-companion-gate3-nud-sink-amendment.md) — Authoritative
- [Authoritative: standalone doc-comment declaration and structured Yumark](2026-09-01-doc-comment-yumark-addendum.md) — Authoritative
- [Authoritative: Yumark frame transaction storage](2026-09-01-yumark-frame-transaction-storage-addendum.md) — Authoritative
- [Authoritative: Yumark Gate 3 embedded-Yulang bridge and committed state allocation](2026-09-01-yumark-gate3-embedded-yulang-allocation-amendment.md) — Authoritative
- [Authoritative: yu-syntax の式 tail 引き渡し追補](2026-09-02-yu-syntax-expression-tail-handoff-addendum.md) — Authoritative
- [Authoritative: yu-syntax recursive-descent parser rewrite](2026-09-02-yu-syntax-recursive-descent-rewrite-plan.md) — Authoritative
- [Authoritative: Yumark Gate 3b canonical recovery episodes](2026-09-02-yumark-gate3b-canonical-recovery-episode-amendment.md) — Authoritative
- [Authoritative: Yumark Gate 3b recovery adoption matrix](2026-09-02-yumark-gate3b-recovery-adoption-matrix.md) — Authoritative
- [Authoritative: G4b E5 index-call control correction](2026-09-03-yu-syntax-g4b-e5-index-call-correction.md) — Authoritative
- [Authoritative: G4b E5 index ML-application control correction](2026-09-03-yu-syntax-g4b-e5-index-ml-application-correction.md) — Authoritative
- [Draft: yu-syntax Gate 3 fixed-tail pilot](2026-09-03-yu-syntax-gate3-fixed-tail-pilot.md) — Authoritative
- [yu-syntax Gate 4–6 dependency-SCC and operator-evidence amendment](2026-09-03-yu-syntax-gate4-6-scc-amendment.md) — Authoritative
- [Authoritative: minimal successor rewrite and token transaction amendment](2026-09-03-yu-syntax-minimal-rewrite-token-transaction-amendment.md) — Authoritative
- [Authoritative: successor rewrite direct functions and no-`IsCut` correction](2026-09-03-yu-syntax-rewrite-direct-functions-no-iscut-amendment.md) — Authoritative; outer-state `check` bridge superseded
- [Authoritative: polymorphic-variant NT-8 same-slot retry trivia ownership](2026-09-04-yu-syntax-pv-nt8-same-slot-trivia-amendment.md) — Authoritative
- [Direct expression and statement owner fence-entry addendum](2026-09-05-direct-expression-successor-acquisition-addendum.md) — Authoritative
- [Direct literal cone for the recursive-descent rewrite](2026-09-05-direct-literal-cone-addendum.md) — Authoritative
- [Direct TND statement-line handoff amendment](2026-09-05-direct-tnd-statement-line-handoff-amendment.md) — Authoritative
- [Direct Type derives episode-boundary amendment](2026-09-05-direct-type-derives-episode-boundary-amendment.md) — Authoritative
- [Fenced current-Item normalization addendum](2026-09-05-fenced-current-item-normalization-addendum.md) — Authoritative
- [Item emission-ownership frontier amendment](2026-09-05-item-emission-ownership-frontier-amendment.md) — Authoritative
- [Fenced block-comment lexical capability amendment](2026-09-05-yumark-fenced-block-comment-lexer-amendment.md) — Authoritative
- [Authoritative: parsed Yulang code fences in Yumark](2026-09-05-yumark-parsed-yulang-fence-addendum.md) — Authoritative
- [Direct declaration-companion vertical-slices amendment](2026-09-06-direct-declaration-companion-vertical-slices-amendment.md) — Authoritative
- [Direct Enum/Error companion trailing-close amendment](2026-09-06-direct-enum-error-companion-trailing-close-amendment.md) — Authoritative
- [Direct Struct companion trailing-close amendment](2026-09-06-direct-struct-companion-trailing-close-amendment.md) — Authoritative
- [Successor typed output and recovery amendment](2026-09-06-successor-typed-output-recovery-amendment.md) — Authoritative
- [Yumark active-prefix trailing-whitespace amendment](2026-09-06-yumark-prefix-trailing-whitespace-amendment.md) — Authoritative, implemented**
- [Successor ambient-claim context prerequisite amendment](2026-09-07-successor-ambient-claim-context-prerequisite-amendment.md) — Authoritative; ordinary-only construction/proof pass complete
- [Successor shared delimited boundary-priority correction](2026-09-07-successor-delimited-boundary-priority-correction.md) — Authoritative; bounded private construction complete
- [Successor delimited PV EffectRow structured-Error extent addendum](2026-09-07-successor-delimited-pv-effect-row-extent-addendum.md) — Authoritative; bounded private construction complete
- [Successor delimited PV structured-Error extent correction addendum](2026-09-07-successor-delimited-pv-extent-correction-addendum.md) — Authoritative; bounded private construction complete
- [Successor PV payload-admission capability amendment](2026-09-07-successor-pv-payload-admission-capability-amendment.md) — Draft; architecture re-entry required
- [Successor PV scalar-frontier evidence plan](2026-09-07-successor-pv-scalar-frontier-evidence-plan.md) — Superseded as a construction prerequisite; historical evidence retained
- [Successor PV wrong-kind primary-completion amendment](2026-09-07-successor-pv-wrong-kind-primary-completion-amendment.md) — Superseded; primary-completion proposal not implemented
- [Successor retry-leading diagnostic-extent amendment](2026-09-07-successor-retry-leading-diagnostic-extent-amendment.md) — Authoritative
- [Structured-recovery extent-validation addendum](2026-09-07-successor-structured-recovery-extent-validation-addendum.md) — Authoritative
- [Structured-recovery prerequisite-ordering addendum](2026-09-07-successor-structured-recovery-prerequisite-ordering-addendum.md) — Authoritative
- [Successor structured-recovery reservation amendment](2026-09-07-successor-structured-recovery-reservation-amendment.md) — Authoritative
- [Successor T2a embedded CST-topology amendment](2026-09-07-successor-t2a-embedded-cst-topology-amendment.md) — Authoritative
- [Successor T2a Yumark evidence-timing correction](2026-09-07-successor-t2a-yumark-evidence-timing-correction.md) — Authoritative
- [Successor T2b PathSegment recovery amendment](2026-09-07-successor-t2b-pathsegment-recovery-amendment.md) — Authoritative
- [Successor T3 TypeCall recovery amendment](2026-09-07-successor-t3-typecall-recovery-amendment.md) — Authoritative; T3 core and shared horizontal private construction complete
- [Successor T4 delimited recovery register correction amendment](2026-09-07-successor-t4-delimited-register-correction-amendment.md) — Authoritative in retained scope; P/E provenance and recovery machinery
- [Successor T4 inherited type-ML correction amendment](2026-09-07-successor-t4-inherited-type-ml-correction-amendment.md) — Authoritative for inherited Type-ML provenance; shared horizontal
- [Act current-Item typed recovery](2026-09-08-successor-act-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Binding current-Item typed recovery](2026-09-08-successor-binding-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Braced canonical Statement sequence current-Item recovery](2026-09-08-successor-braced-statement-sequence-current-item-recovery.md) — Authoritative; private O3b construction complete
- [BracketRowArrow current-Item recovery](2026-09-08-successor-bracket-arrow-current-item-recovery.md) — Authoritative; private BracketRowArrow construction complete
- [BracketRow current-Item recovery](2026-09-08-successor-bracket-row-current-item-recovery.md) — Authoritative; private BracketRow-owned construction complete
- [CaseLike Arrow/Body current-Item recovery](2026-09-08-successor-case-like-arrow-body-current-item-recovery.md) — Authoritative; private O3b construction complete
- [CaseLike structural current-Item recovery](2026-09-08-successor-case-like-structural-current-item-recovery.md) — Authoritative; private O3b construction complete
- [D4e required-Type malformed role correction](2026-09-08-successor-d4e-required-type-role-correction.md) — Authoritative conformance clarification
- [Declaration companion current-Item typed recovery](2026-09-08-successor-declaration-companion-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Declaration variant current-Item typed recovery](2026-09-08-successor-declaration-variant-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Derives current-Item typed recovery](2026-09-08-successor-derives-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Expression Colon current-depth layout-sequence context](2026-09-08-successor-expression-colon-layout-sequence-context.md) — Authoritative; private O3b construction complete
- [Expression Colon/With inline current-Item recovery](2026-09-08-successor-expression-colon-with-inline-current-item-recovery.md) — Authoritative; private O3b inline construction complete
- [Expression shared-delimited current-Item recovery](2026-09-08-successor-expression-delimited-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Expression fixed-tail current-Item recovery](2026-09-08-successor-expression-fixed-tail-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Expression indented Statement recovery-role transport](2026-09-08-successor-expression-indented-statement-role-transport.md) — Authoritative; private O3b construction complete
- [Expression required-operand current-Item recovery](2026-09-08-successor-expression-operand-current-item-recovery.md) — Authoritative; private O3b construction complete; joint certification
- [Forall current-Item recovery](2026-09-08-successor-forall-current-item-recovery.md) — Authoritative; private Forall-owned construction complete
- [If current-Item typed recovery](2026-09-08-successor-if-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Impl current-Item typed recovery](2026-09-08-successor-impl-current-item-recovery.md) — Authoritative; private O3b construction complete
- [LeadingEffectTypeHead current-Item recovery](2026-09-08-successor-leading-row-head-current-item-recovery.md) — Authoritative; private LeadingEffectTypeHead construction complete
- [Mod current-Item typed recovery](2026-09-08-successor-mod-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Pattern default-Expression Missing publication](2026-09-08-successor-pattern-default-expression-publication.md) — Authoritative; private O3b substep complete
- [Pattern delimiter Missing and delegated slot publication](2026-09-08-successor-pattern-delimited-slot-publication.md) — Authoritative; private O3b substep complete
- [Pattern primary and tail-slot current-Item recovery](2026-09-08-successor-pattern-primary-current-item-recovery.md) — Authoritative; private O3b substep complete
- [Pattern sequence current-Item recovery](2026-09-08-successor-pattern-sequence-current-item-recovery.md) — Authoritative; private O3b substep complete
- [Parenthesized and EffectRow current-Item recovery](2026-09-08-successor-pe-current-item-recovery.md) — Authoritative; private P/E-owned construction complete
- [Successor public cutover priority](2026-09-08-successor-public-cutover-priority-amendment.md) — Authoritative; public cutover complete; deferred owner work remains
- [Successor polymorphic-variant current-Item recovery](2026-09-08-successor-pv-current-item-recovery.md) — Authoritative; private PV-owned construction complete
- [Named-record field-internal current-Item recovery](2026-09-08-successor-record-field-current-item-recovery.md) — Authoritative; private field-internal construction complete
- [Named-record sequence and close current-Item recovery](2026-09-08-successor-record-sequence-current-item-recovery.md) — Authoritative; private construction complete
- [Accepted-input compatibility and successor recovery authority](2026-09-08-successor-recovery-authority-amendment.md) — Authoritative; §4 private delimiter integration complete
- [Required-Type equals ownership and field forward progress](2026-09-08-successor-required-type-equals-ownership.md) — Authoritative; private ownership/progress correction complete
- [Caller-owned required-Type Missing roles](2026-09-08-successor-required-type-missing-roles.md) — Authoritative; private helper publication and caller controls complete
- [Role current-Item typed recovery](2026-09-08-successor-role-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Rule ExpressionList current-Item typed recovery](2026-09-08-successor-rule-expression-list-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Rule DSL literal current-Item typed recovery](2026-09-08-successor-rule-literal-current-item-recovery.md) — Authoritative; private O3b construction complete
- [StringLiteral current-Item typed recovery](2026-09-08-successor-string-literal-current-item-recovery.md) — Authoritative; private O3b construction pending
- [Struct header current-Item typed recovery](2026-09-08-successor-struct-header-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Type caller conformance after owner-local recovery migration](2026-09-08-successor-type-caller-conformance.md) — Authoritative conformance clarification; private caller controls complete
- [Successor Type contextual-boundary correction](2026-09-08-successor-type-contextual-boundary-correction.md) — Authoritative; private correction complete
- [VirtualStatementBlock current-Item typed recovery](2026-09-08-successor-virtual-statement-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Operator compilation topology](2026-09-09-operator-compilation-topology.md) — Authoritative; private construction complete
- [Source-root statement topology](2026-09-09-root-statement-topology.md) — Authoritative; private construction complete
- [Draft: canonical AST/direct-CST materialization seam](2026-09-09-successor-canonical-materialization-seam-draft.md) — Superseded by `2026-09-09-successor-rowan-cst-only-amendment-draft.md`
- [Draft: canonical successor syntax products](2026-09-09-successor-canonical-syntax-products-draft.md) — Superseded by `2026-09-09-successor-rowan-cst-only-amendment-draft.md`
- [CaseLike Separator and Catch-close current-Item recovery](2026-09-09-successor-case-like-separator-close-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Cast Body current-Item recovery](2026-09-09-successor-cast-body-current-item-recovery.md) — Authoritative; private construction complete
- [Cast BodyIntroducer current-Item recovery](2026-09-09-successor-cast-body-introducer-current-item-recovery.md) — Authoritative; private construction complete
- [Cast Pattern close current-Item recovery](2026-09-09-successor-cast-pattern-close-current-item-recovery.md) — Authoritative; private construction complete
- [Cast Pattern current-Item recovery](2026-09-09-successor-cast-pattern-current-item-recovery.md) — Authoritative; private construction complete
- [Cast PatternIntroducer current-Item recovery](2026-09-09-successor-cast-pattern-introducer-current-item-recovery.md) — Authoritative; private construction complete
- [Cast TargetIntroducer current-Item recovery](2026-09-09-successor-cast-target-introducer-current-item-recovery.md) — Authoritative; private construction complete
- [CST-derived syntax diagnostics successor amendment](2026-09-09-successor-cst-derived-diagnostics-amendment-draft.md) — Authoritative
- [Declaration field sequence current-Item recovery](2026-09-09-successor-declaration-field-sequence-current-item-recovery.md) — Authoritative; private construction complete
- [Declaration named-field current-Item recovery](2026-09-09-successor-declaration-named-field-current-item-recovery.md) — Authoritative; private construction complete
- [Enum/Error header current-Item recovery](2026-09-09-successor-enum-error-header-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Error-admission schema clarification](2026-09-09-successor-error-admission-schema-clarification.md) — Draft
- [Error-token and Invalid-node topology ordering addendum](2026-09-09-successor-error-invalid-topology-ordering-addendum.md) — Authoritative
- [Expression assignment and type-annotation tails](2026-09-09-successor-expression-structural-tails-draft.md) — Authoritative; private construction complete
- [For structural current-Item recovery](2026-09-09-successor-for-structural-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Draft: successor literal syntax products](2026-09-09-successor-literal-syntax-product-draft.md) — Superseded by `2026-09-09-successor-rowan-cst-only-amendment-draft.md`
- [Rowan CST-only successor amendment](2026-09-09-successor-rowan-cst-only-amendment-draft.md) — Authoritative
- [Rowan CST notation text-attribute escaping addendum](2026-09-09-successor-rowan-text-attribute-escaping-addendum.md) — Authoritative
- [TypeDeclaration header current-Item recovery](2026-09-09-successor-type-declaration-header-current-item-recovery.md) — Authoritative; private O3b construction complete
- [Syntax-phase public topology](2026-09-09-syntax-phase-topology.md) — Authoritative; private construction complete
- [BracedStatementBlock recovery-slot CST draft](2026-09-10-successor-braced-statement-slot-draft.md) — Rejected as unnecessary; bounded ordered-CST decoder proved; no
- [Successor CST slot-schema catalog](2026-09-10-successor-cst-slot-schema-catalog.md) — Draft
- [Expression-delimited raw-slot CST draft](2026-09-10-successor-expression-delimited-raw-slot-draft.md) — Authoritative; private construction complete
- [NamedRecordType recovery-slot CST draft](2026-09-10-successor-named-record-type-slot-draft.md) — Authoritative; private M2 construction complete
- [PolymorphicVariantType foreign-close CST slot draft](2026-09-10-successor-pv-foreign-close-slot-draft.md) — Authoritative; private M2 construction complete
- [RecordPattern foreign-close CST slot draft](2026-09-10-successor-record-pattern-foreign-close-slot-draft.md) — Authoritative; private construction complete
- [RecordPattern structured separator-slot discriminator](2026-09-10-successor-record-pattern-separator-slot.md) — Authoritative; private construction complete
- [TypeCall post-argument residual close recovery](2026-09-10-successor-typecall-close-residual-policy.md) — Authoritative; private construction complete
- [TypeCall close-slot structural boundary](2026-09-10-successor-typecall-close-slot-node.md) — Authoritative; private construction complete
- [Declaration field foreign-close CST topology](2026-09-11-successor-declaration-field-foreign-close-topology.md) — Authoritative; construction complete
- [ML separator-leading ownership](2026-09-12-successor-ml-separator-leading-ownership.md) — Authoritative; M2 construction complete
- [Parenthesized/EffectRow foreign-close CST topology](2026-09-12-successor-type-delimited-foreign-close-topology.md) — Authoritative; private M2 construction complete
- [Use group foreign-close CST topology](2026-09-12-successor-use-group-foreign-close-topology.md) — Authoritative; private M2 construction complete
- [Syntax freeze and vertical-implementation completion-policy amendment](2026-09-17-syntax-freeze-and-vertical-implementation-amendment.md) — Authoritative
- [First HIR slice: operator-chain association](2026-09-18-hir-operator-association-first-slice-draft.md) — Authoritative
- [HIR type attachment — open questions memo](2026-09-18-hir-type-attachment-open-questions.md) — Draft (exploratory memo; records no decision)
- [AssociatedChains ownership amendment](2026-09-19-hir-associated-chains-ownership-amendment.md) — Authoritative
- [First HIR module resolution slice](2026-09-19-hir-simple-module-resolution-first-slice-draft.md) — Authoritative
- [HIR direct-root expression slice](2026-09-20-hir-direct-root-expression-slice.md) — Authoritative; construction complete (2026-09-20)
- [BracketRow close-error CST topology supersession](2026-09-20-successor-bracket-row-close-topology-supersession.md) — Authoritative; construction complete (2026-09-20)
- [B4 outer interval resolver](2026-11-08-b4-outermost-resolver.md) — Draft; conditional fixed-frontier recursion only, source propagation and descent bridges open

- [Cycle12 finite source positions](2026-11-08-cycle12-source-positions.md) — Draft; finite unary structural provenance, not full B4

- [Cycle13 materialized domain](2026-11-08-cycle13-materialized-domain.md): Draft; int-only state-dependent source template closure, not general B4.

- [Cycle14 child templates](2026-11-08-cycle14-child-templates.md): Draft; source-preserving captures and state-independent child-creation descent.

- [Cycle15 source-template closure](2026-11-08-cycle15-source-template-closure.md): Draft; computed source domain and all-state rematerialization, not saturation.

- [Cycle25: ancestor-correlated candidate paths](2026-11-09-cycle25-correlated-path-carrier.md) (Draft; metadata exactness, not B4).

- [Cycle26 global choices](2026-11-09-cycle26-global-choices.md) — Draft; finite correlated diagnostic certificates and model-family iff.

- [Cycle27: own-output stable global certificates](2026-11-09-cycle27-stable-feedback.md) — diagnostic finite search; no language driver claim.

- [Cycle28 diagnostic tree](2026-11-09-cycle28-diagnostic-tree.md): child-preserving finite certificates; no language classification.

- [Cycle29 ordered diagnostic representation](2026-11-09-cycle29-ordered-diagnostic.md) (Draft; finite fragment and explicit decoder boundary)

- [Cycle30: finite scalar evidence saturation](2026-11-09-cycle30-evidence-saturation.md) — Draft, reciprocal-variable fragment.

- [Cycle31 normalized diagnostic](2026-11-09-cycle31-normalized-diagnostic.md)

- [Cycle32 directed scalar-bound closure (Draft)](2026-11-09-cycle32-directed-bounds.md)

- [Cycle33 directed self-output diagnostic search](2026-11-09-cycle33-directed-self-output.md) — bounded certificate/model bridge, not whole B4.

- [Cycle34 directed conflict certificates](2026-11-09-cycle34-directed-conflicts.md) — Draft, sound pruning and complete model-family preservation.

- [Cycle35 structural head certificates](2026-11-09-cycle35-structural-conflict.md) — Draft; executable finite certificates and model-preserving pruning.

- [Cycle36 structural directed-path certificates](2026-11-09-cycle36-structural-paths.md)
- [Cycle37 recursive structural refutation](2026-11-09-cycle37-recursive-structural.md) — Draft, same-head recursive certificates and model-preserving filtering.

- [Cycle39 finite structural closure](2026-11-09-cycle39-structural-closure.md) — Draft, finite-rule exactness rather than unrestricted ordinary completeness.

- [Cycle40 structural carrier coverage](2026-11-09-cycle40-carrier.md): supported-rule completeness and membership fixed point.

- [Cycle47 slot equality feedback](2026-11-09-cycle47-index-equality.md): finite str evidence transport and actual producer execution.

- [Cycle48 finite source semantic completeness](2026-11-09-cycle48-semantic-source.md)

- [Cycle49 finite string source semantic bridge](2026-11-09-cycle49-source-semantic-bridge.md) — Draft; independent source clauses, semantic forcing, and checked readout, not general B4.

- [Cycle50 residual source preservation](2026-11-09-cycle50-residual-source.md) — Draft; exact complete models with retained conditional requests.

- [Cycle51 finite residual batches](2026-11-09-cycle51-residual-batches.md) — Draft; incremental seeds, equalities, and obligations preserve all source models.

- [Cycle52 residual frontier](2026-11-09-cycle52-residual-frontier.md) — Draft: exact pending membership after finite update batches.

- [Cycle53 occurrence diagnostics](2026-11-09-cycle53-occurrence-diagnostics.md) — Draft; preserve original batch/request order, duplicates and missing names, with independent source meaning.

- [Cycle54 scalar-preserving endpoints](2026-11-09-cycle54-scalar-endpoints.md) — Draft; ordinary scalar identity, finite observations, and original source meaning connected to the existing graph inspector.

- [Cycle56: canonical source-alias graph references](2026-11-09-cycle56-source-alias-graph.md) — Draft. Exact finite source identity, unknown alias captures, and original-source scalar inspection; general B4 remains open.

- [Cycle57: canonical source allocation](2026-11-09-cycle57-canonical-source-growth.md) — Draft. Incremental root allocation equals rebuilding; old roots/captures and source models are retained.

- [Cycle58: allocated graph edges](2026-11-09-cycle58-allocated-graph.md) — Draft; exact finite observations, paths and direct cycles under source allocation.

- [Cycle59: generated child source allocation](2026-11-10-cycle59-child-source-allocation.md) — Draft; computed child dependency names, root provenance and exact canonical inspection.
- [Closure-wide source occurrence allocation](2026-11-10-cycle60-closure-source-allocation.md) — Draft; one finite allocation domain for all structurally reachable child dependencies in the unary/int adapter.

- [Allocated graph updates](2026-11-10-cycle61-allocated-graph-updates.md) — Draft; finite old-node edit commutation and ordinary source-model readout through shared child allocation.

- [Source-named interval batches](2026-11-10-cycle62-source-interval-batches.md) — Draft; exact cross-batch reconciliation of arbitrary original endpoints and shared source names.

- [Cycle63 declaration capture and independent head models](2026-11-10-cycle63-declaration-capture-models.md) — Draft; source interval generation bridge, general B4 incomplete.

- [Cycle64: original where source models](2026-11-10-cycle64-where-source-models.md) — Draft; actual capture preserves all where-template models and original endpoint provenance, without selecting a centre.

- [Cycle65: actual where source allocation](2026-11-10-cycle65-where-source-allocation.md) — Draft; computed finite parent owners, no new failure, and exact arbitrary-graph snapshot preservation.

- [One root source table across actual recursive captures](2026-11-10-cycle66-root-source-history.md) — Draft。実where生成の任意有限履歴からroot source閉包、capture endpoint登録、正準ownerの同一性とgraph保持を導く。一般飽和は未達。

- [Computed fresh capture demand names](2026-11-10-cycle67-fresh-capture-demand-names.md) — Draft; collision-free local binder maps and independent original-model exactness across arbitrary actual finite selected paths. Persistent invocation sharing and B4 remain open.
- [Persistent keyed capture registry](2026-11-10-cycle68-persistent-capture-registry.md): Draft; explicit invocation/binder allocation, stable reuse and arbitrary finite original shared-model exactness.

- [Structural addressed capture models](2026-11-10-cycle69-addressed-capture-models.md): Draft; computed finite invocation identities, real where provenance, resumable prefixes and original shared-model exactness.

- [Boundary inputs ledger](2026-11-10-boundary-inputs-ledger.md): Draft; I-13 first through fourth passes across capture, graph, annotations, concrete Protocols, DynamicIndex residual diagnostics, interval expansion/dictionaries, and Main boundaries. Two scoped questions; whole-model input audit remains incomplete.

- [Boundary import inventory](2026-11-10-boundary-input-coverage.tsv): Source hashes and Main/Audit import reachability for 242 CommonRole modules; reproducible with `tools/boundary-input-inventory.py`. Name mentions are not completed input audits.
- [Finite associated source factorization](2026-11-10-cycle76-finite-source-factorization.md): Draft; ordinary source equality before finite associated saturation, independent declaration-model exactness, and the remaining caller inputs. General B4 remains open.
- [Computed named associated-source models](2026-11-10-cycle77-named-associated-source-models.md): Draft; computed table and endpoint slots, independent source-name derivations, concrete evidence and shared-model exactness. General source/template adequacy and B4 remain open.

- [Structural associated goal templates](2026-11-10-cycle78-structural-associated-templates.md): Draft; checked first-order template generation and independent structural source derivations; full source adequacy remains open.

- [Cycle79: checked associated programs](2026-11-10-cycle79-checked-associated-programs.md) — Draft: computed whole-list scope/arity/name validation, exact erasure and existing source-model contracts.

- [Cycle80: associated clause extraction](2026-11-10-cycle80-associated-clause-extraction.md) — Draft: exact grouped equation extraction, source occurrence provenance, and independent derivation correspondence; parser and bare obligations remain outside.

- [Cycle81 source role obligations](2026-11-10-cycle81-source-role-obligations.md): Draft. Lossless finite clause checking and independent role discharge; scalar heads remain explicit.

- [Cycle82 source state role discharge](2026-11-10-cycle82-source-state-role-discharge.md) — Draft: computed joint allocation and evidence-backed all-role readiness.

- [Cycle83 named source entry](2026-11-10-cycle83-named-source-entry.md) — Draft: checked finite source, named scalar assumptions, independent source readiness.

- [Cycle84 source renaming](2026-11-10-cycle84-source-renaming.md): Draft; capture-avoiding finite source names, independent derivations/models, and readiness invariance.

- [Finite-support source renaming](2026-11-10-cycle85-finite-source-renaming.md) — Draft, cycle85 executable collision boundary.

- [Computed source-name allocation](2026-11-10-cycle86-computed-source-allocation.md) — cycle86 proof interface: finite capacity, exact evidence/models/readiness, canonical safe-renaming invariance and idempotence; declaration lowering still open.

- [Checked annotated-literal inputs](2026-11-10-cycle87-annotated-literal-inputs.md) — Draft; literal typing and explicit scalar annotations produce checked source inputs, with independent finite readiness exactness.

- [Checked scalar expression inputs](2026-11-10-cycle88-scalar-expression-inputs.md) — Draft; structural evaluator, existing let/variable typing and independent finite source readiness. Full source lowering remains open.

- [Generated where closure](2026-11-10-cycle89-generated-where-closure.md) — Draft: actual first-order recursive child closure, independent provenance and root success preservation.

- [Interval work closure](2026-11-10-cycle90-interval-work-closure.md) — Draft: real recursive interval where work, explicit outside boundaries, and computed original-source allocation.

- [Guarded recursive interval plans](2026-11-10-cycle91-guarded-interval-plans.md) — finite candidate alternatives, conjunctive children and one shared-source ordinary model; fixed-syntax boundary.

- [Retained interval diagnostic frontier](2026-11-10-cycle92-guarded-interval-frontier.md) — Draft; incomplete child retention and exact guarded-plan erasure; fixed syntax only.

- [Cycle94 frontier ordinary graph family](2026-11-10-cycle94-frontier-ordinary-graphs.md) — Draft; all-model graph integration and replay boundary.

- [State-materialized interval frontiers](2026-11-10-cycle95-state-materialized-frontiers.md) — Draft; ordinary int evidence, all-model Form preservation and finite regenerated work.

- [Cycle96: finite actual materialization changes](2026-11-10-cycle96-materialization-progress.md) — Draft; source-computed progress bound and entire public diagnostic-tree connection; not saturation.

- [Cycle97 diagnostic replay](2026-11-10-cycle97-frontier-replay.md) — Draft, executable tree reuse and source-derived rebuild/visit bounds.

- [Cycle98 checked ordinary replay](2026-11-10-cycle98-checked-ordinary-replay.md) — Draft; executable cumulative solver checks, shared models and internally derived replay Chain.

- [Cycle99 evidence replay](2026-11-10-cycle99-evidence-replay.md) — Draft; internally generated finite scalar batches, exact model preservation/fixedpoint and checked replay.
- [Cycle100 mixed associated/ordinary closure](2026-11-10-cycle100-mixed-evidence-closure.md): Draft finite mixed derivation, fixedpoint and checked replay boundary; full B4 remains open.

- [Cycle101: checked structural source and mixed closure](2026-11-10-cycle101-structural-mixed-source.md) — Draft, finite named-source correspondence and remaining B4 boundaries.
- [Cycle102: ordinary-only variables in structural mixed allocation](2026-11-10-cycle102-ambient-mixed-source.md) — Computed extra slots and exact source-model correspondence; finite scope-resolved name list remains input.

- [Cycle103: named ordinary constraints compute allocation and state](2026-11-10-cycle103-named-ordinary-inputs.md) (Draft implementation contract).

- [Cycle104: checked grouped clauses and named ordinary input](2026-11-11-cycle104-checked-mixed-source.md) (Draft, 2026-11-11). Independent source-model exactness through the actual mixed closure; full B4 remains open.

- [Cycle105: computed evidence discharges retained source roles](2026-11-11-cycle105-evidence-role-discharge.md) — 有限sourceの実mixed evidenceから全role義務へ接続。caller head mapを除去。ordinary整合性とrole dischargeを分離し、B4全体の未達を維持。

- [Cycle106: source evidence and recursive diagnostic forests](2026-11-11-cycle106-source-diagnostic-forest.md) — Draft; Paterson-generated failure-preserving trees and arbitrary-depth source-to-child exactness, without caller fuel or work tables.

- [Cycle107: diagnostic trees and ordered dictionary plans](2026-11-11-cycle107-diagnostic-dictionary-projection.md) — Draft; complete payload equality, failure-preserving enrichment and source-to-dictionary path exactness.

- [Cycle108: source environment and diagnostic order](2026-11-11-cycle108-source-environment-congruence.md) — Draft; equal visible declarations preserve mixed source evidence, full dictionary payloads and all retained failed diagnostic structure.

- [Cycle110: structural ordinary / associated finite feedback](2026-11-11-cycle110-structural-role-feedback.md) — computed carrier, independent schedules, actual solver, and named structural input boundary.

- [Cycle111: independent named structural derivations](2026-11-11-cycle111-named-derivations.md) — Draft implementation, source-name allocation/readback and ordinary solver exactness.
- [Ordinary-state scalar registry bridge](2026-11-11-cycle114-scalar-registry.md) — Draft. Independent four-way fragment classification, actual declaration identities, and all-model dictionary evidence; general B4 remains open.

- [Cycle118 scalar registry exactness and all-model dictionaries](2026-11-11-cycle118-scalar-registry.md) (Draft).

- [Cycle118 annotated expressions to scalar registry dictionaries](2026-11-11-cycle118-expression-registry.md) (Draft).

- [Cycle118 source saturation to scalar registry classification](2026-11-11-cycle118-saturated-registry.md) (Draft).

- [Cycle118 concrete source witness for old B4 target overlap](2026-11-11-cycle118-target-obstruction.md) (Draft, supervisor review).

- [General B4 source boundary inventory](2026-11-11-astra-general-boundary.md) — Draft; concrete ordinary components, field-by-field missing source bridges, and frozen-target addendum mismatch.

- [B4 target V2](2026-11-11-cycle119-b4-target-v2.md) — I-17 guarded rejection, diagnostic trees, independent functionality and revised bridge obligations.

- [General dictionaries and registry order, cycles121–122](2026-11-11-cycle122-general-dictionaries.md) — Partial I-18 item 5 and remaining model/readback boundary.

- [I-19 inspection-pending and local totality](2026-11-11-cycle123-inspection-pending.md) — V3 target repair; deterministic-child boundary remains explicit.

- [Cycle124 dictionary recording and RHS provenance](2026-11-11-cycle124-equation-recording.md) — Draft; exact equation transaction, explicit/default source obligations, and the remaining term interpretation boundary.

- [Cycle125 output-only RHS terms](2026-11-12-cycle125-output-binder-terms.md) — actual source binder interpretation, producer linkage, and retained general boundary.
- [Checked computed output transactions](2026-11-11-cycle126-computed-output-plans.md) — Draft. One visible declaration supplies plans and computed binder outputs; head interpretation and general B4 remain open.

- [Cycle127 headless dictionary recipes](2026-11-11-cycle127-headless-dictionaries.md) — Draft actual-head and whole-tree evidence bridge, item5.

- [Cycle128: raw dictionary source reconstruction](2026-11-12-cycle128-payload-reconstruction.md) — Draft implementation contract for I-18 item5; exact raw-payload/readback fidelity and all-model evidence composition.

- [Cycle128 next bridges: typed slot coverage and computed-frame order](2026-11-12-cycle128-next-bridges.md) — Proposed decomposition; no new proof or implementation claim.

- [Cycle129 dictionary order and typed transport](2026-11-12-cycle129-dictionary-transport.md) — Draft, item5; preserves fixed-context boundaries.

- [Cycle130 recursive source evidence](2026-11-12-cycle130-recursive-evidence.md) — Draft, I-21; per-model equations, exact readback and the original-state universal-model boundary.

- [Cycle131 stable-state skeleton](2026-11-12-b4-stable-evidence-skeleton.md) — Draft, I-23; target-preserving V4 with explicit generation bridge.
- [Cycle131 dictionary policy](2026-11-12-cycle131-dictionary-policy.md) — Draft; K2 guards for completed source trees.

- [Committed evidence and journal obligations](2026-11-12-cycle131-committed-evidence.md)
- [Stale journal choice obstruction](2026-11-12-b4-journal-choice-obstruction.md)

- [Feedback journal source Evidence](2026-11-12-cycle133-feedback-source-evidence.md): source-formed recorded packets, explicit current-selection residual.

- [Cycle136 ordinary source-evidence transport](2026-11-12-cycle136-ordinary-evidence-transport.md) (Draft).

- [Cycles131–136 dictionary module guide](2026-11-12-cycle131-136-module-guide.md)

- [Item 4f nominal support module guide](2026-11-12-general-nominal-support-module-guide.md) — Partial; provenance-retaining guarded expansion, with termination still open.

- [2026-11-12 General nominal guarded installation order](2026-11-12-general-nominal-support-order-module-guide.md) — Item 4g administrative accessibility and the remaining installation-order obligation.
## Cycle150 dictionary Evidence work (2026-11-12, partial)

- [dots-cycle150-alias-mixed-locality](dots-cycle150-alias-mixed-locality.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-alias-recorded-locality](dots-cycle150-alias-recorded-locality.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-binary-branch-leaf](dots-cycle150-binary-branch-leaf.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-branch-coverage](dots-cycle150-branch-coverage.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-finite-joint-example](dots-cycle150-finite-joint-example.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-general-evidence-residual](dots-cycle150-general-evidence-residual.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-named-locality](dots-cycle150-named-locality.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-ordinary-structural-coverage](dots-cycle150-ordinary-structural-coverage.md) — partial structural proof/review; general V5 remains8/14 unresolved.

- [2026-11-13 Termination proof plan](2026-11-13-termination-proof-plan.md) — Item 4h; finite-signature measure, lemma ledger, and the unresolved sibling-output counterexecution analysis.
- [dots-cycle150-alias-tree-locality](dots-cycle150-alias-tree-locality.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-module-guide](dots-cycle150-module-guide.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-recursive-binary-tree](dots-cycle150-recursive-binary-tree.md) — partial structural proof/review; general V5 remains8/14 unresolved.
- [dots-cycle150-tree-coverage](dots-cycle150-tree-coverage.md) — partial structural proof/review; general V5 remains8/14 unresolved.

## Cycle151 variable where Evidence (partial)

- [dots-cycle151-unrecorded-alias-joint](dots-cycle151-unrecorded-alias-joint.md) — partial soundness, general V5 remains8/14unresolved.
- [dots-cycle151-variable-nonterminal-evidence](dots-cycle151-variable-nonterminal-evidence.md) — partial soundness, general V5 remains8/14unresolved.
- [dots-cycle151-variable-where-coverage](dots-cycle151-variable-where-coverage.md) — partial soundness, general V5 remains8/14unresolved.
- [dots-cycle151-real-alias-leaf-regression](dots-cycle151-real-alias-leaf-regression.md) — partial theorem/regression, not unrestricted V5.
- [dots-cycle151-stable-two-alias-dictionary](dots-cycle151-stable-two-alias-dictionary.md) — partial theorem/regression, not unrestricted V5.
- [dots-cycle151-disjoint-output-alias-residual](dots-cycle151-disjoint-output-alias-residual.md) — partial theorem/regression, not unrestricted V5.
- [dots-cycle151-observed-named-output](dots-cycle151-observed-named-output.md) — partial theorem/regression, not unrestricted V5.
- [Item 4i downstream output support](2026-11-13-general-nominal-downstream-support.md) — Partial implementation; independent support guard, snapshot-depth proof, and remaining termination obligations.
- [Item 4i downstream module guide](2026-11-13-general-nominal-downstream-module-guide.md) — Additive guard, boundary, regressions, order contract, and audit.

- [Item 4j: general nominal generation-budget checks](2026-11-13-general-nominal-budget.md) — Partial: actual Container and P/C/W installations, observation-depth transport, bounded measure obstructions; L5–L7 and progress remain open.
- [General nominal budget module guide](2026-11-13-general-nominal-budget-module-guide.md) — Five additive modules and their separate audit part.
- [Cycle152 observed recursive evidence](2026-11-12-cycle152-observed-recursive-evidence.md) — conditional soundness.
- [Cycle152 observed initial example](2026-11-12-cycle152-observed-initial.md) — actual InitialSource.
- [Cycle152 observed request transport](2026-11-12-cycle152-observed-request-transport.md) — ordinary-only trace.

- [Cycle152 named output complete example](2026-11-12-cycle152-observed-complete.md) — exact stated scope.
- [Cycle152 alias installation obstruction](2026-11-12-cycle152-alias-install-obstruction.md) — necessary condition only.
- [Cycle152 module guide](dots-cycle152-module-guide.md).

- [Cycle152 closed observed requests](2026-11-12-cycle152-closed-observed-requests.md) — conditional non-scalar materialization.

- [Cycle152 arbitrary finite arity requests](2026-11-12-cycle152-finite-arity-observed-requests.md) — materialization only.

- [Item 4k: captured-value provenance](2026-11-13-general-nominal-value-provenance.md) — Partial: exact checked/source fixture, additive child-value guard, all-Step depth-zero preservation; stress execution and budget remain open.
- [Captured-value provenance module guide](2026-11-13-general-nominal-value-provenance-module-guide.md) — Ten additive modules and their audit part.

- [Item 4l: concrete provenance checkpoint](2026-11-13-general-nominal-provenance-checkpoint.md) — Partial: actual four-Step P/ExtractA prefix and concrete paired exclusion; the full source checkpoint bridge and L5–L7 remain open.
- [Provenance checkpoint module guide](2026-11-13-general-nominal-provenance-checkpoint-module-guide.md) — Eight additive modules and a separate audit part.
- [2026-11-13-cycle154-finite-observed-example](2026-11-13-cycle154-finite-observed-example.md) — cycle154 条件付き辞書健全性・検証例。

- [2026-11-13-cycle154-historical-request-models](2026-11-13-cycle154-historical-request-models.md) — cycle154 条件付き辞書健全性・検証例。
- [2026-11-13-cycle154-historical-tree-branch](2026-11-13-cycle154-historical-tree-branch.md) — cycle154 条件付き辞書健全性・検証例。
- [2026-11-13-cycle154-historical-value-requests](2026-11-13-cycle154-historical-value-requests.md) — cycle154 条件付き辞書健全性・検証例。
- [2026-11-13-cycle154-value-evidence](2026-11-13-cycle154-value-evidence.md) — cycle154 条件付き辞書健全性・検証例。
- [2026-11-13-cycle154-module-guide](2026-11-13-cycle154-module-guide.md) — cycle154 条件付き辞書健全性・検証例。
- [2026-11-13-cycle154-recorded-requests](2026-11-13-cycle154-recorded-requests.md) — cycle154 条件付き辞書健全性・検証例。
- [Fresh termination analysis](2026-11-13-termination-fresh-analysis.md) — Draft acyclic accumulator counterexample; checked algebraic core and infinite-installation necessity, full Lean trace still open.
- [Unsettled output deferral](2026-11-13-unsettled-output-deferral.md) — Additive head-provenance guard and B4 boundary; conditional pump exclusion and finite-signature accessibility, source budget and concrete prefix certificate remain open.

- [Settled-cover obstruction](2026-11-13-settled-cover-obstruction.md) — Two-role interval-sharing counterexecution on paper; checked declarations/source and exact leaf branch models, complete Step trace and SourceBudget remain open.
- [Shared origins and lazy nonpoint readback](2026-11-13-nonpoint-provenance.md) — Additive provenance guard and emitter, concrete first-round deferral, finite symbolic settled readback, bounded term enumeration, and conditional accessibility; source refinement and SourceBudget remain open.
- [Hole elimination, observations, and interval facets](2026-11-13-hole-elimination.md) — Source-formed cyclic refresh, computed endpoint provenance, fixed-basis readback composition and conditional elimination budget; the actual source-to-elimination bridge and SourceBudget remain open.

- [Source frontier and point identity leaves](2026-11-13-source-frontier.md) — Finite direct K2 paths and source-derived singleton signature cover with actual guarded installation and Acc for the explicit identity-leaf restriction; general SourceBudget remains open.

- [Point-class termination: finite covers from invocation ancestry](2026-11-13-point-class-invocation-budget.md) — Draft proof companion. Exact actual-Step signature cover and Acc from one invocation-depth bound; unconditional reachable-role-hierarchy Acc with a real Wrap installation. Arbitrary recursive Class P source producers remain open.

- [Class P producer: recursive nominal peeling](2026-11-13-classp-recursive-peeling.md) — Draft proof companion. Dynamic inherited paths, fixed finite input readbacks, and unconditional actual-Step Acc for recursive unary peeling on finite ground spines; real Display installation and arbitrary-depth point sources. General ClassPProducer remains open.

- [Class P: compound input producers and a larger recursive class](2026-11-14-classp-compound-inputs.md) — Unconditional actual-Step Acc for multi-argument recursion with a distinguished finite input, checked compound/output/binder source families, and actual nominal compound emission/readback/recovery; general ClassPProducer remains open.

- [Ground-root Class P: finite input production](2026-11-14-ground-root-production.md) — Actual structural containment, shared capture and emitted-child meanings, recovered-input readback, and actual-Step Acc conditional on one local finite-capture factorization; inhabited branching Show source. Unconditional ground-root Acc remains open.

- [Ground capture factorization: actual paths and closed branching Acc](2026-11-14-ground-factorization-progress.md) — Actual nested nominal/pair capture paths, simultaneous finite values, application-fragment counted substitution, and unconditional Show (pair (list int) int) accessibility; general GroundCaptureFactorization remains open.
- [Cycle169 構造的辞書証明書の通常継続](2026-11-13-cycle169-certificate-persistence.md)
- [Cycle169 選択された辞書節点](2026-11-13-cycle169-selected-evidence.md)
- [Cycle169 有限局所coverage](2026-11-13-cycle169-finite-coverage.md)
- [Cycle169 実際のShared安定例](2026-11-13-cycle169-shared-stable.md)
- [Cycle169 名前付きleaf](2026-11-13-cycle169-named-leaf.md)
- [Cycle169 coverage阻害](2026-11-13-cycle169-named-coverage-gap.md)
- [Cycle169 名前付き混合木](2026-11-13-cycle169-named-tree.md)
- [Cycle169 名前付き証明書の通常継続](2026-11-13-cycle169-named-persistence.md)
- [Cycle169 有限journalの子accessibility](2026-11-13-cycle169-journal-accessibility.md)
- [Cycle169 ground productionへの次の橋](2026-11-13-cycle169-next-ground.md)

- [Ground capture readback: recovery, source syntax, and record mass](2026-11-14-ground-capture-readback.md) — Actual missing-root recovery produces finite endpoint forests; source-key-preserving closed reification, record/variant projection inversion, exact checker mass, and reachable-only factorization reduction. General ground-root Acc remains conditional.

- [Cycle170 local coverage and bounded assembly](2026-11-13-cycle170-local-assembly.md) — Draft auxiliary proof progress.

- [Cycle170 next observation bridge](2026-11-13-cycle170-next-observation-bridge.md) — Draft; physical snapshot and semantic source readback obligations.
- [Ground capture assembly after full-report readback (2026-11-14)](2026-11-14-ground-capture-assembly.md) — actual fallback readbacks, simultaneous source labels, normalized descent; general Acc remains conditional.

- [Cycle171 recursive named-spine coverage](2026-11-13-cycle171-spine-coverage.md) — Draft: recursive certificate and ordinary transport.
- [Actual-inspection B4 boundary and fixed-hole phases](2026-11-14-actual-boundary-hole-phases.md) — Six operational V5 transfers, ground progress/terminal existence, source-indexed root readback, snapshot enumeration and conditional phase Acc; general unknown-hole readback remains open.
- [Actual-inspection boundary agreement](2026-11-14-actual-boundary-agreement.md) — Draft owner-decision audit; known-head missing-provenance deferral needs a decision before defining an agreed local boundary. No new boundary or bridge theorem is claimed.
- [Actual boundary agreement with provenance parameters](2026-11-14-actual-boundary-agreement-parameters.md) — Both local policies, six V5 transfers, policy-scoped generated children, conditional execution/where accessibility, and model-preserving recovery repair; semantic completeness and general provenance remain open.

- [Cycle172: conservative checker exactness](2026-11-13-cycle172-checker-exact.md) — exact physical-slot certificate, not language completeness.
- [Cycle172: nested input discovery](2026-11-13-cycle172-nested-input-discovery.md) — actual finished inspection yields finite unary input certificate.
- [Cycle173 actual-inspection evidence and ground composition](2026-11-13-cycle173-actual-evidence.md)
- Cycle173 actual ground witness, concrete branching run and selected-edge schema: `2026-11-13-cycle173-actual-evidence.md` (conditional dictionary bridges; not full B4).
- [Canonical hole transport and reduced-hole source producers](2026-11-14-canonical-hole-transport.md) — Exact shared substitution and mass transport, reduced-hole structural/point-nominal exposure, actual K2 occurs checking, and certified inventory/journal transition branches; universal unknown-hole source production remains open. No missing-provenance deferral is used.

- [Explicit centers at the actual-inspection boundary](2026-11-14-centered-actual-boundary.md) — Center ledger, model equations, centered transition kernel, six V5 structural fields, and conditional compatibility/K2 bridges; full simulation and trigger execution remain open.
- [Uniform source production through actual centers](2026-11-14-uniform-centered-source-production.md) — Nonpoint named-argument readback, uniform full-report captures and source-key exposure, shared packet substitution, uniform child emission, and scalar hole elimination; universal Simulation.next remains open.

- [Cycle174 Actual agreed evidence](2026-11-14-cycle174-agreed-evidence.md) (Draft; scoped diagnostics and conditional dictionary bridges).
- Cycle174 follow-up: `GeneralDictionaryAgreedComputed174`, `SearchOrder174`, `Uniform174` give a complete executable role-DAG certificate (not a language checker), search-order invariance, and finite selected-child depth. `Checked174` and `Uniform174` connect it to current-Local exactness of the noncomputable ground diagnostic. See `2026-11-14-cycle174-uniform-role-search.md`.
- Cycle174 history review: `GeneralDictionaryAgreedHistoryObstruction174` shows ordinary Extension cannot survive genuine observation improvement with a recorded packet; `GeneralDictionaryAgreedRefresh174` transports current Evidence through one fixed-carrier/view actual refresh without post-refresh Extension. See `cycle174-refresh-obligations.md`.
- Cycle174 completion: `GeneralDictionaryAgreedBounded174` supplies certified finite-depth outer recursion; `GeneralDictionaryAgreedRefiningTrace174` proves the current recorded-instance invariant from empty journal through arbitrarily interleaved actual ordinary/new-install and fixed-carrier/view refresh steps. See `2026-11-14-cycle174-bounded-diagnostic.md`, `cycle174-refining-trace.md`, and the current-Local readback bridge note. Unrestricted B4 is still open.

- [Source producer closure and exact simulation handoff](2026-11-14-source-producer-handoff.md) — Explicit-center projection closure, actual settled binder-ledger labels, graph-backed elimination and compatible journal extension; source extraction and universal next remain open, with compiled handoff goal types.
- [Centered point-source bridges](2026-11-14-centered-point-bridges.md) — Exact initial agreement, a reachable ground counterexample to literal erasure with a matching raw execution, and selected inspection guards; unrestricted simulation and full installation availability remain open.
- [Direct centered ground-root accessibility](2026-11-14-centered-direct-accessibility.md) — Unrestricted centered Step accessibility from ground point roots, actual terminal executions, six structural V5 transfers, namespace/nested-use invariants, and conditional selected-plan/where bridges; full guard availability and the P/W trace remain open.
- [Cycle175 recursive evidence after refining histories](2026-11-14-cycle175-dictionary-completion.md)
- [Cycle175 table certificate](2026-11-14-cycle175-table-certificate.md)

- [Cycle175 nominal-only refresh scope](2026-11-14-cycle175-flexible-refresh.md)
- [Cycle175 table cost model and index plan](2026-11-14-cycle175-table-complexity.md)
- [Cycle175 centered migration map, read-only](2026-11-14-cycle175-centered-migration-map.md)
- [Cycle175 compact table](2026-11-14-cycle175-compact-table.md)

- [Cycle176 centered evidence](2026-11-14-cycle176-centered-evidence.md): actual centered recorded-source and current-context scope.
- [2026-11-14 Centered ground composition](2026-11-14-centered-ground-composition.md) — ten V5 fields, a reachable selection/installation obstruction, general center model extension, and conditional P/W ledger rejection; source execution remains open.
- [Source syntax extraction and finite capture refinement](2026-11-14-source-syntax-refinement.md) — Unrestricted request templates/canonicality, coarse-ledger composition, finite simultaneous capture refinement, and conditional historical label extension; reachable source production and universal next remain open.

- [Centered administrative ground composition](2026-11-14-centered-administrative-composition.md) — merge-aware Local, eleven unconditional V5 fields, all-state where accessibility, fixed-snapshot reordering, and explicit production/final-observation residuals.

- [Centered production and terminal observation limits](2026-11-14-centered-terminal-production.md) — persistent packet commitment, exact selected-frame completion residual, same-center merge availability, and an actual ground terminal fork refuting full primitive-observation confluence; the two V5 fields remain open.

- [Centered completion and registered terminal confluence](2026-11-14-centered-completion-registered-confluence.md) — initial Joint/value-support proofs, exact generated/unregistered Local split, and actual inhabited terminal executions refuting literal Local confluence at a generated root; semantic child inputs agree and general production remains open.

- [Centered final Local agreement: fixed choice](2026-11-14-centered-final-local-agreement.md) — exact exit-choice normalization, packet-free order residual, concrete unequal exit predicates under reordered registries, and reachable packet-free Joint; fixed-executor order remains open.

- [Cycle176 module guide](2026-11-14-cycle176-module-guide.md): exact declaration inventory and fragment limits.
- [Cycle177 current committed candidates](2026-11-14-cycle177-committed-candidates.md): direct scalar/named current-model consumers; exact G general producer remains open.

- [Cycle177 next nominal research](2026-11-14-cycle177-next-nominal.md): unproved two-endpoint merge residual and exact reusable lemmas.

- [Cycle 178: same-model nominal residual](2026-11-14-cycle178-nominal-residual.md)
- [Centered source continuation and historical journal compatibility](2026-11-14-centered-source-continuation.md) — Identity-based historical labels, exact coarse-ledger persistence, fixed-hole constructor assembly, and the full centered phase/journal accessibility reduction; universal source production remains explicit and unproved.
- [Concrete centered source invariant](2026-11-14-centered-source-invariant.md) — Root initialization, all noninstall and terminal-install preservation, exact child source values and global replacement; full centered Simulation and Acc reduced to one explicit nonterminal-install obligation.
- [Centered nonterminal installation: preservation-contract counterexample](2026-11-14-centered-nonterminal-install.md) — Three sufficient source obligations and their composition; a checked InitialSource with an actual centered install refutes the current universal inventory-preservation contract. Class P accessibility remains open; branch-owned source trace renamed for integration.

- [Centered canonical executor](2026-11-14-centered-canonical-executor.md) — invariant registry representative, actual packet-free trace transport, packet/center/emitter rebasing, and an original-registry executor retaining eleven bridges; canonical order remains conditional on exit lifting or concrete permutation simulation.
- [Centered reachable permutation: correspondence and installation obligation](2026-11-14-centered-reachable-permutation.md) — concrete coherent packet pairing, reachable packet-free initialization, administrative/refresh/merge transport, trusted ledgers and value support; full installation transport and final Local agreement remain open.
- [Centered source retention and the selected-ledger readback obstruction](2026-11-14-centered-source-live-retention.md) — full-frontier strengthened coverage, transport through centered steps and semantic eliminations, and a reachable counterexample to exact selected-ledger input readback; unconditional Class P accessibility remains open.

- [Exact snapshot support cannot be completed by a trusted ledger](2026-11-14-centered-source-snapshot-ledger.md) — snapshot-supported initializer and conditional input promotion; a reachable refresh excludes every trusted exact-readback ledger, so invariant-only completion of that contract is impossible; Class P accessibility remains open.
- [Cycle176 module guide](2026-11-14-cycle176-module-guide.md): exact declaration inventory and fragment limits.
- [Cycle177 current committed candidates](2026-11-14-cycle177-committed-candidates.md): direct scalar/named current-model consumers; exact G general producer remains open.
- [Centered permutation simulation and canonical local order](2026-11-14-centered-permutation-simulation.md) — complete reversible installation transport, coherent table extension, fixed-target Local correspondence, and unconditional canonical executor order; V5 composition has only evidenceNode and generatedChildren as inputs.
- [Centered completion: reachable alias-class obstruction](2026-11-14-centered-completion-alias-obstruction.md) — actual inhabited ground installation/merge trace with merge-closed G′ selection and impossible Joint; stability and the general generatedChildren field remain open.

- [An unsettled-output refresh changes an actual centered decision](2026-11-14-centered-source-unsettled-refresh.md) — Checked unknown-input source, paired equal-model refreshes, source-supported pending versus actual selected/install, and an unsupported descriptor link; owner repair proposed, Step unchanged.
- [Centered class-wide applicability and the unchanged installation guard](2026-11-14-centered-class-local.md) — G″ filters candidates by joint alias-class requests and retains twelve V5 fields; the earlier snapshot enables equality feedback, and a new reachable feasible class selection is blocked by the frozen per-occurrence uniqueness guard. Stable child production remains conditional.

- [Centered output conflicts: head selection, failed equations, and V5](2026-11-14-centered-output-conflict.md) — corrects G″'s output-based candidate filtering, locates installation consistency gates and the missing error contract, distinguishes the nonstable fixture from its unclassified stable extension, and proposes an additive head/effect split with field-by-field proof impact.

- [Centered head choice and post-choice output errors: V6](2026-11-14-centered-head-output-v6.md) — head-only candidates, retained alias-class requests, covered post-choice output conflicts, V6 local laws and seven structural/local bridge analogues; complete effect interpretation, installation and V6 composition remain open.

- [Centered head-only installation and class effects](2026-11-14-centered-head-step.md) — successor Step and live class-effect ledger, V6 installation agreement, model restriction, stable closure, unrestricted ground-point progress and terminal traces, preserved output coverage and all-state local child accessibility; schema/default, feedback, merge-error and final composition obligations remain.

- [Centered V6 availability and canonical execution](2026-11-14-centered-head-availability-order.md) — complete head-step/effect-ledger permutation simulation and unconditional V6 canonical executor order, execution and exactness; selected availability reduced to explicit extension obligations, a source-formed defaults gap and positional schema interface, and the empty-model conflict limitation.


- [Cycle 181: semantic readback compatibility](2026-11-14-cycle181-semantic-overlap.md) — Draft proof engineering; exact finite semantic extension and registered-use overlap.
- [Cycle 181 module guide](2026-11-14-cycle181-module-guide.md) — Draft; finite semantic extension, alias transport, ledger provenance and mode-sensitive frames.
- [Cycle181 日本語の主張・量化子と前提](2026-11-14-cycle181-claims-ja.md)
- [Cycle181 late V6/head-step upstream review](2026-11-14-cycle181-late-upstream-review.md)

- [Cycle182 effect-ledger frames and registered readback](2026-11-14-cycle182-ledger-frames.md) — Draft; original G remains open.

- [Cycle178 theorem/module guide](2026-11-14-cycle178-module-guide.md): exact hypotheses, same-model residuals and restricted G scope.
- [Cycle179 centered discovery](2026-11-14-cycle179-centered-discovery.md)
- [Cycle179 module guide](2026-11-14-cycle179-module-guide.md): current-model discovery, initial common model and finite frame limits.
- [Cycle180: exact extensions and actual centered-journal candidates](2026-11-14-cycle180-model-extension.md) — six focused verified modules; general G.EvidenceNode remains OPEN.
- [Centered V6: stable selection without child materialization](2026-11-14-centered-head-materialization-obstruction.md) — checked inhabited ground InitialSource with V6 selection, positive chosen effects, and stability, but no enabled installation or generated child; constructor-interpretation coverage is absent from the source contract.
- [Centered head source coverage and variant-row obstruction](2026-11-14-centered-head-wf-source.md) — constructor- and arity-aware Initial, positive source fixtures, twelve bridge transfers and three V6 properties; a legal multi-tag output row gives a stable selected counterexample to child production under the stronger boundary.
- [Total materialization of the current WF declaration language](2026-11-14-centered-head-total-materialization.md) — exhaustive Pattern/default equation compiler, emitted and child-center coverage, default effects and fresh-target model extension; corrected packet/observation consumers and successor-boundary law transfers remain open.

- [Centered total-materialization journal integration](2026-11-14-centered-head-mat-journal.md) — corrected packet/journal equations, class-request and center-recording invariants, repeated-target extension, and the row installation model; operational guards, successor Step and boundary-law transfers remain open.
- [Cycle183 uniform historical witnesses and exact origin agreement](2026-11-14-cycle183-origin-agreement.md) (Draft).
- [Cycle184 raw-support producer plan](2026-11-14-cycle184-raw-support.md)
- [Cycle184 residual origin bridge](2026-11-14-cycle184-residual-origin-bridge.md)
- [Cycle184 quantified claims and definition inventory](2026-11-14-cycle184-claims-ja.md)
- [Cycle184 I32 V6 migration obligations](2026-11-14-cycle184-v6-migration.md)

- [Cycle185 actual WF/head-step support](2026-11-14-cycle185-head-support.md)
- [Cycle185 registered site support](2026-11-14-cycle185-head-site-support.md)
- [Cycle185 historical/live effect provenance](2026-11-14-cycle185-effects-support.md)
- [Cycle185 日本語の主張・量化範囲・次の橋](2026-11-14-cycle185-claims-ja.md)

- [Cycle186 semantic identity coherence](2026-11-14-cycle186-semantic-sites.md): actual WF centers and head schema transport.

- [Cycle186 quantified claims](2026-11-14-cycle186-claims-ja.md): whole-head extension, historical bounds criterion and remaining EvidenceNode gaps.

- [Cycle189: 初期leaf Evidenceと同一plan出力条件](2026-11-14-cycle189-claims-ja.md)（2026-11-14、局所証明・一般境界未完了）

- [Cycle190 source linear Evidence](2026-11-14-cycle190-source-linear-evidence.md): source-derived finite linear leaf interface; general EvidenceNode remains open.

- [Cycle190 quantified claims](2026-11-14-cycle190-claims-ja.md): finite variable source Evidence, repeated-capture repair, operational availability boundary.

- [Cycle191 WF installed trees](2026-11-14-cycle191-wf-installed-trees.md): ordinary trace transport and finite installed forests; certificate existence is explicit.
- [Cycle191 quantified claims](2026-11-14-cycle191-claims-ja.md): exact installation/certificate premises and the remaining existence gap.

- [Cycle192 committed-or-installed forests](2026-11-14-cycle192-committed-forest.md) — Draft, I32 certificate boundary.
- [Centered total-materialization trusted caches](2026-11-15-centered-head-mat-trusted-cache.md) — justified refresh/reobservation, actual successor cache and metadata invariants, nine unconditional law shapes, and conditional availability/order composition; concrete fixture, progress, common models, and full K2 projection coverage remain open.
- [Centered total-materialization refresh regression](2026-11-15-centered-head-mat-refresh-regression.md) — actual justified-refresh trace with R pending, finite-progress reduction, centered head descent, and fixed-context total-packet rebasing; general cover, exit lifting, model extension, and exhaustive K2 remain open.
- [Centered total-materialization finite cover](2026-11-15-centered-head-mat-ground-cover.md) — concrete semantic/center/source inventories and unrestricted successor accessibility from an installation-depth bound; the depth producer, exit lifting, general completion, and exhaustive K2 remain open.

- [Cycle194 final classification design](2026-11-14-cycle194-final-classification.md): concrete WF nonleaf completion and general ordinary journal readback; general EvidenceNode remains open.
- [Cycle194 quantified module guide](2026-11-14-cycle194-module-guide.md): 35 theorem statements and explicit remaining contracts.
- Cycle194 structural refinement: module guide now includes 4 further journal-accessibility theorems (39 total); ordinary readback needs coverage but no independent Acc certificate.
- Cycle194 selected-payload refinement: module guide now includes 7 further theorems (46 total), deriving actual selected Classify payload Evidence from ordinary execution and journal coverage.
- Cycle194 final local boundary: 51 total theorems; recorded-node Evidence and concrete Stable-but-not-journal-Covered witness distinguish successful reuse from missing semantic evidence.
- [Total semantic labels and successor ancestry](2026-11-15-centered-head-mat-semantic-depth.md) — full-carrier normalization and corrected child-center readback, original ground-source conversion, and unrestricted retrospective ancestry conditional on finite enabled-head captures and their mass bound; unconditional depth and progress remain open.

- [Ground head readback for total materialization](2026-11-15-centered-head-mat-head-readback.md) — semantic projection and head-mass inversion for arbitrary counted labels, finite center captures from the actual head-only frame, and unconditional ground depth, finite cover, accessibility and progress for the unrestricted successor Step.

- [Canonical exits and live class retention for total materialization](2026-11-15-centered-head-mat-canonical-closure.md) — unrestricted two-way permutation simulation, unconditional canonical exit lifting and order laws, and reachable installation request invariance discharging all future live effects; head baseline, corrected packet assembly, choice agreement, and exhaustive K2 projections remain open.

- [Output targets lose their clause identity](2026-11-15-centered-head-mat-output-target-collision.md) — checked WF ground initial counterexample: two distinct child clauses reuse a locally valid output equation ID, so total materialization gives one target incompatible meanings; stable selected parent refutes PacketAssembly and generated-child production.
- [Cycle195 mixed readback catalogue](2026-11-14-cycle195-reuse-catalogue.md) and [module guide](2026-11-14-cycle195-catalogue-module-guide.md).
- [Cycle195 current completion and limits](2026-11-14-cycle195-current-completion-guide.md).

- [Clause-aware child-output allocation](2026-11-15-centered-head-allocation.md) — additive paired clause/equation allocation, unchanged source contract and shared output binders, twelve closed successor laws, actual two-child collision repair, and independent private-output model extension; general completion retains three named hypotheses.
- [A required merge can empty the journal before completion](2026-11-15-centered-head-merge-conflict.md) — checked WF ground source, inhabited parent installation, actual same-input merge, and stable generated R selection with an empty full journal; refutes unconditional HeadBaseline and SelectedCompletion, without claiming a GeneratedChildren or Statement counterexample.
- [Cycle196 descriptor-changing reinspection transport](2026-11-14-cycle196-view-transport.md): exact same-model source dictionary/readback transport through fixed-skeleton view replacement and actual WF refresh; variable-only automatic reinspection and inhabited descriptor-change regression. Unrestricted refresh and current-Frame production remain open.
- [Cycle196 executable descriptor insertion](2026-11-14-cycle196-executable-view.md) — actual WF refresh and same-model readback.
- [Cycle196 rooted reinspection](2026-11-14-cycle196-rooted-view.md) — finite dictionary support.
- [Cycle196 strict locality regression](2026-11-14-cycle196-rooted-example.md) — local support without global report agreement.
- [Cycle197 nominal observation and mixed journal recovery](../handoff/dots-cycle-197.md) — finite traces, premise-free same-slot nominal syntax refresh transport, and actual mixed-execution packet Instances; general EvidenceNode remains open.

- [Cycle198: arbitrary-slot transport and reachable growing refresh](2026-11-14-cycle198-slot-transport.md)

- [Cycle199: total-plan / partial evidence migration](2026-11-14-cycle199-mat-evidence-migration.md) — actual Mat packet obstruction and empty-request leaf bridge.
- [V7 merged-output rejection and selected-only evidence](2026-11-15-centered-v7-merged-output-conflict.md) — same Alloc Step, twelve closed V7 laws and canonical executor, rejected merge regression, corrected cycle-199 evidence scope, and composition from selected-only EvidenceNode plus GeneratedChildren; a selected ancestor refutes the universal positive-baseline route.

- [Cycle208 default schema successor](2026-11-15-cycle208-default-schema-checkpoint.md) — I38 corrected commitment and twelve operational laws; two semantic bridges remain open.

- [Cycle209 current evidence reconstruction](2026-11-15-cycle209-current-evidence.md) (checkpoint, 2026-11-15).

- [Cycle209 exact checked declaration types](2026-11-15-cycle209-declarations.md) —102 theorem signatures, explicitly restricted replay and auxiliary semantics.

- [Cycle213 semantic binder replay](2026-11-15-cycle213-semantic-replay.md): I40 historical point/nonpoint capture-collapse case; unrestricted EvidenceNode remains open.
- [Cycle214 corrected actual origins and overlap plan](2026-11-15-cycle214-overlap-plan.md): I40 full-domain bridge plan and precise remaining obligations.

- [Cycle215 current projection](2026-11-15-cycle215-current-projection.md): arbitrary recursive/alias-centered and raw reinspection; fixed-model merge-extrema residual.
- [Cycle215 choice reduction](2026-11-15-cycle215-choice-reduction.md): selected Prepared/Failed split, generic conflicts exclusion, semantic fallback transport and remaining overlap obligations.

- [Cycle216 counted current input tests](2026-11-15-cycle216-counted-input-tests.md): actual corrected ancestry, arbitrary normalized record tails, no historical same-declaration assumption.
- [Cycle216 finite merge completion](2026-11-15-cycle216-merge-completion.md): constructive disjoint/owned/mixed support completion; exact overlap criterion and remaining repeated-capture sharing. I40 remains open.

- [Cycle217 current actual head equations](2026-11-15-cycle217-current-head-equations.md)

- [Cycle232 versioned journal proof plan (Draft)](2026-11-17-cycle232-versioned-journal.md) — I44 representation integration, not a language design decision.

- [Cycle232 remaining guarded-boundary bridges (Draft)](2026-11-17-cycle232-remaining-bridges.md) — exact proved/open scope after I44 repair.

- [Cycle233 new-only source trace](2026-11-17-cycle233-new-source-trace.md)

- [Cycle234 mixed trusted-cache kernel](2026-11-17-cycle234-mixed-cache-kernel.md) — Draft implementation and explicit regression/stability scope.

- [Cycle 235: mixed stable evidence and actual 218 child](2026-11-17-cycle235-stable-evidence-218.md)
- [Cycle235 proof detail](2026-11-17-cycle235-stable-evidence-reducer.md)
- [Cycle235 proof detail](2026-11-17-cycle235-ground218.md)
- [Cycle235 uniform point packet](2026-11-17-cycle235-point218-packet.md)

- [2026-11-17-cycle236-administrative-progress.md](2026-11-17-cycle236-administrative-progress.md) — cycle236 additive proof decomposition.
- [2026-11-17-cycle236-choice-history.md](2026-11-17-cycle236-choice-history.md) — cycle236 additive proof decomposition.
- [2026-11-17-cycle236-fresh-aggregate-realization.md](2026-11-17-cycle236-fresh-aggregate-realization.md) — cycle236 additive proof decomposition.

- [Cycle236 remaining bridges](2026-11-17-cycle236-remaining-bridges.md) — exact coverage, common model, installation termination.

- [2026-11-17-cycle237-install-progress](2026-11-17-cycle237-install-progress.md) — cycle237 additive proof plan.

- [2026-11-17-cycle237-selective-head-materialization](2026-11-17-cycle237-selective-head-materialization.md) — cycle237 additive proof plan.

- [2026-11-17-cycle237-semantic-support](2026-11-17-cycle237-semantic-support.md) — cycle237 additive proof plan.
- [Cycle237 compound endpoint 次fixture](2026-11-17-cycle237-compound-endpoint-next.md) — 未構成の actual source prefix と guard を明示。
- [Cycle237 installation progress](2026-11-17-cycle237-install-progress.md) — 実局所2stepと版変化。source到達・無限反復は未証明。
- [Cycle238 equation normalization](2026-11-17-cycle238-equation-model-congruence.md) — 全nominal意味同値と既存歴史modelのaggregate正規化。
- [Cycle238 version loop investigation](2026-11-17-cycle238-version-loop.md) — actual source prefix。無限traceは未証明。
- [Cycle238 compound actual fixture](2026-11-17-cycle238-compound-fixture.md) — sourceからの2stepと非空Models上のcurrent completion不能。EvidenceNode自体は未反証。
- [Cycle239 semantic support and iteration guards](2026-11-17-cycle239-version-support.md)
- [Cycle239 indexed journals](2026-11-17-cycle239-indexed-journals.md)
- [Cycle239 compound child refresh](2026-11-17-cycle239-compound-child-refresh.md)
- [Cycle240 point-preserving successor](2026-11-17-cycle240-point-preserving-successor.md)
- [Cycle240 point-preservation regression and obstruction](2026-11-17-cycle240-point-preservation.md)
- [Cycle240 guarded source regressions](2026-11-17-cycle240-point-regressions.md)
- [Cycle240: point-preserving termination question](../questions/2026-11-17-cycle240-point-preserving-nontermination.md)

- [Cycle241 aggregate redesign (I47)](2026-11-17-cycle241-aggregate-redesign.md)
- [Cycle241 rebase ownership review](2026-11-17-cycle241-rebase-review.md)
- [Cycle241 semantic-key review](2026-11-17-cycle241-semantic-key-review.md)
- [Cycle241 finite work progress](2026-11-17-cycle241-finite-work-progress.md)
- [Cycle241 finite owner producer review](2026-11-17-cycle241-owner-producer-review.md)
- [Cycle242 producer integration](2026-11-17-cycle242-producer-plan.md) — Draft: finite genealogy, consumer retention and checked scheduler.
- [Cycle242 next boundary contract](2026-11-17-cycle242-next-boundary-contract.md) — Draft: executable representation and remaining producer obligations.
- [Cycle242 escaped consumers](2026-11-17-cycle242-escaped-projection.md) — Draft: ordinary/Store/raw projection and limits.
- [Cycle242 live genealogy](2026-11-17-cycle242-live-genealogy.md) — Draft: actual source-derived finite owners.
- [Cycle242 B4 bridge map](2026-11-17-cycle242-b4-bridge-map.md) — Draft: exact fourteen-field target correspondence and unclosed obligations.

- [Cycle243 executable live view](2026-11-17-cycle243-live-view-plan.md)

- [Cycle243 activation checks](2026-11-17-cycle243-activation.md)
- [Cycle243 stable source closure](2026-11-17-cycle243-stable-source-closure.md)
- [Cycle243 boundary progress](2026-11-17-cycle243-boundary-progress.md)

- [cycle244 repeated representation and recovery plan](2026-11-17-cycle244-operational-plan.md)
- [cycle244 complete journal substitution review and lemma graph](2026-11-17-cycle244-journal-substitution-review.md)

- [cycle244 source/site closure and syntax diagnostic](2026-11-17-cycle244-source-site-closure.md)
- [cycle244 actual owner-dependency review](2026-11-17-cycle244-owner-dependency-review.md)
- [cycle244 remaining actual-boundary and scheduler obligations](2026-11-17-cycle244-boundary-obligations.md)

## Cycle245: actual table public models
- [Used support and readback plan](2026-11-17-cycle245-used-support-readback.md)
- [Public model equivalence](2026-11-17-cycle245-public-model-equivalence.md)
- [Scheduler interface and limitations](2026-11-17-cycle245-scheduler-review.md)
- [Actual metadata adapter review](2026-11-17-cycle245-metadata-adapter-review.md)

## Cycle246: guarded actual Presence blocks
- [Constructive guarded-block plan and scope](2026-11-17-cycle246-guarded-presence-blocks.md)

## Cycle247: guarded and actual ordered rebase
- [Guarded recovery plan](2026-11-17-cycle247-guarded-recovery.md)
- [Actual ordered aggregate scope](2026-11-17-cycle247-ordered-aggregate-review.md)
- [Support, duplicate targets and source freshness](2026-11-17-cycle247-ordered-support-adapter.md)
- [Explicit ordered query transport](2026-11-17-cycle247-observed-queries.md)
- [Final boundary review and next actual-origin adapter](2026-11-17-cycle247-final-boundary-review.md)

## Cycle248: actual ordered source adapters
- [Actual merge preparation](2026-11-17-cycle248-actual-merge.md)
- [Actual raw and live state](2026-11-17-cycle248-actual-raw-view.md)
- [Actual origin and packet transport](2026-11-17-cycle248-ordered-origin.md)
- [Single-witness raw/live/packet bundle](2026-11-17-cycle248-common-bundle.md)
- [Refresh target-domain limit](2026-11-17-cycle248-refresh-domain-limit.md)
- [Full-source pool refresh limit](2026-11-17-cycle248-refresh-pool-limit.md)

## Cycle249: actual journals and finite owner frames
- [Reserved versus actual support](2026-11-17-cycle249-reserved-support.md)
- [Actual reserved-slot example](2026-11-17-cycle249-reserved-example.md)
- [Actual propagation public models](2026-11-17-cycle249-active-propagation-models.md)
- [Cross constraints remain necessary](2026-11-17-cycle249-cross-boundary-example.md)
- [Complete actual metadata support](2026-11-17-cycle249-view-support.md)
- [Actual whole-journal support](2026-11-17-cycle249-journal-support.md)
- [Finite support checks](2026-11-17-cycle249-protection-check.md)
- [Journal certificate](2026-11-17-cycle249-journal-certificate.md)
- [Finite materialized substitution](2026-11-17-cycle249-materialized-substitution.md)
- [Owner-frame operation](2026-11-17-cycle249-materialized-owner-frame.md)
- [Finite sequence normalization](2026-11-17-cycle249-frame-sequence.md)
- [Actual historical old-block preparation](2026-11-17-cycle249-actual-history-preparation.md)
- [Actual source initialization](2026-11-17-cycle249-source-owner-frame.md)
- [Final adversarial scope review](2026-11-17-cycle249-final-sequence-review.md)

## Cycle250
- [2026-11-17-cycle250-arbitrary-metadata](2026-11-17-cycle250-arbitrary-metadata.md)
- [2026-11-17-cycle250-post-install-metadata](2026-11-17-cycle250-post-install-metadata.md)
- [2026-11-17-cycle250-reserved-owner-producer](2026-11-17-cycle250-reserved-owner-producer.md)
- [2026-11-17-cycle250-snapshot-blocks](2026-11-17-cycle250-snapshot-blocks.md)
- [2026-11-18-cycle250-multi-owner-commands](2026-11-18-cycle250-multi-owner-commands.md)
- [2026-11-18-cycle250-owner-registry](2026-11-18-cycle250-owner-registry.md)
- [2026-11-18-cycle250-source-compiler-boundary](2026-11-18-cycle250-source-compiler-boundary.md)
- [2026-11-18-cycle250-stable-capture](2026-11-18-cycle250-stable-capture.md)
- [2026-11-18-cycle250-review](2026-11-18-cycle250-review.md)

## Cycle251
- [2026-11-18-cycle251-i48-termination-gate](2026-11-18-cycle251-i48-termination-gate.md)
- [2026-11-18-cycle251-mixed-packet](2026-11-18-cycle251-mixed-packet.md)
- [2026-11-18-cycle251-plan-producer](2026-11-18-cycle251-plan-producer.md)
- [2026-11-18-cycle251-registered-plan-trace](2026-11-18-cycle251-registered-plan-trace.md)
- [2026-11-18-cycle251-review](2026-11-18-cycle251-review.md)
- [2026-11-18-cycle251-role-effects](2026-11-18-cycle251-role-effects.md)
- [2026-11-18-cycle251-role-environment](2026-11-18-cycle251-role-environment.md)
- [2026-11-18-cycle251-role-requests](2026-11-18-cycle251-role-requests.md)
- [2026-11-18-cycle251-term-growth](2026-11-18-cycle251-term-growth.md)

## Cycle252
- [2026-11-18-cycle252-expanded-depth-obstruction](2026-11-18-cycle252-expanded-depth-obstruction.md)
- [2026-11-18-cycle252-i49-invariant-plan](2026-11-18-cycle252-i49-invariant-plan.md)
- [2026-11-18-cycle252-final-review](2026-11-18-cycle252-final-review.md)

- [Cycle262 executable exact alias requests](2026-11-18-cycle262-executable-alias.md) (Draft, representation/proof scope).

- [cycle263 multi-owner and Plan-free finite basis](2026-11-18-cycle263-multi-owner.md) — Draft, 2026-11-18, finite rebase/source-head bridges; not a complete compiler.

- [cycle264 source transition draft](2026-11-18-cycle264-source-transition.md)

- [C561: 元 SourceLedger 生産の固定命題](dots-cycle-561-original-source-ledger.md) (I-109, 2026-12-01, 有限の元イベント入力).

- [C563: 元 G07 選択・本体と G08 catalogue の固定目標](dots-cycle-563-original-g07-g08-supply.md) (I-109, 2026-12-01).

- [C564: 元 G07/G08 の共通供給の証明](dots-cycle-564-shared-original-g07-g08-supply.md) (I-109, 2026-12-01).

- [C565: G03b の元 phase 一回の固定目標](dots-cycle-565-original-g03b-phase-goal.md) (I-109, 2026-12-01).
