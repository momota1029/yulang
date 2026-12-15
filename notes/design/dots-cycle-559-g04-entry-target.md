# C559: G04Entry の目標を固定（I-109、1 / 3）

**固定対象**は [`Yulang.GeneralDeclarativeI65.I72.Producer479.G04Entry : Prop`](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G04Entry485.lean)、blob `4d64aef638d0c54b039f27f90a5bc193a667fe3a`。I-109 が採用した C556 §2 どおり、C485 ですでに書いた `def` をそのまま固定する。同名の別定義、別名で弱めた定義、証明・公理化は追加しない。固定周は C559、通常の期限は C561 の報告。I-109 の変更があれば最新指示を優先する。

## 五つの要求（同じ `check`）

各元の `FullProblem p` と `gd : CheckedTable p.old.state.core.current` に対し、まず **一つ**の Bool 値関数を求める。引数は任意の有限 `n`・`Positions n`・関係の有限リスト・呼び出し側が与える `PriorPhase`・旧または signed の report と witness。根の条件は、実要求の引数の lower の**順序付きリスト全部**に対する `AllRootSafe` と、その全根での `GuardedObservationInput` の積。この二つをこのノートでは「根条件」と呼ぶ。

1. 旧×旧は、有効な例に限らず全入力で `Flat481.check_full_flat p r w` と同じ Bool。
2. 旧×signed と signed×旧はどちらも false。
3. 任意の signed report/wire の受理 iff、その**同じ**位置表・関係上で独立 `TypedInput p gd pos rel` があり、元の `basis.ExactFor`、その wire の `IssueIsFaithful` と根条件、元 report との完全一致が成り立つ。report から出所を推定しない。
4. 任意のその独立 event に exact な prior があり、根条件を満たす根リストが存在すれば、同じ event の report で実際に受理される忠実な有限 wire が存在。根条件なしの wire 生産や任意 source からの prior 生産ではない。
5. signed 受理から、同じ元 event・prior・wire・report・根条件に加え、終端自身の旧型商での戻りと bit の同値、元 graph の実辺かつ全 proper prefix が安全な経路、および **一つの**再構成式について元の `FitsFull p.state` を満たすすべての Model での `eqAt` と元の `Walk .actual` を得る。別 state やモデルごとに別の式を選ばない。

## 既存結果の射程と、次の周に照合すべき箇所

- [C480](../handoff/dots-cycle-480.md) の `every_qualified_event_has_a_faithful_finite_wire480` は `basis.ExactFor event` から wire **単体**の存在を示す。source の既記録順は保持し、未記録なら同じ独立 Read を保存する有限列を作り、release は既に結びついた実 origin を再生する。ここから 3 の逆引きや同じ check の実装を得たとは数えない。C507 の供給経由の接続は独立 ledger を受け取るので、段 3 の生成を済ませたことにもならない。
- `TypedRootSafety482.allRootCheckComplete` は独立な根条件から中間表現である checkpoint リストを再生する。目標の wire の根欄は `List (Fin n)` そのもの。公開 API を差し替えたり、選んだ引数の `rootSafe` だけで済ませたりせず、このリストに対して何を検査／再生するかを次周に確認する。実対照は `Cycle482I74TypedRootPriorityActual`：未選択の第2引数の根が同じ型商に戻る。
- `G04ProducerMeaning479`、`ProducerSpec479.lean` の `declarative_trail_reads_existing_edges_and_returns_at_the_terminal479`、および既存の全モデルの Walk 補題は、独立 event がある方向の部品。geometry の読取りだけから `TypedInput` と prior が得られるとはしない。
- 受理→独立 event の候補では、`readSourceIssueAtRoute` の添付・stamp・route の成功と、`ExactFor` の source support／元 Read、および `AuthoredRunRetained` を区別する。release 側には元 owner・raw ordinal・行・write・origin ordinal の組に加え、event に含まれる `CheckedPhase` の実 release の照合がある。payload は write と元 ordinal を持つが、`CheckedPhase` 自体を持たない。今周はその再構成の可否を決めない。
- [C484](../handoff/dots-cycle-484.md) に、同じ適合 FullProblem と同じ signed report に別々の source と release event が成立する対照がある。両者を payload のタグと独立な根拠で区別する。これは G04Entry の反例ではない。I-96 の存在部が古典選択で成り立つこととも、実行できる data-only の受理検査を得ることとも区別する。

## 境界と検証

C485 の旧相内・型商の `ReturnsUpToEquality` はそのまま。I-108 の invariant 比較は端点制約 `a <: d`、`c <: b`、covariant は点。新しい K2 に接続するときも実端点・実辺だけを使い、unused・存在しない区間・ambient 被覆を使わない。モデル別と全モデル共通の戻り道の量化は決めない。旧型商の定理を新グラフの判定として読み替えない。G04 全ソース・選出・solver・段 3 以降は今回は未着手。

`integration/m1-final` の `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714` と開幕 `work/dots-main` の `3d3f7b79b084156c1fc3ef843d762e18fcc0edf0` と C485 の凍結コミット `ef25dd1ff0b609f7f68e36107acfc25b3d8507e3` の同一 blob と全本文、三つの直接 import、集約 import、既存 `Cycle485I74G04Entry` の定義監査を照合。Lean の差分は 0。この周の証明・コンパイル、全体 Lake、全体ゲート、実機は未実行。
