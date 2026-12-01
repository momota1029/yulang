# I-108 次段の提案：有限の宣言検査から、元の入力を供給する前提を一つずつ外す

これは **順序と目標の提案だけ**。定理・実装・命題定義を追加しない。固定済み G20/G21 と C551 の結論を変更しない。[G 全行一覧](dots-cycle-551-g-line-inventory.md) を基準に、ほかの仮定を一度に外さず、既存の入口側の範囲を保って外す。どこから着手するかはユーザーの判断を待つ。

## 勧める順序

**GD の有限宣言検査 → G04Entry の単一候補入口 → 元 SourceLedger の生産 → G07 の選択と本体の供給 → G08 の需要ごとのカタログ → 相遷移 G03b。** GD と G04 の切り分けが最初。GD は読み込んだ宣言で一度だけ行い、G04 は検査済み表を読む。この順なら診断を強化したせいで宣言を落としたのか、供給の不足なのかを区別できる。G03b の全段を先に閉じるより、手渡す元の入力と存続する既存経路を確定してから、新 graph の再読へ進む方が反例の意味を保てる。

### 1. 最初の一手：GD 内の有界な入口を決める

[C462](../handoff/dots-cycle-462.md) は、実有限 shell がある場合の「Ready でない iff 有限の反例 capture が一つある」。これは各 capture の有限表であって、capture の像の木を有限列挙できるとは言っていない。[C463](../handoff/dots-cycle-463.md) の prepareTable は証明書の健全性を外から受け、受理した宣言を元の順で保持する。

**候補 GD₁ の命題型（提案）**：
~~~text
∃ 実行可能な verify と証明書型,
  ∀ cur d,
    (∀ w, verify cur d w = true → DeclarationReady (authoredRegistry cur) d)
    ∧ (InNamedFiniteShellFragment cur d →
        DeclarationReady (authoredRegistry cur) d → ∃ w, verify cur d w = true)
    ∧ (∀ w, 元の有限反例を確認 cur d w = true →
        ¬ DeclarationReady (authoredRegistry cur) d).
~~~
最初の断片は、実宣言の head と literal where の有限 shell、明示された capture support、現に検査できる縮小語彙。一つの入力条件に Ready 自体や結論と同値の証拠を紛れ込ませない。まず shell の最小な正例と C462 の late capture 負例の射程を照合し、全 GD は独立の目標（任意の元宣言で完全な純データ検査）。**正の証明書が見つからない**場合を宣言時拒否にしない。有限断片が現行例より広がらなければ、全 GD を閉じたと数えず残る前提を記録する。

### 2. 次：型付き単一候補の G04Entry をそのまま閉じる

[C479](../handoff/dots-cycle-479.md) の G04Producer は発行の境界、[C485](../handoff/dots-cycle-485.md) の G04Entry は旧・signed の入口全体。C507 は独立 ledger と prior/event を受けた発行存在を提供するが、入口全体やその入力生成とは違う。

**固定された目標型**は G04Entry を変更せず、概略：
~~~text
∀ p : FullProblem, ∀ gd : CheckedTable p.old.state.core.current,
  ∃ check,
    (旧×旧は全入力で check_full_flat と同値、混在タグは false)
    ∧ (signed 受理 ↔ 同じ元位置の独立 TypedInput・ExactFor・IssueIsFaithful
                      と AllRootSafe・同一 report)
    ∧ (実入力と安全な根一覧があれば有限 wire が存在)
    ∧ (受理時、同じ FitsFull の全モデルで元の Walk の意味を保持).
~~~
狭い signed 入口が対象。任意の元 source が prior や完全な可視ロスターを発行できるという結論はここに入れない。旧範囲での戻り報告が残るなら、I-108 を用いる新 graph への接続は別の補題として元の根・実辺の保存を要求する。古い「相内のある経路」を新 K2 全体に読み替えない。

### 3. 元資料の生産と、SourceSupply522 の二つの未証明成分

**切り分け**：C507 の fixed_guarded_source_supply_holds_on_independent_original_stages507 は、独立 SourceLedger502 を**与えられたとき** SourceAuthority507、SourceCertificates507、SourceModelSound507 を成立させている。この三部分自体を未証明と呼ばない。残るのは、元コンパイラから同じ要求を focus した独立 ledger と外側の prior/event を得る生産。新しい目標の形は：
~~~text
∀ p q, OriginalRequest502 p.old.state p.old.root q →
  独立した有限元ステージの前提 →
  ∃ s : SourceLedger502 (focusSource502 p q),
    (元 ordinal・元 issuer・元の資格/選択印がステージに照合)
    ∧ (その s に既存 SourceSupply507 を適用可能).
~~~
「独立した有限元ステージ」はまだ定義の提案。実ソースのイベントから取り、既に欲しい ledger/complete report を要求する循環を避ける。C503/I-103 の native が可能な同じ元出現では ordinary の正の不一致札を出さない guard は保持する。これにより G04 の入口と G05/G06 の実候補/read の共通材料を一度整理できる。

その後、SourceSupply521 の後半と SourceSupply522 の後半を別々に外す：

- **G07OriginalSplitSourceProducer517**（[C521](../handoff/dots-cycle-521.md) に非空の具体例、汎用の生産は未証明）。固定目標：SourceSupply507 のもと、任意の FullProblem p と SourceLedger502 p について **先に一つ** SeparateChosenInputs517 p を作る。全ての独立 ExactResidualReport508 の selected 枝について、元イベントの有限 OriginalSelectedWriteAnchor515 と、その preorder の各行が元の「選択欄」と「本体欄」の別位置から読めることを得る。データを report ごとに巧妙に選び直さない。意味は同じ literal B6 の適用後の全適合モデルに限り、書込み前に型が決まるとはしない。これが閉じれば既存の橋で G07Goal515。
- **G08OriginalCatalogueProducer522**（[C522](../handoff/dots-cycle-522.md)）。固定目標：SourceSupply521 のもと、任意の p と ledger に **report に先立つ一つの有限 catalogue** を作る。全登録項目が元の有限 plain/nominal 検査を通り、任意の独立な元 AuthoredBodyFrame393 と ExactPlainRootWithOriginalWhere518 に対し、元順序と報告がそのままになる wires/code がその catalogue から取り出せる。固定 G08Goal は SourceSupply521 下ですでに閉じ、スコープを変えない。汎用 catalogue の存在だけを別に証明する。候補をここで再選出しない。
  
つまり SourceSupply522 = SourceSupply507 ∧ G07 側 ∧ G08 側（実際の括弧は 521 を経由）。供給二件を仮定から定理に替えるのが目的で、既存の条件付き定理に新しい仮定を足して達成としない。

### 4. 相の変化 G03b：構築・読取り・診断を分ける

[C454](../handoff/dots-cycle-454.md) の G03 は同じ raw graph・同じ相での結果。まだ open の G03b では、元の author/capture 等式を認可した実イベントと、その適用後の graph の取得が先。提案する目標の形：
~~~text
∀ 元の問題 p, 相 before, 元の認可済み等式 e, 実適用後の after,
  AuthorCaptureStep(p,before,e,after) と独立した元イベントの読取り →
  ∃ fresh, fresh が after の実頂点・実辺・実 ordinal に一致
    ∧ ∀ 元の affected occurrence o,
      指定した新 graph における有限の診断札が、
      o からの実際の strict return（または右の正の安全札）を正しく表す.
~~~
AuthorCaptureStep 等の仮称は今周に定義しない。最初は一つの実手渡しとその影響先だけ。I-108 では invariant 比較はまず端点制約へ分け、実際の graph のみ、unused を無視。存在しない区間、中継、ambient 被覆は使わない。明示的な graph の有限経路と、モデルごと／全モデル共通を結ぶ普遍化は**別**で、その量化は決めない。古い相での安全札や、同じモデルを保つことだけで新相の K2 安全を導かない。兄弟横断の全安定化もこの一手には入れない。

## 並行して始めない独立境界：G20/G21 と K2

G20/G21 の固定定理に残る OldElectionBoundary、PositiveK2Boundary と G20OrdinarySupply／G21SlotSupply は SourceSupply522 と別。目標の形を先に区別する。

- **元選出の出所**：任意の既存の実可視ロスターと独立な旧 trace がある入力について、有限の選出受理が元 ordinal・選出済み候補・参照箇所と一致する。局所の比較受理から旧 trace を推定しない。まず既存検査器の前提を生産できる断片を固定する。
- **有限端点 graph 側**：任意の独立に照合された端点分解 record と有限元ソースについて、生成する全ノード・全実辺・有効な番号は分解の実記録に一致し、strict return 証明書は「少なくとも一つ実際の strict edge を含み、実根に戻る」と指定 graph 上で同値。正の no-return 札を使うなら同じ graph の完全な有限記録を前提とする。元要素の closure が未証明なら全ソースへの否定結論を出さない。
- **実 leaf の供給**：任意の後で固定する lowering 断片の実 value/row 位置について、その原文・kind・使う変性・端点の比較を同じ出現から供給する。既存 checker は使い、区間の共通型や未登録中継を持ち出さない。

これらは I-108 の正の graph 側の準備で、以前の PositiveK2Boundary をこの場で別の型へ差し替えない。graph と型付けモデルを結ぶ十分条件は別の目標。全体の量化決定前にこの適合性を無条件としない。

## 行ごとの範囲外を、どの段で初めて触るか

以下も全て目標の形で、既存の G 定義を広げない。先の入口が閉じるまで並列に着手しない。

| 既存行と残件 | 後続の独立な目標の形 |
| --- | --- |
| G00/G01、visibility/load・parser/import の全域 | 任意の解決済み元呼出しと source map に対して、旧入力の可視順序・宣言名と一致する有限データが得られる。任意 parser の完全性は別工程、最初は既存の入力から。 |
| G02/G03、見ていない payload・非同相 | 任意の実到達子で、検査対象に入るときに限り元 ordinal を保持した札を再生。非同相は上の G03b。全 graph rank で元の K2 を勝手に排除しない。 |
| G05/G06、全 signed source 供給と無制限の衝突 | 任意の許容 ledger / 実候補に対する三値 receipt。肯定的衝突は I-103 guard 下のみ。guard なしは C503 が反例なので目標にしない。 |
| G07/G08、別欄・全需要カタログ | 上記二つの固定 Producer の存在を別々に示す。任意 mask、未承認 native、見えていない残余を自動で加えない。 |
| G09/G10、兄弟の安定化・全席の三値印 | 任意の元の有限可視候補一覧について、各元位置に独立な三値印、かつ選出/診断は同じ一覧から決まる。兄弟全体の安定化は別に「許可された適用列が実際に同じ安定一覧に達する範囲」を固定。 |
| G11/G12、typed frame と signed/B6 の生成 | 任意の実選出と独立に得た元 body について、その typed frame・元位置・既存 B6 記録の回収。明示/既定の既存優先は保つ。 |
| G13、複合 head の反復 | 任意の原文の複合 head 内の同名 occurrence 列に、実際の binder ID と各使用位置の対応を独立に作れるかを検査。比較可能だけで同じ原文出現とはしない。 |
| G14、optional-only と任意 mask | 任意の**認可された**元 projection の物理位置に対し、端点のあり/なしと mask が独立な source 意味を保つ。存在しない端点を仮定した証明はしない。 |
| G15/G16、where 森と兄弟 route のproducer | 任意の元 selected forest と既存 typed 接続について、元 source を壊さない手渡しと同じ local support を得る。動的新兄弟の追加は G03b と分ける。 |
| G17、多前提規則 | 任意の対象有限 provenance DAG の各節で、全前提が同じ記録から独立に供給されるとき、導出された signed 診断は既存 guard 下で正しい。有限 ground 補題の射程を先に固定。 |
| G18/G19、current release と新しいクラス | 任意の元の完了イベントで現行 signed port と write ordinal を回収。その後、クラスが変わるときだけ G03b の fresh graph に接続。以前の release を再命名するだけでは不可。 |
| G20/G21、一般の source lowering・full K2 | 任意の明示した lowering 断片について、実 kind/変性の使う位置・端点制約・ordinary/row 札を実 source から供給し、固定 G20/G21 の既存前提に渡す。rank-2、全 native compound、選出は別の目標。I-108 の endpoint graph の量化を暗黙に足さない。 |

**最初に承認してほしい具体的な段取り：** GD₁ の有限断片と正・負・札なしの境界だけを固定する。G04 や G03b の名を同時に「完了」としない。GD を先にせず、すでに CheckedTable を持つ範囲の G04 に先行する案もあり、その場合は GD 側の前提を明記した中間成果とする。今周はこの提案の参照照合だけ。
