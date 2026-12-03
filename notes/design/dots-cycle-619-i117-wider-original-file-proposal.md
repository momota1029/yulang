# I-117 提案: 案2の実書込み検査から、より広い原本の NoFalseRejection A へ

**提案のみ・採否待ち。** 新しい命題を固定せず、Lean・実装・既存の凍結定義は変更しない。準備共有・索引・キャッシュ（C611–618）は終了。提案への次の指示を受け取るまで実装へ移さない。

## 出発点と除外範囲

[C610](../handoff/dots-cycle-610.md) の凍結定理 I116.SurfaceNoFalseRejectionA594I116 はそのまま。案2で今後の比較基準にするのは、元ファイルと実呼出しに対する Canonical610.scoped_canonical_original_file_checker_holds : ScopedCanonicalOriginalFile610。I-117 の開始時点では監査待ちだったが、同周に [監督の独立監査](https://github.com/momota1029/yulang/blob/7a744d2b53c4f0405d0b456d2b34ad7bde6f6f5a/notes/design/supervisor-audit-2026-12-04-c610/README.md) が統合枝に到着し、凍結定理・実配線検査とも**案2の公表範囲で合格**。予約24／新規30の対照、Spare への直接適用、三種の曖昧性拒否を独立に確認している。これは案2の基準採用の条件を満たすが、全 receipt の独立性・Rust 統合・次段実装の承認ではない。旧 iff は同じ閉じた値の別の新規番地を許すが、こちらは S2 の実予約に一致する OriginalPhysicalWire を要求する。実例の24と30の差は既知で、旧定理を偽とするものではない。検査者が外部から渡した裸の Packet を認証する入口は作らない。

[C594 の範囲と追補](dots-cycle-594-associated-output-scope.md) に従い、現状は単一ファイルの正準バイト表記、単項 role・既知の単要素 list receiver（既出 enum または注釈付き直接再帰）、一つの method、0/1 個の literal where、一欄の out。root と子の元候補には複数の実 impl を残す。選出後に閉じた enum 値を照合し、一個の子から親への出力・release を扱う。子なしの0/1書込み、子ありの実2書込みは別経路。C610 の positive trace が無いことを一般の診断に読み替えない。

| 案2の外 | 次に必要な境界 |
|---|---|
| 複数 where・任意深さの子木・安定化、同じ需要のまとめ、解いた出力を別の通常引数に戻す downstream の実呼出し | 新候補の列ではなく、独立な元イベント、兄弟の再読、実書込みの issuer・現相 grant、合流したすべての元 where 位置。 |
| 関連型の直接投影糖衣、関連型・method の default、複数の関連出力、一般の RHS・出力から入力への逆流と出力循環 | §6.1 の明示優先と §6.3 の新変数＋名前付き等式を、元 owner/span・書込み予約へ接続。循環・未完了出力だけを根拠にした展開は保留。候補を出力で絞らない。 |
| 複合 head・非変数の構造位置、複数の名前なし引数、別 kind の value/row、invariant の一般区間、未知の receiver・任意の制約由来の再帰 | 型付き入力と実端点・kind の元対応、各位置における実候補、§10.21 の独立な正則求解と元制約への適合／主要性。直接再帰の例だけから一般化しない。 |
| import/module 可視性、field/with/effect/role の優先、ref・union・cast、任意の signed/native/row、一般の糖衣と Rust 処理系 | §6.2/6.4/6.5・§10.14 の記述どおりの実読込み・呼出し側可視性と優先順位。未決の型を impl 探索で埋めない。原本の Lean 小文法と Rust 全域の同値は別。 |

除外は今回の入口の領域外であり、言語で拒否するという意味ではない。A は元規則で選ばれた辞書ごとに正確な報告と有限配線を一つ求める。B（指定された全報告）、全診断、全 solver 停止、プログラムの実行停止とは別。

## G の前提を引き直した台帳

[C551 の G 全行](dots-cycle-551-g-line-inventory.md) は当時の状態。[C567/I-109 受入](dots-cycle-567-i109-acceptance-map.md) と [C572/I-112 修理](../handoff/dots-cycle-572.md) を差し引き、さらに [C610 の原本入口](../handoff/dots-cycle-610.md) と範囲を突き合わせた。下表の「残る」は**広い原本からの生成**の意味。同じ固定 Prop の証明をもう一度要求するものではない。

| 行 | その後に外れた／閉じた部分 | 広い入口ではなお与えられる入力・未接続 |
|---|---|---|
| GD・G04 | C558 は有限 named shell・literal where・出力なしの GD₁ を閉じた。C560 は G04Entry の凍結命題を閉じた。案2の一欄の宣言表は別の原本経路（C600）。 | 任意の宣言の Ready と全 CheckedTable の生成。G04 は独立 TypedInput・prior・根/guard と同じ current の表、実行版 signed continuation を要する。古典的 Bool 証人をそのまま実行生産と数えない。GD₁ の正の証明書が無いこと自体は宣言拒否ではない。 |
| G00–02 | 案2では一個の実 receiver、狭い known-list の実可視候補・選出と循環を観察しない Keep を呼出し者に渡させない。 | 一般の実 call/load/visibility、variant の外の実サイトと invariant frame、annotated/imported binder。G01/G02 の局所 wire 定理は全候補を生産しない。 |
| G03・G03b | 同相 G03 は元から閉じている。C566 は独立 tape・同じ実 RHS の二子・before 非 alias・認可 centerPair を受けた ordinary named 相変化で、after の strict return と旧 after AliasCycle を結んだ。 | 実 handoff/認可イベント/独立 tape の生成、任意の after を読む仕組み、混在 kind・兄弟全体の安定化、モデル量化。既知クラス上の G19 から新相を得ない。 |
| G05・G06 | 適用可能な実局所 dispatcher は既存。案2は有限の実 site の準備・選出を原本から作る。 | G05ExactVisitInputs487、G05ExactLocalProtocol487、modelSound と元の許可。G06FrameInputExact498、G06SupportExact498、G06ConflictInputExact498 の全域生産。I-103 の native 可能な同じ出現で ordinary の正の不一致を出さない guard を維持。 |
| G07・G08・SourceSupply522 | C562 は独立な元イベント tape・同一 TypedInput との対応から元 Ledger を作る固定 Prop。C564 は、その ledger から G07 の共有選択欄/本体欄（存在）と G08 の先に一つの有限 catalogue を与える。C507 の guarded 3 成分を合わせると、**その前提の下で** SourceSupply522。 | frontend の独立 tape、same TypedInput／prior／issuer、実完了印と現行 grant の元対応、実行できる G07 生産、実選出後 frame/where/B6 の被覆。元行だけから grant を推定しない。案2の実書込み二欄はこの汎用 ledger を供給した定理ではない。 |
| G09・G10 | 狭い案2では実候補の順序と実 ordinal を読み、候補を named out で絞らない。C572 で結果の改変や raw slot 差替えの局所修理を行ったが、この全選出とは別。 | G09 の安定 roster と signed gate、G10 の独立な元三値印／実全可視席の被覆、実際の曖昧性・後段不一致・保留の区別。一般の mixed/native・構造候補の表を全件生産していない。 |
| G11・G12 | 案2は単一の明示 out を実 S2 予約へ書き、post-fit を入力でなく結論で得る。 | 選出済み元 typed frame と元 B6、default/明示混在の同名優先と実位置。一般の親・兄弟の供給および複数出力の post-fit。 |
| G13・G14 | C551 の旧命題の空性はそのまま記録。C572 は、非退化の同一 binder frame と、実 record・空でない全出力・同じ前モデルに対する exact tape/projection を新しい命題で閉じた。 | 元の選出・frame と actual capture を広い構文から生成すること、任意の複合 head 内の反復、出所がない optional-only/mask を勝手に補うことは未接続。 |
| G15–G19 | C572 の G16 は同じ元 frame の実親/兄弟二経路を同じ追記後モデルで照合した。案2は同じ一子の write→settle→親 write→release を具体化した。 | G15 は同じ selected source・元 clause 森・独立 support、G16 は全 eligible route の生産、G17 は多前提の元 provenance と独立完了、G18 は実 ordinal・exact catalogue・現行 signed port/grant、G19 は安定クラスと既存 roster。いずれも一般の再相・兄弟安定化を先取りしない。 |
| G20・G21 | C572 は元 Elected の tree/verdict 子/順序付き writes を exact に検査し、G21 の元四番地の独立 raw と basic/unused/共変 row を実 child に結んだ。旧 whole の未検査 write と、供給で任意 child を差し込めた箇所は新入口で修理。 | 元 Elected そのもの、全 visible ordinal の独立供給（旧 OldElectionBoundary）、局所の正 K2（PositiveK2Boundary）、G20OrdinarySupply の元窓／端点と ordinary 葉。G21 の旧 SlotSupply を unrestricted input にせず、修理で扱えた primitive の外の compound/任意 kind・rank-2 lowering を残す。K2 の全域同値や、raw 四位置例が旧 named election まで成立することは出ない。 |

特に C562/C564 の結論が成立したことと、任意の原本から前提なしで実データが出ることは別。C610 の存在は、それらを呼出し側に置かない**この文法の**結果であり、C551 の全汎用前提を外した証明ではない。

## 進める順番と、将来の命題の形

以下は記号を説明するためだけの擬似的な量化。新しい Prop 名・定義の固定ではない。各段で (i) 前提を全部同時に満たす実正例に定理を適用、(ii) 中間の名目上の証拠を偽装した負例、を出す（I-112）。

1. **案2の監査範囲を確認し、原本の独立な読み取りを先に閉じる。** 下の[対応表](dots-cycle-619-i116-shared-definition-audit.md)の「共有したままの核」と「直接関係の証明がある部分」を分ける。選出結果を使わず、元の文から候補・raw 行・実書込み先を作る比較を最初に置く。
   - 形：任意の現在範囲の元バイト列 \(b\) と実 call \(q\) について、正準構文と元位置という条件だけから、lowering の宣言列・生行・予約が、実際に書かれた文/親/元位置を直接読む関係を全件かつ元順で実装する。候補の採否・適合モデルを仮定しない。認証する報告や write を読み返して先に表を作らない。
2. **同じ ordinary 語彙で二つの literal where、まず同相の部分。** 一子だけで暗黙だった「全席を同じ元親へ返す」を先に試験する。独立に候補を全件列挙し、当初の曖昧さを最終拒否と混同しない。固定の既出 head を手で成功させるのではなく、実 where 位置を二つ読む。
   - 形：任意の元ファイル・call と実二子（まず新 handoff を必要としない範囲）で、独立な source seat/where 関係が全実候補の印・木・結果を与えるとき、元位置と ordinal を保つ実列が出て、両子の同じ後モデルを保った一つの正規 report/wire が再生される。行順は物理証拠として保存し、連言の意味は §6.3 どおり兄弟の順序に依らない。全候補を与えた signed roster を前提に戻さない。
3. **一件の実 release から後続の一需要へ。** 本当に変わる相を追加し、G03b の after 読み・G16/G18 の元イベント供給を別々に確認してから合成する。両閉域の出力が保たれる仮定だけで K2 安全を継承しない。
   - 形：任意のこの断片の元呼出しと、独立 source 規則が認可する同一 issuer の一手について、lowering が完了印・実番地・grant を同じ元行から生産する。実 after に属する各 affected occurrence で、実端点を読み直した診断札がその根（または実際に調べた位置）への正長の戻りと一致する。写し込み前の値を確定しない。現行 graph での A の正しい証拠と、出生元・後状態の意味を分けて証明する。
4. **関連型の糖衣と default の一件ずつ。** 投影は新変数＋独立な等式つき where に展開する既定の §6.3 を使う。default は §6.1 の明示同名優先・省略時だけを別の文法節で扱い、選出を変えない。同じ原本の physical reservation を保つ範囲だけを最初の目標にする。
   - 形：任意の段階的に許した source occurrence で、元 RHS/owner/span と出力名から展開した後の実制約・予約・後状態の書込み列が、独立な該当規則の witness と対応する。出力が違うだけの二候補を勝者／敗者に分けない。元の採用待ち・未完了・循環に該当すれば、既存の保留と K2 をそのまま返す。
5. **複数普通引数・構造 head、最後に可視性／row・signed を拡げる。** G13/G14 の実反復と record の射影、C572 の result/raw iff を足場に、まず ordinary 部分で §4.7b と §10.21 に合う元制約を生産する。その後、外側可視性・§6.4 の優先段・kind 別の照合を別々に拡げる。古典的供給や適合モデルの存在は実行入口の仮定にしない。
   - 形：任意の対象構文・実 call の**元制約**に対し、各実引数の当該 kind・端点と同じ元位置の等式を生成し、正則解は元制約を満たして、その断片の任意の解と比べて情報を捨てない。任意の呼出し側の実 loader/visibility のもとで、独立 source 選出の候補・元 tree と実正規配線が対応する。signed は元 prior/issuer/grant を生産できる拡張でのみ足し、G04 の古典的 Bool を流し込まない。

先に目指す出口の形は「任意の拡張文法内の元バイト列 \(b\)、そこに実在する call \(q\)、独立な source 規則の正 outcome \(d\) に対し、同じ原本・位置・辞書 \(d\) と実書込み／raw 全配線の証拠を持つ正規 report/wire が一つ存在し、元ファイル入口で受理される。逆に任意に受理された組は同じ実原本の独立証拠を持つ」。文法領域は構文・束縛・可視性・型のサポートを記述し、既に成功したかどうかで定義しない。全言語・全診断へいつ広げるかは別の判断。

## K2 が最初に効く位置と、今は出さない問い

今の小断片でも、呼出しの regular solve の**後**、最初に本当に調べる需要の根／非変数位置で、候補選出より先に効く。[章6末 K2](../../spec/06-roles.md#L488)・[§10.21](../../spec/10-inference-core.md#L791) と I-108/114 に合わせる。例えば \([loop\ 0].label()\) を実 where が読むと、外側 list の binder 捕捉ではなく、子の観測根 \(\mu=\{next:\mu\}\) に入った箇所に正の実戻りがある。調べない Keep はこの位置に入らない。C606 の実入口の根チェックと、C594 の参照で正の trace が無いことは区別する。

拡張で最初に**新しく**必要なのは、前段の安全札が既にある状態で、実 author/capture 等式を受けた after の最初の根を再読する箇所（段3）。元の成分の等しさは仕様に沿って同じ点を見るが、存在しない区間・中継・ambient 被覆は作らない。不変区間の比較は先に実端点不等式に分け、unused と nominal の body を辿らず、実端点・実辺のうち調べた位置だけを使う。初期の片向き下界を都合よく型等式に変えない。

未完了出力だけから展開しない既存の遅延規則を使う。保留中でも普通等式が実 K2 の根を作れば拒否、保留に埋めない。兄弟の途中の曖昧は安定（EOF）まで遅延し、まとめた需要の診断位置は既決どおり全位置を宣言順に残して一つを選ばない。モデルごとの戻りか全モデル共通かは新たに選ばない。この最初の段は一つの実 after graph を読むだけなので、ここで質問を要しない。後で、実際に許した構文で二量化の差が観測入口を変える例が出たときにのみ分離し、仕様または既存の遅延でも消えない場合に遅延案を先に示す。今周は質問ノートを作らない。
