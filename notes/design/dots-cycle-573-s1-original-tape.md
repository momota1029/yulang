# I-111 S1: 元の byte と文・子の所有を保つ tape

[I-111 の段分け](dots-cycle-570-surface-a1-fixed-goal.md)の S1。一つの独立した located 小文法 `File`（C570、凍結済み）と、その中の実 call を入力とする。今回この段の目標を固定して実例で全前提を検査する。S1 の生成器・目標の証明をこの周には置かない。

- **Top**: 元 statement の通し番号は配列の添字。範囲と元 bytes、および head/shell を記録。impl の where と member RHS、role の署名、再帰・呼出しの RHS、call receiver の item は shell に埋めず別の child に置く。各 child は元の statement 番号と種別・局所位置・範囲・元 bytes を持つ。lex 順は (owner, site rank) で、registry ordinal とは別。
- **復元**: child の所有を使う decoder は、shell と child の内容から元 `Located Statement` を復元する。LF の gap（最初・文間・末尾）と実 statement bytes から全文を exact に再生する。単に元 `File` や `Statement` を出力のフィールドとして運ばない。独立な関係は元 statement と child の範囲・payload・slice、両方向の全件被覆、順序と owner を指定する。span が偶然合うだけでは owner が付かない。
- **registry**: impl に限った単調な元 statement の番号列。すべての実候補を元順に持ち、同じ head の別宣言も消さない。型や選出結果でフィルタをしない。role と method、name の参照先は元 syntax の独立な関係で示す。call の同名 method は全席、literal where の binder は同じ impl の list binder、自己再帰の callee と param は同じ元 binder。対象 scope でこの情報を得るのに final selection は不要。
- **境界**: 固定 C570 の `SyntaxScope` と `CallAt` の他に caller 前提は置かない。quoted member は raw bytes で、内容を平文値へ評価しない。C572 の [補間対照](../handoff/dots-cycle-572-body-interpolation-scope.md) も元 scope に残す。Rust の CST key と Lean の独立な所有は別。仕様参照は [§4.2](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/04-types.md)、[§6.2/6.3](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/06-roles.md)、[§3.1](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/03-expressions.md)。S2 で型付き著者 provenance を作るのであって、S1 の位置だけから C561 の authored stamp は作れない。
- 目標: 実行可能な一つの emitter、任意の scope 内全文と実 call に対しその出力が独立 exact tape、かつ decoder で元全文（bytes と全 located statement）へ往復する。出力側に既存の `CheckedTable`、typed root、model、K2、signed lane、古典的 G04/G07 を入れない。

証明の分割は C574 以降: (1) statement から shell/child と字句参照を生成し、元位置の lookup と欠落・余分なしを別々に示す、(2) 元 slice で LF gap の境界を再生、(3) registry の元順・同じ head の保持、(4) decoder の元 statement と全文の同一性、(5) 同じ input の合成。入力は independent grammar の located File であり、任意 bytes の parser correctness はこの段の主張ではない。
