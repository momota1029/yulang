# I-111 S1: 元の byte と文・子の所有を保つ tape

[I-111 の段分け](dots-cycle-570-surface-a1-fixed-goal.md)の S1。一つの独立した located 小文法 `File`（C570、凍結済み）と、その中の実 call を入力とする。今回この段の目標を固定して実例で全前提を検査する。S1 の生成器・目標の証明をこの周には置かない。

- **Top**: 元 statement の通し番号は配列の添字。範囲と元 bytes、および head/shell を記録。impl の where と member RHS、role の署名、再帰・呼出しの RHS、call receiver の item は shell に埋めず別の child に置く。各 child は元の statement 番号と種別・局所位置・範囲・元 bytes を持つ。lex 順は (owner, site rank) で、registry ordinal とは別。
- **復元**: child の所有を使う decoder は、shell と child の内容から元 `Located Statement` を復元する。LF の gap（最初・文間・末尾）と実 statement bytes から全文を exact に再生する。単に元 `File` や `Statement` を出力のフィールドとして運ばない。独立な関係は元 statement と child の範囲・payload・slice、両方向の全件被覆、順序と owner を指定する。span が偶然合うだけでは owner が付かない。
- **registry**: impl に限った単調な元 statement の番号列。すべての実候補を元順に持ち、同じ head の別宣言も消さない。型や選出結果でフィルタをしない。role と method、name の参照先は元 syntax の独立な関係で示す。call の同名 method は全席、literal where の binder は同じ impl の list binder、自己再帰の callee と param は同じ元 binder。対象 scope でこの情報を得るのに final selection は不要。
- **境界**: 固定 C570 の `SyntaxScope` と `CallAt` の他に caller 前提は置かない。quoted member は raw bytes で、内容を平文値へ評価しない。C572 の [補間対照](../handoff/dots-cycle-572-body-interpolation-scope.md) も元 scope に残す。Rust の CST key と Lean の独立な所有は別。仕様参照は [§4.2](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/04-types.md)、[§6.2/6.3](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/06-roles.md)、[§3.1](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/03-expressions.md)。S2 で型付き著者 provenance を作るのであって、S1 の位置だけから C561 の authored stamp は作れない。
- 目標: 実行可能な一つの emitter、任意の scope 内全文と実 call に対しその出力が独立 exact tape、かつ decoder で元全文（bytes と全 located statement）へ往復する。出力側に既存の `CheckedTable`、typed root、model、K2、signed lane、古典的 G04/G07 を入れない。

証明の分割は C574 以降: (1) statement から shell/child と字句参照を生成し、元位置の lookup と欠落・余分なしを別々に示す、(2) 元 slice で LF gap の境界を再生、(3) registry の元順・同じ head の保持、(4) decoder の元 statement と全文の同一性、(5) 同じ input の合成。入力は independent grammar の located File であり、任意 bytes の parser correctness はこの段の主張ではない。

## C574 用の組立順（事前照合、まだ実装していない）

1. 元の `f.statements.zipIdx` を一度基準にする。役割・head/where・引用 RHS・再帰/呼出しで、top は `headerOf`、child は元 record の span と tag で作る。各元文について child rank が厳密増加、異なる owner では 6 倍の基数差が後続 child より大きい、と分ける。catalog は lookup 前に絞らない。`List.mem_zipIdx_iff_getElem?` / `List.getElem?_mapIdx` を使うと元番地の両方向、`List.pairwise_append` で順序が示せる。
2. `Link` は元文ごと・参照種別ごと・元 target 番号ごとに、元の全宣言から列挙。選出結果に依存させない。同名 method を持つ別 role は独立な複数 target。where binder と rec binder は当該 owner 内、rec invocation が参照する関数は元文より前であることを `Binds` と同じ source position で照合。
3. decode 側の `find?` は `find?_eq_some_iff_append` / `mem_of_find?_eq_some` が利用可能。owner + site の一意性は `Child.order` と `Pairwise` から。必要 child と不在 child の両方を `childrenExact` から出す。位置で探して後から所有者を任意に足さない。
4. 全文は元 bytes 上の境界列 `[0, start₀, end₀, …, N]` を使用。span/文順から単調と byte 範囲内、prefix/文間/suffix の LF は C570 `TextScope`。Lean 4.35 の `ByteArray.extract_append_extract` または `Array.extract_append_extract` と `Array.toList_extract` による切り出しの合成が候補。空の先頭／末尾 gap も一枠に数える。
5. `emit` は型付けや候補成功で失敗させない。既存 `SyntaxScope` の外の挙動は凍結命題の対象外。子の raw bytes だけの変更は全文と located AST が両方再生できても不正。二つの復元式だけで `ExactTape` を略さない。

### Exact tape, if returned, is unique

The frozen relation already determines all seven tape fields; the new Lean uniqueness theorem requires no emitter and needs neither `SyntaxScope` nor a new total-order premise. Coverage gives equal membership for children and lexical links, strict order gives no duplicates and canonical order; top lookup, byte length and source gaps then fix the remaining fields together with registry and call owner. The seed witness is therefore its only exact tape. A duplicate child still passes both reconstruction equalities and two-way membership, but fails pairwise order. This is a regression against treating a set of events as the ordered tape.

### Two Lean 4.35 library preflights

The next proof need not use any native computation. The generic stitching lemma was checked by induction on the list of cut points: for `i ≤ j ≤ k`, `ByteArray.extract_append_extract` reduces to `extract i k` by min/max; `ByteArray.extract_zero_size` handles full coverage. `ByteArray.data_append` and `Array.toList_append` transport this to the list of bytes. This does not yet prove that the actual gap-and-statement zip is that cut list.

For the syntax decoder, a pointwise `f x = some (g x)` on every member is enough for `List.mapM f xs = some (List.map g xs)` by `List.mapM_cons`; that generic lemma was also checked. `List.getElem?_zipWith_eq_some`, `List.getElem_zip` and `List.getElem?_zipIdx` are available. Keep the proof of actual owned lookup and of gap ordering separate from these two generic lemmas.

The separately runnable [decoder preflight](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle573I111S1DecoderPreflight.lean) already proves `read_whole_syntax_from_top_and_child_catalog`. It uses only `SpanScope f`, top length/source lookup and exact child membership to derive the whole located syntax equality. An original source has one payload and span per owner/site; a qualified `find?` returns that unique child, and absence is proved when no where was written. The statement of the frozen goal is unchanged. This is not a construction of the catalogs, the byte-gap proof for the actual tape, or a generic S1 emitter.
