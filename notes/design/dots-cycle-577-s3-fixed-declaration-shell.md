# S3 前半の凍結: 元の宣言と静的イベント

SurfaceS3Goal577 は、C570 設計の S3 のうち、需要実行よりも前に作れる **宣言の検査表と元イベントの種**を固定する。C570 の最終命題および C575/S2 は変更しない。C561 の元 stage 全体が既に供給されたという意味ではない。

## 固定された入出力

- caller 側では同じ元の SyntaxScope と実 CallAt だけ。対象は C574 が実際に生成した tape。C576 が同じ tape から実際に作った型付け prefix と ExactPrefix を、結論側で要求する。
- 旧 LookupImpl の全 ordinal と原 statement index を別々に保ち、C570 の RegistryRow、本文と literal where の元 span と一致させる。サイズが同じだけでも、同じ head と判定されるだけでも不十分。
- SourceBundle の語彙は、既存 list 宛先（1個の type 引数）、実 enum の nullary 名、実 role の unary 出力なし署名。余分な ctor/role や constructor の fallback を加えない。型レイアウトだけを宣言し、variance／nominal body の mode を推測しない。snapshot はこの語彙の同じ表。
- 実 verifyPositive558 には同じ ordinal の宣言、実 head/where の capture support と clause ordinal を渡す。検査済みの行だけで既存の依存型 PreparedDeclarations463.CheckedTable cur を構成できることを要求する。cur は同じ source bundle と同じ S2 の普通の状態を持つ。元の registry は全行を保存し、認証なしを意味論的な不一致にしない。
- WhereSeed は元 literal where の registry ordinal／statement index、全 byte span、元の child role と binder key を双方向で照合する。同じ名前の role 宣言は NameScope で一意。RawEquationSeed は元 prefix の実式列の連番を保ち、式そのものが receiver / enum item / 再帰 RHS のどの原規則から出たかも独立に確認する。区間は同一の元列を保持し、逆辺を足さない。

## C561 との接続は別に残る

- AuthoredEquationEvent561 には、C570 の元式を FullProblem の実 rawAt の同じ連番に配置する証明が必要。C562 の ledger 生成はそこから使えるが、同じ payload の式を後から拾って著者由来にしない。
- AuthoredBodyFrame393 は実需要に対する in-scope 宣言、配置と capture を要求する。これ自体は終端の選出を意味しないが、静的な where span から適当な capture を作ってよいわけでもない。C498 の readG06OriginalLocation498 はこの frame と実 roster cell、head/where 位置、生成された child と引数を読む。WhereSeed はこの動的段への原位置であり、それらを捏造して先取りしない。
- AuthoredInputEvent561 の既存 PrecheckedHead、first/offered と実 Read、C562 の StageInputEventsRetained561 は未供給。出力 binder がない事実から、原式・where・実読出しの被覆まで空にしてよいとは言えない。単独 root role が必要な SourceContext は静的 registry とは別。曖昧入力の registry は残し、後段の需要具体化を分ける。

## 次の証明順

1. tape の同一 File を C576 で復元し、registryOrigins の元 ordinal で有限行を作る。原 Binds の constructor/role/where の照合が成功することを lemma 化する。head/role を winner から引かない。
2. 元列の zipIdx と独立な RegistryRow／OriginalWhereSeed の双方向対応を示す。既存 S1 の registryRead と allLinks を使う。局所 Lean 試験では同じ ordinal の正しい WhereSeed が一意で、同じ登録行の clause と出所が一致すると確認した。原式の種はまず元 prefix の列を保ち、左 slot の剰余 2/3/1 で receiver/enum/再帰を区別する。剰余だけを出所の証明にしない。
3. 同じ bundle での実 GD1 checker の flag と CheckedTable を接続。対応する純粋な表の組み立ては独立な局所 Lean 試験で確認した。最後に同じ実 tape からの stage 生成を結び、凍結命題を変えずに証明する。
4. その後、具体化された需要の stage へ C561 の原式・実 where frame・実読出しを渡す課題を別に追う。signed lane、終端候補、K2 の後付け解はここでは使わない。
