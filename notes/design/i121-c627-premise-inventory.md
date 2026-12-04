# I-121 固定前の照合: 原本の単一再帰と release 後の K2

対象は I-120 の地上二子と一件の release を残し、後続一需要だけに単一の直接再帰を入れる切断。I-116、C610、I-118、I-119、I-120 は編集しない。I-120 の監督独立監査は integration の `notes/design/supervisor-audit-2026-12-04-c626/README.md` で六点合格を確認した。この結果を I-121 の監査に代用しない。

C594 の `[loop 0].label ()` と `[loop 0].keep ()` は同じ入れ物と where の差を既に持つが、数字リテラル自身が入力なので C626 の release とは無関係。単にその呼出しを後へ置くと、写した値を消しても同じ型が読めてしまう。ここでは最小の依存を加える。親が実際に `rose::one` を release し、`my loop(n: rose) = {next: loop n}` に `[loop prepared]` として渡す。変えたのは引数の注釈と呼出しの値の由来。C594 の Label/Keep の違いと実 where は残す。元に追加する再帰宣言も demand も一つずつ。ここでは実行時停止は主張しない。

| 実行側の欄・本体・guard | 独立な元側と照合する位置 |
| --- | --- |
| UTF-8、末尾 LF、先行宣言ブロック、単一 rec block、連続する末尾二 call、トークンと綴り、q | `Canonical` の UTF-8 renderer と各行 lexical、宣言制約、実 occurrence。rec は annotation、field、RHS の callee・引数を別に保持。 |
| 再帰名・引数名と RHS の capture、後続の callee、引数の producer 参照、重複 binder の除外 | `WrittenRecUse` は宣言通りの右辺の自己呼出し、正式引数の読み、別名条件、実後続 binder の相互の相違を直接要求。登録表・resolver は呼ばない。 |
| 生産側 singleton と enum の名前・tag・一意性 | `AuthoredProducer` の singleton と `UniqueEnumAt`。 |
| 生産側・左右の scope、名指し head/list head、候補順、敗者印、唯一の勝者と実宣言 | `DeclaredSeat`, `Wins`, `ImpAt`, `OrderedExact`。実宣言の前置部分だけを走査。宣言の byte 起点は後ろに実行があることを保つ view で同じ。 |
| 親 list binder、二 where と binders、出力名・RHS・role・署名・method、本体の constructor | 親行の独立な head/where/RHS 等式、`UniqueRoleAt`、`Reads` と実出力 enum/tag、その本体等式。 |
| 左右の選出行の空 where、役割・method・assoc 名・str、名指し出力・一意 enum、**実文字列本体** | `AuthoredProducer` に各欄と `I120.WrittenStringBody`。敗者を前もって除外しない。 |
| where は選出後の仮束縛と出力照合、出力の先着衝突 | 独立に書かれた `Reads` の二つの where・親 RHS。値環境の有効域条件も保つ。 |
| 三実書込み番地・各 source span、issuer、完了印、生成済みの現 grant | `ExactRelease` と `ExactRead`。アドレスのサイズは rec を含む実 file 長。grant の use は後続の括弧内の `prepared` 本体の UTF-8 範囲。 |
| 旧 stem に未割当、実 write を適用、追加する普通の等式、phase 1 の新名を再取得、再帰注釈に一致 | `ExactRead` と `Authored.annotation`、親で既に定める enum の唯一性。古い値を引き継がず、準備前の候補頭や grant を外部から受けない。 |
| 元の rec field/RHS の実 byte site、RHS ≤ return、実 application の item = return の二方向、正則 solver | `ExactGraph.rawIntervals` の三つと独立な source 形。RHS の逆辺なし。`RegularSchemeInference.infer` と C583 の全観察深さでの主要解の証明を使う。片向き下界から同一番地を作らない。 |
| 解いた item/return の field と child を読み直し、入力の record 名一致と実戻りを確認 | `ExactGraph` / `CanonicalEdges` は実 source の field、rec owner、q の item を区別。§6末の 11/28 決定のとおり、同じと証明した正則観測の reachable item と return を正規形の一点にする。RHS の独立な raw slot は消さないが reachable graph に偽の逆辺を作らない。 |
| 実 head に合う後続候補全件・role と method・str・実リテラル；keep は空 where / output、inspect は一件の where・束縛と出力 var・assoc | `AuthoredDemands` の完全な位置列と `AuthoredDemandAt`。root の位置は常に、where ordinal 0 は書かれた where がある場合のみ。候補列の読み取りと選出は別。 |
| 新 graph の戻り路、元 where の owner・ordinal・span、実検査 endpoint、graph owner、issuer、現在の phase | `ExactWire` の `writtenReturn` と `CanonicalEdges`。root は戻らず、item だけに長さ1の実 field edge。空経路も旧 graph・別 owner の経路も正確な wire ではない。unused の補助ノード・存在しない中継は使わない。 |
| K2 があれば report は rejected、なければ唯一の winner。最後の report と wire の完全比較 | `AuthoredOutcome` の独立な子の存在／不在と `Wins`、`ExactWire` の全欄。K2 は曖昧性や選択より先。曖昧だが K2 がないという別診断の完全性は切断外。 |

ここで照合したのは新しい限定版のすべての実行分岐を独立な元欄に割り当てること。一般の Yulang の字句・競合・型推論、C594 のすべての例その他を採用する宣言ではない。固定 Prop は `ScopedCanonicalRecursiveReleaseI121`。期限は C627 を1周目として3周目。Frozen Prop の両方向や二つの K2 の読みの一致を主張するのは、対応する Lean 証明が閉じてから。
