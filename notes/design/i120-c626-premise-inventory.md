# I-120 固定前の照合: 終端の実リテラル本体

対象は一件の release を後続の一需要が読む C622 の地上断片。I-119 を変更しない。この断片で実行側が読む欄・本体を、元側の関係と照合した。これは一般の Yulang にリテラル本体を要求する変更ではない。

| 実行側の照合 | 元側の根拠 | I-120 の追加 |
| --- | --- | --- |
| `decode` の UTF-8・正準な綴り・宣言と末尾二呼出し、`realize` の q とその直前 | `CanonicalSource` と q・p の指定。正準入力→実デコードは C623。逆ではデコーダが返す各行の字句と、実行が要求した二つの呼出しを別々に導く | なし |
| 生産側リスト単一子受信、列挙子の本名・tag、後続束縛の名と一意性 | `AuthoredCompletedRelease622` の receiver、`UniqueEnumAt`、`OnlyBinding` | なし |
| root/left/right/next の候補順・敗者印・唯一の成功、実 impl 位置・頭 | `DeclaredSeat`・`Wins`・`ImpAt` と `OrderedExact`。C623 の roster 對応を再利用。選ばれない本体は検査しない | なし |
| 親 impl の list 変数、二つの where と束縛、関連出力名、宣言と method 名・戻り、関連出力の RHS | root 側の head、children、parameter、output、`UniqueRoleAt`、assoc、returns、method | なし |
| 左右終端子の空の where、役割と method、関連出力名、str、名指し enum の出力と一意性 | 左右 scope の `ImpAt`・`UniqueRoleAt`・`UniqueEnumAt` と出力等式 | なし |
| 左の採用 impl の実 method 本体（`Replay622.child` の `.string _`） | 旧 `x.leftRole.returns = "str"` は署名のみで本体を見ない。C623 の実バイト反例 | `WrittenStringBody x.leftImpl` |
| 右の採用 impl の実 method 本体（同じ `child` の別呼出し） | 旧 `x.rightRole.returns = "str"` も署名のみ。監督独立監査の右変異でも拒否 | `WrittenStringBody x.rightImpl` |
| where 期待値、左右が同じ変数を読む場合の衝突、親の RHS の値 | 独立な `Reads` と env の有効域。二つが同変数を読むなら同じ値を要求するため先着検索は条件を増やさない。C626 で両方向を確認 | なし |
| 親本体が出力の constructor（名前・tag） | `x.rootImpl.body = .ctor x.outName x.outTag` | なし |
| 実書き込み番地と byte site、issuer・完了印・現行 grant、生産側の値と後続の新しい読み、普通の等式、戻り経路 | `ExactReleaseWire622` の別個の報告照合。独立前提へ成功を混ぜず、既存の `post_write_ground_replay623` に位置の境界だけを与えて再構成。片向き bound では輸送せず、地上範囲に正の K2 経路はない | なし |
| 後続の型名・実 impl、関連出力なし、where なし、署名と str、実リテラル本体 | `OriginalAfterRead622` に全てあり、値名は出力後の enum から取得 | なし |

監督の独立監査は integration `214d15fca511148673bbfd09e6d4569646fadb22` の `notes/design/supervisor-audit-2026-12-04-c623/README.md`。C626 の独自比較も不足が左右の二本体のみと一致。前段の source evidence、後続宣言、および実行側は改変しない。意味判断、K2 の読みの選定、Rust や spec の変更はこの周に含めない。
