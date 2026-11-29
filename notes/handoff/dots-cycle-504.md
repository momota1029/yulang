# dots-cycle-504

道具: モデル名不明; 委譲: なし  
利用予算: 不明。Lean は公式 4.35.0。

## 対象と権限

- I-102。固定起点 `13a41af7e581c5c39c519ccdf3130232ef052d92`、権威 `22980fdb529acc39fcfbe5b64f887630b4f171e0`、進行指示 blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox blob `eb7e62b191e331414689fa9daa0502ef8e2e33a7` から再読。STOP なし。
- C503 の実反例により、固定 `SourceSupply` はそのままでは偽。固定 G06Goal には C500 の条件付き合成定理がある。今回は修復案の局所的な対象を広げる。固定された意味・インターフェースを変えず、G07 へ進まない。

## A–E の成果

- A: 元の認可済み native ModeWindow の有限走査と、有向のゼロ動作経路の有限 worklist を、それぞれ元の関係と同値化。native window 不在かつ ordinary 根の元の backed tag 不一致なら、retained に頼らず旧 Fits で G06 の肯定入力を、FitsFull で G05 の局所不一致を示した。無認可・誤アドレス・誤トークンと raw 優先を独立に検査。
- B: 任意の許可動作フィルタの worklist と元の経路の同値を証明。レコードフィールドの意味輸送から旧 G06 の厳密な受理条件・旧 envelope に接続。実データで root-only が拒む field 20 を認定し、保留・誤トークンと区別。多段経路、循環、除外動作も検査。
- C: ordinary の同一剛性動作すべて（先頭レコードフィールド、variant、正しい primitive pair の両 slot、ordinary nominal の invariant value 引数）について、対応する旧モデル値の同値が子へ伝わる。raw の式追跡は等値であり、新しい backed 行の権限にはしない。元の candidate と物理行で variant→pair→nominal を辿る実例は、旧 Fits、元の location・token を備え、record-only では扱えなかった。G06 と G05 の局所健全性を同じモデル上で検査。
- D: 元の native window が実在しても、認可済みの両端点に候補の子の構造が合わない例を認定した。捕捉や atom を読まず、有限の構造検査をすべての実 `DeepRead` が通る補題により、失敗だけを根拠にする。G05 は元の candidate index, ordinal, roster cell を探す肯定 `[1]` 専用の発行器であり、同一の旧モデルで正の rigid match と両立しない。`[0]` や `[2]`、失敗時の分類は扱わない。

- E: 構造が通る場合も、実 `DeepRead` が存在するかを元の比較窓ごとに有限探索で厳密に判定。正規化パターン中の binder 名と元の ordinary atom が使う有限端点に絞り、同一 binder の選択を全出現で共有する。元の再生器の十分な燃料をパターン長から証明。片々では読める二つの invariant subread が、共有 binder では読めない例を別途検証した。C503 の本物の native window は検出され続ける。実読取りがないという判定を旧 G06/G05 の局所証拠へ接続したが、候補本体・候補全体の positive verdict、既定 dispatch、性能や一般 SourceSupply の保証ではない。

## 仕様・旧実装との照合

- `06-roles.md` blob `2732b1d76476e382489803943a9f44fa18aef544`：保留 center を理由に有効な両端点を排除しない。アドレス、元の window と declaration、既存 token、raw K2 の制約は固定。新言語仕様、優先順位、既定 dispatch の変更なし。本成果は補助計算・指定スコープの健全性と有限検索の完全性であり、一般の principal/供給定理ではない。
- Y2 `work/dots-audit` `55574b6052ef1534fd0fc36d6d3617ebede59a0e` を照合。 `x-oracle` X3/4 は旧 record 構文上の制約、X8–10 は実 μ を伴わない。`record-role-cycle-3` の Parent producer は実例だが、ここで扱った mixed の fixture と同じ評価ではない。旧実行系を新たに再実行したとはしない。

## 境界と次の一手

- 真に compatible な mixed native の C503 反例は、この局所認定で肯定に変わらない。未解決は、元の native 読みと元の ordinary backed 行の同じ意味位置において、両者の値を同じ旧 Fits の中で対応させる独立の根拠。一般供給のために異なるサイトやモデルの事実を同一視しない。
- 判断点は `notes/questions/2026-11-29-c504-native-ordinary-attestation.md`。根拠が得られるまではそのケースの証明書のみ留保する。プログラムの選択・保留・拒否を変える提案ではない。

## 公開対象の検証

- GitHub 固定 commit A 7c9c45ce418ee6be4f9040bf44468cdcaf965932、B 54d53f6cf90909dea14d0b757387c758cf1e3218、C 0f56621ee1523e6a6f579c80e8b549c499fd0dcb、D 795a7b7293394e14cd03ee09547e831b209ef6c7、E 2a31446268f8b253052dc2c0ae1f986c577d7c0d。全追加 Lean は固定 blob を読み戻して厳格検査済みのソースとのバイト一致を確認。読み戻しから独立に再検査が完了した段階は AB, C。残りは同一バイトの事前検査。公式 Lean 4.35.0 `--trust=0 -DwarningAsError=true` を使用。新規 production 23 本、独立 Audit 5 本、75 宣言の依存は標準三公理の部分集合のみ。新規集約の直接検査は成功。focused Lake の合格は数えない。全パッケージ Lake・監督用 verifier・CI は対象外。
- 検証ログ SHA-256: AB-replay `b1da656214ad1f6e11074c6fce456fe2ce64927776ef62b453d636b00ea1132a`、C-replay `fd9b31aa7a014ead0f5fb8cb308e4fb7279a52d6721439cb04951a2f6a7a94ac`、strict-source `dfc249c31dc23ead9f8478694ab5e413ddd7ebf2627f685ccdd5ec314ac6335c`、strict-audits `249f47fd7b84dfb58e244c9e42c62c133197cb8ca39c8b21f59f58fed9ce27a2`、focused `e7fbb67c73904515963e88549e28c8cd54417a936ac3d649d2af2a19f0ebecba`。
- 差分37パスは新規成果34、umbrella の import 追記、心拍、本報告。旧ソースは削除せず `work/dots-main` のみ反映。
