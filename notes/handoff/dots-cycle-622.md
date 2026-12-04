# Yulang C622: I-119 の固定命題と、一件の実 release の正例

## 指示と対象

統合枝 `b41a63205070b2158957fa993fbf397be35dbc9b` の [I-119](https://github.com/momota1029/yulang/blob/b41a63205070b2158957fa993fbf397be35dbc9b/notes/plan/dots-inbox.md) と常設指示を読み、C621 の正常終了を確認した。I-119 の 1 周目（3 周目は C624）。途中で監督側の独立 C620 監査が [統合枝 `bd3ad172af32b3ec38663972e37c6ea80c5475e1`](https://github.com/momota1029/yulang/blob/bd3ad172af32b3ec38663972e37c6ea80c5475e1/notes/design/supervisor-audit-2026-12-04-c620/README.md) に出た。旧凍結の地上断片は合格、C612/C613 の再利用は一部という範囲。inbox の内容は変わらなかった。I-116、C610、I-118 の命題・証明、準備共有／索引／キャッシュは変更していない。

## 固定命題と実バイト

新しい [`ScopedCanonicalSingleReleaseI119`](../../lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Goal622.lean) を固定した。任意の元バイトと呼出し位置について、文法上の正準な元ファイルの独立 release／後読みに、受理される正確な配線が存在し、逆にすべての受理に独立な元証拠がある、という両方向。入力に前選出・tape・辞書・適合モデル・成功証明を置かない。**全称命題はまだ証明していない。**

- [実ファイル](verification/c622/positive.yu) は UTF-8 883 バイト、`左` を含む。§6.1・§6.3 の関連型名を返値に書く通常の method、二つの literal where、完了後の等式、同じファイル内の普通の binder receiver（§6.4）を使う。新しい release 構文ではない。式 `prepared.finish ()` は書込み前の未決定値でなく、完了後に求め直した `rose` を読む。普通の別名付けを、片方向の上界／下界からは作らない。
- 元ファイルにおける独立の四つの完全な候補印、すべての前提、正しい配線の存在を Lean で満たした。固定命題を仮定した場合の前半を、その同じ実バイトと独立前提に `fixed_target_applies_to_the_actual_release` で適用した。定理そのものを証明したわけではない。
- issuer は producer 呼出し 14 と当選 impl 11。三書込みは元バイト範囲 `[570,603)`→87、`[604,641)`→107、`[657,659)`→86 の順。grant は番地86、後続 binder の `[864,872)`、現在相1。`rose` の前段 head は未決定、後段の読出し先62から enum 行2を取得。後続の候補では行12の `azure` が false、行13の `rose` が true。
- `authored_two_children_output_iff_produced` は、二つの書かれた出力欄だけに支えられる独立な環境と、実際に生産した子二つ／親の出力読出しの一致を両方向で結ぶ。地上の一件の通常等式による後読みに `ordinary_ground_read_is_recomputed`、片向きのタグ二つの拒否に `bound_cannot_solve_as_equality`、再生成した単一の list→enum 辺で任意の位置から非空の戻りがないことに `ground_scope_has_no_actual_positive_return` を得た。旧相の K2 安全札は使わない。モデルごと／全モデルに同一の経路という二択も決めていない。

## 検証・公開

`positive_original_byte_decode` と `original_byte_fixture_accepts` は、**その実バイトだけからの無条件の Lean 定理**。同じバイト入口で、完了印、別 issuer、古い grant、書込み番地、写込み前の値を使った読出し、辺にない K2 経路、空の K2 経路、下界だけの別名化、上界だけの別名化の九対照がすべて拒否されたことも Lean で通した。大きな一括簡約は時間／メモリ上限に当たったため、UTF-8 の改行とブロック・各行の読む関係・元バイトの合成・各請求欄の比較に分け、既に固定した decoder は変えなかった。

- 固定ソース [`0ded18e0e1ace70ac23348b48195b40d01ac7553`](https://github.com/momota1029/yulang/commit/0ded18e0e1ace70ac23348b48195b40d01ac7553)。開始後 `work/dots-main` だけを expected-head／non-force で更新。中間・最終の実装、専用監査、集約追記、元ファイルを固定コミットから読み戻し、送った内容と全件一致。[固定 blob](verification/c622/pins.json)。
- 公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)、新規14モジュールを `lean -j 1 --trust=0 -DwarningAsError=true` の焦点ビルドで確認した。専用監査3本（10＋10＋13照会、重複あり）、標準の `propext`、`Classical.choice`、`Quot.sound` に限る。[コマンドと監査出力](verification/c622/readback.txt)。同じ実バイトの補助実行も一正・九負のとおり。全体 `lake build`、`verify-lean.sh`、今回の新しいバイト列に対する Rust `parse_file` は実行していない。
- 開始 `2026-12-04T02:34:48.106Z`、報告時 `2026-12-04T03:17:26.315Z`、約 42.64 分。クラウド切断から再接続後は作業ファイルを回収し、独立の出力先と焦点入力で再検査した。使用量の枠は不明。

## 残り

最初の未証明の全称義務は [`CanonicalByteIngress622`](../../lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Ingress622.lean)（正準なすべての対象バイトの復元）。正例一件の復元と「復元したときその元バイトは厳密に一致」は通った。次は正準文法全体のブロック・行復元、四需要の一般 roster の iff、元 release の全般的な完了／grant 取得（G16/G18）と再生成した端点の全般的な後読出し（G03b）の合成。現在の正準文法は Lean の限定文法であり、予約語などを含む Rust と同一の字句・実装一般ではない。複数 release、安定化、投影/default、再帰、広い K2 の選択は範囲外。質問ノートはない。次回は I-119 のこの固定命題に限って続ける。
