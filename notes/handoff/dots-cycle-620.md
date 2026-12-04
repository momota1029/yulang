# Yulang C620: I-118 同相二子の元バイト列検査を閉じた

[統合枝の I-118](https://github.com/momota1029/yulang/blob/27796be90558acf5f2a2150316a2aaee93c1f910/notes/plan/dots-inbox.md) と常設指示を読み直した。I-117 の待機を解除するのはこの仕事だけ。凍結した I-116/C610 と C611–618 の準備・索引・キャッシュは変更していない。

## 固定命題と証明

[固定した ScopedCanonicalTwoWhereI118](../../lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I118Goal620.lean) を変更せず、[scoped_canonical_original_two_where_checker_holds](../../lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I118Theorem620.lean) を証明した。

- 任意の元バイト列・出現と報告／配線について、検査器が受理すれば、同じバイト列から復元した正準ファイル、その実呼出し、独立な元規則の正の選出と、正確な物理証拠がある。
- 逆に、正準ファイルとその実呼出し、固定した ordinary ground 範囲、および独立な正の元選出があれば、同じ選出について正確な物理証拠を持つ受理報告と配線が存在する。解析済み表、選出済み辞書、候補印、前渡しの適合モデル、検査成功は前提ではない。
- 一つ目の補題は構文だけからのバイト復元。残りは復元したファイルに対する両方向。元文の実 impl 位置で root と二子を別々に列挙し、負けた false 印も実文順で保存する。旧 role/ordinal への対応は C612 と S3 を用いて示した。
- 二節の元 UTF-8 範囲を切り出せる。第1節は旧の `4N+2i+1`、第2節は `6N+i`、親出力は `4N+2i`。予約は旧 raw 入力と相互に衝突しない。書込み後の地上モデルが S2 の既存 root/item 方程式と実書込みを満たす。

## 実バイト列と対照

[正例](verification/c620/positive.yu) は二つの本物の sibling need、左の負け席、左で捕捉した値を親出力に含む。固定定理そのものを、全文のバイト列と全前提に実際に適用した。正例の行では二節は [526,555) と [560,593)、書込み先は 69、82、68。

- 候補印の偽造・削除・並べ替え、誤った節の位置、誤った書込み先、改変した後状態は、元バイト列入口で拒否されることを Lean で証明した。
- 左右を入れ替えた同相の意味と選出辞書のメンバーは同じ。物理順は入れ替わった実行として保持する。重複 impl と、選出後の関連出力の不一致は、構文では受け入れ、物理的な正の主張はすべて拒否する。
- 既知 enum の singleton list receiver、同じ相、末端 named impl と literal out を対象とする。再帰を含む新二子経路、別相、広い K2、default・投影、Rust パーサ／コンパイラは未検証。C610 の既存範囲はそのまま。

## 検証・公開

公開ソース [`bde60bee3a99`](https://github.com/momota1029/yulang/commit/bde60bee3a99094090761c13d7cf0268face5280)。新規 Lean 28 モジュール、監査 4 ファイル、実バイト列 4 ファイル、集約 3 ファイルの Git blob（計39）を読み戻した。空の出力先から Lean 4.35.0 の `lean -j 1 --trust=0 -DwarningAsError=true` で新規28モジュールを全て再コンパイル。3本の公理監査（35件の `#print axioms`）は標準公理のみ。元ファイル4件と改変拒否6件の補助実行も PASS。初回の補助実行だけは起動行の `IO` 型推論で失敗し、ランナー1ファイルを型明示して同じ読み戻しツリーから再実行した。Lean 定理や集約はその修正で変更していない。全体ビルドと Rust パーサは実行していない。[再現手順](verification/c620/README.md)・[全ログ](verification/c620/readback.txt)・[固定 blob](verification/c620/pins.json)。

開始 00:32:30 UTC、公開・検証まで約46分。

この周の命題が閉じたので I-118 の指示どおり、次回以降は inbox が変わるまで新しい仕事を始めない。心拍と元指示の確認は続ける。質問ノートはない。使用量の枠は不明。
