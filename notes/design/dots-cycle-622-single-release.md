# C622 / I-119 — 完了した関連型を後続の実 method 需要へ一回だけ渡す

基準: integration/m1-final b41a63205070b2158957fa993fbf397be35dbc9b、inbox
574ed0411993710789a6944838c2743541933fdb。I-118/610/I-116 は変更しない。

spec §6.3 の「関連型は、新しい型変数と等式で表す」「片付いていない impl の出力を根拠にした展開は保留」「型の頭として覚えてよいのは、根拠のあるものだけ」に従う。§6.1 では associated type 名を型として method の戻り値欄に書く（Index の `-> value`）。したがって `our x.make_ready: () -> out`、完了した `type out = rose`、普通の `my prepared = ...` と後続の `prepared.finish ()` は、関連型を where の入力に逆流させず実需要を作る。release はソースに新しいキーワードを書くことではなく、実際に選出し子を片付けた需要が、書いた等式を後続の通常推論に使える状態にする事象である。§10.3 の effect release は無関係。

最小断片では UTF-8 の単一正準ファイル、実 enum、既知の単要素 list receiver、二つの同相の literal where 子、root 出力用一欄、同 file 内の後続の普通の binder receiver、地上の結果だけを扱う。権限の由来は producer call の元位置と選出された impl の元位置の組。完了は両子の成功と選出された root の out 等式が満たされた事実、grant はその完了した出力一欄を実際に参照する binder use のみに限る。元コンパイラの表示形式や物理番号として仕様がこれらの内部名を指定するとは主張しない。書込み番地は I-118 と同じ root の予約式を使う。予約済みの子欄と root 欄は別物。

元規則と比較器の境界: 新しい source decoder が実バイトから source 位置と文字列を読む。独立な関係は同じデータ型を使うが decoder / checker を呼ばず、元宣言・head 一致・語彙束縛・先行順序・選出後の等式を述べる。phase 0 には bound head はない。phase 1 は両子の成功・書込み後に普通の等式を入れて得る束縛型を読み、後続の method 候補を初めて見る。片向きの束縛を等式に変えない。地上の enum head と list→enum の端点グラフで return はない。空を含めた任意の K2 正証明書は拒否するが、他の断片でモデル毎/全モデル共通の差は決めない。

最初の義務は AuthoredCompletedRelease622: producer/after-use の binder 連結と、実 root の出力等式から completion/grant を独立に生産すること。次は元バイト ingress、G16/G18 で読み取った一手の報告の一致、独立な fresh graph に対する G03b の reread、最後に両方向。選出結果・成功した check・旧相の safe 印は caller の前提にしない。

### 30 分時点の検証

`ScopedCanonicalSingleReleaseI119` を新しい名前で固定。実バイトについて `positive_original_canonical`、`exAuthoredCompletedRelease`、`exOriginalAfterRead` が同じ例に成り立ち、`fixed_target_applies_to_the_actual_release` で固定命題（まだ証明されていない）の前半を実際に適用した。独立な四本の順序つきテープと実配線も同じ例で確認した。通常の地上代入について `authored_two_children_output_iff_produced`、有効な一件の等式の再求解と片方向の拒否、単一構造辺に非空戻りがない補題を加えた。十個の厳格公理照会はいずれも標準三公理以内。実行比較の正例 true・九対照 false は補助。独立の全称の sound/complete・Rust パーサの合格ではない。
