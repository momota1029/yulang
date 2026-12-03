# Yulang C612：K2 でも元ファイルを準備し直さない検査入口

## 今回の結果

C611 では通常側の候補検査と書き込みに準備済みの表を使い回せましたが、K2 側は元のバイト列から demand、根、
field を読み直していました。今回は同じ元の準備から一つの観測を作り、その根と field を判定にも停止結果にも使います。

- **根・field・停止の同値**：観測から取り出した根と field は元の読み取りに一致します。同じ入力ビットで同じ
  `finiteCoverReturn551` を実行し、再帰停止時には判定の真偽だけでなく、実際の demand・根・field をすべて保ちます。
  元の通常経路に戻す場合も同じ trace です。
- **失敗と不在を混同しない**：外側の `none` は読み取り失敗、`some none` は読めたが対象がない場合です。
  実際の需要なし、名前付きの根を読めたが field がない場合、field を読めなかった場合、実際に field を読んだ場合を
  別々にしました。最初の根の観測は field 側の失敗で消えません。
- **バイト列入口の同値**：一度だけ元ファイルを準備する入口を追加しました。受理・拒否だけでなく報告と配線の組全体が
  C611・元の入口と一致し、実番地を要求する入口と、凍結 I-116 の旧条件の入口はそれぞれ元の条件を保ちます。
  外から渡された Packet・準備済み表・field・判定ビットを認証する入口ではありません。
- **独立な役割候補の照合**：I-116 の role 列挙の集合への所属は、元の文位置を直接調べた条件と同じです。
  実際の S5 の型付き座席に現れる role 位置も同じ集合でした。並びや実装個数の同一性は主張せず、同じ role に
  2 つの適合 impl があるときの曖昧さを取り除いていません。

## 証明の入口

`prepared_demand_is_exactly_the_actual_demand_before_child_heads`、
`shared_root_observation_projects_to_the_actual_original_root`、
`shared_field_observation_projects_to_the_actual_original_field`、
`preparing_once_preserves_k2_stop_payload_and_fallback_trace` を順に使います。
準備表を受け取る内部補題は「そのファイルで実際に計算した roster と一致する」場合の等式です。
公開バイト入口は自分でその表を作り、受理した場合には元の呼出し位置と証拠を回復できることを示しました。

`accounted_byte_entry_prepares_once_even_if_preparation_fails` と
`accounted_observation_reads_one_root_and_only_the_actual_record_field` が数えるのは、計測用解釈の境界呼出しです。
元ファイルの準備は1回、事前の根の観測も1回、物理 field の読み取りは実際の record root のときだけ。
準備処理そのものの内部パス数や、コンパイラの実行時間を意味しません。
同じバイト列で別の呼出しへ古い報告だけを移すと、両入口とも拒否します。

## 検証と範囲

公式 Lean 4.35.0（eb6cafb7290e8bd5f2937522d8d804f58f02bafc）。8本の新規実装・証明モジュール、
3本の監査モジュール、43個の宣言を `-j 1 --trust=0 -DwarningAsError=true` で確認し、標準公理のみでした。
固定した依存4,557（キャッシュ照合4,371＋厳格な再構成186）の同一 Git blob を使い、公開後は別の作業ディレクトリで再現。
`compile.sh` と `run-archive.sh`、監査・各ステージのログは [検証資料](verification/c612/) にあります。

保存済み原本73件、別の合成32件、生成行列135件の計240件で、C610・C611・C612 は全件同じ組または同じ拒否。
準備が成功した187件については、根・field・判定と K2 停止または次の trace も元の結果と照合しました。
一度書いた子を保ったままの後段不一致、実番地24と別の新規番地30、正当な捕獲、報告の移植と不正バイト列を別にテスト。
読み取り失敗と不在については、実際の停止ペイロードに対する観測型の対照も用意しました。

Yulang2 の既存 X7/X9/X10 は読んだ上で、元の形を表せない・正則根に届かない差を区別しました。
今回の同値の根拠は旧実機の推測ではなく、元の Lean の読み取りとの比較です。
凍結済み I-116、K2 の規則、Rust、spec、main、integration は未変更。
全体の Lake・監督側 verify-lean.sh、新しいパーサー実行はしていません。

## 次

[次回の引継ぎ](../design/dots-cycle-612-next.md)。最新の監督レビューを確認します。

## 公開履歴

開始 2026-12-03T16:33:24.446Z UTC、封印 50.04 分。
A `b8362da75ef4ae5801654bf2e23d2b189c01f0c7`、B `5f5548b143443976cb6d8de5053c09d1002026b7`、C `7ecbc9498da30974fdc9b9ff5c6e57a8bd0fd044`。`work/dots-main` のみ。
