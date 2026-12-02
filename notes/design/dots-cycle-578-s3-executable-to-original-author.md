# C578: S3a 実行器から旧 authored prefix まで

固定 `SurfaceS3Goal577` の定義を変えずに `Lower578.frozen_surface_S3_goal` で閉じた。入力は原 `File` の構文スコープと実 `CallAt`。実 S1 tape 同一性と S2 prefix を改めて導き、literal `where` と raw 式タグを供給する。成功した最終選出、`CheckedTable`、ledger や K2 札を入力にしていない。

| どの境界か | この周でできたこと | まだ違うもの |
|---|---|---|
| 字句側 | 同じメソッドの別 role・同じ head の別 impl をそのまま保持 | candidate の選出や可否 |
| 宣言側 | role・型・where 名を元の一覧から読み、全 impl を元 ordinal のまま登録。実 GD1 と同じ ordinal の旗を計算 | 旗が無いことを不一致と読むこと |
| 式側 | receiver・enum・再帰 RHS の規則ごとにタグを付けてから元順序と照合 | 再帰型の等式解や native endpoint |
| 旧問題入口 | 一意に書かれた root role がある場合のみ、元の ordinary 式と制約を同じ位置に置いた C570 `SourceContext` と C561 の `AuthoredEquationEvent561` を構成 | `AuthoredInputEvent561` と全 `OriginalFiniteSourceStage561` |

既知の実 seed は root ShowPack、元式の (raw ordinal,left) は (0,42)、(1,43)、(2,37)。同じメソッドの role が二つある実例では静的 stage が得られるが、唯一の root を要求する旧問題では選ばずに none を返す。この差を消すために C570 の範囲を強めたり、最終選出から戻って root を作ったりしない。

次の接続では、literal where の原 ordinal/role/binder を同じ authored row から読み、その需要の本物の child 引数を供給することと、C561 の元 read を供給することを分ける。後者は `PrecheckedHead`、本来の source/visible ordinal、`offered` と `FirstIs`、同一 raw 行を指す作者の位置、および論理的な `Read` を要求する。旧 `StageCorrespondence561` と `StageInputEventsRetained561` はそれらを作った後だけ適用する。`ShowPack` の再帰入力に関する K2 はここでも未解決で、通常の片向き制約から型等式を仮定しない。
