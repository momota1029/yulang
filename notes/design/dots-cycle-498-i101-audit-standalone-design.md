# I-101: C494–496 の旧 Audit を単独で読めるようにする

固定した作業先から、対象世代の Audit-to-Audit の直接 import を正確に
数える。読み込まれている module に限って、その実 example 宣言と
proof body を、同一 namespace・同一定理名のまま専用の
`Yulang.*Fixture498` に移す。旧 Audit は固有の監査コマンドを残し、
下流の Audit は fixture を直接読む。fixture は別 Audit を import
せず、監査コマンドそのものも持たない。

移動に必要な旧 C414 の共有元も含め、旧・新を同じ公式 Lean で
個別に検査する。既存 `#print axioms` と `#eval` の出力は保持し、
旧証明の削弱や旧入口18本の削除は行わない。既存行の消去が許される
パスと行数は I-97/I-99 の明細に記載し、全体 build はしない。
