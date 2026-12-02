# C592 | 元 Tape の名前束縛を選出に重ねる

C591 は本文の元バイトまでを照合した。今回は同じ S1 Tape のリンクを
owner（文番号）と site で切り出し、typed/registry の番号とは別に保持する。
リンクの独立仕様は元 File の CallAt / RoleAt / ImplAt / RecAt、元の綴りと
先行する再帰宣言。既存の OriginalLink と ExactTape を用い checker は変えない。

- 実 Tape における各纖維の正確なメンバーを両向きに示す。位置全体の在庫と、
  選出した根・子が使うリンクの有限証拠は別。where-free では旧の別候補の
  where を選出へ流し込まない。
- 正の File 入口に、元の method/receiver/impl/where/child のリンクを結ぶ。
  受理された正例全体に適用し、実 Seed・Keep と再帰の静的な入口の境界を
  区別する。同じ本文座標のまま別 leaf/role/binder に差し替える対照を置く。
- I-114 の片向き制約→正則主要解→K2、G20/G21、C561、signed/Rust は変更しない。
