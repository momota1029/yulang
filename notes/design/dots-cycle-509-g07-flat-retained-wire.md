# G07: 既存の三つの Nat 列で保持済み report を読む

新しい選択 branch の proof-free witness は、旧と同じ locators、
sourceRows、orderedTree の三つの列で表せる。最初の二列を値側の
既存 codec に任せ、三列目を、元の候補木の visits (有長 prefix)
と lower/actual/upper の実物理行の順序つき packet に分ける。
子の期待リクエスト、slot の所有者、選択元の frame は packet を信じず
既知の編成表と元のソースから読む。余分な visits bytes は受け付けない。

この入口の完全性は、元イベントが独立に検証済みの表に実在し、
実出力も同状態に保持された範囲まで。型推論の既定経路へは入れていない。
フラットな旧レーンと raw K2 の意味を変えない。
