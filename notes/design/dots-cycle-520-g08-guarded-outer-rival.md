# C520 範囲: G08 の非一点混合 roster における元引数の外タグ衝突
- 入力は固定 I-103 の SourceLedger・C519 の完全な original signed receipt。候補の負証拠は既存の正の guard receipt（任意 capture で native 照合が不能）と、同じ候補・同じ元引数の中心の直接 source-backed row と、正規化済みの外タグ差を同時に持つ場合だけ。
- この狭い負証拠から、任意の旧 Fits モデルに対し旧 head と今回の新 whole-plain head の**両方**を排除する。モデルなしで型不整合をごまかさないため例の old-fit と post-fit も作る。nested clash を自動昇格させない。
- 元の全可視列と raw ordinal を読む。各セルを旧の正/負/未解決または新しい正の scoped clash に分ける。欠損や guard 拒否を不一致へ変換しない。raw K2 と符号付き visit の優先順位を維持。旧の全セルだけなら結果が完全に一致。完備性は与えられた全セルの有限読み返しと guard に相対的。
- 実例: 元の非一点の X6 合流入力で実構造候補の外タグだけ別の番号にして、同じ中心の正の衝突から唯一の plain 勝者を元の where/関連型書込みまで通す。古い全体入口や意味論は変更しない。
