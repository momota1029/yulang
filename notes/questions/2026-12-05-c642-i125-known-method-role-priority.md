# I-125: 型が分かっている `x.method` で、異なる role をどう数えるか

**遅延案（先頭）**: 受け手と二つの通常引数が判明していても、下記二ケースの公開診断と勝者は固定しない。role の名前、実位置の照合で残った行、K2 の帰りが出る行を**別々の事実**として残す。既知の上の段が決まる呼出しに role goal を作らないこと、一つの role の goal の内部で K2 が先であることは変えない。この遅延は**作業の保留**であり、これらの完成したプログラムを EOF で新しく「保留」と診断する提案ではない。

## 1. 同名 role が二つ、普通の head が当たるのは片方だけ

[独立 UTF-8 fixture](../design/i125-c642/fixtures/one-impl-two-role-names.yu) の差分（前置きの `loop`、一件の release、`rose::one` は完全なファイルにある）:

```yulang
role Visit 'x 'y:
    our x.view: 'y -> str

role Guest 'x 'y:
    our x.view: 'y -> str

impl Visit ({n: 'a}) rose:
    our x.view y = "選ぶ"

my finalized = ({n: loop prepared}).view (rose::one)
```

受け手は外側の `n` field を持つ record、第二位置は `rose`。上の段に `view` はない。両 role に `view` が書かれているが、このファイルには `Guest` の impl 自体がない。普通の照合では `Visit` の1行だけが残り、K2 はない。

- **名前を数える**: `Visit` と `Guest` で role 段の曖昧。
- **この入力に当たる impl を持つ role を数える**: `Visit` だけなのでそこで決まる。

**質問**: この既知 receiver の例では、どちらが仕様か。例は `where` の成否にも出力の型にも依らない。

## 2. 同じ名前の二つの role が残り、一方の入力位置だけで K2

[独立 UTF-8 fixture](../design/i125-c642/fixtures/one-role-k2-other-role-safe.yu) では、上の `Visit` の impl を差し替え、`Guest` の impl を足す。呼出しは同じ:

```yulang
impl Visit ({n: ({next: 'a})}) rose:
    our x.view y = "選ぶ"

impl Guest ({n: 'a}) rose:
    our x.view y = "guest"

my finalized = ({n: loop prepared}).view (rose::one)
```

どちらも普通の二位置に確定した不一致はない。`Visit` だけが位置0の `n` の下で名なし再帰の constructor `next` を調べようとして K2。`Guest` はそこを変数で受けるので安全。引数 **root 自体**はどちらも K2 でなく、片方の role の検査から初めて帰りが出る。宣言順を反転する対照でも、帰りがあるのは `Visit` だけである。

- **role 間の同名曖昧を先にする**: まだ一つの role goal を作らないので、この例は role 段の曖昧。
- **同名の role を個別に調べ、任意の K2 が先**: この例は K2 拒否。`Guest` に逃がさない。

**質問**: この二つの role が別々のとき、どちらの公開診断を出すか。同じ role の内部では、既存の K2 優先に変更を求めない。

## spec と再現

- [§6.4 の既知型と SCC の規則](https://github.com/momota1029/yulang/blob/32433718b3c3ac7038efabb419f4c21ede8b300e/spec/06-roles.md#L279-L313)、[§5 の階層検索](https://github.com/momota1029/yulang/blob/32433718b3c3ac7038efabb419f4c21ede8b300e/spec/05-effects.md#L225-L231)、[§10.5.3](https://github.com/momota1029/yulang/blob/32433718b3c3ac7038efabb419f4c21ede8b300e/spec/10-inference-core.md#L232-L240) は上段が先、同じ段の複数候補は曖昧と定める。未知 receiver の規則は可視 role の名前を数えるが、この二例の既知 receiver にその規則を持ち込まない。
- [§6.2](https://github.com/momota1029/yulang/blob/32433718b3c3ac7038efabb419f4c21ede8b300e/spec/06-roles.md#L60-L77) は impl の読み込み・可視性と同一 role の曖昧を定める。[K2](https://github.com/momota1029/yulang/blob/32433718b3c3ac7038efabb419f4c21ede8b300e/spec/06-roles.md#L498-L508) の文言は goal に当たる impl の候補間についてで、異なる role の同名選択と K2 の相対順までは固定しない。[§10.14](https://github.com/momota1029/yulang/blob/32433718b3c3ac7038efabb419f4c21ede8b300e/spec/10-inference-core.md#L525-L543) の既知型部分は構造 field と入力済みの fallback の接続に留まる。
- 通常引数も receiver の外形も既知で、関連型出力を候補選びに使わない。SCC 安定化へ単に遅らせても新しい情報がない。古い I-126 の pooled scan の診断を見えるようにしたが、それは新しい役割間順序の証拠ではない。
- [検証ログ](../design/i125-c642/runtime.txt): 独立に書いた4ファイルの bytes と Lean 側の元データの一致、型付き scan の role ごとの行、順の反転、両方安全な対照、誤った出現と別ファイルの配線の拒否を確認。これは質問を具体化する範囲であり、I-125 の完成・固定ではない。

## 回答（2026-12-05、I-129）

[持ち主の回答を記録した I-129](https://github.com/momota1029/yulang/blob/fa80f7e214776f4e2720ac2a1cdd9230c5c0980b/notes/plan/dots-inbox.md#L1556-L1575) を受領。旧質問と対照例は変更しない。

1. **Visit に決まる。** 既知の受け手・引数に head が当たる可視の impl が候補。Guest の role 宣言だけでは候補は増えない。[spec 6.4](https://github.com/momota1029/yulang/blob/fa80f7e214776f4e2720ac2a1cdd9230c5c0980b/spec/06-roles.md#L284-L305)
2. **別の role にまたがっても K2 拒否が先。** 上段が空で role の段に進んだ場合は同名の method を持つ role の公開 impl をすべて照合し、一つでも対象の constructor 検査があれば安全な候補の数・宣言順にかかわらず拒否する。上段で見つかれば role を調べない。[spec K2 の追記](https://github.com/momota1029/yulang/blob/fa80f7e214776f4e2720ac2a1cdd9230c5c0980b/spec/06-roles.md#L525-L526)
