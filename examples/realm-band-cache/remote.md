# GitHub と自分の HTTPS サーバーからライブラリを使う

`paper.yu` に配布元を含む `use` を書く。次の二つのホスト名とパスは例なので、
実際に配布している場所に置き換える。

```yuami
use github.com/team/theme/colors::palette as a v1.9
use packages.example.org/lab/theme/colors::palette as b v1.9
say (a,b)
```

最後の `/` より前がライブラリで、その後の `colors` はルートの `colors.yu` を指す。
`palette` はこのファイルが公開する名前である。同じ名前やファイルを使っていても、
配布元ごとに異なるライブラリとして読み込む。

## 取得と更新を分ける

```sh
yuami fetch paper.yu
yuami check paper.yu
yuami lock paper.yu
yuami run paper.yu
```

`fetch` は原稿からたどれる依存先を取得し、プログラムを実行しない。`check` と
言語サーバーは手元の版だけを参照する。`lock` は検査に成功すると `yulang.lock` に
`paper.yu` の記録を作る。初回の実行が成功した時点で固定するには `run --lock` を使う。
`run` と `lock` も不足する版を取得できるので、最初の `fetch` は省略できる。

たとえば `1.9.12` の固定後に作者が `1.9.13` を公開した場合、次の順で確認できる。

```sh
yuami fetch paper.yu
yuami run paper.yu
yuami lock --update paper.yu
yuami run paper.yu
```

1 回目の `run` は固定した `1.9.12` を使う。固定版を手元から消していた場合も
`fetch` が復元する。更新後の 2 回目は `1.9.13` を使う。`lock --update` が失敗した場合は
元の固定が残る。別の原稿の記録は変わらない。

ネットワークを使えない環境では、あらかじめ取得した版だけを使って更新できる。

```sh
YUAMI_OFFLINE=1 yuami lock --update paper.yu
```

手元に 1.9.13 だけが残っている場合、1.9.12 に固定した原稿はオフラインでは実行できない。
この更新に成功すれば 1.9.13 で実行できる。1.9.11 しかないときは更新も失敗する。

## 静的サイトで配布する

Yuami のリポジトリのルートで、[青](blue/colors.yu) と [赤](red/colors.yu) の
2 版から配布物を作る。`yuami` はネイティブ CLI とする。

```sh
yuami realm pack examples/realm-band-cache/blue --out public/lab/theme
yuami realm pack examples/realm-band-cache/red --out public/lab/theme
```

`public` を HTTPS で配信すると、次の 3 ファイルをそのまま利用できる。
専用のサーバープログラムは不要である。Unix では、作成時の JSON は所有者だけが
読み書きできる。別の利用者として動く Web サーバーで直接配信する場合は、
公開するファイルとその上位のディレクトリに、配信に必要な権限を設定しておく。

| 公開時のパス | 内容 |
| --- | --- |
| `/lab/theme/yulang.json` | 版ごとの番号と配布ファイルの SHA-256 |
| `/lab/theme/1.9.12.json` | `"blue"` を返す版 |
| `/lab/theme/1.9.13.json` | `"red"` を返す版 |

版の番号は [realm.toml](blue/realm.toml) の `realm.version` から読む。同じ版は
上書きできない。新版を配布するときは、版ごとの JSON を置いてから一覧を更新する。
配布するファイルには正規化した `realm.toml`、ルートにあれば `yulang.lock`、
配下の `.yu` ファイルが含まれる。`.git`、`.yulang`、`target` は除く。
使っていない原稿も収録されるため、公開するディレクトリの内容を事前に確認する。

版ごとの JSON は形式 2 で、標準の演算子で解析できたソースには構文木を表す
`syntax` が付くことがある。取得した側はソースと照合してから手元に保存する。
構文木がなくてもソースから解析できる。形式 1 だけに対応した旧版を使っている場合は、
新しい配布物の取得前に CLI を更新する。

配布先が `packages.example.org` の場合、次の原稿は `red` と出力する。

```yuami
use packages.example.org/lab/theme/colors::palette v1.9.13
say palette
```

## Git で配布する

リポジトリのルートに `realm.toml` と `colors.yu` を置き、
`v1.9.12` または `1.9.12` のようなタグを付ける。Git から取得する場合、
`realm.version` は省略できる。指定する場合はタグの版にそろえる。
同じ版の二つのタグが別々のコミットを指すと、新しい版を選ぶときにエラーになる。

原稿を固定した後、別のマシンで元の版を使うには、原稿と `yulang.lock` を一緒に移し、
`yuami run paper.yu` を実行する。タグが移動したり削除されたりしても、配布元が元の
コミットを返せるなら、内容を照合して復元する。取得できないときは実行前に止まる。
同じタグを付け直しても、元のロックに対する差し替えはできない。
過去の版も利用できるようにするには、公開したタグとコミットを配布元に残しておく。

GitHub では初めから Git を使う。他のホストで Git を使うには、
ライブラリ直下の `yulang.json` への要求に HTTP 404 を返し、同じライブラリの
パスで Git の Smart HTTP を提供する。一覧の形式が正しくない場合や、一覧に載っている
版の JSON が見つからない場合には、配布元の設定を確認する。どちらの場合も Git への
問い合わせは行わない。Git の取得には利用者の環境にある
`git` コマンドが必要になる。取得時に作業ツリーの展開やサブモジュールの取得は行わない。

## 接続先を制限する

既定では公開アドレスの HTTPS だけに接続する。研究室内のサーバーを使うときは、
次のようにホスト名とポートを指定する。複数の指定はコンマで区切る。
証明書の検査はこの場合にも行う。

```yuami
use code.lab.example:8443/my-lab/yu.stats/plots::draw v1
say: draw [1,2,3]
```

```sh
YUAMI_PRIVATE_HOSTS=code.lab.example:8443 yuami fetch paper.yu
YUAMI_OFFLINE=1 yuami run paper.yu
```

`YUAMI_OFFLINE=1` は依存先の取得に伴う通信を止める。
実行したプログラム自身には、通常のネイティブ版の入出力機能がある。
初めて使う配布元を信頼できるかは、実行前に確認する。
ハッシュは固定後の変更の検出に使う。配布先を移す場合は原稿の `use` も書き換える。

版、別名、固定と取得の規則は [言語仕様 §2.6 と §2.7](../../spec/02-declarations.md) を参照。
