# Ripples on a bell strike

The word “First” appears just before the bell sounds.
In this four-second clip, each section starts with a title and each new note triggers a ripple.
Move the first note to hear and see the difference.

<ProjectPreview />

## Name a performance with `mark`

Start with the performance from [the bell example](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/echo.yu).
The English edition uses `"bell"` as the label and translates the two titles.
Name the part with `mark` and play it twice with `sequence`.
Save this example as `timing.yu` and run [`yulang run timing.yu`](./cli.md).

```yulang
use std::mark::score::*
use std::mark::performance::*

my bell = mark "bell": track(gain=50,"tines",read_score(". 0 . 7 . 14 - -"))
my song = sequence [bell,bell]
say: beats song
for m in song.marks:
    say (m.name, m.start, m.cells)
    say m.attacks
```

```text
8.0
(bell, 0, 8)
[(1, false), (3, false), (5, false)]
(bell, 8, 8)
[(9, false), (11, false), (13, false)]
```

The first number gives the total duration in beats.
Each occurrence of the part adds an entry to `marks`.
The fields `start` and `cells` give the starting position and duration in [score cells](./music.md).

Each pair in `attacks` gives a cell position from the start of the entire performance and a flag indicating an accent.
Each part opens with a rest, so the first notes start in cells 1 and 9.
The trailing hyphens sustain the last note without triggering another attack.

## Show a title with `\on` and draw ripples with `\hits`

Save this program as `echo.yu`.
Both `\on("bell")` and `\hits("bell")` refer to the same label.
The `\pop` inside `\on` displays “First” and “Second” at the start of the two sections.
Inside `\hits`, `\ripple` and `\burst` start together at each attack.

```yulang-fragment
use std::mark::score::*
use std::mark::performance::*
use std::mark::movie::*
use std::mark::drawing::ink

my bell = mark "bell": track(gain=50,"tines",read_score(". 0 . 7 . 14 - -"))
my song = sequence [bell,bell]
write_movie(bpm=120,hosts=false,manuscript::get())

...

\stage(ink 12 28 46)

\on("bell"):
    \pop(y=96,size=32)[First|Second]

\conduct(song)

\hits("bell"):
    \ripple(y=230,ink=ink(104,244,202),104)

    \burst(y=230,ink=ink(255,213,105),70)
```

`\conduct(song)` places the performance in the current segment.
You can refer to its labels before or after `\conduct` within that segment.
A hold or a line of dialogue ends the segment and puts its labels out of scope.
A chord counts as one attack. Attacks with the same label in the same frame also trigger a single effect.

## Render a four-second MP4

Set up the [video export tools](./video.md) and run this command in the directory containing the manuscript.

```sh
yulang movie echo.yu --score -o echo.mp4
```

Play `echo.mp4`. The title changes to “Second” at two seconds.
The `--score` option also saves the isolated performance as `echo.movie/score.wav`.
Open `echo.movie/timing.json` and compare the `frame` values for `on` and `hits` under `effects`.

| Cue | First pass | Second pass |
| --- | --- | --- |
| `\on` | 0 | 60 |
| `\hits` | 8, 22, 38 | 68, 82, 98 |

At 120 beats per minute, each beat lasts half a second.
With two cells per beat, the first rest lasts 0.25 seconds.
At 30 frames per second, the first ripple appears in frame 8.

## Start the first note with the title

Replace the opening `. 0` in `read_score` with `0 -`.
This moves the first attack one cell earlier and sustains the note through its old position.
Check the timing before rendering the new video.

```sh
yulang movie echo.yu --plan -o moved.mp4
```

In `moved.movie/timing.json` only the first attack of each pass moves, to frames 0 and 60.
The title and the first ripple now appear together.
The other attacks stay in place and the clip still lasts 120 frames.

In [the moving sound example](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/labels.yu), `\orb` uses the same curves as `pan` and `gain` to control a circle’s position and radius.
Explore more examples in the [gallery](./gallery.md).
