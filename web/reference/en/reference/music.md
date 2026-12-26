# Music, scores, and playback

Use `std::mark::score` to specify pitch and duration and `std::mark::performance` to combine voices.
Inspect a score with `yulang run`, export a WAV file with `yulang wav`, or listen with `yulang play`.
You can inspect a score without speakers or video tools.

Tutorial · [Compare two timbres on a single chord](./first-music.md).

## Read chords and rests with `read_score`

This example holds one chord for two cells and rests for two more.
The `cells` field counts all four cells, including rests.
The `events` list has one entry for each attack, so a chord counts as one event.

Use [parentheses](./functions.md) in `read_score("…")` to accept the default tuning and root.

```yulang
use std::mark::score::*

my part = read_score("0,4,7 - | . .")
my chord = part.events[0]
say part.cells
say (chord.start, chord.stop)
say: chord.tones.map: \t -> t.step
say: highest_hz: read_score(". .")
```

```text
4
(0, 2)
[0, 4, 7]
nil
```

The first cell has index 0. The interval includes `start` and excludes `stop`.
The chord sounds in cells 0 and 1, and the rest starts at cell 2.
The function `highest_hz` returns the highest frequency wrapped in `just`, or `nil` for a score without pitched notes.

| Notation | Meaning |
| --- | --- |
| `0`, `4`, `-1` | By default, numbers give offsets in semitones from the root. In `read_score(root=69,"0")` the root is 440 Hz. |
| `0,4,7` | Play the comma-separated notes together. |
| `-`, `.` | A lone hyphen extends the previous note or chord by one cell. A period adds one cell of rest. |
| `\|` | Separate groups for readability without adding cells. |
| `read_drums "X.x."` | Read a drum pattern. `X` marks an accented hit, `x` a regular hit, and `.` a rest. |

## Write a performance with `note`, `pause`, and `phrase` and count cells with `fold_music`

In `std::mark::music`, `note 0 2` holds middle C for two cells. The first number counts semitones from middle C.
`pause 1` adds one silent cell. `phrase` inserts an existing score, preserving its chords and tuning.
Give `note` and `pause` a positive integer duration.

```yulang
use std::mark::music::*
use std::mark::score::*

my exercise() =
    note 0 2
    pause 1
    phrase: read_score("0,4,7 -")

my part = transcribe: exercise()
my count(acc:int, piece:score) = acc + piece.cells
say part.cells
say: builtin::length part.events
say: fold_music 0 count: exercise()
```

```text
5
2
5
```

`exercise` sends notes and rests through the `playing` [effect](./effects.md).
`transcribe` joins the pieces into one score. The durations add up to five cells (2 + 1 + 2).
Only two events start sounds, one for the single note and one for the chord.
`fold_music` calls `count` three times, once per piece including the rest. Each call receives the running total and the next score.
This example runs `exercise()` twice. Keep `part` to reuse the result of a single performance.

[`garden.yu`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/garden.yu) turns one performance into both a score and a drawing of flowers.
See [Ripples on a bell strike](./first-sync.md) to animate a drawing when a note starts.

## Arrange voices with `track`, `parallel`, and `sequence`

Use `track` to assign a sound to a score. Its `division` parameter sets the number of cells per beat and defaults to 2.
Use `parallel` to start the voices together and wait for the longest one to finish.
Use `sequence` to start each performance when the previous one ends.

```yulang
use std::mark::score::*
use std::mark::performance::*

my part = read_score("0,4,7 - | . .")
my a = keys part
my b = track(division=1, "glass", part)
my together = parallel [a, b]
my in_order = sequence [a, b]
say (together.cells, in_order.cells)
say: beats together == 4.0
say: beats in_order == 6.0
```

```text
(8, 12)
true
true
```

The same four cells last two beats in `a` and four beats in `b`.
The combined grid uses the least common multiple of the two divisions, here 2 cells per beat.
Playing the voices together takes 4 beats (8 cells). Playing them in order takes 6 beats (12 cells).
In `parts together`, rests fill the end of the shorter voice.

## Export a WAV file with `yulang wav`

Save this program as `song.yu`. The call to `write_audio` sets the tempo in beats per minute.
The call to `conduct` sends the performance to the renderer.
Adjust the volume with `gain` and the stereo position with `pan`, where `0` is the center.

```yulang-fragment
use std::mark::score::*
use std::mark::performance::*
use std::mark::movie::*

my part = read_score("0,4,7 - | . .")
my song = track(gain=35, pan=0, "glass", part)
write_audio 120
conduct song
```

```sh
yulang wav song.yu -o song.wav
```

At 120 beats per minute, the two beats last one second including the rests.
Change the tempo to `write_audio 60` to make the file two seconds long.
The output is 48 kHz, 16-bit stereo PCM. If you omit `-o`, the command replaces the source file’s extension with `.wav` to form the output path.
The native [CLI](./cli.md) with the `syntax` feature can export WAV files without Python, FFmpeg, or fonts.

## Change `gain`, `pan`, and `tempo` over time

In [the breeze example](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/breeze.yu), the sound moves from left to right as its volume rises and falls.
Use `gain` for volume (0 to 200), `pan` for stereo position (−100 to 100), and `tempo` for beats per minute (1 to 600).

The expression `ramp 8 80 140` changes a value linearly from 80 to 140 over eight beats.
Pass a function to `curve 8` to calculate a value every eighth of a beat. The argument runs from 0.0 at the start to 1.0 at the end.
If the change ends before the performance does, the final value holds.

To speed up the whole ensemble, use `tempo (ramp 8 80 140): parallel [a, b]`.
Only one input to `parallel` can specify a tempo.
For different volume levels, apply `gain` to each voice before combining them with `parallel`.

## Listen while editing with `yulang play --watch`

Direct playback requires the `playback` feature. The `window` feature for [games](./games.md) includes it.
On Linux, building requires the ALSA development files and `pkg-config`, and playback requires a default audio output.
Run these commands from the repository root to test the [sample performance](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/band.yu) and play it in a loop.

```sh
cargo build --locked -p yu-core --features playback --bin yulang
target/debug/yulang test examples/yumark_movie/band.yu
target/debug/yulang play examples/yumark_movie/band.yu --watch
```

Omit `--watch` to play the file once.
While looping, saving a change to the specified file reruns the program. The new performance starts on the next loop once it is ready.
If a type error or another failure prevents the update, the last successful performance keeps playing. Press Ctrl+C to stop.
Editing an imported file alone does not trigger a rerun.
Use a trusted program because each rerun repeats side effects such as file writes.

## Explore timbre, tuning, and video

| Task | Functions and examples |
| --- | --- |
| Change the sound of a sustained note | [`morph`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/morph.yu) blends two timbres over a given number of beats. |
| Compare tunings | Pass the original score in 12-tone equal temperament to [`retune` and `adaptive`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/retune.yu) separately. |
| Show which notes are playing | Pass the same score to [`piano_roll` and `perform`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/score_view.yu). |

For manuscripts with dialogue or external audio, follow the [video instructions](./video.md) and use `yulang movie --score`.
The file `score.wav` contains the synthesized performance, while `mix.wav` also includes dialogue and sound effects.
The [score and timbre examples (in Japanese)](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/score.md) cover subdivisions and sound settings in more detail.
