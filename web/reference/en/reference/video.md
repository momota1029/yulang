# Video with Yumark

`yulang movie` turns pages and directions in a [Yumark manuscript](./documents.md) into an MP4 video.
Yulang 0.2.0-preview exports 1280 × 720 pixels at 30 frames per second (fps).
This example shows a title for one second, then draws a line through three points in the next second.

Tutorial · [Animate a firefly over a lake in three seconds](./first-video.md).
[Ripples on a bell strike](./first-sync.md) shows how to time an effect to the start of a passage or to each note.

## Set up the export tools

Use a native [CLI](./cli.md) with PDF support and the fonts for typesetting.
If you install `yulang-with-fonts` from the [releases](https://github.com/momota1029/yulang/releases), keep `bin` and `share` together under the same directory.
If you supply the fonts separately, set `YUMARK_FONTS` to their directory.
Use trusted manuscripts because Yulang runs each one as a program.

| Task | Additional requirements for this example |
| --- | --- |
| Preview the pages with `run` | None |
| Check timing with `movie --plan` | Python 3.10 or later, NumPy, and Poppler’s `pdfinfo` |
| Export an MP4 with `movie` | All of the above, plus Pillow, cairocffi, Cairo, Poppler’s `pdftoppm`, and FFmpeg with libx264 and AAC |

These `sh` commands create a Python virtual environment in the working directory and install the Python packages.
Install Cairo, Poppler, and FFmpeg separately.
This example has no dialogue, so it runs without the VOICEVOX speech synthesizer.

```sh
python3 -m venv .venv
export YUMARK_MOVIE_PYTHON="$PWD/.venv/bin/python"
"$YUMARK_MOVIE_PYTHON" -m pip install 'numpy>=2,<3' 'pillow>=11,<14' 'cairocffi==1.7.1'
```

## Set up scenes and durations with `write_movie`

Pass the tempo in beats per minute (`bpm`) and the manuscript to `write_movie`.
Set `hosts=false` to hide the speaker icons.
Save this manuscript as `path.yu`.

```yulang-fragment
use std::mark::movie::*
use std::mark::drawing::*

my points = [pt(9000,20000), pt(31000,5000), pt(53000,20000)]
my board() = drawing 62000 34000:
    fill (ink 16 34 70): rect(pt(0,0),pt(62000,34000))
    for p in points:
        fill (ink 255 214 88): circle(p,900)

write_movie(bpm=120, hosts=false, manuscript::get())

...

\card[Three points][Follow the line]

\fade(1)

\hold(2)

\scene{
    \board()
}

\trace(ink=ink(95,242,212),width=4,beats=2,points)

\subtitle(2)[Up and down]
```

After `...`, separate commands with blank lines.
`\card` creates a title page.
`\scene` lays out the drawings or text in a block on a single page.
A **cue** sets how long a page stays on screen.
`\hold(2)` shows it for two beats without a caption, and `\subtitle(2)[…]` shows it for two beats with a caption.
Each cue uses the current page until a new scene begins.
Keep captions short enough to fit on two lines.

`\fade(1)` fades in from white over one beat.
`\trace` connects the points in `points` in order, spending the same amount of time on each segment.
Each direction applies only to the next cue.
Ending a manuscript with a direction is an error because the direction has no cue to set its duration.

## Align `drawing` and `trace`

Each scene must fit on a single page measuring 640 × 360 points.
Place a `drawing 62000 34000` at the start of `\scene` so the drawing and `\trace` can share coordinates.
The origin is 10 points from the left edge and 8 points from the top.
Coordinates increase to the right and down, with 100 units per point.

In the example, `board` draws the yellow dots and `\trace` draws the line over them.
Reserve the bottom 77 points for captions or speakers when they appear.
The [star drawing example (in Japanese)](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/stars.yu) computes the points with a function.

## Convert beats to timestamps and frame numbers with `bpm`

`bpm` takes an integer from 1 to 600.
At a constant tempo, each beat lasts `60 / bpm` seconds.
At 120 beats per minute, each beat lasts half a second, or 15 frames at 30 fps.
The following calculation gives the timestamps in seconds and the frame numbers for beats 0, 2, and 4.

```yulang
my beats = [0, 2, 4]
say: beats.map: \b -> b * 0.5
say: beats.map: \b -> b * 15
```

```text
[0.0, 1.0, 2.0]
[0, 30, 60]
```

Frame numbers start at zero.
Each cue includes its start frame and excludes its end frame.
The title occupies frames 0 through 29 and the line animation occupies frames 30 through 59.
Each segment takes one beat, so the line reaches the middle dot at frame 45, 1.5 seconds into the video.
For beats that span a fractional number of frames, the exporter rounds each boundary to the nearest frame using the total beat count from the start.

## Preview pages and timings with `run` and `movie --plan`

Run these commands from the directory containing `path.yu`.
The first writes the static pages to `board.pdf` and prints the editing instructions to standard output.
The second skips video encoding and creates preview files in `path.movie/`.

```sh
yulang run -o board.pdf path.yu
yulang movie path.yu --plan -o path.mp4
```

| File | What to check |
| --- | --- |
| `storyboard.pdf` | Two pages show the title and the dots. The moving line appears in the video. |
| `timing.json` | `fps` is 30 and `frames` is 60. Each entry in `cues` has `start` and `end` frame numbers. |
| `subtitles.srt` | The caption runs from 1 to 2 seconds. |
| `mix.wav` | The audio track lasts as long as the video. This example is silent. |

## Export an MP4 with `yulang movie`

Omit `--plan` to produce `path.mp4` and the preview files from the same manuscript.

```sh
yulang movie path.yu -o path.mp4
```

Without `-o`, the exporter saves the video next to the manuscript under the same name with the extension `.mp4`.
Running the command again replaces files with the same output names.
A run with `--plan` leaves an existing MP4 untouched.

To add [music](./music.md), use `--music` with a local WAV file in mono or stereo integer PCM format.
The [video examples and voice credits (in Japanese)](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/README.md) cover dialogue and speech synthesis.
