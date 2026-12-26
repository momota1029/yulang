# One chord, two timbres

Listen for the start of each chord and how the sound fades.
The notes and timing stay the same. Only the timbre changes, from `keys` to `glass`.

<ProjectPreview />

## Hold a chord for three cells

Start with the three notes C, E and G.
In `read_score`, `root=60` sets middle C as the starting pitch.
The numbers `0,4,7` give the distances in semitones from that C.
Commas put the notes in the same cell so they start together.

Save each short example as `main.yu` and run [`yulang run main.yu`](./cli.md).
These first two steps print the timing without playing audio.

```yulang
use std::mark::score::*

my chord = read_score(root=60, "0,4,7 - - .")
say chord.cells
say: chord.events.map: \e -> (e.start, e.stop)
```

```text
4
[(0, 3)]
```

The two hyphens extend the chord through cells 1 and 2.
The period adds a rest in cell 3, so the chord stops at the start of that cell.

## Play the parts in order with `sequence`

Pass the same score to two calls to `track`.
Keep both gain settings at 35 so you can compare the sounds without adjusting the volume between them.

```yulang
use std::mark::score::*
use std::mark::performance::*

my chord = read_score(root=60, "0,4,7 - - .")
my a = track(gain=35, "keys", chord)
my b = track(gain=35, "glass", chord)
my pair = sequence [a, b]
say (chord.cells, pair.cells)
say: beats pair
say: beats: parallel [a, b]
```

```text
(4, 8)
4.0
2.0
```

Each part has four cells. At the default two cells per beat, that gives two beats per part.
With `sequence`, the second part starts on beat three. With `parallel`, both start on beat one.

## Export a three-second WAV file

Save the complete program as `chord.yu`.
The native CLI can write the WAV file without an audio device.
The call to `write_audio` sets the tempo to 80 beats per minute and `conduct` sends the combined performance to the renderer.

```yulang-fragment
use std::mark::score::*
use std::mark::performance::*
use std::mark::movie::*

my chord = read_score(root=60, "0,4,7 - - .")
my a = track(gain=35, "keys", chord)
my b = track(gain=35, "glass", chord)
my pair = sequence [a, b]

write_audio 80
conduct pair
```

```sh
yulang wav chord.yu -o chord.wav
```

Open `chord.wav` and start at low volume.
One beat lasts 60 ÷ 80 = 0.75 seconds. Listen for `glass` halfway through, at 1.5 seconds.
The file ends at 3 seconds.

## Hear both timbres together

Change `sequence [a, b]` to `parallel [a, b]` and keep the first recording for comparison.

```sh
yulang wav chord.yu -o together.wav
```

In `together.wav` the two sounds start together and the file lasts 1.5 seconds.
Try changing only the gain of `b` from 35 to 10. Can you still pick out the second timbre?

See [Music](./music.md) for stereo position and tempo changes, or choose another project in the [gallery](./gallery.md).
