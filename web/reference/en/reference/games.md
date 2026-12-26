# Making games

The `game` function in [`std::game`](https://github.com/momota1029/yulang/blob/main/lib/std/game.yu) reads input and draws one picture per frame.
To control when to read input and show the picture, use `window` from [`std::window`](https://github.com/momota1029/yulang/blob/main/lib/std/window.yu).
Hit detection and replay also work without opening a window.

Tutorial · [Build a game about photographing an eclipse](./first-game.md).
In [Sprites and cameras](./sprites.md), you score points by clicking a moving gem.

## Run the games with the `window` feature

Build the desktop [CLI](./cli.md) from the repository root.
The `window` feature includes `syntax` for parsing, GPUI for the display, and `playback` for audio.

```sh
cargo build --locked -p yu-core --features window --bin yulang
target/debug/yulang examples/window/tap.yu
target/debug/yulang examples/window/night_post.yu
target/debug/yulang examples/window/chimes.yu
```

Run one game at a time. Press Esc or close the window to quit.
If the audio device fails to open, the game prints a warning and continues in silence.

Linux requires an X11 or Wayland display and a graphics driver.
Build dependencies on Ubuntu include `pkg-config`, `libfontconfig1-dev`, `libxcb1-dev`, `libxkbcommon-dev`, `libxkbcommon-x11-dev`, and `libasound2-dev`.

## Draw a circle at the click position with `game`

Save this desktop example as `dot.yu` and run `target/debug/yulang dot.yu`.
A left click moves the circle to the click position and plays a short tone.

```yulang-fragment
use std::game::*

my $dot = pt 320 180
game 640 360: \f ->
    case f.click:
        nil -> ()
        just p ->
            &dot = p
            tone(440,90)
    background f: ink 15 22 42
    fill ink(255,200,85): circle $dot 18
```

Creating the [reference](./control.md) `$dot` outside `game` keeps the position between frames.
The origin is at the top left. The `x` coordinate increases to the right and `y` increases downward.
Change `18` to `36` in the call to `circle` to double the radius.

The `game_frame` value `f` holds input and timing data for one frame.

| Expression | Value |
| --- | --- |
| `f.click` | `just p` for the oldest unread left click, or `nil` if there is none |
| `f.mouse` | `just p` for the current pointer position, or `nil` if unknown or outside the picture |
| `held f "up"` | Whether the player is holding the up arrow key |
| `pressed f "space"`, `released f "space"` | Whether the space bar was pressed or released since the last sample |
| `f.time_ms`, `f.dt` | Milliseconds since the window opened and seconds since the previous frame (`dt` starts at 0 and is capped at 0.05) |

A quick tap can make both `pressed` and `released` true in one frame.
During drawing, `next` skips to the next frame and `last` ends the game.
Both discard the current picture but keep any state changes and sound requests made so far.

## Test hits on a moving target with `inside_disk`

[TAP](https://github.com/momota1029/yulang/blob/main/examples/window/tap.yu) checks `f.click` against the target's last displayed position before moving the target.
This example tests a point inside a target of radius 5 and a point on its edge.

```yulang
use std::game::*

my target = ball(pt 20 30,5,pt 0 0)
say: inside_disk(pt 23 33,target)
say: inside_disk(pt 23 34,target)
```

```text
true
false
```

The point `(23,34)` is exactly 5 units from the center, so it counts as a miss.
The last argument to `ball` sets the velocity. With `pt 0 0` the ball starts at rest.

`advance_frame f room disks` moves the balls by `f.steps` steps of 10 milliseconds each.
Each frame takes 0 to 5 steps and carries any remaining fraction of a step to the next frame.
Pass the returned `bodies` to the next frame and read `impacts` for collisions along the way.
The simulation checks for overlap at the end of each step, so a fast ball can pass through a pin.

## Rewind a flight in NIGHT POST

In [NIGHT POST](https://github.com/momota1029/yulang/blob/main/examples/window/night_post.yu), press Space to start and use the up and down arrows to fly through five beacon gaps.
Press P to pause or resume. Hold S to fly at quarter speed.
Hold the left arrow to rewind and release it to take control again.
Press R to replay the flight silently from the start of the recording.

The drawing function passed to `scenes` takes `(f,scene)` and returns the next scene.
During flight, the game saves the plane's position and score in a `timeline` every 10 milliseconds.
This example records just the height, rewinds, and changes course.

```yulang
use std::game::*

my start = timeline 3 210
my up = remember start 208
my back = rewind up
say back.current
say: replay_step(back).current
my down = remember back 212
say: replay_step(down).current
```

```text
210
208
212
```

`timeline 3 210` starts at `210` and holds up to three values, including the current one.
Both `rewind` and `replay_step` return a new history.
Calling `remember` after rewinding replaces the old path from that point on.
There is no later value in `down`, so the last call to `replay_step` stays at `212`.

To change the course, edit the heights in `gates`.
The value of `gap` sets how far above or below each center the plane can fly.
Drawing the plane and course inside `with_camera` and the score outside keeps the score in place as the camera scrolls.

## Preview paths without playing sounds in CHIMES

In [CHIMES](https://github.com/momota1029/yulang/blob/main/examples/window/chimes.yu), click the board to drop a marble and try to light all five pins.
Hold the pointer still to see a dashed blue line trace the next marble's path up to 1.2 seconds ahead.
Click the strip below the gold line to keep that path on screen, then move to another column to compare the two paths.

Inside `window`, the game waits for `next_frame()` and uses `frame_timing` to calculate the step count.
It reads the pointer position with `hover()`, displays the preview over the board with `present_overlay`, then checks for a click with `poll_click()`.
When there is no click, `poll_click()` returns `nil` so the marble can keep moving.

The preview and the live game use the same `roll` function to compute collisions.
The preview uses `record_sounds` to capture sound requests and draws a white ring at the end of each interval that contains one.
This example checks the return value and requested tone duration without an audio device.

```yulang
use std::window::*

{
    my (score,sounds) = record_sounds:
        tone(440,90)
        1
    say score
    say sounds[0].ms
}
```

```text
1
90
```

`record_sounds` logs requests for the `speaker` [effect](./effects.md) in order.
The preview also skips the scoring code, so comparing paths leaves the score unchanged.
To try a different layout, move a pin by changing its coordinates in `pins`.

## Test input without opening a window

A CLI built with `--features syntax` can type-check games and run tests with simulated input.
Run these commands from the repository root.

```sh
target/debug/yulang check examples/window/night_post.yu
target/debug/yulang check examples/window/chimes.yu
target/debug/yulang examples/window/replay.yu
target/debug/yulang examples/window/futures.yu
```

[`replay.yu`](https://github.com/momota1029/yulang/blob/main/examples/window/replay.yu) resumes the computation after `click()` twice, once on each side, and prints `[left, right]`.
[`futures.yu`](https://github.com/momota1029/yulang/blob/main/examples/window/futures.yu) tries three shots from the same board, aiming left, right, then left.
The first and third shots end at the same position with matching sound logs.
