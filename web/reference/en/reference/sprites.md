# Sprites and cameras

A **sprite** is a picture that `std::game` can draw repeatedly.
You can test animation timing, pointer coordinates, and playback speed without opening a window.
In the desktop example, click a flashing gem as it moves across five tiles to score points.

<ProjectPreview />

## Build a sprite from a palette and strings with `pixels`

`pixels palette rows` reads strings from top to bottom, one character per pixel.
Each entry in `palette` pairs a character with a color.
`ink` takes red, green, and blue values in that order, each an integer from 0 to 255.

```yulang
use std::game::*

my palette = [("g",ink 255 197 69), ("w",ink 255 248 198)]
my gem = pixels palette [".g.","gwg",".g."]
say: builtin::length gem.layers
```

```text
2
```

Here `g` stands for gold, `w` for off-white, and `.` for a transparent pixel.
The [implementation of `pixels`](https://github.com/momota1029/yulang/blob/main/lib/std/game/sprites.yu) builds one drawing layer per palette entry used in the image.
All four `g` pixels share a layer, and `w` adds a second one.

Supply at least one nonempty row and give every row the same width.
Each palette key must be a single character other than `.`, and keys must be unique.
Invalid rows, invalid keys, and unknown characters in the image abort the program.

## Select a frame with `animation_frame` and draw it with `sprite_at`

`animation_frame elapsed_ms period_ms frames` selects a sprite from a list based on elapsed time.
Every 200 milliseconds, the sprite switches between solid gold and gold with a white center.
Printing the time and layer count makes the changes visible in the terminal.

```yulang
use std::game::*

my palette = [("g",ink 255 197 69), ("w",ink 255 248 198)]
my dim = pixels palette [".g.","ggg",".g."]
my lit = pixels palette [".g.","gwg",".g."]
for ms in [0,199,200,399,400]:
    my image = animation_frame ms 200 [dim,lit]
    say (ms,builtin::length image.layers)
```

```text
(0, 1)
(199, 1)
(200, 2)
(399, 2)
(400, 1)
```

The animation returns to the first sprite at 400 milliseconds.
Use whole milliseconds, with an elapsed time of at least zero and a frame duration of at least one.
The list must contain at least one sprite.

When drawing, `sprite_at(zoom=6,angle=15,p,image)` scales the sprite by six, rotates it 15 degrees clockwise, and places its center at `p`.
`zoom` must be positive and finite. Its default is 1.
`angle` defaults to zero degrees.
To make a row of tiles, draw the same sprite at several positions.

## Convert pointer coordinates with `on_screen` and `in_world`

A `camera` maps its `center` in the game world to its `anchor` on the screen.
`on_screen cam p` maps a world point to the screen. `in_world cam p` applies the inverse transform.
This example moves the camera 10 world units to the right at twice the normal scale.

```yulang
use std::game::*

my cam = camera {center:pt 150 90, anchor:pt 300 180, zoom:2}
my tile = pt 50 90
my a = on_screen cam tile
my moved = scroll cam 10 0
my b = on_screen moved tile
my c = in_world moved b
say (a.x,a.y)
say (b.x,b.y)
say (c.x,c.y)
```

```text
(100.0, 180.0)
(80.0, 180.0)
(50.0, 90.0)
```

The tile moves 20 units to the left on screen.
Converting the new screen position back to world coordinates gives the original `(50,90)`.
`follow(zoom=2,f,target)` creates a camera that places `target` at the center of the screen.
Draw inside `with_camera cam:` to apply the transform to a group of sprites.
Camera zoom must also be positive and finite.

When `f.click` or `f.mouse` holds `just p`, `p` is a screen point.
If the camera moves, use the camera that drew the displayed picture to compute `in_world cam p` for hit detection.

## Pass the score between frames with `scenes`

`scenes width height initial render` passes the frame information and the current state to `render` as a pair.
The return value becomes the state for the next frame.
An [`enum`](./types.md) lets `case` select a different view for the title, gameplay, or results.
Here the score starts at zero, and the remainder after division by five selects the tile for the gem.

[Set up the desktop CLI](./games.md) and save this program as `gems.yu` at the repository root.
Run `target/debug/yulang gems.yu` and click the center of the gem on the leftmost tile.

```yulang-fragment
use std::game::*

my palette = [("b",ink 59 91 155), ("g",ink 255 197 69), ("w",ink 255 248 198)]
my tile = pixels palette ["bbbbb","b...b","b...b","b...b","bbbbb"]
my gems = [
    pixels palette ["..g..",".ggg.","ggggg",".ggg.","..g.."],
    pixels palette ["..g..",".gwg.","gwwwg",".gwg.","..g.."]
]
my slots = (0..<5).map: \i -> pt(50 + 50*i, 90)

scenes 600 360 0: \(f,score) ->
    my cam = follow(zoom=2,f,pt 150 90)
    my target = slots[std::int::mod score 5]
    background f: ink 12 21 48
    with_camera cam:
        for p in slots: sprite_at(zoom=9,p,tile)
        sprite_at(zoom=6,target,animation_frame f.time_ms 200 gems)
    text_at(size=24,ink=ink(178,226,255),pt(300,75),"SCORE  %{score}")
    case f.click:
        nil -> score
        just p ->
            my zone = ball(target,15,pt 0 0)
            if inside_disk(in_world cam p,zone): score+1 else: score
```

The tile is five pixels wide and five pixels tall.
With a sprite scale of 9 and a camera zoom of 2, each side spans 90 screen units.
The centers are 100 units apart, leaving a gap of 10.
Drawing the score outside `with_camera` keeps it in place when the camera moves.

The hit area is a circle of radius 15 around the gem in world coordinates.
If the point returned by `in_world` lies inside the circle, the score increases by one and the gem moves right on the next frame.
Clicks on the boundary miss.
A hit on the last tile sends the gem back to the first.

## Change speed with `time_scale` and rewind with `replay_start`

`time_scale steps percent carry` multiplies the number of updates by the speed percentage and adds the previous remainder.
Dividing by 100 gives the number of updates to run now (`steps`) and the remainder for the next call (`carry`).
Pass integers with `steps` at least zero, `percent` from 0 to 100, and `carry` from 0 to 99.
Start with zero carry.

```yulang
use std::game::*

my $carry = 0
for speed in [50,0,50,100]:
    my clock = time_scale 1 speed $carry
    &carry = clock.carry
    say (clock.steps,$carry)
```

```text
(0, 50)
(0, 50)
(1, 0)
(1, 0)
```

At 50% speed, the first call leaves a remainder of 50. Pausing at 0% preserves it.
The next call at 50% completes a step, and 100% passes through the original step count.
Each step in `f.steps` represents 10 milliseconds.
The window clock `f.time_ms` keeps running while the game is paused.
To pause the animation too, compute the time for `animation_frame` from the steps the game actually took.

Saving elapsed time in a [history](https://github.com/momota1029/yulang/blob/main/lib/std/game/timeline.yu) lets the animation follow the game as it rewinds.
This history holds three snapshots, including the current one.

```yulang
use std::game::*

my $log = timeline 3 0
for ms in [10,20,30]:
    &log = remember $log ms
my first = replay_start $log
say first.current
say: replay_step(first).current
say $log.current
```

```text
10
20
30
```

Adding 30 pushes out the initial 0, so `replay_start` goes back to 10.
Advancing to 20 with `replay_step` leaves the original `$log.current` at 30.
[NIGHT POST](https://github.com/momota1029/yulang/blob/main/examples/window/night_post.yu) saves the step count used for animation timing along with the plane’s height and tilt.

Try more games and videos in the [project gallery](./gallery.md).
