# Solar Snap

The moon crosses the sun above the mountains at dusk.
Press Space to take a photo when the sunlight forms a thin ring.
You get one shot on each pass from left to right.

<ProjectPreview />

## Score a shot from the moon's position

The screen is 800 units wide, with the sun centered at 400.
Let `x` be the horizontal position of the moon's center.
A shot within 10 units of the sun's center earns 3 points.
A shot more than 10 units away but within 30 earns 1 point. Farther out, it earns nothing.

Save the scoring code as `points.yu` and try it with the [CLI](./cli.md) using `yulang run points.yu`.
You can test the boundaries without opening a window.

```yulang
my points x =
    if x < 370 or x > 430: 0
    elsif x < 390 or x > 410: 1
    else: 3

say: points 368
say: points 370
say: points 400
say: points 412
```

```text
0
1
3
1
```

At 368, the moon is still 32 units from the center, too far to score.
A shot at 370 earns 1 point, and a shot at 400 earns the full 3.
Even after crossing the center, the moon is still close enough at 412 to earn 1 point.

## Move the moon to the right and bring it back

Use a [reference](./control.md) to keep track of the position.
`my $x = 716` sets the starting position, `$x` reads it, and `&x += 2` moves the moon two units to the right.

Try three frames of motion starting near the right edge.
Replace the contents of `points.yu` with this example and run the same command.

```yulang
my $x = 716
for steps in [1, 1, 2]:
    &x += 2*steps
    if $x > 720:
        &x = 80
    say $x
```

```text
718
720
80
```

At 720, the moon is still on the right.
The next move takes it to 724, which sends it back to 80 on the left.
The moon has a radius of 77, so keeping its center between 80 and 720 leaves the whole moon in view.

In the game, `f.steps` supplies the step count for each frame.
Each step represents 10 milliseconds.
With `2*f.steps`, the moon moves four units when two steps fall in one frame.

## Allow one shot per pass

`pressed f "space"` is true if the player pressed Space since the last frame.
Keep track of each shot in `$taken` so pressing Space again during the same pass has no effect.

The code under `game 800 450: \f ->` repeats these steps on every frame.

1. If the player pressed Space and still has a shot, add `points $x` to the total.
   Set `&taken = true` even on a miss.
2. Move the moon to the right.
   When it returns to the left, set `&taken = false` to allow another shot.
3. Draw the sky, sun, and mountains with `sky f`, then draw the moon and score on top.

Scoring before moving the moon uses the position the player saw when pressing Space.
The game displays the score for each shot and saves no image files.

To draw the ring of light, layer circles of different sizes.
Use `fill` to draw the moon with a radius of 77 over the sun with a radius of 90.
Even when the centers align, a bright rim remains. Use `paint` to trace the moon's edge in mint green.

## Run `target.yu` and adjust the difficulty

Download `target.yu` or save the complete program below under that name.
Put the file in the Yulang repository root, install the [desktop prerequisites](./games.md), and run these commands from that directory.

```sh
cargo build --locked -p yu-core --features window --bin yulang
target/debug/yulang target.yu
```

When `SPACE    Take a photo` appears at the bottom, watch the moon and press Space to take your shot.
The `SCORE` in the top right carries over to the next pass.
Press Esc to quit.

```yulang-fragment
use std::game::*

my points x =
    if x < 370 or x > 430: 0
    elsif x < 390 or x > 410: 1
    else: 3

my night = ink 16 22 50
my cream = ink 255 242 204
my gold = ink 255 192 83
my mint = ink 109 240 208
my sun = pt 400 210

my sky f =
    background f: ink 36 36 82
    for p in [pt 56 157,pt 116 235,pt 190 106,pt 257 180,pt 572 138,
              pt 643 209,pt 687 89,pt 741 169,pt 542 251,pt 212 263]:
        fill cream: circle p 2
    for r in [106,128,150]:
        paint pen(width=2,ink 96 75 132): circle sun r
    fill ink(254,104,87): circle sun 90
    fill gold: circle sun 83
    fill cream: circle sun 72
    fill ink(117,81,149): polygon [pt 0 275,pt 135 234,pt 379 348,
        pt 654 248,pt 800 307,pt 800 450,pt 0 450]
    fill ink(68,58,117): polygon [pt 0 306,pt 194 356,pt 311 311,
        pt 510 363,pt 739 272,pt 800 294,pt 800 450,pt 0 450]
    fill night: polygon [pt 0 330,pt 127 302,pt 370 385,pt 591 336,
        pt 734 365,pt 800 324,pt 800 450,pt 0 450]

my $x = 80
my $score = 0
my $taken = false
my $message = "SPACE    Take a photo"

game 800 450: \f ->
    if pressed f "space" and not $taken:
        my n = points $x
        &score += n
        &taken = true
        &message = if n == 0: "Miss" else: "Nice shot    +%{n}"

    &x += 2*f.steps
    if $x > 720:
        &x = 80
        &taken = false
        &message = "SPACE    Take a photo"

    sky f
    my moon = pt $x 210
    fill night: circle moon 77
    paint pen(width=3,mint): circle moon 77
    text_at(size=25,ink=cream,pt 117 40,"SOLAR SNAP")
    text_at(size=21,ink=mint,pt 701 40,"SCORE   " + $score.show)
    text_at(size=21,ink=cream,pt 400 413,$message)
```

If the moon moves too fast, change `&x += 2*f.steps` to `&x += f.steps` and run `target/debug/yulang target.yu` again.
The moon moves at half speed, giving you about twice as long to land a 3-point shot.

[Back to the project gallery](./gallery.md).
