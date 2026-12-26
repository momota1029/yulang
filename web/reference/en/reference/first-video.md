# A firefly over a moonlit lake

A firefly traces a figure eight over a lake, leaving two sparks in its wake.
Make this three-second silent animation in Yumark, then change one expression to send the firefly along a different path.

<ProjectPreview />

## Divide three seconds into 90 frames

At 30 frames per second, the firefly needs 90 positions for a three-second flight.
Give `\rhythm` a string with one `x` per frame to tell it when to move the firefly.
Save this example as `timing.yu` and run [`yulang run timing.yu`](./cli.md) to check the length and the angles.

```yulang
my frames = 0..<90
my ticks = frames.map: \i -> "x"
say: (ticks.join "").len
say: [0, 1, 45, 89].map: \i -> 4.0 * i
```

```text
90
[0.0, 4.0, 180.0, 356.0]
```

Applying [`map` to the range](./collections.md) `0..<90` gives one `"x"` for each frame number.
Joining them gives a string of 90 characters.
At four degrees per frame, the last frame lands at 356 degrees, one step short of a full turn.

## Draw the lake and plot the flight in `scene.yu`

Download `scene.yu` at the top of the page or save the code below under the same name.
The `lake` function draws the background, and `flight` computes the points the firefly visits.
Start by comparing `flight` with the `\hop` commands near the end.

```yulang-fragment
use std::mark::movie::*
use std::mark::drawing::*

my gold = ink 255 201 70
my cream = ink 255 249 190
my pine = ink 10 20 51
my frames = 0..<90
my ticks = frames.map: \i -> "x"
my flight delay = frames.map: \i ->
    my angle = 4.0 * i - delay
    pt(31000 + 20400*sin_deg(angle), 22600 - 4400*sin_deg(2*angle))

my tree x h =
    for j in 0..3:
        my w = h * (0.09 + 0.04*j)
        my y = 34000 - h + j*h*0.19
        fill pine: polygon [pt(x,y), pt(x-w,y+h*0.43), pt(x+w,y+h*0.43)]

my lake() = drawing 62000 34000:
    for i in 0..24:
        fill (ink(20+5*i, 26+3*i, 80+4*i)): rect(pt(0,i*800),pt(62000,i*800+850))
    for i in 1..57:
        my s = pt(31000 + 30200*sin_deg(137*i), 6600 + 6000*cos_deg(55*i))
        fill cream: circle(s,95+60*cos_deg(42*i))
    my moon = pt 42600 10900
    fill (ink 224 143 156): circle(moon,7900)
    fill (ink 255 184 131): circle(moon,7000)
    fill (ink 255 230 165): circle(moon,6000)
    fill (ink 87 71 158): polygon [pt(0,14500),pt(13900,8800),pt(26800,16000),
        pt(36600,12200),pt(48700,16900),pt(62000,10100),pt(62000,21000),pt(0,21000)]
    fill (ink 39 44 112): polygon [pt(0,10200),pt(17500,16700),pt(25900,13300),
        pt(40200,19600),pt(57600,12400),pt(62000,13000),pt(62000,21300),pt(0,21300)]
    for i in 0..17:
        my y = 19800 + i*780
        fill (ink(46-2*i, 121-5*i, 164-5*i)): rect(pt(0,y),pt(62000,y+850))
        my glint = pt(42600 + 1200*sin_deg(130*i), y+180)
        fill (ink 255 188 122): ellipse(glint, 4100-185*i, 105)
    fill pine: polygon [pt(0,26700),pt(17400,34000),pt(0,34000)]
    fill pine: polygon [pt(62000,28100),pt(47400,34000),pt(62000,34000)]
    tree 5200 23800
    tree 10000 10600
    tree 12800 5800
    tree 57600 18400
    tree 53500 12000
    tree 50400 5900

write_movie(bpm=120, hosts=false, manuscript::get())

...

\scene{
    \lake()
}

\cover()

\hop(ink=gold,radius=3,flight 16)

\hop(ink=gold,radius=5,flight 8)

\hop(ink=gold,radius=10,flight 0)

\hop(ink=cream,radius=6,flight 0)

\rhythm(division=15,ticks.join "")
```

The `lake` function paints the sky and water in thin bands of color, then adds narrow ellipses for the moon’s reflection.
Inside `\scene`, the drawing becomes the background.
The `\cover()` command fills the screen with it.

Each `\hop` moves a dot of light along a list of points.
Two dots of different sizes follow `flight 0` to give the firefly a bright center and a golden glow.
The smaller sparks follow `flight 8` and `flight 16`, which subtract 8 and 16 degrees from the angle.
At four degrees per frame, they trail the firefly by two and four frames.

## Render the flight with `yulang movie`

Set up the [video export tools](./video.md), then run this command in the directory that contains `scene.yu`.

```sh
yulang movie scene.yu -o scene.mp4
```

Open `scene.mp4` and pause at 1.5 seconds.
The firefly is crossing the lake from right to left, with the sparks trailing below and to the right.

At `bpm=120`, one beat lasts half a second.
With `division=15`, `\rhythm` divides each beat into 15 equal parts, so each `x` lasts exactly one frame.
The rhythm controls the motion here. The video stays silent.

## Change the figure eight to an ellipse

In `flight`, `sin_deg(angle)` controls the horizontal position and `sin_deg(2*angle)` controls the vertical position.
The firefly moves up and down twice for each trip from side to side and back, so its path crosses in the middle.

Replace only `sin_deg(2*angle)` with `cos_deg(angle)` and export the result under a new name.

```sh
yulang movie scene.yu -o orbit.mp4
```

This time the firefly completes one ellipse in three seconds.
Pause at the same 1.5-second mark to catch it at the bottom of the ellipse.
For more projects to try, see the [gallery](./gallery.md).
