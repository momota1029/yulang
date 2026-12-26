# A sunset ride to the lighthouse

Turn a bike ride along the coast into a one-page PDF with a sunset illustration and a bar chart.
The title and the chart both use the distances from the three legs of the ride.

<ProjectPreview />

## 1. Add up the distances with `fold`

The first leg takes you 4 km to the pier, the second 8 km to the cove, and the last 6 km to the lighthouse on the cape.
Try the short examples one at a time by saving each as `main.yu` and running [`yulang run main.yu`](./cli.md).
For the PDF step, use the [Yumark fonts and a CLI with PDF support](./documents.md).

```yulang
my km = [4, 8, 6]
my total = km.fold 0: \sum n -> sum + n
say "%{total} km"
```

```text
18 km
```

[`fold`](./collections.md) starts `sum` at 0 and adds the distance `n` of each leg in turn.
The running total goes from 4 to 12 to 18.
The final value goes in the PDF title.

## 2. Find the right edge of each bar

Start all three bars at the same position and extend them to the right by 1,200 units per kilometer.
With the left edge at 22,300, calculate the right edge of each bar.

```yulang
my stops = ["Pier", "Cove", "Cape"]
my km = [4, 8, 6]
for i in 0..2:
    my end = 22300 + 1200*km[i]
    say "%{stops[i]}  %{end}"
```

```text
Pier  27100
Cove  31900
Cape  29500
```

The range `0..2` supplies the indices 0, 1, and 2.
List indices start at 0, so `stops[i]` and `km[i]` give the destination and distance for the same leg.
Subtracting 22,300 from 31,900 gives a length of 9,600 units for the Cove bar, exactly twice the length of the Pier bar.

## 3. Turn the `drawing` into a PDF

Save this program as `report.yu` or use the file from the download above.

The origin of `drawing` is at the top left, with `x` increasing to the right and `y` increasing downward.
On the left, the program paints the sky, the sun, and the sea in that order.
The sea covers the bottom of the sun, and seven progressively narrower rectangles form its reflection.
On the right, `fill` draws each bar and `text_at` places the destination on one side and the distance on the other.

```yulang-fragment
use std::mark::format::*
use std::mark::slides::*
use std::mark::drawing::*

my stops = ["Pier", "Cove", "Cape"]
my km = [4, 8, 6]
my total = km.fold 0: \sum n -> sum + n
my total_text = total.show

my navy = ink 19 54 72
my teal = ink 10 126 127
my coral = ink 234 85 54
my paper = ink 255 248 225

my chart = drawing 36000 14800:
    fill paper: rect(pt 0 0, pt 36000 14800)
    fill ink(255, 205, 139): rect(pt 0 0, pt 15000 9500)
    fill coral: circle(pt 5200 6750, 3500)
    for x in [2600, 4700]:
        draw: polyline [pt(x-700, 1800), pt(x, 2140), pt(x+700, 1800)]
    fill teal: rect(pt 0 8500, pt 15000 14800)
    for i in 0..6:
        my w = 3000 - 400*i
        my y = 8900 + 650*i
        fill paper: rect(pt(5200-w, y), pt(5200+w, y+150))
    fill navy: polygon [pt 3600 14800, pt 9900 9700,
                        pt 15000 8200, pt 15000 14800]
    fill paper: polygon [pt 10400 10000, pt 11000 5100,
                         pt 12400 5100, pt 13000 10000]
    fill coral: polygon [pt 10880 6080, pt 12520 6080,
                         pt 12700 7550, pt 10700 7550]
    fill navy: rect(pt 11450 8340, pt 11950 10000)
    fill navy: rect(pt 10700 3700, pt 12700 5300)
    fill paper: rect(pt 11100 4000, pt 12300 4900)
    fill navy: polygon [pt 10200 3700, pt 11700 2200, pt 13200 3700]

    for i in 0..2:
        my y = 3100 + 4300*i
        my end = 22300 + 1200*km[i]
        text_at(align="end", size=1550, ink=navy, pt(21400, y), stops[i])
        fill teal: rect(pt(22300, y-850), pt(end, y+850))
        text_at(align="start", size=1550, ink=navy, pt(end+600, y), km[i].show)

write_slides manuscript::get()

...

\slide[Sunset ride to the lighthouse   /   \total_text; km]{
\chart;
}
```

The Yumark manuscript starts after `...`.
A single `\slide[title]{body}` gives the report a landscape page.
The expression `total.show` turns the total into a string, and `\total_text;` inserts it into the title.
The finished drawing appears in place of `\chart;`.
Run this command in the directory where you saved `report.yu`.

```sh
yulang run report.yu -o report.pdf
```

Open `report.pdf`.
The title shows 18 km and the middle bar, Cove, is the longest.

## 4. Take a detour on the last leg

Suppose a detour on the way to the lighthouse adds 3 km to the ride.
In `report.yu`, change `my km = [4, 8, 6]` to `my km = [4, 8, 9]` and save the new PDF under a different name.

```sh
yulang run report.yu -o detour.pdf
```

Compare the two pages.
The total is now 21 km, and only the Cape bar grows, overtaking the Cove bar.
The chart has room for three legs of 1 to 9 km each.
For longer rides, reduce `1200` in the formula so that the distance labels still fit on the right.

Pick another project from the [gallery](./gallery.md).
