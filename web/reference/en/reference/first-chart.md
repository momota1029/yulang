# Three rooms, twelve echoes

Imagine clapping in a studio, a hall, and an atrium, then measuring the sound twice in the morning and twice in the afternoon in each room.
Turn the 12 fictional readings into a one-page PDF showing both room averages and individual readings.
Draw outlines around the points first by room and then by time of day to see which grouping brings similar readings together.

<ProjectPreview />

## 1. Find the mean echo delay

`echo` lists the time in milliseconds (ms) from each clap to its echo.
The first four readings come from the studio, the next four from the hall, and the last four from the atrium.
Save this example as `main.yu` and run [`yulang run main.yu`](./cli.md).

```yulang
my echo = [24,28,32,36, 45,47,53,55, 64,68,72,76]
my mean i = (echo[i] + echo[i+1] + echo[i+2] + echo[i+3]) / 4.0
for start in [0, 4, 8]:
    say "%{mean start} ms"
```

```text
30.0 ms
50.0 ms
70.0 ms
```

`mean 4` takes four readings starting at the fifth entry and calculates `(45 + 47 + 53 + 55) / 4.0`.
The mean for the hall is exactly halfway between the other two.
Will the hall still sit in the middle when the chart includes more measurements?

## 2. Build two axes from four measurements with `assay_pca`

**Principal component analysis** (PCA) combines measurements to find directions along which the readings vary most.
The first such direction is the first principal component (PC1).
Of the directions perpendicular to PC1, the one with the most variation becomes PC2.

The matrix `values` in the full program has four rows and 12 columns.
Each column represents one clap.
For example, the first column, `S1`, records a morning clap in the studio.

| Row | Measurement | Value for `S1` |
| --- | --- | --- |
| `Echo` | Echo delay | 24 ms |
| `Decay` | Reverberation time | 0.6 s |
| `Clarity` | Clarity | 18 dB |
| `Level` | Sound level | 65 dB |

`assay_pca(scale=true, 0, data)` uses the first numeric table.
Since the measurements use different units, the calculation subtracts each row’s mean and divides by its sample standard deviation before finding the axes.
A row with 12 identical values has zero standard deviation, so it cannot be standardized.

The chart uses room and time labels to assign colors and shapes to the points.
To build `labels`, the program uses integer division by 4 to select a room for each index `i`.
Even indices give morning readings and odd indices give afternoon readings.
For matching records across tables, see [measurement IDs and matrices](./matrices.md).

## 3. Outline each room with `geom_encircle`

Use a [CLI with PDF support and the Yumark fonts](./documents.md).
Save this program as `rooms.yu` or use the download above.
The `card` on the left shows mean delays as bars, and the `chart` on the right plots the 12 readings.

```yulang-fragment
use std::mark::format::*
use std::mark::typeset::*
use std::mark::slides::*
use std::mark::drawing::*
use std::mark::pcatools::*
use std::bioc::*
use std::bioc::pcatools::*

my names = ["Studio", "Hall", "Atrium"]
my ids = ["S1","S2","S3","S4","H1","H2","H3","H4","A1","A2","A3","A4"]
my echo = [24,28,32,36, 45,47,53,55, 64,68,72,76]
my values = [
    echo,
    [0.6,1.1,0.7,1.2, 1.5,2.0,1.3,2.1, 2.6,3.1,2.4,3.4],
    [18,16,19,16, 13,11,15,12, 7,8,10,6],
    [65,69,70,66, 74,78,79,73, 66,70,71,66]]
my fields = ["Echo","Decay","Clarity","Level"]
my labels = [["id","Room","Time"]] + (0..11).map: \i ->
    my time = if builtin::int_mod(i,2) == 0: "AM" else: "PM"
    [ids[i], names[builtin::int_div(i,4)], time]

my data = (summarized fields ids values).annotate_samples labels
my fit = assay_pca(scale=true, 0, data)
my edge = geom_encircle(s_shape=0.35, expand=0.11)
my chart = fit.biplot_layer edge 1 (just 2) 0 1 0

my mean i = (echo[i] + echo[i+1] + echo[i+2] + echo[i+3]) / 4.0
my card = drawing 9800 15000:
    my white = ink 255 255 250
    my gold = ink 251 191 92
    fill ink(22, 54, 82): rect(pt 0 0, pt 9800 15000)
    text_at(ink=white, size=930, pt 4900 1500, "Mean echo delay")
    for i in 0..2:
        my y = 3950 + i*3850
        my ms = mean(4*i)
        text_at(size=900, ink=white, align="start", pt(950,y), names[i])
        text_at(size=900, ink=gold, align="end", pt(8850,y), "%{ms} ms")
        fill gold: rect(pt(950,y+850), pt(950+100*ms,y+1580))

my small(d: _ -> [typography] rows) = with_size(fragment d, 11)
write_slides manuscript::get()

...

\slide[Three rooms, twelve echoes]{
\place(x=32, y=92, width=180, height=275){\card;}

\place(x=235, y=92, width=448, height=275){\small{\chart;}}
}
```

The two `\place` commands position the panels side by side.
On the right, `\small{...}` sets the type size to 11 points, which scales the plot down to fit its frame.
Run this command in the directory containing `rooms.yu` and open `rooms.pdf`.

```sh
yulang run rooms.yu -o rooms.pdf
```

The hall points, `H1` through `H4`, sit near the middle of the horizontal axis but higher than either of the other groups.
The percentages on the axes, 71.9% and 25.3%, tell how much of the total variance in the four standardized measurements each component explains.
The outlines help trace points of the same color.
They carry no statistical confidence level.

## 4. Compare room and time groups with `biplot_layer`

In `fit.biplot_layer edge 1 (just 2) 0 1 0`, each argument controls part of the plot.

| Argument | Effect on the plot |
| --- | --- |
| `edge` | `s_shape=0.35` sets the curve shape. `expand=0.11` adds a margin equal to 11% of the plot’s shorter side |
| `1` | Groups points by color and outline using column 1 of `labels` (room). Column 0 holds IDs |
| `just 2` | Uses column 2 (time) for the marker shape. Circles show morning readings and squares show afternoon readings |
| `0 1` | Plots PC1 horizontally and PC2 vertically. Component indices start at 0 |
| Final `0` | Draws zero arrows for the weights of the measurements |

On the `my chart` line, replace `1 (just 2)` with `2 (just 1)` and save the second PDF under a different name.

```sh
yulang run rooms.yu -o time.pdf
```

The morning and afternoon outlines now span all three rooms and overlap considerably.
Only the columns used for color and shape changed, so the component scores for each point and the percentages on the axes stay the same.
For these 12 readings, the points group more closely by room than by time of day.

The [three-component example](https://github.com/momota1029/yulang/blob/main/examples/yumark_statistics/pcatools_profile.yu) uses 18 readings and changes only the vertical axis to compare two views of the same data.
Find more projects in the [gallery](./gallery.md).
