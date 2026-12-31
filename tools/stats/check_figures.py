"""Compare statistical picture methods and render the YuMark examples."""

import argparse
import math
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

LIBRARY = Path("lib/std/mark/stats.yu")
EXAMPLES = Path("examples/yumark_statistics")
SETUP = r"""
use std::mark::stats::*
use std::stats::laws::*
use std::stats::estimates::*
use std::stats::model::*

my x = [1.0,2,2,3,4,5,5,6,7,15]
my y = [2.0,4,5,6,9,6,3,5,7,12]
my labels = ["A","B"]
my edges = [0,2,4,8,16]
my groups = [x,y]
my rows = [[2,5],[3,6],[5,4]]
my truth = [1,0,0,1,1]
my scores = [0.6,0.2,0.7,0.9,0.5]
my events = [true,false,true,true,false]
my times = [0.0,2,2,3,4]
my model = as_fitted (lm (x.map (\v -> [v])) y) y
my law = normal 0 1
my table = {estimate:[3,4],lower:[1,2],upper:[5,6]}
my values = table.estimate
"""
CASES = {
    "scatter_plot": ("x", "", "y"),
    "regression_plot": ("x", "0.95", "y"),
    "residual_plot": ("model", "", ""),
    "histogram_plot": ("x", "edges", ""),
    "distribution_plot": ("x", "", ""),
    "density_plot": ("x", "1.1", ""),
    "histogram_density_plot": ("x", "edges 1.1", ""),
    "ecdf_plot": ("x", "", ""),
    "survival_plot": ("times", "", "events"),
    "qq_chart": ("x", "law", ""),
    "normal_qq_plot": ("x", "", ""),
    "qq_band_plot": ("x", "0.95 law", ""),
    "pp_chart": ("x", "law", ""),
    "roc_plot": ("truth", "", "scores"),
    "precision_recall_plot": ("truth", "", "scores"),
    "time_plot": ("x", "", ""),
    "forecast_plot": ("x", "", "table"),
    "acf_plot": ("x", "5", ""),
    "pacf_plot": ("x", "5", ""),
    "trace_plot": ("groups", "", ""),
    "box_plot": ("groups", "labels", ""),
    "interval_plot": ("values", "0 labels", "table.lower table.upper"),
    "coefficient_plot": ("table", "labels", ""),
    "bar_plot": ("values", "labels", ""),
    "correlation_plot": ("rows", "labels", ""),
}


PCA_SETUP = r"""
use std::bioc::*
use std::bioc::pcatools::*
use std::mark::pcatools::*
use std::stats::infer::*
use std::stats::adjust::*

my samples = [["id","group","temp"],["A1","A","12"],["B1","B","21"],
               ["A2","A","13"],["B2","B","20"],["C","C","15"]]
my e = experiment [["id"],["delay"],["rate"],["level"]] samples [[1,3,5,7,4],[1,6,3,2,5],[1,9,2,6,2]]
my fit = e.assay_pca 0
"""
PCA_CASES = {
    "screeplot": ("fit", "", ""),
    "screeplot_marked": ("fit", "2", ""),
    "plot_loadings": ("fit", "0 3", ""),
    "loading_map": ("fit", "[2,0] 3", ""),
    "contribution_plot": ("fit", "[2,0] 2", ""),
    "biplot": ("fit", "0 1 3", ""),
    "biplot_by": ("fit", "1 0 1 3", ""),
    "biplot_encircled": ("fit", "1 0 1 3", ""),
    "biplot_shaped": ("fit", "1 2 0 1 0", ""),
    "biplot_layer": ("fit", "(geom_encircle {}) 1 (just 2) 0 1 2", ""),
    "pairsplot": ("fit", "[1,0,2]", ""),
    "pairsplot_by": ("fit", "1 [2,0,1]", ""),
    "pairsplot_shaped": ("fit", "1 2 [1,0]", ""),
    "eigencorplot": ("fit", "[0,1] [2]", ""),
    "eigencorplot_by": ("fit", "spearman_test benjamini_hochberg [0,1] [2]", ""),
}

CLUSTER_SETUP = PCA_SETUP + r"""
use std::bioc::bluster::*
use std::bioc::graphs::*
use std::mark::clusters::*
my labels = [3,9,9,3,9]
my ids = ["A1","B1","A2","B2","C"]
my xy = fit.get_scores [0,1]
my g = xy.make_knn_graph 2
my s = xy.approx_silhouette labels
my p = xy.neighbor_purity 2 labels
"""
CLUSTER_CASES = {
    "graph_plot": ("g", "xy labels", ""),
    "cluster_map": ("fit", "0 1 g labels", ""),
    "cluster_map_at": ("fit", "[1,4] 0 1 g labels", ""),
    "silhouette_plot": ("s", "", ""),
    "named_silhouette_plot": ("s", "ids", ""),
    "separation_plot": ("s", "p", ""),
    "named_separation_plot": ("s", "ids p", ""),
    "cluster_flow": ("labels", "", "[1,1,1,0,0]"),
}

MATRIX_SETUP = r"""
use std::mark::clusters::*
use std::bioc::ensemble::*
use std::stats::cluster::*
my x = [[1.0,-3.0],[0.0,4.0],[2.0,-4.0]]
my ids = ["P","Q","R"]
my tree = diana x
my m = x.order_rows_by_tree tree ids ["M","E"]
"""
MATRIX_CASES = {
    "dendrogram": ("tree", "", ""),
    "named_dendrogram": ("tree", "ids", ""),
    "cut_dendrogram": ("tree", "2 ids", ""),
    "clustered_heatmap": ("m", "", ""),
    "clustered_heatmap_at": ("m", "2.0", ""),
    "heatmap_values": ("m", "", ""),
    "heatmap_values_at": ("m", "3.0", ""),
}

SOM_SETUP = r"""
use std::mark::clusters::*
use std::bioc::som::*
my x = [[0.0,2],[2.0,3],[5.0,5],[6.0,4],[3.0,2],[1.0,4]]
my grid = hexagonal_grid 2 2
my f = x.batch_som grid [1.1,0.0] [x[0],x[1],x[2],x[3]]
my fields = ["First","Second"]
"""
SOM_CASES = {
    "som_overview": ("f", "", ""),
    "som_components": ("f", "0 1 fields", ""),
    "som_components_at": ("f", "5.0 0 1 fields", ""),
}


ORDINATION_SETUP = r"""
use std::mark::clusters::*
use std::stats::distance::*
use std::stats::ordination::*
use std::stats::gap::*
my x = [[0.0,1.0],[1.0,0.0],[3.0,5.0],[3.8,6.0],[4.0,5.0]]
my d = with_metric manhattan x
my f = pcoa 2 d
my labels = [0,0,1,1,1]
my ids = ["A","B","C","D","E"]
my lm = landmark_pcoa [0,1,2] 2 d
my held = lm.validate_landmarks [3,4] d
my g = gap_summary [1.5,0.9,0.5] [[1.6,1.4,0.7],[1.9,1.7,0.9]]
"""
ORDINATION_CASES = {
    "pcoa_plot": ("f", "0 1 labels", ""),
    "pcoa_plot_at": ("f", '[(2,"C")] 0 1 labels', ""),
    "pcoa_shepard": ("f", "ids d", ""),
    "landmark_plot": ("held", "0 1", ""),
    "landmark_plot_at": ("held", '[(1,"E")] 0 1', ""),
    "landmark_shepard": ("held", '["D","E"]', ""),
    "gap_plot": ("g", "", ""),
    "gap_plot_at": ("g", "3", ""),
    "gap_reference_plot": ("x", "34 0 1", ""),
}


MANIFOLD_SETUP = """
use std::bioc::manifold::*
use std::bioc::procrustes::*
use std::mark::manifold::*
my x = [[0.0,0],[1.0,0],[2.0,0.5],[4.0,1],[9.0,1],[10.0,1.5],[11.0,2]]
my y = [[0.0,0],[1.0,0],[10.0,1.5],[4.0,1],[2.0,0.5],[9.0,1],[11.0,2]]
my labels = ["A","A","B","A","C","B","C"]
my ids = ["a","b","c","d","e","f","g"]
my pairs = [(0,1),(1,2),(3,4)]
my delta = x.neighborhood_changes 2 0 y
my scores = x.embedding_sweep [2,1,3] y
my strict = x.embedding_sweep [3,1,2] x
my matched = x.procrustes y
"""
MANIFOLD_CASES = {
    "map_comparison": ("x", '"X" "Y" labels y', ""),
    "map_tracks": ("x", '"X" "Y" labels pairs y', ""),
    "neighborhood_map": ("x", '"X" "Y" delta y', ""),
    "neighborhood_map_at": ("x", 'ids "X" "Y" delta y', ""),
    "rank_plot": ("delta", '', ""),
    "rank_plot_at": ("delta", 'ids', ""),
    "preservation_plot": ("scores", '', ""),
    "retention_comparison": ("scores", '"X" "Y" strict', ""),
    "procrustes_plot": ("matched", "0 1", ""),
    "procrustes_plot_at": ("matched", "ids 1 0", ""),
}


# Public parts for custom figures: they draw an axis or format a label, not a dataset.
PARTS = {
    "axis_grid", "caption_size", "cell_color", "cell_label", "compact_number",
    "indexed_grid", "lower_index", "tick_labels", "tick_text", "y_grid",
}


def methods(binary):
    src = LIBRARY.read_text()
    actual = set(re.findall(r"^pub (?!role )(\w+)", src, re.MULTILINE))
    assert PARTS <= actual, PARTS - actual
    actual -= PARTS
    wrappers = set(re.findall(r"^    pub data\.(\w+)", src, re.MULTILINE))
    assert set(CASES) == actual == wrappers, (actual ^ set(CASES), wrappers ^ actual)
    pca = LIBRARY.with_name("pcatools.yu").read_text()
    pca_methods = set(re.findall(r"^    pub fit\.(\w+)", pca, re.MULTILINE))
    assert pca_methods == set(PCA_CASES), pca_methods ^ set(PCA_CASES)
    clusters = LIBRARY.with_name("clusters.yu").read_text()
    cluster_methods = set(re.findall(r"^    pub m\.(\w+)", clusters, re.MULTILINE))
    checked = set(CLUSTER_CASES) | set(MATRIX_CASES) | set(SOM_CASES) | set(ORDINATION_CASES)
    assert cluster_methods == checked, cluster_methods ^ checked
    maps = LIBRARY.with_name("manifold.yu").read_text()
    functions = set(re.findall(r"^pub (?!role )(\w+)", maps, re.MULTILINE))
    wrappers = set(re.findall(r"^    pub m\.(\w+)", maps, re.MULTILINE))
    assert set(MANIFOLD_CASES) == functions == wrappers, (functions ^ set(MANIFOLD_CASES), wrappers ^ functions)
    check_methods(binary, SETUP, CASES)
    check_methods(binary, PCA_SETUP, PCA_CASES)
    check_methods(binary, CLUSTER_SETUP, CLUSTER_CASES)
    check_methods(binary, MATRIX_SETUP, MATRIX_CASES)
    check_methods(binary, SOM_SETUP, SOM_CASES)
    check_methods(binary, ORDINATION_SETUP, ORDINATION_CASES)
    check_methods(binary, MANIFOLD_SETUP, MANIFOLD_CASES)


def check_methods(binary, setup, cases):
    for name, (receiver, before, after) in cases.items():
        program = (
            setup
            + f"""
my one = {name} {before} {receiver} {after}
my two = {receiver}.{name} {before} {after}
say: one.width == two.width and one.height == two.height
say: one.contents == two.contents and one.contents.len > 0
"""
        )
        r = subprocess.run(
            [binary, "run"], check=False, input=program, capture_output=True, text=True, timeout=60
        )
        assert r.returncode == 0 and r.stdout.splitlines() == ["true", "true"], (
            name,
            r.stderr,
            r.stdout[:500],
        )
    print(f"{len(cases)} picture methods matched dimensions and complete drawing commands")


def pictures(renderer, src, folder):
    dest = folder / "output.html"
    subprocess.run([renderer, "--html", src, dest], check=True, timeout=120)
    return [ET.fromstring(s) for s in re.findall(r"<svg .*?</svg>", dest.read_text(), re.DOTALL)]


def projected_sites(panels):
    labels = [[t.text for t in panel.findall("text")] for panel in panels]
    assert {"68.4%", "21.1%"} <= set(labels[0])
    # PC1 follows (5*offset + level - 10)/sqrt(26). PC2 and PC3
    # are drift and change. Check marker centers, including the points
    # which overlap in the first view but separate in the second.
    first = [-math.sqrt(26), math.sqrt(26), 0, 0, 2 / math.sqrt(26), 5 / math.sqrt(26)]
    vertical = [[-2, -2, 2, 2, 2, 0], [0, 0, -2, 2, 1, -2]]
    for i, ys in enumerate(vertical, start=1):
        assert {"PC1", f"PC{i + 1}", "north", "south", "east", "west", "coast", "plain"} <= set(labels[i])
        circles = panels[i].findall("path[@fill='#026b70']")
        squares = panels[i].findall("path[@fill='#b8451d']")
        assert len(circles) == 4 and len(squares) == 2
        for marker, x, y in zip(circles + squares, first, ys):
            values = [float(v) for v in re.findall(r"-?\d+(?:\.\d+)?", marker.get("d"))]
            for axis, expected in enumerate((19250 + 2500 * x, 6750 - 2500 * y)):
                coords = values[axis::2]
                center = (min(coords) + max(coords)) / 2
                assert abs(center - expected) < 1e-7, (center, expected)


def grouped_sites(panels):
    labels = [[t.text for t in plot.findall("text")] for plot in panels]
    assert "Keep  2   /   81.6%" in labels[0]
    assert len(panels[0].findall("path[@stroke-dasharray]")) == 1
    assert len(panels[0].findall("path[@fill='#e1efef']")) == 4
    keys = ["zone", "Quay", "Park", "Hill", "shift", "Dawn", "Noon", "Dusk"]
    palette = ["#026b70", "#535faa", "#ab507a"]
    # The same eighteen measurements must have the same encoding on all six
    # off-diagonal panels, irrespective of the pair of axes displayed.
    expected = [(hue, shape) for hue in palette for shape in ("circle", "square", "triangle") for _ in range(2)]
    for i, repeats in ((1, 1), (2, 6)):
        assert labels[i][:8] == keys
        markers = []
        for path in panels[i].findall("path[@stroke='#ffffff']"):
            if path.get("fill") in palette:
                d = path.get("d")
                shape = "circle" if "C" in d else {3: "square", 2: "triangle"}[d.count("L")]
                markers.append((path.get("fill"), shape))
        assert markers == repeats * expected
    # Every zone contributes six observations to each histogram. Check
    # that its total height is equal to one third of the full stack.
    totals = [[0.0] * 3 for _ in range(3)]
    for path in panels[2].findall("path"):
        if path.get("fill") not in palette or path.get("stroke") is not None:
            continue
        xy = [float(v) for v in re.findall(r"-?\d+(?:\.\d+)?", path.get("d"))]
        if min(xy[1::2]) > 2500:  # skip both keys
            panel = int((xy[0] - 2500) // 11000)
            totals[panel][palette.index(path.get("fill"))] += max(xy[1::2]) - min(xy[1::2])
    for heights in totals:
        assert min(heights) > 0 and max(heights) - min(heights) < 1e-7, heights
    assert [t for t in labels[3] if t.endswith(" ***")] == ["0.96 ***", "0.95 ***", "0.92 ***"]


def profile_panels(panels):
    labels = [[t.text for t in p.findall("text")] for p in panels]
    for i, name in enumerate(("PC2  (33.7%)", "PC3  (19.2%)")):
        assert labels[i][-2:] == ["PC1  (41.7%)", name]
        assert {"Studio", "Hall", "Atrium", "AM", "PM"} <= set(labels[i])
        paths = panels[i].findall("path")
        for tone in ("#026b70", "#535faa", "#ab507a"):
            markers = [p for p in paths if p.get("fill") == tone and p.get("stroke") == "#ffffff"]
            assert len(markers) == 6
            assert sum("C" in p.get("d") for p in markers) == 3
            edge, = [p for p in paths if p.get("stroke") == tone and p.get("fill") == "none"]
            data = edge.get("d")
            assert data.endswith("Z") and data.count("L") > 24
            xy = list(map(float, re.findall(r"-?\d+(?:\.\d+)?", data)))
            assert all(3600 <= x <= 36800 for x in xy[::2])
            assert all(4200 <= y <= 21600 for y in xy[1::2])
    assert labels[2][:3] == ["PC1", "PC2", "PC3"]
    assert labels[2][3::4] == labels[3][:5] == ["Peak", "Bass", "Level", "Noise", "Echo"]
    assert labels[2][4:7] == ["0.31", "−0.17", "0.57"]
    assert {"Other features", "50.6%", "63.4%", "83.5%"} <= set(labels[3])
    # The light track is the full denominator. Check that the actual
    # rectangles agree with the legend and stop at the displayed share.
    rects = panels[3].findall("path")
    assert len(rects) == 24
    for j, percent in enumerate((50.6, 63.4, 83.5)):
        start = (j + 1)*6
        track, *bars = rects[start:start+6]
        assert track.get("fill") == rects[5].get("fill")
        end = 4500.0
        for key, bar in zip(rects[:5], bars, strict=True):
            assert bar.get("fill") == key.get("fill")
            xs = [float(v) for v in re.findall(r"-?\d+(?:\.\d+)?", bar.get("d"))][::2]
            assert math.isclose(min(xs), end)
            end = max(xs)
        assert math.isclose((end-4500)/289, percent, abs_tol=0.05)


def cluster_panels(panels):
    first, quality, second, flow = panels
    coarse = ["0  (n=6)", "1  (n=6)", "2  (n=6)"]
    fine = ["0  (n=5)", "1  (n=2)", "2  (n=5)", "3  (n=6)"]
    for graph, groups, bridges in [(first, coarse, 2), (second, fine, 5)]:
        labels = [t.text for t in graph.findall("text")]
        assert labels[:len(groups)] == groups
        assert labels[-5:] == ["PC2  (36.7%)", "PC1  (62.4%)", "A06", "A07", "A13"]
        assert len(graph.findall("path[@stroke-dasharray]")) == bridges

    # The three boundary points come last within their respective groups.
    # Associate each ID with both the width bar and the purity on its row.
    names = [t for t in quality.findall("text") if re.fullmatch(r"A\d\d", t.text)]
    assert sorted(t.text for t in names) == [f"A{i:02}" for i in range(1, 19)]
    assert [t.text for t in names[5::6]] == ["A06", "A07", "A13"]
    bars = [t for t in quality.findall("path") if t.get("d").startswith("M16540 ") and t.get("fill") != "none"]
    votes = quality.findall("path[@stroke-width='72']")
    assert len(votes) == len(bars) == len(names)
    widths = {}
    for name, bar, vote in zip(names, bars, votes):
        y = float(name.get("y"))
        x0, top, x1, _, _, bottom, _, _ = map(float, re.findall(r"[\d.]+", bar.get("d")))
        left, start, x, end = map(float, re.findall(r"[\d.]+", vote.get("d")))
        assert math.isclose(y, (top + bottom) / 2) and start == end == y
        widths[name.text] = x1 - x0
        if name.text in {"A06", "A13"}:
            assert math.isclose((x - left) / 9700, 3 / 4)
    assert min(widths, key=widths.get) == "A06"
    assert [t.text for t in flow.findall("text")] == ["Reference", "Alternative"] + coarse + fine
    # Two arcs and one vertical side describe a ribbon. At each end its
    # thickness must encode the same number of stations.
    ribbons = [p.get("d") for p in flow.findall("path") if p.get("d").count("C") == 2]
    assert len(ribbons) == 5
    for path, count in zip(ribbons, [5, 1, 1, 5, 6]):
        ys = list(map(float, re.findall(r"[\d.]+", path)))[1::2]
        expected = 12500 * count / 18
        assert math.isclose(ys[-1] - ys[0], expected)
        assert math.isclose(ys[4] - ys[3], expected)


def matrix_panels(panels):
    tree, heat = panels
    sites = ["B01", "B04", "B07", "B02", "B08", "B05", "B03", "B06", "B09"]
    times = ["06:00", "09:00", "18:00", "21:00", "12:00", "15:00"]
    raw = [
        [8, 6, -3, -4, 1, -2], [-2, -1, 7, 8, -3, -2], [-3, -3, -1, 2, 9, 6],
        [9, 5, -4, -4, 0, -2], [-3, -2, 9, 6, -3, 0], [-4, -4, -2, 1, 7, 8],
        [6, 7, -3, -3, -1, -3], [-2, 0, 5, 8, -2, -2], [-5, -3, 0, 1, 8, 7],
    ]
    labels = tree.findall("text")
    assert [t.text for t in labels[1:18:2]] == sites
    assert [t.text for t in labels[:18:2]] == [str(i // 3) for i in range(9)]
    ticks = sorted(labels[18:], key=lambda t: float(t.get("x")))
    assert [t.text for t in ticks] == ["21.8", "16.3", "10.9", "5.45", "0", "Height"]
    assert len(tree.findall("path[@stroke-width='86']")) == 8

    # The row and column trees should terminate at the centers of the
    # labeled cells. Match endpoints independently of branch draw order.
    labels = heat.findall("text")
    assert [t.text for t in labels[:6]] == times
    assert [t.text for t in labels[6:-3:7]] == sites
    assert [t.text for t in labels[-3:]] == ["−8", "0", "8"]
    xs = [float(t.get("x")) for t in labels[:6]]
    ys = [float(t.get("y")) for t in labels[6:-3:7]]
    branches = heat.findall("path[@fill='none']")
    assert len(branches) == 8 + 5
    leaves_x, leaves_y = [], []
    for edge in branches:
        coords = list(map(float, re.findall(r"[\d.]+", edge.get("d"))))
        for x, y in (coords[:2], coords[-2:]):
            if x == 6450:
                leaves_y.append(y)
            if y == 4550:
                leaves_x.append(x)
    for tips, centers in ((leaves_x, xs), (leaves_y, ys)):
        assert len(tips) == len(centers)
        assert all(math.isclose(t, c) for t, c in zip(sorted(tips), centers))

    # Recover every value in input coordinates, including the three
    # nines outside the color scale. Check text, extent and ink separately.
    tiles = [p for p in heat.findall("path") if p.get("fill") != "none"]
    assert len(tiles) == 54 + 9
    for i, name in enumerate(sites):
        for j, time in enumerate(times):
            expected = raw[int(name[1:]) - 1][int(time[:2]) // 3 - 2]
            value = labels[7 + 7 * i + j]
            assert int(value.text.replace("−", "-")) == expected
            assert math.isclose(float(value.get("x")), xs[j])
            assert math.isclose(float(value.get("y")), ys[i])
            tile = tiles[6 * i + j]
            x0, y0, x1, _, _, y1, _, _ = map(float, re.findall(r"[\d.]+", tile.get("d")))
            assert math.isclose((x0 + x1) / 2, xs[j]) and math.isclose((y0 + y1) / 2, ys[i])
            index = sum(abs(expected) >= cut * 8 for cut in (0.1, 0.35, 0.6, 0.85))
            band = 4 + (index if expected > 0 else -index)
            assert tile.get("fill") == tiles[54 + band].get("fill")
            assert value.get("fill") == ("#ffffff" if index >= 3 else "#1e364d")


def som_panels(panels):
    units, components = panels
    hits = [4, 2, 1, 2, 3, 2, 2, 5, 2, 3, 0, 4]
    distances = [40.3, 53.9, 51.8, 37.2, 31.7, 63.6, 72.5, 61.6, 33.1, 62, 49.7, 27.3]
    morning = [-19.3, -8, 8, 11.5, -12.7, -6.5, 2, 14.4, -3, -8.67, 9.06, 22.3]
    evening = [16.5, 8.5, -5, 10.5, 10.3, 4.5, -2.5, -10.6, 0, -12, -10.9, -19.3]
    # All four maps share one layout. In particular, unit 10 must keep
    # its code in the component maps even though no stations map to it.
    for panel, titles, arrays, legend in [
        (units, ["Observations", "Neighbor distances"], [hits, distances], ["0", "5", "0", "72.5"]),
        (components, ["Morning", "Evening"], [morning, evening], ["−20", "0", "20"]),
    ]:
        labels = panel.findall("text")
        assert [t.text for t in labels[50:]] == legend
        cells = [p for p in panel.findall("path") if p.get("d").count("L") == 5]
        assert len(cells) == 24
        for h, values in enumerate(arrays):
            assert labels[25*h].text == titles[h]
            for i, expected in enumerate(values):
                tag, number = labels[1+25*h+2*i:3+25*h+2*i]
                assert tag.text == f"#{i}" and float(number.text.replace("−", "-")) == expected
                hexagon = cells[12*h+i]
                xy = list(map(float, re.findall(r"[\d.]+", hexagon.get("d"))))
                cx, cy = (sum(xy[k::2])/6 for k in range(2))
                assert math.isclose(float(tag.get("x")), cx) and math.isclose(float(number.get("x")), cx)
                assert float(tag.get("y")) < cy < float(number.get("y"))
                row, col = divmod(i, 4)
                assert math.isclose(cx, 9500 + h*19000 + (col - 1.25 - (row % 2)*0.5)*3600)
                assert math.isclose(cy, 1810 + (0.58 + (2-row)*math.sqrt(0.75))*3600)
                if panel is components and abs(expected) >= 20:
                    assert hexagon.get("fill") == "#084b57"


def path_numbers(node):
    return list(map(float, re.findall(r"[-+]?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?", node.get("d"))))


def circle_center(node, radius):
    x, y = path_numbers(node)[:2]
    return x - radius, y


def ordination_panels(panels):
    layout, shepard = panels
    labels = layout.findall("text")
    assert [t.text for t in labels[-7:]] == [
        "PCo 2  (28.3%)", "PCo 1  (43.3%)", "B", "C", "G", "H", "L"
    ]
    horizontal = float(labels[8].get("x")) - float(labels[6].get("x"))
    vertical = (float(labels[3].get("y")) - float(labels[5].get("y"))) / 0.4
    assert math.isclose(horizontal, vertical)
    # Use the actual plotted point separations. Changing the sign of
    # either principal coordinate has no effect on the comparison.
    marks = [t for t in layout.findall("path") if t.get("fill") != "none"][3:]
    groups = [0,0,0,1,2,2,2,2,1,1,1,0]
    points = []
    for mark, group in zip(marks, groups, strict=True):
        assert mark.get("fill") == ["#026b70", "#535faa", "#ab507a"][group]
        x, y = path_numbers(mark)[:2]
        dx, dy = [(1,0),(-0.92,-0.92),(0,-1.36)][group]
        points.append(((x-333*dx)/horizontal,(y-333*dy)/horizontal))
    seats = [23,34,28,37,72,55,65,84,115,145,128,96]
    walk = [17,14,11,15,6,3,2,5,8,4,6,10]
    categories = ["PPPHTTTHHHHP", "010011110101", "110101101111"]
    pairs = []
    for i in range(12):
        for j in range(i+1, 12):
            binary = sum(column[i] != column[j] for column in categories)
            d = (abs(seats[i]-seats[j])/122 + abs(walk[i]-walk[j])/15 + binary)/5
            a = math.dist(points[i],points[j])
            pairs.append((d,a,d-a,chr(65+i)+"–"+chr(65+j)))
    shepard_panel(shepard, pairs, "0.2")


def landmark_panels(panels):
    layout, shepard = panels
    labels = layout.findall("text")
    assert [t.text for t in labels[:2]] == ["Landmarks  (n=6)", "Held out  (n=5)"]
    assert [t.text for t in labels[-7:]] == [
        "PCo 2  (37.7%)", "PCo 1  (62.3%)", "A", "B", "C", "D", "E"
    ]
    scale = (float(labels[7].get("x")) - float(labels[5].get("x")))/10
    assert math.isclose(scale, (float(labels[2].get("y")) - float(labels[4].get("y")))/4)
    circles = layout.findall("path[@fill='#026b70']")[1:]
    squares = layout.findall("path[@fill='#535faa']")[1:]
    anchors = [(0,0),(0,7),(5,0),(11,0),(11,7),(5,7)]
    check = [(3,2.5,0),(4,2.5,6),(2,5.5,1),(9,3,2),(7,5.5,0)]
    assert (len(circles), len(squares)) == (6,5)
    points = [circle_center(p, 333) for p in circles]
    points.extend(tuple(z+0.92*333 for z in path_numbers(p)[:2]) for p in squares)
    floor = anchors + [p[:2] for p in check]
    for i, p in enumerate(floor):
        for j in range(i):
            assert math.isclose(math.dist(p, floor[j]), math.dist(points[i],points[j])/scale)
    pairs = []
    for i, p in enumerate(check):
        for j in range(i+1,len(check)):
            d = math.dist(p,check[j])
            a = math.dist(p[:2],check[j][:2])
            pairs.append((d,a,d-a,chr(65+i)+"–"+chr(65+j)))
    assert math.isclose(math.sqrt(sum(p[2]**2 for p in pairs)/10), 2.108398078128662)
    shepard_panel(shepard, pairs, "0.36")


def shepard_panel(shepard, pairs, stress):
    pairs.sort(key=lambda row: -abs(row[2]))
    peak = max(max(row[:2]) for row in pairs)
    texts = [t.text for t in shepard.findall("text")][-18:]
    assert texts[-2:] == ["Stress", stress]
    for i, (d,a,r,key) in enumerate(pairs[:4]):
        assert texts[4*i] == key
        for value, tag in zip((d,a,r), texts[4*i+1:4*i+4], strict=True):
            assert math.isclose(float(tag.replace("−","-")),value,rel_tol=0.005)
    dots = shepard.findall("path[@fill='#026b70']")
    focus = shepard.findall("path[@fill='#ad461b']")
    assert len(focus) == 1 and len(dots) == len(pairs)-1
    for i, (p, (d,a,_,_)) in enumerate(zip(focus+dots, pairs, strict=True)):
        x,y = circle_center(p,284 if i == 0 else 186)
        assert math.isclose(x,3350+14800*(d/peak+0.04)/1.09)
        assert math.isclose(y,16440-14800*(a/peak+0.04)/1.09)


def gap_panels(panels):
    comparison, original, rotated = panels
    ref = comparison.findall("path[@stroke='#ad461b']")
    points = comparison.findall("path[@fill='#026b70']")
    assert len(ref) == len(points) == 24
    assert [t.text for t in comparison.findall("text") if not t.text.isnumeric()] == ["Original","PCA"]
    for i in range(12):
        a,b = circle_center(points[i],168)
        x,y = circle_center(points[i+12],168)
        assert math.isclose(x-a,19000) and math.isclose(y,b)
    # The two charts have different y scales. Recover each scale from
    # its labelled ticks and inspect both ends of every error bar.
    for panel, k, gaps, errors in [
        (original,2,[-0.2547,0.4768,0.3335,0.4891,0.5385,0.7804],
         [0.1670,0.3310,0.3578,0.3406,0.3616,0.3866]),
        (rotated,1,[-0.2620,-0.4074,-0.9192,-1.0641,-1.2214,-1.1073],
         [0.3117,0.4169,0.5015,0.4785,0.4744,0.4981]),
    ]:
        first, second = panel.findall("text")[:2]
        start = float(first.get("y"))
        slope = (float(second.get("y"))-start)/0.5
        base = float(first.text.replace("−","-"))
        bars = panel.findall("path[@stroke-width='58']")[::3]
        dots = [t for t in panel.findall("path") if t.get("fill") != "none"]
        for i, (bar, dot, gap, error) in enumerate(zip(bars,dots,gaps,errors,strict=True),1):
            assert dot.get("fill") == ("#ad461b" if i == k else "#026b70")
            x, y = circle_center(dot,327 if i == k else 231)
            x0, y0, x1, y1 = path_numbers(bar)
            assert math.isclose(x,x0) and x0 == x1 and math.isclose(y,(y0+y1)/2)
            assert math.isclose(x,3600+(i-0.5)*33200/6)
            assert math.isclose((y-start)/slope+base,gap,abs_tol=0.000051)
            assert math.isclose((y1-y0)/(2*slope),error,abs_tol=0.000051)


def map_comparison_panels(panels, paper):
    pair, curve = panels
    sheet = paper == "isomap"
    n, last = (48, 10) if sheet else (24, 11)
    titles = ["Front view", "Isomap"] if sheet else ["t-SNE", "UMAP"]
    labels = [t.text for t in pair.findall("text")]
    assert labels[:2] == titles
    assert labels[2:] == (["1 to 4", "5 to 8", "9 to 12"] if sheet else ["Morning", "Midday", "Evening"])
    radius = 282 if sheet else 360
    points = []
    for fill, dx, dy in [("#026b70", -1, 0), ("#535faa", .92, .92), ("#ab507a", 0, 1.36)]:
        markers = pair.findall(f"path[@fill='{fill}']")
        assert len(markers) == 2*(n//3)+1
        centers = []
        for dot in markers[:-1]:
            x, y = path_numbers(dot)[:2]
            site = x+dx*radius, y+dy*radius
            panel = len(centers)//(n//3)
            assert abs(site[0] - (9420 + panel*19160)) <= 8150.0001
            assert abs(site[1] - 8500) <= 5900.0001
            centers.append(site)
        points.append(centers)

    links = pair.findall("path[@stroke='#8ea6b0']")
    if sheet:
        assert len(links) == 2*4*11
        # No links from the end of one track to the start of another.
        for index, edge in enumerate(links):
            track, column = divmod(index, 11)
            row = [pt for group in points for pt in group[4*track:4*track+4]]
            xy = path_numbers(edge)
            assert math.dist(xy[:2], row[column]) < 1e-6
            assert math.dist(xy[2:], row[column+1]) < 1e-6
    else:
        assert not links

    labels = [t.text for t in curve.findall("text")]
    assert labels[6:6+last] == [str(i+1) for i in range(last)]
    assert labels[-5:] == ["%", "Neighbors  (k)", "Chance", *titles]
    traces = []
    for stroke in ["#516677", "#026b70", "#b7451b"]:
        key, graph = curve.findall(f"path[@stroke='{stroke}']")
        assert len(path_numbers(key)) == 4
        assert bool(graph.get("stroke-dasharray")) == (stroke == "#516677")
        series = path_numbers(graph)
        xs, ys = series[::2], series[1::2]
        assert len(xs) == len(ys) == last
        assert all(x < t for x, t in zip(xs, xs[1:]))
        assert all(2240 <= y <= 12700 for y in ys)
        traces.append([(12700-y)/(12700-2240) for y in ys])
    chance, first, second = traces
    for k, p in enumerate(chance, 1):
        assert math.isclose(p, k/(n-1))
    totals = [(4, 95, 158)] if sheet else [(1, 20, 11), (7, 162, 162)]
    for k, a, b in totals:
        assert math.isclose(first[k-1], a/(n*k))
        assert math.isclose(second[k-1], b/(n*k))


def neighborhood_panels(panels):
    maps, ranks = panels
    labels = [t.text for t in maps.findall("text")]
    assert labels[:2] == ["Walking distance", "Straight line"]
    assert labels[-4:] == ["Kept  2", "Lost  2", "Gained  2", "Station"]
    centers = maps.findall("path[@stroke='#1e364d']")
    assert len(centers) == 3
    callouts = maps.findall("path[@stroke='#7b96a4']")
    assert len(callouts) == 12
    for i in range(2):
        names = labels[2+6*i:8+6*i]
        assert set(names) == set("ABCDGH")
        dots = {key: path_numbers(edge)[2:] for key, edge in zip(names, callouts[6*i:6*i+6])}
        origin = circle_center(centers[i], 502)
        # Leaders end on the same points as the links from the station.
        for stroke, keys in [("#026b70", "AB"), ("#b7451b", "CD"), ("#4b57a6", "GH")]:
            links = [path_numbers(p) for p in maps.findall(f"path[@stroke='{stroke}']")]
            local = [xy for xy in links if math.dist(xy[:2], origin) < 1e-6]
            expected = keys if keys == "AB" or keys == ("CD", "GH")[i] else ""
            assert len(local) == len(expected)
            for key in expected:
                assert any(math.dist(xy[2:], dots[key]) < 1e-6 for xy in local)
    labels = [t.text for t in ranks.findall("text")]
    assert labels[5:29] == [
        "A", "1", "1", "Kept", "B", "2", "3", "Kept", "C", "3", "6", "Lost",
        "D", "4", "8", "Lost", "G", "10", "2", "Gained", "H", "9", "4", "Gained"
    ]
    assert labels[-10:] == [str(i) for i in range(1, 11)]
    for color, changes in [("#026b70", [1]), ("#b7451b", [3, 4]), ("#4b57a6", [-8, -5])]:
        lines = ranks.findall(f"path[@stroke='{color}'][@fill='none']")
        assert len(lines) == len(changes)
        for edge, diff in zip(lines, changes):
            x, y, u, v = path_numbers(edge)
            assert y == v and math.isclose((u-x)/1978, diff)


def procrustes_panels(panels):
    trials, fitted = panels
    assert len(trials.findall("path[@stroke='#8ea6b0']")) == 36
    assert [t.text for t in trials.findall("text")][:2] == ["Seed 13", "Seed 29"]
    labels = [t.text for t in fitted.findall("text")]
    assert labels[6:] == [
        "L", "Yes", "0.692", "C", "Yes", "0.641", "J", "Yes", "0.611",
        "D", "Yes", "0.583", "E", "Yes", "0.579", "RMSE  (fit)", "0.432"
    ]
    # The highlighted displacement joins the hollow and filled markers.
    link, reference = fitted.findall("path[@stroke='#b7451b']")
    aligned, longest = fitted.findall("path[@fill='#b7451b']")
    endpoints = path_numbers(link)
    assert math.dist(endpoints[:2], circle_center(reference, 338)) < 1e-6
    assert math.dist(endpoints[2:], circle_center(aligned, 338*.64)) < 1e-6
    links = fitted.findall("path[@stroke='#516677']") + [link]
    distances = [math.dist(path_numbers(t)[:2], path_numbers(t)[2:]) for t in links]
    assert len(distances) == 18 and max(distances) == distances[-1]
    bars = [longest] + fitted.findall("path[@fill='#bdced6']")
    assert len(bars) == 5
    for bar, dist in zip(bars, sorted(distances, reverse=True)):
        a, _, b, _ = path_numbers(bar)[:4]
        assert math.isclose((b-a)/16290, dist/max(distances))


def rendered(binary, renderer, folder):
    from pypdf import PdfReader

    for name, title in [
        ("main", "速さから停止距離を読む"),
        ("groups", "植物の乾燥重量を比べる"),
        ("series", "ヒューロン湖の水位を予測する"),
        ("pcatools", "七つの測定値から地点の違いを読む"),
        ("pcatools_groups", "地点と時間帯の違いを見分ける"),
        ("pcatools_profile", "部屋の響きを三つの主成分で比べる"),
        ("pcatools_clusters", "通行量から地点を分ける"),
        ("clustered_matrix", "人通りが増えたのは何時か"),
        ("som", "自転車が集まるのは朝か夕方か"),
        ("ordination", "図で近い二館は本当に似ているか"),
        ("landmarks", "床の点だけで高さは分かるか"),
        ("gap", "比べる相手で群数はどう変わるか"),
        ("isomap", "丸めた紙を点の位置から広げる"),
        ("embeddings", "同じ三つの群でも、隣の駅は同じか"),
        ("neighborhoods", "川向こうの店へは歩いて何メートルか"),
        ("procrustes", "向きの違いを除くと何が残るか"),
        ("pcatools_files", "第 3 主成分で見分ける二つの地点"),
    ]:
        src = EXAMPLES / f"{name}.yu"
        pdf = folder / f"{name}.pdf"
        subprocess.run([binary, "-o", pdf, src], check=True, timeout=120)
        pages = PdfReader(pdf).pages
        npages, nfigures = {
            "pcatools": (2, 5), "pcatools_groups": (2, 4), "pcatools_profile": (2, 4),
            "pcatools_clusters": (2, 4), "clustered_matrix": (1, 2), "som": (1, 2),
            "ordination": (1, 2), "landmarks": (1, 2),
            "isomap": (1, 2), "embeddings": (1, 2), "neighborhoods": (1, 2),
            "procrustes": (1, 2),
        }.get(name, (1, 3))
        assert len(pages) == npages, (name, len(pages))
        text = "\n".join(page.extract_text() for page in pages)
        assert title in text and all(f"図 {i}" in text for i in range(1, nfigures + 1)), text
        panels = pictures(renderer, src, folder)
        assert len(panels) == nfigures, name
        for graph in panels:
            assert graph.findall("path")
            assert graph.findall("text")
            _, _, w, h = map(float, graph.get("viewBox").split())
            for label in graph.findall("text"):
                assert 0 <= float(label.get("x")) <= w
                assert 0 <= float(label.get("y")) <= h
                if name in ("main", "groups", "series", "clustered_matrix", "gap"):
                    assert len(label.text) <= 8, label.text
        if name == "main":
            for panel in panels:
                assert len(panel.findall("path[@fill='#006b6f']")) == 50
            assert len(panels[0].findall("path[@fill='#cfe7e8']")) == 1
            assert len(panels[2].findall("path[@stroke-dasharray]")) == 1
        if name == "groups":
            assert len(panels[0].findall("path[@fill='#ffffff']")) == 2
            assert len(panels[1].findall("path[@fill='#006b6f']")) == 3
            # Every pair contributes one mean difference and one interval.
            assert len(panels[2].findall("path[@fill='#006b6f']")) == 3
            labels = [t.text for t in panels[2].findall("text")]
            assert [t for t in labels if "処置" in t] == ["対照−処置1", "対照−処置2", "処置1−処置2"]
        if name == "series":
            assert all(len(p.findall("path[@stroke-dasharray]")) == 2 for p in panels[:2])
            assert len(panels[2].findall("path[@fill='#cfe7e8']")) == 1
            labels = [t.text for t in panels[2].findall("text")]
            assert "1" in labels and "0" not in labels, labels
        if name == "pcatools_files":
            projected_sites(panels)
        if name == "pcatools_groups":
            grouped_sites(panels)
        if name == "pcatools_profile":
            profile_panels(panels)
        if name == "pcatools_clusters":
            cluster_panels(panels)
        if name == "clustered_matrix":
            matrix_panels(panels)
        if name == "som":
            som_panels(panels)
        if name == "ordination":
            ordination_panels(panels)
        if name == "landmarks":
            landmark_panels(panels)
        if name == "gap":
            gap_panels(panels)
        if name in ("isomap", "embeddings"):
            map_comparison_panels(panels, name)
        if name == "neighborhoods":
            neighborhood_panels(panels)
        if name == "procrustes":
            procrustes_panels(panels)
        if name == "pcatools":
            labels = [[t.text for t in g.findall("text")] for g in panels]
            assert "Cumulative  (%)" in labels[0] and "44.7%" in labels[0]
            assert {"A", "B", "A1", "B4", "width", "PC2  (34.9%)"} <= set(labels[1])
            assert labels[2][-5:] == ["level", "angle", "rate", "drift", "delay"]
            assert labels[3] == ["PC1  (44.7%)", "PC2  (34.9%)", "PC3  (15.1%)"]
            assert len(panels[4].findall("path")) == 12
            assert labels[4][:4] == ["hour", "temp", "depth", "speed"]
            assert [t for t in labels[4] if t.endswith(" *")] == ["0.92 *", "0.97 *", "0.89 *"]
        print(f"{name}: {npages} PDF page(s), {nfigures} checked SVG panels")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--math-pdf", type=Path, help="Also check PDF and HTML output with pypdf")
    args = parser.parse_args()
    cli = args.binary.resolve()
    methods(cli)
    if args.math_pdf:
        with tempfile.TemporaryDirectory() as tmp:
            rendered(cli, args.math_pdf.resolve(), Path(tmp))
