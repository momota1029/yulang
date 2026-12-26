#!/usr/bin/env python3
"""Compare YuMark group outlines with grid or an installed PCAtools layer."""

import argparse
import json
import math
from pathlib import Path
import random
import subprocess

# Coordinates are in a 400 by 240 panel in drawing units, with y down.
# An interior point and a repeated vertex affect the mean, not the hull.
SIZE = (400.0, 240.0)
CLOUD = [(40, 50), (325, 65), (295, 190), (45, 160), (160, 105), (40, 50)]
ASYMMETRIC = [(196, 20), (225, 177), (50, 128), (354, 103), (138, 220)]
CASES = [(CLOUD, shape, opened, 0.05, 0.1)
         for shape in (0, 0.5, 1, 1.5, 2) for opened in (False, True)] + [
    ([(160, 130)], 0.5, False, 0.05, 0.1),
    ([(160, 130)] * 3, 1, True, 0.0, 0.08),
    ([(40, 160), (310, 80)], 0.7, False, 0.07, 0.12),
    ([(40, 160), (100, 160), (260, 160), (310, 160)], 0.9, True, 0.01, 0.09),
    ([(180, 10), (180, 185), (180, 90), (180, 150)], 0.45, True, 0.04, 0.06),
    ([(60, 190), (320, 190), (320, 20), (60, 20)], 0.5, False, 0.0, 0.1),
    ([(v, v) for v in (10, 20, 30, 40, 50)], 0.5, False, 0.05, 0.1),
    ([(20, 150), (250, 182), (205, 50), (330, 89), (216, 93)], 0.5, False, 0.05, 0.1),
    (ASYMMETRIC, 1.7, False, 0.08, 0.1),
    ([(51, 30), (112, 34), (155, 50), (314, 74), (201, 184), (46, 165)], 0.3, False, 0, 0.1),
    (ASYMMETRIC, 0.5, True, 0.05, 0.1),
    (ASYMMETRIC[::-1] + [(196, 20)]*4, 1.7, True, 0.08, 0.1),
    ([(380, 120), (210, 204), (30, 120), (210, 36)], 1.0, True, 0.04, 0.1),
    ([(24, 158), (192, 228), (300, 155), (320, 68), (128, 12)], 0.75, True, 0.02, 0.1),
]
DEFAULTS = (0.5, False, 0.05, 0.1)

# Rebuild the normalized controls using R's convex hull, then let grid
# generate the curve. The reference does not evaluate any package source.
REFERENCE = r"""
library(grid)
pdf(NULL, width=20, height=12)
options(digits=16)
draw <- function(x, y, s, opened, margin, spread) {
    z <- cbind(x / 400, 1 - y / 240)
    m <- colMeans(z)
    u <- z[chull(z), , drop=FALSE]
    if (nrow(u) == 1) {
        u <- sweep(spread * rbind(c(0,1),c(1,0),c(0,-1),c(-1,0)), 2, m, "+")
    } else if (nrow(u) == 2) {
        diff <- u[1,] - u[2,]
        off <- c(-diff[2],diff[1]) * spread / sqrt(sum(diff^2))
        u <- rbind(u[1,], m+off, u[2,], m-off)
    }
    radial <- sweep(u, 2, m)
    pad <- margin * 240 * radial / sqrt(rowSums(radial^2))
    xs <- u[,1]*400 + pad[,1]
    ys <- (1-u[,2])*240 - pad[,2]
    cat(xs, "\n")
    cat(ys, "\n")
    g <- xsplineGrob(xs/400, 1-ys/240, shape=s-1, open=opened)
    p <- xsplinePoints(g)
    cat(400*convertX(p$x, "npc", valueOnly=TRUE), "\n")
    cat(240*(1-convertY(p$y, "npc", valueOnly=TRUE)), "\n")
}
"""


PCATOOLS = r"""
suppressPackageStartupMessages(library(PCAtools))
library(grid)
pdf(NULL, width=20, height=12)
options(digits=16)
draw <- function(x, y, s, opened, margin, spread, controls.only=FALSE) {
    samples <- data.frame(x=x, y=240-y)
    layer <- if (s == 0.5 && !opened && margin == 0.05 && spread == 0.1) {
        PCAtools::geom_encircle()
    } else {
        PCAtools::geom_encircle(s_shape=s, s_open=opened, expand=margin, spread=spread)
    }
    plot <- ggplot(samples, aes(x, y)) +
        scale_x_continuous(limits=c(0,400), expand=c(0,0)) +
        scale_y_continuous(limits=c(0,240), expand=c(0,0)) + layer
    b <- ggplot_build(plot)
    g <- PCAtools::GeomEncircle$draw_group(b$data[[1]], b$layout$panel_params[[1]], b$layout$coord)
    if (controls.only) {
        return(cbind(400*convertX(g$x, "npc", valueOnly=TRUE),
                     240*(1-convertY(g$y, "npc", valueOnly=TRUE))))
    }
    for (item in list(g, xsplinePoints(g))) {
        cat(400*convertX(item$x, "npc", valueOnly=TRUE), "\n")
        cat(240*(1-convertY(item$y, "npc", valueOnly=TRUE)), "\n")
    }
}
"""


def references(rscript, use_package):
    source = [PCATOOLS if use_package else REFERENCE]
    for points, shape, opened, expand, spread in CASES:
        x, y = (",".join(map(str, axis)) for axis in zip(*points))
        source.append(f"draw(c({x}),c({y}),{shape},{str(opened).upper()},{expand},{spread})")
    output = subprocess.check_output([rscript, "--vanilla", "-e", "\n".join(source)],
                                     text=True, timeout=60)
    return [list(map(float, line.split())) for line in output.splitlines()]


def run(cli, write_yu, name, program):
    if write_yu:
        write_yu.mkdir(parents=True, exist_ok=True)
        (write_yu / f"{name}.yu").write_text(program, encoding="utf-8")
    output = subprocess.check_output([cli, "run"], input=program, text=True, timeout=240)
    return [item for line in output.splitlines() for item in json.loads(line)]


def outlines(cli, write_yu):
    source = [r"""
use std::mark::drawing::*
use std::mark::pcatools::*
my panel = pt 400 240
my coordinates (ps:list point) = [ps.map(\p -> p.x),ps.map(\p -> p.y)]
my trace spec points =
    my control = encircle_controls panel points spec
    my steps = (encircle_path panel points spec).steps
    my vertices = steps.fold []: \out s -> out+s.points
    coordinates(control)+coordinates(vertices)
"""]
    for points, shape, opened, expand, spread in CASES:
        dots = ",".join(f"pt {x} {y}" for x, y in points)
        opts = f"s_shape={shape},s_open={str(opened).lower()},expand={expand},spread={spread}"
        layer = "geom_encircle {}" if (shape, opened, expand, spread) == DEFAULTS else f"geom_encircle({opts})"
        source.append(f"say: trace ({layer}) [{dots}]")
    return run(cli, write_yu, "encircle", "\n".join(source) + "\n")


def controls_match(ref, yu, opened):
    # Closed curves can start at any of the vertices. Enforce the
    # same orientation in both cases and the same gap for open paths.
    if len(ref) != len(yu) or not ref:
        return False
    for i in range(1 if opened else len(ref)):
        if all(math.isclose(a, b, rel_tol=1e-12, abs_tol=1e-10)
               for p, q in zip(ref, yu[i:] + yu[:i], strict=True)
               for a, b in zip(p, q, strict=True)):
            return True
    return False


def distance(x, y, start, end):
    ax, ay = start
    dx, dy = end[0] - ax, end[1] - ay
    t = ((x - ax)*dx + (y - ay)*dy) / (dx*dx + dy*dy) if dx or dy else 0
    u = max(0, min(t, 1))
    return math.hypot(x - ax - u*dx, y - ay - u*dy)


def deviation(a, b, opened):
    path = b if opened else b + b[:1]
    edges = list(zip(path, path[1:]))
    return max(min(distance(x, y, p, q) for p, q in edges) for x, y in a)


def hull_order(args):
    # No margin or spline: check the exact order, including the first
    # vertex. Repeated observations can affect the rendering in R.
    rng = random.Random(26012026)
    clouds = [[[rng.randrange(10, 391), rng.randrange(5, 235)] for _ in range(4+i % 16)]
              for i in range(128)]
    for i, cloud in enumerate(clouds):
        cloud.extend([cloud[0]]*(i % 6))
    source = [r"""
use std::mark::pcatools::*
use std::mark::drawing::*
my layer = geom_encircle(s_shape=1,s_open=true,expand=0)
my trace (ps: list (list float)) =
    my dots = ps.map: \p -> pt p[0] p[1]
    (layer.encircle_controls (pt 400 240) dots).map: \p -> [p.x,p.y]
"""]
    for i in range(0, len(clouds), 16):
        source.append(f"say: ({json.dumps(clouds[i:i+16])}).map trace")
    got = run(args.cli, args.write_yu, "hull_order", "\n".join(source) + "\n")

    reference = (PCATOOLS if args.pcatools else "") + r"""
ordered <- function(p) p[chull(p[,1]/400, 1-p[,2]/240),,drop=FALSE]
for (s in readLines("stdin")) {
    p <- matrix(scan(text=s, quiet=TRUE), ncol=2, byrow=TRUE)
    hull <- ordered(unique(p))
    raw <- if (exists("draw", mode="function")) {
        draw(p[,1],p[,2],1,TRUE,0,0.1,controls.only=TRUE)
    } else ordered(p)
    cat(nrow(hull), t(hull), t(raw), "\n")
}
"""
    rows = "".join(" ".join(str(v) for pt in c for v in pt) + "\n" for c in clouds)
    output = subprocess.check_output([args.rscript, "--vanilla", "-e", reference],
                                     input=rows, text=True, timeout=300)
    repeated = []
    assert len(got) == len(clouds)
    for i, (line, yu) in enumerate(zip(output.splitlines(), got, strict=True)):
        size, *xy = map(float, line.split())
        points = list(zip(xy[::2], xy[1::2], strict=True))
        hull, raw = points[:int(size)], points[int(size):]
        assert controls_match(hull, yu, True), (i, hull, yu)
        if not controls_match(raw, yu, True):
            # Some R releases repeat a hull vertex for identical input
            # points. Report these differences separately, and still
            # require the same distinct coordinates in clockwise order.
            unique = list(dict.fromkeys(raw))
            assert len(unique) < len(raw) and controls_match(unique, yu, False), (i, raw, yu)
            repeated.append(i)
    print(f"{len(got)} ordered hulls matched chull on unique points")
    print(f"{len(repeated)} differences on raw inputs with repeated vertices: {repeated}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli")
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path, help="save the inputs for Wasm replay")
    parser.add_argument("--hulls", action="store_true", help="also compare 128 open paths, including duplicates")
    parser.add_argument("--pcatools", action="store_true",
                        help="take both controls and curves directly from PCAtools 2.26.0")
    args = parser.parse_args()
    expected = references(args.rscript, args.pcatools)
    actual = outlines(args.cli, args.write_yu)
    assert len(expected) == len(actual) == len(CASES)*4
    for i, (_, shape, opened, _, _) in enumerate(CASES):
        start = i*4
        controls = list(zip(*expected[start:start+2], strict=True))
        vertices = list(zip(*actual[start:start+2], strict=True))
        assert controls_match(controls, vertices, opened), (i, controls, vertices)
        ref = list(zip(*expected[start+2:start+4], strict=True))
        yu = list(zip(*actual[start+2:start+4], strict=True))
        error = max(deviation(ref, yu, opened), deviation(yu, ref, opened)) / max(SIZE)
        print(f"{i:2}: shape {shape} open {opened}, relative deviation {error:.7f}")
        assert error < 0.0005, (i, error)
    reference = "PCAtools" if args.pcatools else "chull and grid"
    print(f"{len(CASES)} group outlines matched {reference}")
    if args.hulls:
        hull_order(args)


if __name__ == "__main__":
    main()
