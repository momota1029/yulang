"""Read the three OBJ variants with Blender. Work in a new background scene."""

import sys
from itertools import pairwise
from pathlib import Path

import bmesh
import bpy
from mathutils import Vector


def kept_rings(path, raw, original):
    """Recover every kept ring, then measure the omitted samples column by column."""
    rings = [original[i : i + 12] for i in range(0, len(original), 12)]
    kept = [rings.index(raw[i : i + 12]) for i in range(0, len(raw), 12)]
    if kept != sorted(set(kept)) or not set(range(0, 31, 6)).issubset(kept):
        raise ValueError(f"{path}: a drawing mark is absent or out of order")
    if len(kept) >= len(rings):
        raise ValueError(f"{path}: expected fewer rings")
    worst = 0.0
    for a, b in pairwise(kept):
        for i in range(a + 1, b):
            u = (i - a) / (b - a)
            for j, point in enumerate(rings[i]):
                restored = rings[a][j].lerp(rings[b][j], u)
                worst = max(worst, (point - restored).length)
    if worst > 0.25001:
        raise ValueError(f"{path}: {worst} mm exceeds the drawing tolerance")
    print(f"{path.name}: {len(kept)} rings, {worst:.6g} mm maximum sample error")
    return kept


def inspect(path, pull, original=None):
    # Keep the order in the file to measure ring centres independently
    # of the importer's vertex order.
    raw = []
    for line in path.read_text().splitlines():
        if line.startswith("v "):
            x, y, z = map(float, line.split()[1:])
            raw.append(Vector((x, -z, y)) * 1000)
    if original is None:
        if len(raw) != 31 * 12:
            raise ValueError(f"{path}: expected 31 rings of 12 points")
        kept = list(range(31))
    else:
        kept = kept_rings(path, raw, original)

    old = set(bpy.context.scene.objects)
    bpy.ops.wm.obj_import(filepath=str(path), forward_axis="NEGATIVE_Z", up_axis="Y")
    (obj,) = set(bpy.context.scene.objects) - old
    mesh = bmesh.new()
    try:
        mesh.from_mesh(obj.data)
        mesh.transform(obj.matrix_world)
        mesh.normal_update()
        count = 12 * len(kept)
        if (len(mesh.verts), len(mesh.faces)) != (count, count - 12 + 2):
            raise ValueError(f"{path}: vertex or face count")
        if any(not (e.is_manifold and e.is_contiguous) for e in mesh.edges):
            raise ValueError(f"{path}: boundary or inconsistent winding")
        if mesh.calc_volume(signed=True) <= 0 or any(
            f.calc_area() <= 0 for f in mesh.faces
        ):
            raise ValueError(f"{path}: inward or degenerate mesh")
        points = [v.co * 1000 for v in mesh.verts]
        error = max(min((p - q).length for q in points) for p in raw)
        if error > 0.001:
            raise ValueError(f"{path}: coordinate error {error} mm")
        centres = [sum(raw[i : i + 12], Vector()) / 12 for i in range(0, len(raw), 12)]
        target = Vector((12, 16, -100))
        # Read all six authored stations, independently of the fitter.
        marks = [
            (0, 0, 0),
            (2, -1, -12),
            (15, 3, -36),
            (3, 10, -59),
            (24, 12, -82),
            (12, 16, -100),
        ]
        for i, xyz in enumerate(marks):
            actual = centres[kept.index(i * 6)]
            expected = Vector(xyz).lerp(target * (-xyz[2] / 100), pull)
            if (actual - expected).length > 0.001:
                raise ValueError(f"{path}: wrong centre at drawing row {-xyz[2]}")
        deviation = max(p.cross(target).length / target.length for p in centres)
        print(f"{path.name}: {error:.6g} mm round trip, {deviation:.6g} mm from chord")
        return deviation, raw
    finally:
        mesh.free()


if __name__ == "__main__":
    if not bpy.app.background or bpy.data.filepath:
        raise RuntimeError("Use a fresh background Blender process")
    paths = [Path(p).resolve() for p in sys.argv[sys.argv.index("--") + 1 :]]
    if len(paths) not in (3, 6):
        raise ValueError(
            "Pass loose, eased and taut OBJ paths, then optionally their drafts"
        )
    amounts = (0.0, 0.8, 1.0)
    full = [inspect(p, amt) for p, amt in zip(paths[:3], amounts, strict=True)]
    loose, eased, taut = (d for d, _ in full)
    if not (loose > eased > 0.001 > taut):
        raise ValueError("Expected progressively straighter ribbons")
    if len(paths) == 6:
        for p, amt, (_, original) in zip(paths[3:], amounts, full, strict=True):
            inspect(p, amt, original)
