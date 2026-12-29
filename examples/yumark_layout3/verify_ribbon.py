"""Read the three OBJ variants with Blender. Work in a new background scene."""

import sys
from pathlib import Path

import bmesh
import bpy
from mathutils import Vector


def inspect(path, pull):
    # Keep the order in the file to measure ring centres independently
    # of the importer's vertex order.
    raw = []
    for line in path.read_text().splitlines():
        if line.startswith("v "):
            x, y, z = map(float, line.split()[1:])
            raw.append(Vector((x, -z, y)) * 1000)
    if len(raw) != 31 * 12:
        raise ValueError(f"{path}: expected 31 rings of 12 points")

    old = set(bpy.context.scene.objects)
    bpy.ops.wm.obj_import(filepath=str(path), forward_axis="NEGATIVE_Z", up_axis="Y")
    (obj,) = set(bpy.context.scene.objects) - old
    mesh = bmesh.new()
    try:
        mesh.from_mesh(obj.data)
        mesh.transform(obj.matrix_world)
        mesh.normal_update()
        if (len(mesh.verts), len(mesh.faces)) != (372, 362):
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
        for actual, xyz in zip(centres[::6], marks, strict=True):
            expected = Vector(xyz).lerp(target * (-xyz[2] / 100), pull)
            if (actual - expected).length > 0.001:
                raise ValueError(f"{path}: wrong centre at drawing row {-xyz[2]}")
        deviation = max(p.cross(target).length / target.length for p in centres)
        print(f"{path.name}: {error:.6g} mm round trip, {deviation:.6g} mm from chord")
        return deviation
    finally:
        mesh.free()


if __name__ == "__main__":
    if not bpy.app.background or bpy.data.filepath:
        raise RuntimeError("Use a fresh background Blender process")
    loose, eased, taut = (
        inspect(Path(p).resolve(), amount)
        for p, amount in zip(
            sys.argv[sys.argv.index("--") + 1 :], (0.0, 0.8, 1.0), strict=True
        )
    )
    if not (loose > eased > 0.001 > taut):
        raise ValueError("Expected progressively straighter ribbons")
