"""Reopen the saved scene and the GLB independently and check the sampled hair."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

import bpy
from mathutils import Matrix, Vector
from mathutils.bvhtree import BVHTree
from mathutils.kdtree import KDTree

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from measure_hair import report
from sweep_mesh import read_hair, surface_points


def check(test, message):
    if not test:
        raise ValueError(message)


def frame_error(found, expected):
    return max((a - b).length for a, b in zip(found.col, expected.col))


def geometry(obj, expected, head):
    """Match positions without relying on vertex order or UV seam splits."""
    search = KDTree(len(expected))
    for i, p in enumerate(expected):
        search.insert(p, i)
    search.balance()
    relative = head.matrix_world.inverted() @ obj.matrix_world
    verts = [(relative @ v.co) * 1000 for v in obj.data.vertices]
    matched = [search.find(v) for v in verts]
    ids = [i for _, i, _ in matched]
    error = max(distance for _, _, distance in matched)
    check(error < 0.001 and len(set(ids)) == len(expected), f"{obj.name}: vertices ({error} mm)")
    # Weld the duplicate UV and normal seams of the imported GLB logically.
    faces = [tuple(ids[v] for v in f.vertices) for f in obj.data.polygons]
    edges = Counter((a, b) for f in faces for a, b in zip(f, f[1:] + f[:1]))
    check(all(a != b and n == 1 and edges[b, a] == 1 for (a, b), n in edges.items()),
          f"{obj.name}: open, nonmanifold or inconsistently wound edge")
    check(len(expected) - len(edges) // 2 + len(faces) == 2, f"{obj.name}: topology")
    points = [None] * len(expected)
    for index, vertex in zip(ids, verts):
        points[index] = vertex
    return points, faces, error


def verify(data, kind, track):
    scene = bpy.context.scene
    scene.frame_set(0)
    bpy.context.view_layer.update()
    head = scene.objects["Head"]
    locks = {k["name"]: k for k in data["locks"]}
    expected = {"Surface", *locks}
    check({o.name for o in head.children} == expected, "Unexpected children")
    points = surface_points(data["head"])
    skin = scene.objects["Surface"]
    points, faces, error = geometry(skin, points, head)
    surface = BVHTree.FromPolygons(points, faces)
    check(surface.find_nearest(points[0])[1].z > 0, "Inverted surface")
    local = {"Surface": Matrix.Identity(4)}
    contacts = {}
    meshes = {}
    roots = {}
    bands = defaultdict(list)
    for name, lock in locks.items():
        obj = scene.objects[name]
        rows = lock["sections"]
        check(obj["layout_path"] == name and obj["section_count"] == len(rows), name)
        check(abs(obj["length_mm"] - lock["length"]) < 0.001, name)
        if kind == "blend":
            check(all(k in obj.vertex_groups for k in ("Root", "Tip")), name)
            check("Flow" in obj.data.uv_layers, f"{name}: UV")
        root = rows[0]
        pose = Matrix(root["basis"]).transposed().to_4x4()
        pose.translation = Vector(root["center"]) / 1000
        local[name] = pose
        coords = [p for row in rows for p in row["rim"]]
        coords, faces, delta = geometry(obj, coords, head)
        error = max(error, delta)
        # Each contact must involve the intentionally embedded root region.
        mesh = meshes[name] = BVHTree.FromPolygons(coords, faces)
        bands[(name.rpartition("/")[0], lock["polar"])].append(lock)
        n = data["sides"]
        roots[name] = {i for i, f in enumerate(faces) if min(f) < n <= max(f) < 2 * n}
        hits = [i for i, _ in mesh.overlap(surface)]
        check(hits, f"{name}: detached")
        last = max(max(faces[i]) // n for i in hits)
        check(4 * last <= len(rows) - 1, f"{name}: surface contact through section {last}")
        contacts[name] = last
        # The root cap should face away from the tip.
        normal = mesh.find_nearest(root["center"])[1]
        check(normal.dot(Vector(root["basis"][2])) < -0.999, f"{name}: inverted cap")
    # Adjacent locks are allowed to blend. Report the actual surface contacts
    # separately from the projection of their first rings.
    gaps = []
    for band in bands.values():
        band.sort(key=lambda k: k["azimuth"])
        for left, right in zip(band, band[1:]):
            a, b = left["name"], right["name"]
            if not any(i in roots[a] and j in roots[b]
                       for i, j in meshes[a].overlap(meshes[b])):
                gaps.append((a, b))
    print(kind, "pairs without first-strip contact", gaps)
    location = Vector((0, 0, 0.001 * (max(data["head"]["radii"]) + 8)))
    frames = track["frames"] if track else []
    keys = frames + frames[:1] if frames else [None]
    for i, key in enumerate(keys):
        scene.frame_set(i)
        target = Matrix(key["basis"]).transposed() if key else Matrix.Identity(3)
        check(frame_error(head.matrix_world.to_3x3(), target) < 1e-5, f"head at {i}")
        check((head.matrix_world.translation - location).length < 1e-6, f"position at {i}")
        inv = head.matrix_world.inverted()
        for name, pose in local.items():
            observed = inv @ scene.objects[name].matrix_world
            check(frame_error(observed.to_3x3(), pose.to_3x3()) < 1e-5, f"{name}: axes at {i}")
            check((observed.translation - pose.translation).length < 1e-6, f"{name}: pivot at {i}")
    print(f"{kind}: {len(locks)} locks, {len(keys)} poses, max error {error:.6f} mm, "
          f"last contact at ring {max(contacts.values())}")


def main(source, out, motion):
    if not bpy.app.background or bpy.data.filepath:
        raise RuntimeError("Use blender -b --factory-startup for verification")
    data = read_hair(source)
    result = report(data)
    worst = result["worst"]
    print("measurements", worst)
    check(worst["outside_radius"] > 1, "Unverified support clearance")
    check(worst["normal_deg"] < 90, "Normal discontinuity")
    track = json.loads(motion.read_text())["motion"] if motion else None
    bpy.ops.wm.open_mainfile(filepath=str(out / "hair.blend"), use_scripts=False)
    verify(data, "blend", track)
    bpy.ops.wm.read_factory_settings(use_empty=True)
    if track:
        bpy.context.scene.render.fps = track["fps"]
    bpy.ops.import_scene.gltf(filepath=str(out / "hair.glb"))
    verify(data, "glb", track)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--motion", type=Path)
    args = parser.parse_args(sys.argv[sys.argv.index("--") + 1:])
    main(args.source.resolve(), args.out.resolve(), args.motion)
