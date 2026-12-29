"""Read the saved Blender and GLB files in a new Blender background process."""

import json
from itertools import combinations, product
from pathlib import Path
import sys

import bpy
from mathutils import Matrix, Vector

# Comparison in mm after the Blender and glTF single-precision transforms.
TOL = 0.001


def compare(label, found, expected, tolerance=TOL):
    if not all(abs(x - y) <= tolerance for x, y in zip(found, expected, strict=True)):
        raise ValueError(f"{label}: measured {tuple(found)}, expected {expected}")


def bounds(vectors):
    axes = list(zip(*vectors))
    return [min(axis) for axis in axes], [max(axis) for axis in axes]


def compare_basis(label, transform, expected):
    axes = list(transform.to_3x3().col)
    for i, (a, b) in enumerate(zip(axes, expected, strict=True)):
        compare(f"{label} axis {i}", a, b, 1e-5)
    return axes


def separated(vertices_a, vertices_b, axes_a, axes_b):
    # Project the measured corners directly, independently of Yuami's
    # center/radius computation. Parallel edges need no extra plane.
    directions = axes_a + axes_b + [a.cross(b) for a, b in product(axes_a, axes_b)]
    for axis in directions:
        if axis.length < 1e-6:
            continue
        unit = axis.normalized()
        a = [v.dot(unit) for v in vertices_a]
        b = [v.dot(unit) for v in vertices_b]
        if min(max(a), max(b)) - max(min(a), min(b)) <= TOL:
            return True
    return False


def check_boxes(boxes, label, expected):
    lo, hi = bounds(p for ends in boxes.values() for p in ends[:2])
    compare(label + " min", lo, expected["lo"])
    compare(label + " max", hi, expected["hi"])
    skipped = 0
    for (i, (a, b, va, aa)), (j, (c, d, vb, ab)) in combinations(boxes.items(), 2):
        overlap = [min(v, y) - max(u, x) for u, v, x, y in zip(a, b, c, d)]
        if min(overlap) > TOL:
            if not separated(va, vb, aa, ab):
                raise ValueError(f"{label}: {i} intersects {j}, bounds overlap by {overlap} mm")
            skipped += 1
    return skipped


def verify(model, kind):
    key = model["id"]
    scene = bpy.context.scene
    inverse = scene.objects[key].matrix_world.inverted()
    expected = {p["name"] for p in model["parts"] + model["anchors"]}
    seen = {o["layout_path"] for o in scene.objects
            if o.name.startswith(key + "/") and "layout_path" in o}
    if seen != expected:
        raise ValueError(f"{key}: unexpected or missing paths {seen ^ expected}")
    boxes = {}
    local = {}
    graph = bpy.context.evaluated_depsgraph_get()

    def find(record, tag):
        name = f"{key}/{record['name']}"
        obj = scene.objects[name]
        if obj["layout_kind"] != tag or obj["layout_path"] != record["name"]:
            raise ValueError(f"{name}: item identity changed")
        if obj.parent is None or obj.parent.name != name.rpartition("/")[0]:
            raise ValueError(f"{name}: group changed")
        return obj.evaluated_get(graph)

    for pin in model["anchors"]:
        obj = find(pin, "anchor")
        transform = inverse @ obj.matrix_world
        compare(obj.name, transform.translation * 1000, pin["position"])
        compare_basis(obj.name, transform, pin.get("basis", Matrix.Identity(3)))
    for link in model["links"]:
        child, target = link["origin"], link["target"]
        pin = scene.objects[f"{key}/{child}"]
        mate = scene.objects[f"{key}/{target}"]
        if pin["layout_target"] != target:
            raise ValueError(f"{pin.name}: changed attachment")
        pos = pin.matrix_world.translation * 1000
        compare(pin.name, pos, mate.matrix_world.translation * 1000)
        compare_basis(pin.name, pin.matrix_world, mate.matrix_world.to_3x3().col)
        # Walk from the pin toward the common ancestor. This also checks
        # pivots when an attachment pin belongs to a nested subgroup.
        node = pin
        while not mate.name.startswith(node.parent.name + "/"):
            node = node.parent
        compare(node.name + " pivot", node.matrix_world.translation * 1000, pos)
        compare_basis(node.name + " pivot", node.matrix_world, pin.matrix_world.to_3x3().col)

    for part in model["parts"]:
        obj = find(part, "part")
        transform = inverse @ obj.matrix_world
        axes = compare_basis(obj.name, transform, part.get("basis", Matrix.Identity(3)))
        # The GLB bevel trims the corners. Recover the design cuboid from
        # the six face extremes in local coordinates before applying rotation.
        lower, upper = bounds(v.co for v in obj.data.vertices)
        extent = (Vector(upper) - Vector(lower)) * 1000
        size = part.get("size", Vector(part["hi"]) - Vector(part["lo"]))
        compare(obj.name + " local size", extent, size)
        local[obj.name] = [Vector(v) for v in product(*zip(lower, upper))]
        vertices = [transform @ v * 1000 for v in local[obj.name]]
        lo, hi = bounds(vertices)
        compare(obj.name + " min", lo, part["lo"])
        compare(obj.name + " max", hi, part["hi"])
        boxes[obj.name] = lo, hi, vertices, axes

    skipped = check_boxes(boxes, key, model)
    print(f"OK {kind} {key} | {len(boxes)} parts | {len(model['anchors'])} anchors"
          f" | {skipped} pairs overlap only in bounds")
    return local


def verify_motion(model, track, local, kind):
    scene = bpy.context.scene
    key = model["id"]
    objects = scene.objects
    root = objects[key]
    [target] = [p["target"] for p in model["links"] if p["origin"] == track["origin"]]
    origin = objects[f"{key}/{track['origin']}"]
    joint = objects[f"{key}/{target}"]
    moving = origin
    while not joint.name.startswith(moving.parent.name + "/"):
        moving = moving.parent
    # Only the parent socket and the attached group may move in local space.
    rest = {o.name: o.matrix_basis.copy() for o in objects
            if o.name.startswith(key + "/") and o not in (moving, joint)}
    if scene.render.fps != track["fps"] or scene.render.fps_base != 1:
        raise ValueError("Unexpected frame rate")
    frames = track["frames"]
    if kind == "blend" and (scene.frame_start, scene.frame_end) != (0, len(frames) - 1):
        raise ValueError("The playback range should skip the duplicate endpoint")
    error = 0.0
    for i, sample in enumerate(frames + frames[:1]):
        scene.frame_set(i)
        label = f"{key} frame {i}"
        inverse = root.matrix_world.inverted()
        for name, base in rest.items():
            actual = objects[name].matrix_basis
            compare(name, actual.translation * 1000, base.translation * 1000)
            compare_basis(name, actual, base.to_3x3().col)
        for link in model["links"]:
            child = objects[f"{key}/{link['origin']}"].matrix_world
            mate = objects[f"{key}/{link['target']}"].matrix_world
            compare(label, child.translation * 1000, mate.translation * 1000)
            compare_basis(label, child, mate.to_3x3().col)
        pin = inverse @ origin.matrix_world
        compare(label, pin.translation * 1000, sample["position"])
        compare_basis(label, pin, sample["basis"])
        tie = inverse @ objects[f"{key}/{track['follower']}"].matrix_world
        compare(label + " follower", tie.translation * 1000, sample["tie"])
        error = max(error, (tie.translation * 1000 - Vector(sample["tie"])).length)
        boxes = {}
        for name, corners in local.items():
            m = inverse @ objects[name].matrix_world
            vertices = [m @ v * 1000 for v in corners]
            boxes[name] = (*bounds(vertices), vertices, list(m.to_3x3().col))
        check_boxes(boxes, label, sample)
    print(f"OK {kind} | {len(frames)} frames + endpoint | max follower error {error:.7f} mm")


def main(source, out):
    if not bpy.app.background or bpy.data.filepath:
        raise RuntimeError("Use blender -b --factory-startup for verification.")
    doc = json.loads(source.read_text(encoding="utf-8"))
    motion = doc.get("motion")
    for kind in ["blend", "glb"]:
        if kind == "blend":
            bpy.ops.wm.open_mainfile(filepath=str(out / "layout3.blend"), use_scripts=False)
        else:
            bpy.ops.wm.read_factory_settings(use_empty=True)
            if motion:
                bpy.context.scene.render.fps = motion["fps"]
            bpy.ops.import_scene.gltf(filepath=str(out / "layout3.glb"))
        if motion:
            bpy.context.scene.frame_set(0)
        bpy.context.view_layer.update()
        for model in doc["models"]:
            local = verify(model, kind)
            if motion:
                verify_motion(model, motion, local, kind)


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[sys.argv.index("--") + 1:]))
