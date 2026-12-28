"""Read the saved Blender and GLB files in a new Blender background process."""

import json
from itertools import combinations
from pathlib import Path
import sys

import bpy
from mathutils import Vector

# Comparison in mm after the Blender and glTF single-precision transforms.
TOL = 0.001


def compare(label, found, expected):
    if not all(abs(x - y) <= TOL for x, y in zip(found, expected, strict=True)):
        raise ValueError(f"{label}: measured {tuple(found)}, expected {expected}")


def bounds(vectors):
    axes = list(zip(*vectors))
    return [min(axis) for axis in axes], [max(axis) for axis in axes]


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
        compare(obj.name, (inverse @ obj.matrix_world).translation * 1000, pin["position"])
    for link in model["links"]:
        child, target = link["origin"], link["target"]
        pin = scene.objects[f"{key}/{child}"]
        mate = scene.objects[f"{key}/{target}"]
        if pin["layout_target"] != target:
            raise ValueError(f"{pin.name}: changed attachment")
        pos = pin.matrix_world.translation * 1000
        compare(pin.name, pos, mate.matrix_world.translation * 1000)
        # Walk from the pin toward the common ancestor. This also checks
        # pivots when an attachment pin belongs to a nested subgroup.
        node = pin
        while not mate.name.startswith(node.parent.name + "/"):
            node = node.parent
        compare(node.name + " pivot", node.matrix_world.translation * 1000, pos)

    for part in model["parts"]:
        obj = find(part, "part")
        transform = inverse @ obj.matrix_world
        lo, hi = bounds(transform @ v.co * 1000 for v in obj.data.vertices)
        compare(obj.name + " min", lo, part["lo"])
        compare(obj.name + " max", hi, part["hi"])
        boxes[obj.name] = lo, hi

    lo, hi = bounds(p for ends in boxes.values() for p in ends)
    compare(key + " min", lo, model["lo"])
    compare(key + " max", hi, model["hi"])
    for (i, (a, b)), (j, (c, d)) in combinations(boxes.items(), 2):
        overlap = [min(v, y) - max(u, x) for u, v, x, y in zip(a, b, c, d)]
        if min(overlap) > TOL:
            raise ValueError(f"{i} intersects {j} by {overlap} mm")
    print(f"OK {kind} {key} | {len(boxes)} parts | {len(model['anchors'])} anchors")


def main(source, out):
    if not bpy.app.background or bpy.data.filepath:
        raise RuntimeError("Use blender -b --factory-startup for verification.")
    doc = json.loads(source.read_text(encoding="utf-8"))
    for kind in ["blend", "glb"]:
        if kind == "blend":
            bpy.ops.wm.open_mainfile(filepath=str(out / "layout3.blend"), use_scripts=False)
        else:
            bpy.ops.wm.read_factory_settings(use_empty=True)
            bpy.ops.import_scene.gltf(filepath=str(out / "layout3.glb"))
        bpy.context.view_layer.update()
        for model in doc["models"]:
            verify(model, kind)


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[sys.argv.index("--") + 1:]))
