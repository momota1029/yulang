"""Convert Yuami sections and parallels to an editable Blender file and a GLB."""

import argparse
import json
import math
from pathlib import Path
import sys

import bpy
from mathutils import Vector

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sweep_mesh import mesh_lock, mesh_surface, read_hair
from to_blender import frame, material, studio


def follow(head, motion):
    """Reuse only the orientations from the robot's neck track."""
    keys = motion["frames"]
    scene = bpy.context.scene
    if not keys or motion["fps"] < 1:
        raise ValueError("Empty track or invalid frame rate")
    scene.render.fps = motion["fps"]
    scene.frame_start = 0
    scene.frame_end = len(keys)
    head.rotation_mode = "QUATERNION"
    for i, key in enumerate(keys + keys[:1]):
        if key["index"] != i % len(keys):
            raise ValueError(f"Bad sample index at {i}")
        head.rotation_quaternion = frame(key, Vector()).to_quaternion()
        head.keyframe_insert(data_path="rotation_quaternion", frame=i)
    for curve in head.animation_data.action.fcurves:
        for point in curve.keyframe_points:
            point.interpolation = "LINEAR"
    scene.frame_set(0)


def build(data, out, angle, motion):
    if not bpy.app.background:
        raise RuntimeError("Run in a separate background instance")
    out.mkdir(parents=True, exist_ok=False)
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene = bpy.context.scene
    scene.unit_settings.system = "METRIC"
    scene.unit_settings.length_unit = "MILLIMETERS"
    collection = scene.collection
    head = bpy.data.objects.new("Head", None)
    head.empty_display_size = 0.009
    collection.objects.link(head)
    # Place the support above the studio floor. Keep all local measures intact.
    head.location.z = 0.001 * (max(data["head"]["radii"]) + 8)
    mesh_surface(data["head"], head, collection, material((251, 206, 174)))
    ink = material((66, 56, 94))
    for lock in data["locks"]:
        mesh_lock(lock, head, collection, ink)
    bpy.context.view_layer.update()

    options = {}
    if motion is not None:
        follow(head, motion)
        options = dict(export_animation_mode="SCENE", export_anim_scene_split_object=False,
                       export_frame_range=True, export_optimize_animation_size=False)
    bpy.ops.export_scene.gltf(filepath=str(out / "hair.glb"), export_format="GLB",
                              export_extras=True, export_animations=motion is not None, **options)
    if motion is not None:
        scene.frame_end -= 1

    studio(0, head.location.z * 2, True)
    camera = scene.camera
    target = head.location + Vector((0, 0, 0.005))
    a = math.radians(angle)
    camera.location = target + Vector((math.sin(a), -math.cos(a), 0.18))
    camera.rotation_euler = (target - camera.location).to_track_quat("-Z", "Y").to_euler()
    camera.data.ortho_scale = 2.55 * head.location.z
    bpy.ops.wm.save_as_mainfile(filepath=str(out / "hair.blend"), compress=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--angle", type=float, default=0.0)
    parser.add_argument("--motion", type=Path)
    args = parser.parse_args(sys.argv[sys.argv.index("--") + 1:])
    track = json.loads(args.motion.read_text())["motion"] if args.motion else None
    build(read_hair(args.source), args.out.resolve(), args.angle, track)
