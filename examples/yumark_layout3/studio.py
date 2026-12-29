"""Set up an empty Blender scene and check the pinhole projection against Yuami."""

import json
import sys
from pathlib import Path

import bpy
from bpy_extras.object_utils import world_to_camera_view
from mathutils import Matrix, Vector

MM = 0.001
SENSOR = (36.0, 24.0)
BORDER = 2.0


def place(scene, name, data, frame):
    position, right, back, up = map(Vector, frame)
    # Blender cameras and area lights look down -Z with +Y up.
    pose = Matrix((right, up, -back)).transposed().to_4x4()
    pose.translation = position * MM
    obj = bpy.data.objects.new(name, data)
    scene.collection.objects.link(obj)
    obj.matrix_world = pose
    return obj


def film(scene, point):
    u, v, z = world_to_camera_view(scene, scene.camera, point)
    return Vector(((u - 0.5) * SENSOR[0], (0.5 - v) * SENSOR[1], z / MM))


def ribbon(scene, path, root, color):
    before = set(scene.objects)
    bpy.ops.wm.obj_import(filepath=str(path), forward_axis="NEGATIVE_Z", up_axis="Y")
    (obj,) = set(scene.objects) - before
    obj.location += Vector(root) * MM
    mat = bpy.data.materials.new(path.stem)
    mat.use_nodes = True
    mat.diffuse_color = (*color, 1)
    shader = mat.node_tree.nodes["Principled BSDF"].inputs
    shader["Base Color"].default_value = mat.diffuse_color
    shader["Roughness"].default_value = 0.29
    obj.data.materials.append(mat)
    for face in obj.data.polygons:
        face.use_smooth = len(face.vertices) == 4
    return obj


def check(scene, objects, expected):
    bpy.context.view_layer.update()
    coords = []
    for obj, mark in zip(objects, expected, strict=True):
        # Measure the actual root cap, independently of the object's origin.
        caps = [f for f in obj.data.polygons if len(f.vertices) > 4]
        if len(caps) != 2:
            raise ValueError(f"{obj.name}: expected two end caps")
        root = max((obj.matrix_world @ cap.center for cap in caps), key=lambda p: p.z)
        if (film(scene, root) - Vector(mark)).length > 0.001:
            raise ValueError(
                f"{obj.name}: projected root or depth differs from the drawing"
            )
        coords.extend(film(scene, obj.matrix_world @ v.co) for v in obj.data.vertices)
    margin = min(
        min(SENSOR[0] / 2 - abs(x), SENSOR[1] / 2 - abs(y)) for x, y, _ in coords
    )
    if abs(margin - BORDER) > 0.001 or min(p.z for p in coords) <= 0:
        raise ValueError(f"Expected a tight {BORDER} mm margin, found {margin}")
    print(
        f"Checked {len(coords)} vertices and {len(objects)} roots. Border {margin:.5f} mm"
    )


def build(plan, loose, eased, taut, target):
    if not bpy.app.background or bpy.data.filepath:
        raise RuntimeError("Use a fresh background Blender process")
    if target.suffix != ".blend" or target.exists():
        raise ValueError("Give a new .blend path")
    shot = json.loads(plan.read_text(encoding="utf-8"))
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene = bpy.context.scene
    scene.unit_settings.system = "METRIC"
    scene.unit_settings.length_unit = "MILLIMETERS"
    scene.render.engine = "CYCLES"
    scene.cycles.samples = 12
    scene.cycles.max_bounces = 3
    scene.cycles.use_denoising = True
    scene.render.resolution_x, scene.render.resolution_y = (900, 600)
    scene.render.resolution_percentage = 100
    scene.world = bpy.data.worlds.new("Dusk")
    scene.world.color = (0.079, 0.084, 0.15)
    cam = bpy.data.cameras.new("Sensor")
    cam.lens = shot["lens"]
    cam.sensor_fit = "HORIZONTAL"
    cam.sensor_width, cam.sensor_height = SENSOR
    cam.clip_start, cam.clip_end = 0.001, 10
    scene.camera = place(scene, "Camera", cam, shot["camera"])
    lamps = [
        ("Key", (1.0, 0.80, 0.66), 1.1, 172, 97),
        ("Rim", (0.58, 0.74, 1.0), 1.4, 67, 164),
    ]
    for spec, frame in zip(lamps, shot["lights"], strict=True):
        name, color, energy, w, h = spec
        light = bpy.data.lights.new(name, "AREA")
        light.color, light.energy, light.shape = color, energy, "RECTANGLE"
        light.size, light.size_y = w * MM, h * MM
        place(scene, name, light, frame)
    colors = [(0.87, 0.093, 0.054), (0.034, 0.255, 0.66), (0.046, 0.55, 0.384)]
    objects = [
        ribbon(scene, *args)
        for args in zip((loose, eased, taut), shot["roots"], colors, strict=True)
    ]
    check(scene, objects, shot["film"])
    bpy.ops.wm.save_as_mainfile(
        filepath=str(target), check_existing=True, compress=True
    )


if __name__ == "__main__":
    build(*(Path(x).resolve() for x in sys.argv[sys.argv.index("--") + 1 :]))
