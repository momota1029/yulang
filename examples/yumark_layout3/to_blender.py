"""Blender 4.5 background script. Arguments after -- are models.json and output directory."""

import json
import math
from pathlib import Path
import sys

import bpy
from mathutils import Matrix, Vector


def metre(point):
    return Vector(point) / 1000


def material(rgb):
    key = "#%02x%02x%02x" % tuple(rgb)
    mat = bpy.data.materials.get(key)
    if mat:
        return mat

    def linear(channel):
        x = channel / 255
        return x / 12.92 if x <= 0.04045 else ((x + 0.055) / 1.055) ** 2.4

    mat = bpy.data.materials.new(key)
    mat.diffuse_color = (*map(linear, rgb), 1)
    mat.use_nodes = True
    shader = mat.node_tree.nodes.get("Principled BSDF")
    shader.inputs["Base Color"].default_value = mat.diffuse_color
    shader.inputs["Roughness"].default_value = 0.48
    return mat


def solid(name, part):
    size = metre(part["hi"]) - metre(part["lo"])
    corners = [(x * size.x, y * size.y, z * size.z)
               for z in (-0.5, 0.5) for y in (-0.5, 0.5) for x in (-0.5, 0.5)]
    mesh = bpy.data.meshes.new(name)
    mesh.from_pydata(corners, [], [(0, 2, 3, 1), (4, 5, 7, 6), (0, 1, 5, 4),
                                  (1, 3, 7, 5), (3, 2, 6, 7), (2, 0, 4, 6)])
    mesh.update()
    mesh.materials.append(material(part["rgb"]))
    obj = bpy.data.objects.new(name, mesh)
    # A finish for the preview. Keep the editable cuboid and its dimensions.
    bevel = obj.modifiers.new("Soft edges", "BEVEL")
    bevel.width = min(0.004, 0.09 * min(size))
    bevel.segments = 4
    bevel.harden_normals = True
    return obj


def pivots(model):
    # A named group's pivot is the pin that joins it to its parent.
    points = {pin["name"]: metre(pin["position"]) for pin in model["anchors"]}
    result = {}
    for link in model["links"]:
        child, parent = link["origin"], link["target"]
        if (points[child] - points[parent]).length > 1e-6:
            raise ValueError(f"Detached pins: {child} and {parent}")
        # Select the first child group outside the shared namespace.
        prefix = ""
        for name in child.split("/")[:-1]:
            prefix = f"{prefix}/{name}" if prefix else name
            if not parent.startswith(prefix + "/"):
                if prefix in result:
                    raise ValueError(f"Multiple pivots for {prefix}")
                result[prefix] = points[child]
                break
    return result


def assemble(model):
    label = model["id"]
    if model["clashes"]:
        raise ValueError(f"{label} has intersecting boxes: {model['clashes']}")
    group = bpy.data.collections.new(label)
    bpy.context.scene.collection.children.link(group)
    root = bpy.data.objects.new(label, None)
    group.objects.link(root)
    root.empty_display_size = 0.025
    origins = pivots(model)
    mates = {link["origin"]: link["target"] for link in model["links"]}
    frames = {"": (root, Vector())}

    def add(item, position, is_pin):
        path = item["name"]
        parent, origin = frames[""]
        prefix = ""
        segments = path.split("/")
        for segment in segments[:-1]:
            prefix = f"{prefix}/{segment}" if prefix else segment
            if prefix not in frames:
                node = bpy.data.objects.new(f"{label}/{prefix}", None)
                group.objects.link(node)
                node.empty_display_size = 0.01
                node.parent = parent
                # Fixed subgroups inherit the parent frame.
                pivot = origins.get(prefix, origin)
                node.location = pivot - origin
                frames[prefix] = node, pivot
            parent, origin = frames[prefix]
        name = f"{label}/{path}"
        if is_pin:
            obj = bpy.data.objects.new(name, None)
            obj.empty_display_type = "SPHERE"
            obj.empty_display_size = 0.003
            if path in mates:
                obj["layout_target"] = mates[path]
        else:
            obj = solid(name, item)
        if obj.name != name:
            raise ValueError(f"Blender cannot preserve the name {name!r}")
        group.objects.link(obj)
        obj.parent = parent
        obj.location = position - origin
        obj["layout_path"] = path
        obj["layout_kind"] = "anchor" if is_pin else "part"

    for pin in model["anchors"]:
        add(pin, metre(pin["position"]), True)
    for part in model["parts"]:
        add(part, (metre(part["lo"]) + metre(part["hi"])) / 2, False)
    return root


def stage(objects):
    """Rotate each whole assembly for comparison, preserving local coordinates."""
    turn = Matrix.Rotation(math.radians(-19), 3, "Z")
    widths = [sum(abs(b) * s for b, s in zip(turn[0], hi - lo))
              for _, lo, hi in objects]
    spacing = 0.065
    total = sum(widths) + spacing * (len(widths) - 1)
    x = -total / 2
    for (root, lo, hi), width in zip(objects, widths):
        root.rotation_euler = turn.to_euler()
        center = (lo + hi) / 2
        center.z = lo.z
        root.location = Vector((x + width / 2, 0, 0)) - turn @ center
        x += width + spacing
    bpy.context.view_layer.update()
    return total, max((hi - lo).z for _, lo, hi in objects)


def studio(width, height):
    scene = bpy.context.scene
    scene.render.engine = "CYCLES"
    scene.cycles.samples = 32
    scene.cycles.use_denoising = True
    scene.render.resolution_x = 1600
    scene.render.resolution_y = 1050
    scene.view_settings.view_transform = "AgX"
    scene.view_settings.look = "AgX - Medium High Contrast"
    target = Vector((0, 0, height * 0.48))
    scene.world = bpy.data.worlds.new("Soft blue")
    scene.world.color = (0.45, 0.52, 0.65)

    def place(obj, position):
        scene.collection.objects.link(obj)
        obj.location = Vector(position)
        obj.rotation_euler = (target - obj.location).to_track_quat("-Z", "Y").to_euler()

    camera = bpy.data.cameras.new("Comparison")
    camera.type = "ORTHO"
    camera.ortho_scale = max(width * 1.12, height * 1.86)
    scene.camera = bpy.data.objects.new(camera.name, camera)
    place(scene.camera, target + Vector((0, -3.2, 0.7)))
    for name, position, energy, size, color in [
        ("Window", (-1.0, -1.3, 1.8), 65, 1.3, (1, 0.8, 0.7)),
        ("Sky", (1.4, -0.9, 1.1), 36, 1.6, (0.72, 0.86, 1)),
        ("Rim", (0.1, 0.85, 1.6), 72, 1.1, (1, 0.87, 0.72)),
    ]:
        data = bpy.data.lights.new(name, "AREA")
        data.energy, data.size, data.color = energy, size, color
        data.shape = "DISK"
        place(bpy.data.objects.new(name, data), position)
    bpy.ops.mesh.primitive_plane_add(size=30, location=(0, 0, -0.0001))
    floor = bpy.context.object
    floor.name = "Backdrop"
    floor.data.materials.append(material((219, 231, 225)))
    bpy.ops.object.select_all(action="DESELECT")
    for area in bpy.context.screen.areas:
        if area.type == "VIEW_3D":
            space = area.spaces.active
            space.shading.color_type = "MATERIAL"
            space.shading.show_cavity = True
            space.overlay.show_overlays = False
            rv = space.region_3d
            rv.view_location = target
            rv.view_distance = camera.ortho_scale
            rv.view_perspective = "ORTHO"
            rv.view_rotation = scene.camera.rotation_euler.to_quaternion()


def main(source, out):
    if not bpy.app.background or bpy.data.filepath:
        raise RuntimeError("Use blender -b --factory-startup for this example.")
    doc = json.loads(source.read_text(encoding="utf-8"))
    if doc["unit"] != "mm" or doc["axes"] != ["right", "back", "up"]:
        raise ValueError("Unknown units or coordinate frame")
    out.mkdir(parents=True, exist_ok=True)
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene = bpy.context.scene
    scene.unit_settings.system = "METRIC"
    scene.unit_settings.length_unit = "MILLIMETERS"
    objects = [(assemble(m), metre(m["lo"]), metre(m["hi"])) for m in doc["models"]]
    width, height = stage(objects)
    # Keep the preview floor, lights and camera out of the portable model.
    bpy.ops.export_scene.gltf(filepath=str(out / "layout3.glb"), export_format="GLB",
                              export_apply=True, export_extras=True)
    studio(width, height)
    bpy.ops.wm.save_as_mainfile(filepath=str(out / "layout3.blend"), compress=True)


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[sys.argv.index("--") + 1:]))
