"""Connect Yuami rings in Blender. Distances are converted once at the boundary."""

import json
from pathlib import Path

import bpy
from mathutils import Matrix, Vector


def read_hair(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if data["unit"] != "mm" or data["axes"] != ["right", "back", "up"]:
        raise ValueError("Unexpected units or axes")
    sides = data["sides"]
    names = {"Head", "Surface"}
    bands = data["head"]["parallels"]
    if not bands or len(bands[0]) < 3 or any(len(row) != len(bands[0]) for row in bands):
        raise ValueError("Incomplete surface")
    if not data["locks"] or sides < 3:
        raise ValueError("An empty fringe or invalid section")
    for lock in data["locks"]:
        key = lock["name"]
        if key in names or not key.strip() or len(key.encode()) > 63:
            raise ValueError(f"Missing or duplicate lock name: {key}")
        names.add(key)
        rows = lock["sections"]
        if len(rows) < 2 or any(len(row["rim"]) != sides for row in rows):
            raise ValueError(f"{key}: incomplete sweep")
    return data


def surface_points(head):
    return [head["north"], *(p for band in head["parallels"] for p in band), head["south"]]


def mesh_surface(head, parent, collection, material):
    """Join the supplied parallels, using a single vertex at each pole."""
    coords = [Vector(p) * 0.001 for p in surface_points(head)]
    count = len(head["parallels"][0])
    south = len(coords) - 1
    end = south - count
    faces = []
    for j in range(count):
        k = (j + 1) % count
        faces.append((0, j + 1, k + 1))
        for start in range(1, end, count):
            a, b = start + j, start + k
            faces.append((a, a + count, b + count, b))
        faces.append((end + j, south, end + k))
    mesh = bpy.data.meshes.new("Surface")
    mesh.from_pydata(coords, [], faces)
    mesh.update()
    if mesh.validate():
        raise ValueError("Invalid surface topology")
    for face in mesh.polygons:
        face.use_smooth = True
    mesh.materials.append(material)
    obj = bpy.data.objects.new(mesh.name, mesh)
    collection.objects.link(obj)
    obj.parent = parent
    return obj


def transform(section, unit):
    pose = Matrix(section["basis"]).transposed().to_4x4()
    pose.translation = Vector(section["center"]) * unit
    return pose


def mesh_lock(lock, parent, collection, material, unit=0.001):
    """Keep the mounting frame as the object's editable pivot."""
    rows = lock["sections"]
    name = lock["name"]
    pose = transform(rows[0], unit)
    local = pose.inverted()
    verts = [local @ (Vector(p) * unit) for row in rows for p in row["rim"]]
    n = len(rows[0]["rim"])
    end = len(verts) - n
    faces = []
    for start in range(0, end, n):
        for j in range(n):
            a = start + j
            b = start + (j + 1) % n
            faces.append((a, b, b + n, a + n))
    faces.extend([tuple(reversed(range(n))), tuple(range(end, len(verts)))])
    mesh = bpy.data.meshes.new(name)
    mesh.from_pydata(verts, [], faces)
    mesh.update()
    if mesh.validate():
        raise ValueError(f"{name}: invalid ring topology")
    mesh.materials.append(material)
    uv = mesh.uv_layers.new(name="Flow")
    for face in mesh.polygons:
        if face.index >= end:
            continue
        face.use_smooth = True
        j = face.index % n
        for i, corner in enumerate(face.loop_indices):
            v = mesh.loops[corner].vertex_index // n
            uv.data[corner].uv = (2 * (j + int(i in (1, 2))) / n, v / (len(rows) - 1))
    obj = bpy.data.objects.new(name, mesh)
    if obj.name != name:
        raise ValueError(f"Cannot preserve lock name {name}")
    collection.objects.link(obj)
    obj.parent = parent
    obj.matrix_basis = pose
    obj["layout_path"] = name
    obj["length_mm"] = lock["length"]
    obj["section_count"] = len(rows)
    obj.vertex_groups.new(name="Root").add(list(range(n)), 1, "REPLACE")
    obj.vertex_groups.new(name="Tip").add(list(range(end, len(verts))), 1, "REPLACE")
    return obj
