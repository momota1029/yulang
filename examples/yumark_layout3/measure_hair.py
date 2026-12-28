"""Check the mm geometry independently of Blender's topology and transforms."""

import json
from pathlib import Path
import sys

import numpy as np


def unit(v):
    length = np.linalg.norm(v, axis=-1, keepdims=True)
    if not np.all(np.isfinite(length) & (length > 0)):
        raise ValueError("Nonfinite or degenerate direction")
    return v / length


def dot(u, v):
    return (u * v).sum(axis=-1)


def scaled(p, r, shift):
    q = p / r
    q[..., 0] -= shift * np.maximum(q[..., 2], 0)**2 / r[0]
    return q


def outside(p, r, shift):
    """Lower bound for scaled radius over each face, including either diagonal."""
    q = scaled(p, r, shift)
    n = unit(q.mean(axis=-2))
    projection = dot(q, n[..., None, :]).min(axis=-1)
    # The positive part squared is convex, with derivative of Lipschitz
    # constant 2. Its interpolation error is bounded by the variance in z.
    correction = abs(n[..., 0] * shift / r[0]) * np.ptp(q[..., 2], axis=-1)**2 / 4
    return (projection - correction).min()


def angle(v):
    return np.degrees(np.arccos(np.clip(dot(v[1:], v[:-1]).min(), -1, 1)))


def measure(lock, head, sides):
    name = lock["name"]
    rows = lock["sections"]
    p = np.array([s["center"] for s in rows], dtype=float)
    axes = np.array([s["basis"] for s in rows], dtype=float)
    rim = np.array([s["rim"] for s in rows], dtype=float)
    sizes = np.array([[s["width"], s["thickness"]] for s in rows], dtype=float)
    r = np.array(head["radii"], dtype=float)
    shift = head["part"]

    def check(condition, label):
        if not condition:
            raise ValueError(f"{name}: {label}")

    def close(a, b, label, atol=1e-7):
        check(np.all(np.isfinite(a)) and np.all(np.abs(a - b) <= atol), label)

    check(len(rows) >= 2 and rim.shape == (len(rows), sides, 3), "section count")
    check(np.all(sizes > 0) and np.all(r > 0), "dimensions")
    close(axes @ axes.transpose(0, 2, 1), np.eye(3), "orthonormality")
    close(np.linalg.det(axes), 1, "handedness")
    x, y, z = axes.transpose(1, 0, 2)
    # Differentiate the mounting point numerically, independent of normal3.
    def at(theta, phi):
        a, b = np.radians([theta, phi])
        v = r * [np.sin(a) * np.sin(b), -np.sin(a) * np.cos(b), np.cos(a)]
        v[0] += shift * max(0, np.cos(a))**2
        return v

    a, b = lock["polar"], lock["azimuth"]
    step = 1e-5
    close(p[0], at(a, b), "root")
    along = unit(at(a + step, b) - at(a - step, b))
    across = unit(at(a, b + step) - at(a, b - step))
    close(z[0], along, "meridian", 1e-6)
    close(y[0], unit(np.cross(along, across)), "outward normal", 1e-6)

    delta = np.diff(p, axis=0)
    length = np.linalg.norm(delta, axis=1).sum()
    close(length, lock["measured"], "reported length")
    close(length, lock["length"], "length", 0.001)
    chords = unit(delta)
    close(z[1:-1], unit(chords[1:] + chords[:-1]), "interior tangent")
    close(z[-1], chords[-1], "end tangent")
    # Reflect the old lateral axis across the tangent bisector plane.
    bisector = unit(z[1:] + z[:-1])
    moved = x[:-1] - 2 * dot(bisector, x[:-1])[:, None] * bisector
    close(moved, x[1:], "excess roll")
    t = np.arange(sides) * (2 * np.pi / sides)
    ellipse = np.stack((np.cos(t), np.sin(t)), axis=1)
    close(rim, p[:, None, :] + (ellipse * sizes[:, None, :] / 2) @ axes[:, :2], "rim")

    adj = np.roll(rim, -1, axis=1)
    quads = np.stack((rim[:-1], adj[:-1], adj[1:], rim[1:]), axis=2)
    normals = unit(np.cross(adj[1:] - rim[:-1], rim[1:] - adj[:-1]))
    check((dot(normals, quads.mean(axis=2) - (p[1:] + p[:-1])[:, None] / 2) > 0).all(),
          "inward side")
    depth = np.linalg.norm(scaled(rim, r, shift), axis=-1)
    check(depth[0].min() < 1 < depth[0].max(), "root must straddle the surface")
    start = (len(rows) - 1) // 4
    lower = min(outside(quads[start:], r, shift), outside(rim[-1], r, shift))
    return {
        "name": name,
        "root_mm": float(np.linalg.norm(at(a, b) - p[0])),
        "length_mm": float(abs(length - lock["length"])),
        "roll": float(np.linalg.norm(moved - x[1:], axis=-1).max()),
        "tangent_deg": float(angle(z)),
        "normal_deg": float(angle(normals)),
        "inside_through": int(np.flatnonzero((depth < 1).any(axis=1)).max()),
        "outside_radius": float(lower),
    }


def gap(a, b):
    """Signed gap of two root contours projected onto their line of centres."""
    pa, pb = a["sections"][0], b["sections"][0]
    t = unit(np.array(pb["center"]) - pa["center"])
    return float(min(pb["rim"] @ t) - max(pa["rim"] @ t))


def report(data):
    head = data["head"]
    r = np.asarray(head["radii"])
    rings = np.asarray(head["parallels"])
    if not (np.isfinite(r).all() and (r > 0).all() and np.isfinite(head["part"])):
        raise ValueError("Invalid support dimensions")
    # Independent angular grid, including the order around the seam.
    north = scaled(np.asarray(head["north"]), r, head["part"])
    south = scaled(np.asarray(head["south"]), r, head["part"])
    m, n, _ = rings.shape
    a = np.arange(1, m + 1)[:, None] * np.pi / (m + 1)
    b = np.arange(n) * (2 * np.pi / n)
    grid = np.stack((np.sin(a) * np.sin(b), -np.sin(a) * np.cos(b),
                     np.broadcast_to(np.cos(a), (m, n))), axis=2)
    if not (np.allclose(north, [0, 0, 1], atol=1e-8, rtol=0) and
            np.allclose(south, [0, 0, -1], atol=1e-8, rtol=0) and
            np.allclose(scaled(rings, r, head["part"]), grid, atol=1e-8, rtol=0)):
        raise ValueError("Surface does not match support")
    rows = [measure(lock, data["head"], data["sides"]) for lock in data["locks"]]
    bands = {}
    for lock in data["locks"]:
        group = (lock["name"].rpartition("/")[0], lock["polar"])
        bands.setdefault(group, []).append(lock)
    gaps = {}
    for locks in bands.values():
        band = sorted(locks, key=lambda k: k["azimuth"])
        for a, b in zip(band, band[1:]):
            gaps[a["name"] + " - " + b["name"]] = gap(a, b)
    worst = {key: float(max(row[key] for row in rows)) for key in rows[0]
             if key not in ("name", "outside_radius")}
    worst["outside_radius"] = min(row["outside_radius"] for row in rows)
    return {"count": len(rows), "worst": worst, "projected_gaps_mm": gaps, "locks": rows}


if __name__ == "__main__":
    for path in sys.argv[1:]:
        print(json.dumps(report(json.loads(Path(path).read_text())), indent=2))
