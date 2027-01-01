#!/usr/bin/env python3
"""Exact certificate checks for the noncommuting sparse-observed Wilson cube.

Run with Python 3; only the standard library is used.  All geometric,
quaternion, action-price, and exponent inequalities use Fraction arithmetic.
Decimals in the JSON report are display-only.  The exponent certificate is
conditional on the stated trajectory beta=(11/(3*pi**2)+o(1))*log(1/a).

Companion: external/yang_mills/ExactlyObservedCubesInEveryWilsonEnergyBand.txt,
section 5.  This checks its finite certificates, not a continuum mass gap.
"""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json


Q_ONE = (F(1), F(0), F(0), F(0))
Q_BASIS = tuple(tuple(F(i == j) for i in range(4)) for j in range(4))
SCALAR = F(287, 291)
IMAGINARY = F(34, 291)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def qmul(left, right):
    a, x, y, z = left
    b, u, v, w = right
    return (a*b-x*u-y*v-z*w, a*u+b*x+y*w-z*v,
            a*v+b*y+z*u-x*w, a*w+b*z+x*v-y*u)


def qstar(q):
    return (q[0], -q[1], -q[2], -q[3])


def qdot(left, right):
    return sum(x*y for x, y in zip(left, right))


def qproduct(factors):
    result = Q_ONE
    for factor in factors:
        result = qmul(result, factor)
    return result


def moved(vertex, axis, step=1):
    target = list(vertex)
    target[axis] += step
    return tuple(target)


@dataclass(frozen=True, order=True)
class Edge:
    base: tuple
    axis: int


@dataclass(frozen=True, order=True)
class Face:
    base: tuple
    first: int
    second: int

    def word(self):
        """Positive first/second orientation, with inverse return edges."""
        x, u, v = self.base, self.first, self.second
        return ((Edge(x, u), 1), (Edge(moved(x, u), v), 1),
                (Edge(moved(x, v), u), -1), (Edge(x, v), -1))


def cube_configuration():
    links = {}
    for axis in range(3):
        for xyz in product((0, 1), repeat=3):
            if xyz[axis] != 0:
                continue
            q = [SCALAR, F(0), F(0), F(0)]
            j, k = (axis+1) % 3, (axis+2) % 3
            q[1+k] = IMAGINARY * (2*xyz[j]-1)
            q[1+j] = -IMAGINARY * (2*xyz[k]-1)
            links[Edge((*xyz, 0), axis)] = tuple(q)
    return links


def touching_faces(private_edges):
    faces = set()
    for edge in private_edges:
        for transverse in range(4):
            if transverse == edge.axis:
                continue
            u, v = sorted((edge.axis, transverse))
            faces.add(Face(edge.base, u, v))
            faces.add(Face(moved(edge.base, transverse, -1), u, v))
    return sorted(faces)


def face_value(face, links, replacement=None):
    factors = []
    for edge, orientation in face.word():
        value = links.get(edge, Q_ONE)
        if replacement is not None and edge == replacement[0]:
            value = replacement[1]
        factors.append(value if orientation == 1 else qstar(value))
    return qproduct(factors)


def opposite_staple(face, edge, links):
    """Return C with Re U_face = Re(s C*) for an arbitrary target s."""
    word = face.word()
    indices = [i for i, item in enumerate(word) if item[0] == edge]
    require(len(indices) == 1, "target edge must occur exactly once")
    index = indices[0]
    factors = []
    for offset in range(1, 4):
        other, sign = word[(index+offset) % 4]
        value = links.get(other, Q_ONE)
        factors.append(value if sign == 1 else qstar(value))
    remainder = qproduct(factors)
    staple = qstar(remainder) if word[index][1] == 1 else remainder
    for probe in Q_BASIS:
        require(face_value(face, links, (edge, probe))[0]
                == qmul(probe, qstar(staple))[0],
                "oriented opposite-staple linear identity failed")
    return staple


def retained_tree(private_edges):
    """A buffered four-dimensional spanning tree omitting all 12 links."""
    vertices = set(product(range(-1, 3), range(-1, 3),
                           range(-1, 3), range(-1, 2)))
    root = min(vertices)
    reached, tree = {root}, set()
    queue = deque([root])
    while queue:
        x = queue.popleft()
        for axis in range(4):
            for step in (-1, 1):
                y = moved(x, axis, step)
                edge = Edge(x if step == 1 else y, axis)
                if y not in vertices or y in reached or edge in private_edges:
                    continue
                reached.add(y)
                tree.add(edge)
                queue.append(y)
    require(reached == vertices, "retained buffered graph is disconnected")
    require(len(tree) == len(vertices)-1, "retained BFS is not a tree")
    require(not tree.intersection(private_edges), "tree uses a private edge")
    return vertices, tree


def atan_interval(x, terms):
    """Certified rational alternating-series interval, 0<x<1."""
    require(F(0) < x < F(1), "atan interval requires 0<x<1")
    partial = sum(((-1)**k)*x**(2*k+1)/F(2*k+1)
                  for k in range(terms))
    next_size = x**(2*terms+1)/F(2*terms+1)
    return ((partial, partial+next_size) if terms % 2 == 0
            else (partial-next_size, partial))


def exponent_certificate():
    # Machin's identity and alternating remainders certify the simple pi bounds.
    a_lo, a_hi = atan_interval(F(1, 5), 12)
    b_lo, b_hi = atan_interval(F(1, 239), 4)
    machin_lo, machin_hi = 16*a_lo-4*b_hi, 16*a_hi-4*b_lo
    pi_lo, pi_hi = F(314159, 100000), F(314160, 100000)
    require(pi_lo < machin_lo < machin_hi < pi_hi, "pi interval failed")
    running_lo = F(11)/(3*pi_hi*pi_hi)
    running_hi = F(11)/(3*pi_lo*pi_lo)
    rarity_hi = F(13, 10)*running_hi
    line_margin = F(49, 100)-rarity_hi
    require(rarity_hi < F(483, 1000), "rarity exponent is not below .483")
    require(line_margin > F(7, 1000), "line exponent is not above .007")
    physical_power = 1-F(49, 100)
    require(physical_power > F(1, 2), "anchor distance is not o(sqrt(a))")
    old_box_margin = F(12, 5)-F(31, 5)*running_hi
    require(old_box_margin > F(96, 1000), "earlier box exponent failed")
    return {
        "certified_pi_interval": [str(pi_lo), str(pi_hi)],
        "running_coefficient_interval": [str(running_lo), str(running_hi)],
        "line_rarity_exponent_upper": str(rarity_hi),
        "line_candidate_power": "49/100",
        "line_surplus_power_lower": str(line_margin),
        "line_surplus_power_lower_decimal": float(line_margin),
        "physical_anchor_distance_power": str(physical_power),
        "earlier_box_surplus_power_lower": str(old_box_margin),
    }


def main():
    links = cube_configuration()
    private = set(links)
    require(len(private) == 12, "cube must have twelve private links")
    require(SCALAR**2+2*IMAGINARY**2 == 1, "displayed link is not unit")
    require(all(qdot(q, q) == 1 for q in links.values()), "nonunit link")
    faces = touching_faces(private)
    incidence = {face: private.intersection(e for e, _ in face.word())
                 for face in faces}
    histogram = Counter(map(len, incidence.values()))
    require(histogram == {1: 48, 4: 6}, "full 4D face histogram differs")
    internal = [face for face in faces if len(incidence[face]) == 4]
    exterior = [face for face in faces if len(incidence[face]) == 1]
    temporal = [face for face in exterior if face.second == 3]
    require(len(temporal) == 24, "expected 24 one-private temporal faces")
    require(len(exterior)-len(temporal) == 24,
            "expected 24 one-private exterior spatial faces")

    expected_face_price = 2*IMAGINARY**2*(2*SCALAR-IMAGINARY)**2
    expected_dot = 1-4*IMAGINARY**2*(SCALAR+IMAGINARY)**2*(2*SCALAR-IMAGINARY)**2
    require(expected_face_price == F(8323200, 88529281), "face certificate differs")
    require(expected_dot == F(642387371329, 832972004929), "dot certificate differs")
    for face in faces:
        q = face_value(face, links)
        require(qdot(q, q) == 1, "nonunit plaquette")
        price = 1-q[0]
        require(0 <= price <= 2, "invalid Wilson price")
        expected = expected_face_price if face in internal else 1-SCALAR
        require(price == expected, "face price differs from certificate")

    for edge in private:
        incident = [face for face in faces if edge in incidence[face]]
        inside = [face for face in internal if edge in incidence[face]]
        require(len(incident) == 6 and len(inside) == 2,
                "private edge does not have two internal and four exterior faces")
        require(sum(face.second == 3 for face in incident) == 2,
                "private edge does not have two temporal faces")
        left, right = [opposite_staple(face, edge, links) for face in inside]
        require(qdot(left, left) == qdot(right, right) == 1, "nonunit staple")
        require(qdot(left, right) == expected_dot, "staple pair differs")
        require(abs(qdot(left, right)) < F(4, 5), "marker does not hold")

    # 2+sqrt(2+2*(4/5)) < 39/10, verified without floating-point roots.
    require(F(18, 5) < F(19, 10)**2, "strong-staple failure bound failed")
    total = sum(1-face_value(face, links)[0] for face in faces)
    require(total == 6*expected_face_price+48*(1-SCALAR), "cost decomposition failed")
    require(total == F(108350272, 88529281), "total price certificate differs")
    require(total < F(153, 125) < F(13, 10), "cost does not leave cap margin")
    vertices, tree = retained_tree(private)
    for face in faces:
        for edge, _ in face.word():
            require(edge.base in vertices and moved(edge.base, edge.axis) in vertices,
                    "retained-tree buffer misses a touching face")

    report = {
        "status": "PASS",
        "arithmetic": "exact rational; decimal displays only",
        "private_links": len(private),
        "touching_4d_faces": len(faces),
        "private_edge_incidence_histogram": dict(sorted(histogram.items())),
        "internal_spatial_faces": len(internal),
        "one_private_exterior_spatial_faces": 24,
        "one_private_temporal_faces": len(temporal),
        "internal_face_real_part": str(1-expected_face_price),
        "internal_staple_dot": str(expected_dot),
        "internal_staple_dot_decimal": float(expected_dot),
        "total_original_touching_price": str(total),
        "total_original_touching_price_decimal": float(total),
        "margin_to_cap_cost_1_30": str(F(13, 10)-total),
        "retained_tree_vertices": len(vertices),
        "retained_tree_edges": len(tree),
        "trajectory_exponents": exponent_certificate(),
        "scope": "finite cube and counting certificates; no mass-gap assertion",
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
