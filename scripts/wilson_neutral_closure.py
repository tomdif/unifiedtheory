#!/usr/bin/env python3
"""Finite checks for WILSON_NEUTRAL_CLOSURE.md. Print JSON or use --write."""

import argparse
import json
from collections import deque
from itertools import combinations, product
from pathlib import Path

import numpy as np


OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_neutral_closure.json"


def rounded(value):
    return float(f"{value:.10g}")


def split_tree(graph, k):
    """Build a rooted tree and export connected pieces of the required sizes."""
    root = min(graph)
    parent = {root: None}
    order = [root]
    for i in order:
        for j in sorted(graph[i]):
            if j not in parent:
                order.append(j)
                parent[j] = i
    assert len(order) == len(graph)
    bags = {i: {i} for i in order}
    pieces = []
    for i in reversed(order):
        if len(bags[i]) >= k:
            pieces.append(bags[i])
        elif i != root:
            bags[parent[i]].update(bags[i])
        else:
            neighbor = next(piece for piece in pieces
                            if any(graph[j] & piece for j in bags[i]))
            neighbor.update(bags[i])
    assert sum(map(len, pieces)) == len(graph)
    assert set().union(*pieces) == set(graph)
    for piece in pieces:
        assert k <= len(piece) <= 21*k
        queue = deque([min(piece)])
        seen = set(queue)
        while queue:
            unseen = graph[queue.popleft()] & piece - seen
            seen.update(unseen)
            queue.extend(unseen)
        assert seen == piece
    return pieces


def face_checks(n=8, duration=4):
    """Periodic first three coordinates and two open time boundaries."""
    def step(x, i):
        y = list(x)
        y[i] = (x[i] + 1) % n if i < 3 else x[i] + 1
        return tuple(y)

    def boundary(x, axes):
        return [(y, tuple(j for j in axes if j != i)) for i in axes
                for y in (x, step(x, i))]

    graph = {}
    cubes = []
    for x in product(range(n), range(n), range(n), range(duration+1)):
        for axes in combinations(range(4), 3):
            if 3 in axes and x[3] == duration:
                continue
            faces = set(boundary(x, axes))
            assert len(faces) == 6
            cubes.append(faces)
            for face in faces:
                graph.setdefault(face, set()).update(faces - {face})
    assert len(graph) == 3*n**3*(2*duration+1)
    assert max(map(len, graph.values())) == 20

    def sign_bit(edge):
        x, (axis,) = edge
        return int((sum((j+1)*a for j, a in enumerate(x)) + 7*axis) % 23 == 0)

    defect = {p for p in graph if sum(map(sign_bit, boundary(*p))) % 2}
    assert all(len(cube & defect) % 2 == 0 for cube in cubes)
    # A nonexact closed class has one face in every parallel 12-torus.
    sheet = {(x, a) for x, a in graph if a == (0, 1) and x[:2] == (0, 0)}
    assert len(sheet) == n*(duration+1)
    assert all(len(cube & sheet) % 2 == 0 for cube in cubes)
    pieces = []
    for k in (2, 7, 64):
        sizes = list(map(len, split_tree(graph, k)))
        pieces.append(dict(k=k, count=len(sizes), minimum=min(sizes), maximum=max(sizes)))
    return dict(n=n, duration=duration, faces=len(graph), cubes=len(cubes),
                maximum_degree=20, exact_defect_faces=len(defect),
                nonexact_sheet_faces=len(sheet), partitions=pieces)


def switch_check():
    """A binary ferromagnetic chain with stationary and free endpoint weights."""
    length = 7
    middle = length // 2
    words = np.array(list(product((0, 1), repeat=length)))
    powers = 2 ** np.arange(length-1, -1, -1)
    # 1 denotes a negative spin. One-site costs at the free ends are halved.
    w = np.array([4., 1.])
    kernel = np.outer(w, w) * np.array([[2., 1.], [1., 2.]])
    _, eigenvectors = np.linalg.eigh(kernel)
    phi = abs(eigenvectors[:, -1])
    free = np.prod(kernel[words[:, :-1], words[:, 1:]], axis=1)
    stationary = free * phi[words[:, 0]] * phi[words[:, -1]]
    free /= free.sum()
    stationary /= stationary.sum()
    joint = np.outer(stationary, free)
    # Test only U. Every three consecutive sites may contain at most one minus.
    passed = np.all(np.array([words[:, j:j+3].sum(axis=1) <= 1
                              for j in range(length-2)]), axis=0)
    diff = words[:, None, :] != words[None, :, :]
    bad = np.all(diff[:, :, :middle+1], axis=2) | np.all(diff[:, :, middle:], axis=2)
    worst = float(np.max((bad @ free)[passed]))
    assert 0 < worst < .25 and np.any(~passed)
    switched = 0
    changed_pass = 0
    for i, j in zip(*np.where(~bad & diff[:, :, middle])):
        lo = hi = middle
        while diff[i, j, lo-1]:
            lo -= 1
        while diff[i, j, hi+1]:
            hi += 1
        mask = int(powers[lo:hi+1].sum())
        a, b = i ^ mask, j ^ mask
        assert (a ^ mask, b ^ mask) == (i, j)
        assert np.array_equal(diff[a, b], diff[i, j])
        assert words[a, middle] == words[j, middle]
        assert abs(joint[i, j] / joint[a, b] - 1) < 1e-12
        switched += 1
        changed_pass += int(passed[i] != passed[a])
    assert changed_pass > 0
    field = np.array([0., 1000.])
    f = field[words[:, middle]]
    median = 0.
    assert free[f == median].sum() > .5
    central = (f[:, None] - f[None, :])**2
    endpoint = (f - field[words[:, 0]])**2
    err = float(np.sum(stationary * passed * (f-median)**2))
    switched_loss = float(np.sum(joint * ~bad * central))
    endpoint_loss = float(stationary @ endpoint)
    assert 0 < err <= 4*switched_loss <= 16*endpoint_loss
    return dict(model="binary chain", paths=len(words), switched_pairs=switched,
                switch_changes_acceptance=changed_pass, worst_failure_given_pass=rounded(worst),
                accepted_median_loss=rounded(err), four_times_switched_loss=rounded(4*switched_loss),
                sixteen_times_endpoint_loss=rounded(16*endpoint_loss))


def binary(ratio):
    return np.array([[1+ratio, 1-ratio], [1-ratio, 1+ratio]]) / 2


def marked_norm_check():
    """Rare events can have large operator norm. Test (4) in the stationary norm."""
    h, rare, gap = 9, 1e-6, .001
    pi = np.array([1-rare, rare])
    p = (1-gap)*np.eye(2) + gap*np.outer(np.sqrt(pi), np.sqrt(pi))
    half = np.linalg.matrix_power(p, h)
    indicator = np.diag([0., 1.])
    marked = half @ indicator @ half
    norm = float(np.linalg.eigvalsh(marked)[-1])
    assert abs(norm - (rare+(1-rare)*(1-gap)**(2*h))) < 1e-12
    assert norm > .9
    cost = 4*h*(np.eye(2)-p)
    assert np.linalg.eigvalsh(cost+2*norm*np.eye(2)-indicator)[0] >= 0
    assert np.linalg.eigvalsh(cost+2*rare*np.eye(2)-indicator)[0] < 0
    return dict(model="persistent rare state", probability=rare, marked_norm=rounded(norm),
                probability_substitution_fails=True)


def spectral_check():
    """Project a product chain onto a noisy reading of its slower coordinate."""
    h, d, eps = 9, 10000, 1e-8
    p = np.kron(binary(1-1e-6), binary(.2))
    eye = np.eye(4)
    # In orthonormal coordinates. Failure redraws the first bit uniformly.
    reading = np.kron(binary(1-eps), np.ones((2, 1))/np.sqrt(2))
    j = np.linalg.matrix_power(p, h) @ reading
    q = j @ j.T
    rhs = 84*h*(eye-p)+16*eps*eye
    assert np.linalg.eigvalsh(rhs-(eye-q))[0] >= -1e-12
    bridge = np.linalg.matrix_power(p, d//2)
    gram = bridge @ q @ bridge
    observed = j.T @ bridge @ bridge @ j
    assert np.max(abs(observed.sum(axis=1)-1)) < 1e-10
    top = np.linalg.eigvalsh(observed)[::-1]
    assert np.max(abs(np.pad(top, (0, 2))-np.linalg.eigvalsh(gram)[::-1])) < 1e-11
    base = eye - bridge @ bridge
    upper = (1+84*h/d)*base + 16*eps*eye
    assert np.linalg.eigvalsh(eye-gram-base)[0] >= -1e-11
    assert np.linalg.eigvalsh(upper-(eye-gram))[0] >= -1e-11
    lower_gap = 1-(1-1e-6)**d
    upper_gap = (1+84*h/d)*lower_gap+16*eps
    assert 0 < lower_gap < 1-top[1] < upper_gap < .02
    return dict(model="two independent bits", h=h, d=d, failure_probability=eps,
                true_d_tick_gap=rounded(lower_gap), observed_gap=rounded(1-top[1]),
                upper_bound=rounded(upper_gap))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = dict(scope="Incidence and finite comparison examples only. No infrared bound.",
                  faces=face_checks(), median=switch_check(), marked=marked_norm_check(),
                  spectral=spectral_check())
    output = json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()

