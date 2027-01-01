# Review of the lattice gap proof through 0.835

24 December 2026 AST · Reviews [the all-sector bound](WILSON_SHARED_TRANSFER.md) and [the shared-site expansion](WILSON_SHARED_SITES.md) · uncommitted

**No error found. This is a partial review, not a certification.** The claim is a gap of at least $0.15522095$ per lattice tick for $0\le b\le0.835$ on spatial sides at least five. It is a strong-coupling statement: the leading estimate of the true gap at $b=0.835$ is about $-4\log c_1(b)\approx6.4$. It says nothing about $b\to\infty$, and the continuum mass gap stays open.

## Re-derived by hand

| Step | Result |
|---|---|
| Ground-state bound $L(x)$ | Correct. 375 squares, and $18375-2250-750=15375$ pairs |
| Pairing formula and strand count | Correct |
| Vertex exponents, private-edge losses, translation average | Correct |
| Support and Cauchy step, comparisons (3)–(7) | Correct. $h\ge s_r$ holds in all four rows |
| Inverse-eigenvalue step to (8) | Correct |
| One-link angular estimates (2)–(7) | Correct |
| Gauge-tree argument | Correct |
| Changing one side, binary comparison, passage to all volumes | Identity (2) and the comparison are correct. The earlier-trace credits were read, not re-derived |

## Checked by computation

- `wilson_shared_transfer.py --bits 192` and `wilson_marked_pairs.py` reproduce the stored records exactly.
- Closed nonbacktracking walks through length 12, from the Ihara–Bass formula: 321,295,500, equal to their enumeration.
- Largest pair correlation over 400 field settings: $0.202938$, against the bound $0.204344$.
- Face inequality (1), with $SU(2)$ replaced by the 24-element binary tetrahedral group, over 30 field settings including a local search: smallest eigenvalue $0.0457>0$. This can expose an error but does not prove the inequality for $SU(2)$.

Scripts: [counts and correlation](scripts/wilson_shared_review_counts.py), [face inequality](scripts/wilson_shared_review_face.py).

## Not checked

- The source of the counting program, the interval primitives and the angular shape code, beyond the replays above.
- The earlier-trace credits (3)–(6) of [the bridge](WILSON_SWARM_BRIDGE.md) that the clock calculation uses.
- The lone-square estimate in §5, and the infinite-volume vacuum statement in §6.
- The 320-bit replay.
