#!/usr/bin/env python3
"""mean +- blocked error of N0, NA, NB from MEASURE lines of cdt logs."""
import sys, numpy as np
for fn in sys.argv[1:]:
    rows = [l.split() for l in open(fn) if l.startswith("MEASURE")]
    a = np.array([[float(r[5]), float(r[7]), float(r[9])] for r in rows])
    nb = 20; out = []
    for j, name in enumerate(("N0", "NA", "NB")):
        bl = np.array([b[:, j].mean() for b in np.array_split(a, nb)])
        out.append(f"{name} = {a[:, j].mean():10.2f} +- {bl.std(ddof=1)/np.sqrt(nb):6.2f}")
    print(f"{fn:28s} n={len(a):6d}  " + "   ".join(out))
