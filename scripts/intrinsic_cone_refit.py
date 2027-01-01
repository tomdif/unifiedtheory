#!/usr/bin/env python3
"""Delete the latent chart and randomly relabel the entire order between blocks."""
from intrinsic_light_cone import np, sample, fit, extend, assert_valid, cone, stats, save


def rebuild(p, m, rng):
    # Only this function supplies information to the generator. The clocks and
    # directions are returned to the evaluator and never passed to another fit.
    model = fit(p)
    result = extend(p, model, m, rng)
    return model, result


def run(seed, n0=1024, T=1.5):
    p, t, w = sample(n0, T, 4, seed)
    rng = np.random.default_rng(seed+30000)
    m = n0//2
    out = []
    for step in range(1, 4):
        n = len(p)
        reindex = rng.permutation(n)
        p = p[np.ix_(reindex, reindex)]
        try:
            model, result = rebuild(p, m, np.random.default_rng(seed+10000*step))
        except ValueError as err:
            out.append(dict(seed=seed, n=n, step=step, failure=str(err)))
            break
        est, th, wh, vals = model
        q, v, raw, pred, late = result
        assert_valid(p, pred, late)
        # Ground truth used only for coupling and scoring.
        t, w = t[reindex], w[reindex]
        if wh.shape[1] != 4:
            out.append(dict(seed=seed, n=n, step=step, failure="wrong cluster",
                            detected=int(wh.shape[1])))
            break
        U, _, Vh = np.linalg.svd(wh.T @ w)
        directions = v @ U @ Vh
        lo, hi = T*n/n0, T*(n+m)/n0
        times = np.sort(rng.uniform(lo, hi, m))
        truth = cone(times, directions, t, w)
        t = np.r_[t, times]
        w = np.vstack((w, directions))
        p = np.block([[p, np.zeros((n, m), bool)], [pred, late]])
        wrong = int(np.sum(cone(t,w,t,w) != p))
        out.append(dict(seed=seed, n=n, step=step, T=lo, estimated_T=est, end_T=hi,
                        detected=int(wh.shape[1]), cross=stats(truth, pred),
                        invalid_transitive_triples=0, whole_wrong=wrong,
                        whole_error=wrong/((n+m)*(n+m-1)//2)))
        del model, result, wh, th, vals, q, v, raw, pred, late
    return out


if __name__ == "__main__":
    runs = []
    for k in [1024, 2048]:
        for s in range(5):
            rows = run(920000+k+s, k)
            print(k, s, [round(x["cross"]["error"],4) if "cross" in x else x["failure"]
                         for x in rows], flush=True)
            runs.append(rows)
    save(runs, "intrinsic_cone_refit")
