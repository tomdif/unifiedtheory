#!/usr/bin/env python3
"""Certify V+z again, with its required time component div_V z.

Uses the previously verified full linear residual S, and exactly bounds z and
D_V z over every Hermite segment. The nonlinear defect is bounded analytically.
"""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time
import yang_mills_fourier_2d as a
from verify_yang_mills_linear_correction import interval_record

ROOT = Path(__file__).resolve().parents[1]


def main():
    candidate_path = ROOT/'data/yang_mills_linear_correction_candidates.json'
    linear_path = ROOT/'data/yang_mills_linear_correction_audit.json'
    raw = json.loads(candidate_path.read_text())
    linear = json.loads(linear_path.read_text())
    assert linear['status'] == 'PASS'
    assert linear['candidate_sha256'] == hashlib.sha256(candidate_path.read_bytes()).hexdigest()
    results = []
    for candidate, certificate in zip(raw['candidates'], linear['certificates']):
        start = time.perf_counter()
        times = list(map(F, candidate['times']))
        nodes = [a.read_node(x) for x in candidate['base_nodes']]
        znodes = [a.read_node(x) for x in candidate['correction_nodes']]
        slopes = [[a.read_node(x) for x in pair] for pair in candidate['correction_slopes']]
        z_bound = dz_bound = curl_bound = F(0)
        for i, (left, right) in enumerate(zip(times, times[1:])):
            v = a.affine(nodes[i], nodes[i+1])
            z = a.hermite(znodes[i], znodes[i+1], *slopes[i], right-left)
            dz = [[a.covariant(v, z[j], k) for j in range(2)] for k in range(2)]
            z_bound = max(z_bound, a.pair_bound(z))
            dz_bound = max(dz_bound, sum(a.vbound(dz[k][j]) for k in range(2) for j in range(2)))
            curl_bound = max(curl_bound, a.vbound(a.vadd(dz[0][1], a.vscale(dz[1][0], -1))))
        m = F(certificate['M']['rational'])
        s = F(certificate['S']['rational'])
        duration = times[-1]
        # W=V+z, Psi_W=div_V z. Its full defect is s-Q_V(z,D_Vz)-C(z).
        new_residual = s+6*z_bound*dz_bound+4*z_bound**3
        new_curvature = m+curl_bound+z_bound**2
        # The original verifier checked z(0)=A0-V(0), so W(0)=A0 exactly.
        radius = a.choose_radius(F(0), duration, new_curvature, new_residual)
        slack = a.tube_slack(F(0), duration, new_curvature, new_residual, radius)
        assert slack > 0
        midpoint = list(map(F, certificate['corrected_midpoint_interval']['rational']))
        path_error = F(certificate['corrected_path_operator_error']['rational'])
        lo, hi, _, _ = a.refine(*midpoint, path_error+4*radius)
        blo, bhi = map(F, certificate['baseline_continuum_interval']['rational'])
        alo, ahi = map(F, certificate['corrected_continuum_interval']['rational'])
        assert max(lo, alo) <= min(hi, ahi)
        result = {'status': 'PASS', 'time_segments': len(times)-1,
                  'base_cutoff': candidate['base_cutoff'], 'correction_cutoff': candidate['correction_cutoff'],
                  'Z_all_time': a.bound_record(z_bound), 'D_V_z_all_time': a.bound_record(dz_bound),
                  'covariant_curl_z_all_time': a.bound_record(curl_bound),
                  'new_full_residual_bound': a.bound_record(new_residual),
                  'new_curvature_bound': a.bound_record(new_curvature),
                  'new_tube_radius': a.bound_record(radius), 'strict_tube_slack': a.bound_record(slack),
                  'continuum_interval': interval_record(lo, hi),
                  'gain_over_uncorrected_width_lower': a.decimal_out((bhi-blo)/(hi-lo), 6),
                  'gain_over_adjoint_width_lower': a.decimal_out((ahi-alo)/(hi-lo), 6),
                  'verification_seconds_diagnostic': time.perf_counter()-start}
        results.append(result)
        print('Recentered',len(times)-1,'segments:',result['continuum_interval']['decimal_outward'],
              'gain >=',result['gain_over_uncorrected_width_lower'],flush=True)
    output = {'status': 'PASS', 'method': 'New relative-gauge tube about W=V+z with Psi=div_V z',
              'linear_audit_sha256': hashlib.sha256(linear_path.read_bytes()).hexdigest(),
              'candidate_sha256': linear['candidate_sha256'], 'certificates': results}
    (ROOT/'data/yang_mills_recentered_correction_audit.json').write_text(json.dumps(output, indent=2)+'\n')


if __name__ == '__main__':
    main()
