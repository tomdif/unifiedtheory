#!/usr/bin/env python3
"""Remove the old radius search's arbitrary 1e-14 floor, using audited bounds."""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from verify_yang_mills_wilson_certificate import tube_slack, bound_record
from wilson_observable_refinement import refine
from yang_mills_second_correction import interval_record

ROOT = Path(__file__).resolve().parents[1]


def main():
    source = ROOT/'data/yang_mills_spectral_second_audit.json'
    candidate = ROOT/'data/yang_mills_spectral_second_candidates.json'
    audit = json.loads(source.read_text())
    assert audit['status'] == 'PASS'
    assert audit['candidate_sha256'] == hashlib.sha256(candidate.read_bytes()).hexdigest()
    # Only the Taylor audit's reference is already a true unitary transport
    # enclosure. The older midpoint reference has a different meaning.
    assert audit['path_Taylor_order'] == 10
    raw = json.loads(candidate.read_text())
    first_path = ROOT/'data/yang_mills_linear_correction_candidates.json'
    assert raw['first_candidate_sha256'] == hashlib.sha256(first_path.read_bytes()).hexdigest()
    first = json.loads(first_path.read_text())['candidates'][raw['first_candidate_index']]
    duration = F(first['times'][-1])
    certificates = []
    for certificate in audit['certificates']:
        curvature = F(certificate['M']['rational'])
        residual = F(certificate['R']['rational'])
        assert residual > 0
        radius = 2*duration*residual
        slack = tube_slack(F(0), duration, curvature, residual, radius)
        if slack <= 0:
            raise ValueError('Floor-free trial radius failed its sufficient inequality')
        lo, hi = map(F, certificate['transport_reference_interval']['rational'])
        lower, upper, _, _ = refine(lo, hi, 4*radius)
        old_lo, old_hi = map(F, certificate['continuum_interval']['rational'])
        assert old_lo <= lower <= upper <= old_hi
        certificates.append({**certificate, 'rho': bound_record(radius),
                             'strict_tube_slack': bound_record(slack),
                             'continuum_interval': interval_record(lower, upper)})
    output = {'status': 'PASS', 'source_audit_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
              'candidate_sha256': audit['candidate_sha256'],
              'method': 'Reuse exact full residual and true transport enclosures; verify rho=2TR without an arbitrary positive floor.',
              'certificates': certificates}
    (ROOT/'data/yang_mills_iterated_sharpened_audit.json').write_text(json.dumps(output, indent=2)+'\n')
    for certificate in certificates:
        print(certificate['name'], certificate['continuum_interval']['decimal_outward'])


if __name__ == '__main__':
    main()
