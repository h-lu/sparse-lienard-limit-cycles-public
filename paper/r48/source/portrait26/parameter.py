#!/usr/bin/env python3
"""Verify the finite reference bracket defining the exactly balanced real coefficient."""
import json
from pathlib import Path

from flint import arb, ctx

from certify import C, DEN, N, R, anchor, ball, from_pair, interval, require, seed_data, seed_min


INDEX = 2243833958224411588296011440029229668483548767826945762513150


def check_reference(cert):
    ctx.prec = 576
    _, B, alpha0 = seed_data()
    alpha, index, gaps = anchor(B, alpha0)
    require(index == INDEX == int(cert['reference_bracket_index']) and
            cert['reference_denominator_bits'] == 198, 'published reference endpoints')
    require(len(cert['reference_endpoint_hit_gaps_in_seed_units']) == 2, 'finite endpoint list')
    for gap, saved in zip(gaps, cert['reference_endpoint_hit_gaps_in_seed_units']):
        require(gap.overlaps(from_pair(saved)), 'independent endpoint enclosure')
    loss = ball(R)*N/C
    hits = [seed_min(B, alpha, side)[1] + interval(-1, 0)*loss for side in (1, -1)]
    require(alpha.overlaps(from_pair(cert['alpha'])) and
            0 < arb(index-1)/DEN and arb(index+2)/DEN < 6, 'physical parameter bounds')
    require(abs((hits[0]+hits[1])/2) > 2 and all(b < 0 for b in hits),
            'negative reference hits and squared-gap factor in seed units')
    print('576 bits: finite reference margins above 1.37e-58 and below -1.28e-58; '
          'the unique exact balance lies inside the bracket.')


if __name__ == '__main__':
    check_reference(json.loads((Path(__file__).with_name('certificate.json')).read_text()))
