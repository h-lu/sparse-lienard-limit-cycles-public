"""Replay the finite inputs of the degree-48 theorem from any working directory."""

import argparse
import sys

sys.dont_write_bytecode = True

import flint

from arithmetic import changes, check
from seed import certify_seed
from terminal import certify_terminal
from valleys import certify_valleys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=320, help="FLINT ball precision (default 320)")
    args = parser.parse_args()
    check(args.bits >= 192, "use at least 192 bits for the seed enclosure")
    flint.ctx.prec = args.bits
    print(f"Degree-48 certificate | python-flint {flint.__version__} | {flint.ctx.prec} bits")
    seed_ordinary, seed_incoming = certify_seed()
    prepared_support, (ordinary, positive, depths) = certify_valleys()
    certify_terminal()
    support = sorted(prepared_support | {46,47,48})
    expected = [5,9,10,11,20,21,22,23,30,31,32,33,40,41,42,46,47,48]
    check(support == expected and len(prepared_support) == 15, "exact support")
    old = changes(seed_ordinary) + changes([-s for s in ordinary])
    ordered_signs = [1, *reversed(positive), *seed_incoming, *depths, -1, 1]
    transferred = changes(ordered_signs)
    check((old,transferred) == (20,34) and old+transferred+2+2 == 58, "final count")
    print("  reflection through exterior:", " ".join("+" if s > 0 else "-" for s in ordered_signs))
    print("  support:", *support)
    print("  20 old brackets + 34 transferred brackets + 2 fold brackets + 2 simple marks = 58")
    print("All finite enclosures and count checks passed.")


if __name__ == "__main__":
    main()
