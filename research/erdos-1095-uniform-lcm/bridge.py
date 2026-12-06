"""Certify g(k) < L_k on blocks of consecutive integers by a finite sieve."""
from argparse import ArgumentParser
from bisect import bisect_right
from itertools import accumulate
from math import isqrt

LIMIT = 4_000_000
SCALE = 1 << 48


def primes_upto(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((n - p * p) // p + 1)
    return [p for p in range(n + 1) if sieve[p]]


def ceildiv(a, b):
    return (a + b - 1) // b


def prefix(values):
    return list(accumulate(values, initial=0))


primes = primes_upto(LIMIT)
inverse = prefix(ceildiv(SCALE, p) for p in primes)
squares = prefix(ceildiv(SCALE, p * p) for p in primes)
log_lo = prefix(p.bit_length() - 1 for p in primes)
log_hi = prefix((p - 1).bit_length() for p in primes)


def block(a, b, y, z):
    """Augment primes up to y. Omit primes in (z,a]. Bound every k in [a,b]."""
    if not (3 <= y < z < a <= b and z * 2 > b and y * y > 2 * b and 2 * (b-z+1) < z):
        return None
    omitted_bits, small_bits, retained_squares, omitted_inverse, omitted_count = block_totals(a, b, y, z)
    H = omitted_bits - small_bits
    # Retained large primes have bad density at most b/p^2. Omitted primes
    # have bad density at most (b+1)/p - 1 from their two Lucas digits.
    bad = b * retained_squares + (b + 1) * omitted_inverse - SCALE * omitted_count
    M = max(1, ceildiv(bad, SCALE))
    r = 6 * M - 1
    margin = H - 2 * r * b.bit_length() - 3 * M - 3
    return margin, M, H, y, z


def block_totals(a, b, y, z):
    """Return the five prefix-sum differences used by the integer margin."""
    i, j, m, n = (bisect_right(primes, x) for x in (y, z, a, b))
    return (
        log_lo[m] - log_lo[j],
        log_hi[i],
        squares[j] - squares[i] + squares[n] - squares[m],
        inverse[m] - inverse[j],
        m - j,
    )


def blocks(start):
    a = start
    while a <= LIMIT:
        b = min(LIMIT, a + a // 200)
        yield a, b, a // 72, a - a // 16
        a = b + 1


def prefix_trace(start, boundaries=()):
    """Propose interval lengths and running totals at all block cutoffs."""
    cutoffs = sorted({cutoff for parameters in blocks(start) for cutoff in parameters}.union(boundaries))
    previous = 0
    for cutoff in cutoffs:
        count = bisect_right(primes, cutoff)
        yield (cutoff, count - previous, log_lo[count], log_hi[count],
               squares[count], inverse[count], count)
        previous = count


def verify(start):
    count = 0
    smallest_margin = None
    for a, b, y, z in blocks(start):
        result = block(a, b, y, z)
        if not result or result[0] < 0:
            raise ValueError((a, b, result))
        smallest_margin = result[0] if smallest_margin is None else min(smallest_margin, result[0])
        count += 1
    print(f'Checked {start} through {LIMIT} in {count} blocks. Minimum bit margin {smallest_margin}.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--emit-block-totals', action='store_true',
                        help='print the five untrusted numeric inputs per block for Lean')
    output.add_argument('--emit-prefix-trace', action='store_true',
                        help='print the proposed cutoff intervals and running totals for Lean')
    parser.add_argument('--prefix-boundary', action='append', type=int, default=[],
                        help='include an additional cutoff when emitting the prefix trace')
    args = parser.parse_args()
    if args.prefix_boundary and not args.emit_prefix_trace:
        parser.error('--prefix-boundary requires --emit-prefix-trace')
    if any(not 0 < boundary <= LIMIT for boundary in args.prefix_boundary):
        parser.error('--prefix-boundary must lie in the finite sieve range')
    if args.emit_block_totals:
        for parameters in blocks(100_000):
            print(*block_totals(*parameters))
    elif args.emit_prefix_trace:
        for row in prefix_trace(100_000, args.prefix_boundary):
            print(*row)
    else:
        verify(100_000)
