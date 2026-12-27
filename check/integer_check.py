#!/usr/bin/env python3
"""integer_check.py -- independent exact-integer checks for the four sections and the counting steps.

  python check/integer_check.py                all rows; ends with BAD=0 and EXIT=0
  python check/integer_check.py --plant NAME   repeat with one planted fault; EXIT=1 when it is caught

Points of F_2^6 are the numbers 1..63 (bit i = coordinate i); a functional f in 1..63 stands for the
hyperplane {x : f.x = 0}.  The program reads data/sections.json and the lists in the Lean modules, and it
recomputes everything else from the definitions.

Rows
  A  data/sections.json equals the lists in the Lean modules
  B  each of the four lists is an abstract section: 45 planes, five through every point, no common line
  C  focal points and beta-flats, by testing all 63 * 63 pairs; each beta-flat has one focal point and back
  D  dimension of the span of the focal points and all functionals that vanish on them
  E  the alternating forms of the two spanning examples, their radical and the weights of all functionals
  F  the counting steps of the global bounds: 15 alpha-points, 112 other points, 2032 other flats
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, '..', 'src', 'FanoSections')
#        name        focal points, dimension of their span, functionals vanishing on them
EXPECT = {'6D': (11, 6, [0]), '5D': (15, 5, [0, 32]), '4D': (15, 4, [0, 22, 32, 54]), '6Db': (11, 6, [0])}
FORM_ROWS, RADICAL = [4, 8, 1, 2, 0, 0], [0, 16, 32, 48]
WEIGHTS = {2: 4, 4: 14, 6: 36, 8: 9}
PLANTS = ('transcription', 'block', 'degree', 'focal', 'beta', 'dimension', 'form', 'radical', 'weights', 'count',
          'alpha')


def dot(f, x):
    return bin(f & x).count('1') % 2


def rank(vectors):
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def lean_lists(name):
    with open(os.path.join(SRC, 'Sections', name), encoding='utf-8') as f:
        text = f.read().replace('\r\n', '\n')
    out = {}
    for m in re.finditer(r'^def (\w+) : List (\(List Nat\)|Nat) := (\[.*?\])\n(?=/--|\n|end)', text, re.S | re.M):
        body = m.group(3)
        if m.group(2) == 'Nat':
            out[m.group(1)] = [int(t) for t in re.findall(r'\d+', body)]
        else:
            out[m.group(1)] = [[int(t) for t in re.findall(r'\d+', r)] for r in re.findall(r'\[([\d, ]+)\]', body)]
    return out


def is_plane(block):
    s = set(block)
    return len(block) == len(s) == 7 and all(1 <= x < 64 for x in s) and all(x ^ y in s for x in s for y in s if x != y)


def pairs_of(blocks):
    """All (f, P) such that every block inside the hyperplane f passes through P."""
    out = []
    for f in range(1, 64):
        inside = [set(B) for B in blocks if all(dot(f, x) == 0 for x in B)]
        out += [(f, P) for P in range(1, 64) if all(P in B for B in inside)]
    return out


def apply_form(rows, x):
    out = 0
    for i, r in enumerate(rows):
        if x >> i & 1:
            out ^= r
    return out


def main(argv):
    plant = None
    if argv:
        if len(argv) != 2 or argv[0] != '--plant' or argv[1] not in PLANTS:
            print(__doc__)
            print('plants: ' + ' '.join(PLANTS))
            return 2
        plant = argv[1]
    total = failures = 0

    def row(letter, text, count, bad):
        nonlocal total, failures
        total += count
        failures += len(bad)
        print('%s %-62s %7d %s' % (letter, text, count, 'ok' if not bad else 'BAD %d: %s' % (len(bad), bad[0])))

    with open(os.path.join(HERE, '..', 'data', 'sections.json'), encoding='utf-8') as f:
        data = json.load(f)['sections']
    lean = lean_lists('ExampleData.lean')
    if plant == 'transcription':
        data['5D']['blocks'][7][3] ^= 1

    bad, count = [], 0
    if sorted(data) != sorted(EXPECT):
        bad.append('names of the sections')
    for n in EXPECT:
        for key, prefix in (('blocks', 'section'), ('focal_points', 'foci'), ('beta_flats', 'betas')):
            if lean.get(prefix + n) != data[n][key]:
                bad.append('%s: %s' % (n, key))
            count += 7 * 45 if key == 'blocks' else len(data[n][key])
    row('A', 'integers equal to the Lean lists', count, bad)

    if plant == 'block':
        data['6D']['blocks'][44] = list(data['6D']['blocks'][0])
    if plant == 'degree':
        data['4D']['blocks'].pop()
    bad, count = [], 0
    for n in EXPECT:
        K = data[n]['blocks']
        bad += [] if len(K) == 45 else ['%s: %d blocks' % (n, len(K))]
        bad += ['%s: block %d is not a plane' % (n, i) for i, B in enumerate(K) if not is_plane(B)]
        bad += ['%s: degree of %d' % (n, x) for x in range(1, 64) if sum(x in B for B in K) != 5]
        bad += ['%s: blocks %d, %d' % (n, i, j) for i in range(len(K)) for j in range(i) if len(set(K[i]) & set(K[j])) > 1]
        count += 1 + len(K) + 63 + len(K) * (len(K) - 1) // 2
    row('B', 'four abstract sections', count, bad)

    bad, count, foci = [], 0, {}
    for n in EXPECT:
        got = pairs_of(data[n]['blocks'])
        if plant == 'focal' and n == '4D':
            got = got[:-1]
        F, G = sorted({P for _, P in got}), sorted({f for f, _ in got})
        if plant == 'beta' and n == '6Db':
            G = G[1:] + [63]
        if not len(got) == len(F) == len(G) == EXPECT[n][0]:
            bad.append('%s: %d pairs, %d focal points, %d beta-flats' % (n, len(got), len(F), len(G)))
        if F != data[n]['focal_points'] or G != data[n]['beta_flats']:
            bad.append('%s: lists differ' % n)
        foci[n] = F
        count += 63 * 63
    row('C', 'focal points and beta-flats: 11, 15, 15, 11', count, bad)

    bad, count = [], 0
    for n, (_, dim, ann) in EXPECT.items():
        r = rank(foci[n]) + (1 if plant == 'dimension' and n == '5D' else 0)
        got = [h for h in range(64) if all(dot(h, P) == 0 for P in foci[n])]
        if r != dim or got != ann or len(ann) != 2 ** (6 - dim):
            bad.append('%s: dimension %d, functionals %s' % (n, r, got))
        count += 65
    row('D', 'span of the focal points: dimensions 6, 5, 4, 6', count, bad)

    bad, count = [], 0
    for n in ('6D', '6Db'):
        rows = list(FORM_ROWS)
        if plant == 'form' and n == '6Db':
            rows[5] = 16
        G = [apply_form(rows, x) for x in range(64)]
        pairs = set(pairs_of(data[n]['blocks']))
        bad += ['%s: not alternating' % n for x in range(64) for y in range(64)
                if dot(G[x], y) != dot(G[y], x) or dot(G[x], x)]
        bad += ['%s: focal point %d' % (n, P) for P in foci[n] if (G[P], P) not in pairs]
        rad = [x for x in range(64) if G[x] == 0]
        if plant == 'radical' and n == '6D':
            rad = rad[:-1]
        bad += [] if rad == RADICAL else ['%s: radical %s' % (n, rad)]
        w = {}
        for h in range(1, 64):
            k = sum(dot(h, P) for P in foci[n])
            w[k] = w.get(k, 0) + 1
        if plant == 'weights' and n == '6D':
            w[2] -= 1
        bad += [] if w == WEIGHTS else ['%s: weights %s' % (n, sorted(w.items()))]
        count += 64 * 64 + len(foci[n]) + 64 + 63
    row('E', 'alternating forms and weights of the two 11-point examples', count, bad)

    # Counting.  Two-dimensional subspaces of F_2^7 as pairs x < y < x^y; each has six ordered bases.
    lines = sum(1 for x in range(1, 128) for y in range(x + 1, 128) if y < x ^ y)
    beta_max, rest = divmod(127 * 2 * 15, 6)
    if plant == 'count':
        beta_max -= 1
    bad, count = [], 0
    for ok, name in ((lines == 2667 == 127 * 126 // 6 == 127 * 63 // 3, 'number of five-dimensional subspaces'),
                     (rest == 0 and beta_max == 635, 'at most 635 beta-flats'),
                     (lines - beta_max == 2032, 'at least 2032 other subspaces')):
        bad += [] if ok else [name]
        count += 1
    # Alpha-points.  m = largest number of alpha-points in a hyperplane, n = their number; for a pencil of
    # three hyperplanes with common part of t alpha-points, n + 2t <= 3m.
    worst = 0
    for m in range(16):
        for spans in (False, True):
            if spans and (m < 10 or m > 11):
                continue                                    # SB2: a spanning list of length >= 10 has length <= 11
            if m <= 4:
                t = m                                       # some hyperplane of the section contains all m points
            elif m <= 8:
                t = 5                                       # ... contains five of them
            elif m == 9:
                t = 6                                       # a pencil through four points contains six
            else:
                t = m - 2 if spans else m                   # SB2: at most two points outside; else all inside
            count += 1
            worst = max(worst, 3 * m - 2 * t)
    if plant == 'alpha':
        worst += 1
    bad += [] if worst == 15 else ['largest number of alpha-points %d' % worst]
    bad += [] if 127 - worst == 112 else ['at least 112 other points']
    row('F', 'counting steps: 15, 112, 635, 2032', count + 2, bad)

    code = 0 if failures == 0 else 1
    print('CHECKS=%d' % total)
    print('BAD=%d' % failures)
    print('FloatOps=0')
    print('EXIT=%d' % code)
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
