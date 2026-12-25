"""Generates the Lean certificates of the coordinate strip comparisons for the profiles of modified cores.

A modified core has q = 53 terms in format 12 x 12 x 13 and three maps L_i of ranks p_i, the
profile p = (p_0, p_1, p_2). Its rank is at least 27 as soon as the transcendence degree of its
entries exceeds 26 (37 - 2). The derivative of the entries splits into the derivative with the maps
L_i held constant and a part that factors through the entries of the L_i, of rank at most
D(p) = sum p_i (2 n_i - p_i). So the rank is at least 27 as soon as a lower bound for the rank of
the first part exceeds 26 (37 - 2) + D(p). The lower bounds of the strip comparisons come from two
integer recurrences over boxes of retained widths (see ProfileChecks/Recurrences.lean): one in the
quotient boxes and one that restores image directions. Each recurrence takes, at every state, the
largest of a seed and of the bound at a preceding state plus an entry of a closed pair table.

The script evaluates the recurrences for the profiles with p_0 <= p_1 that neither belong to the
projection test nor pass the restricted tangent test with J(n, q) = 1851, using the Jacobian bounds
J(n, q) = 1851, J((8, 11, 25), q) = 2200 and J((10, 10, 22), q) = 2116. For each profile it
records the first retained mode (none, 0, 1, 2) whose strip test passes, a path of steps that
realizes the value of each recurrence it uses, and, for each closed table entry on a path, the
closure steps that raise the base entries to it, replayed from the order in which the closure
raised them. The Lean checker recomputes the base entries and all derived values, so the
certificate holds only the structure: profile, retained mode, start states, closure steps and path
steps, all encoded as natural numbers.

Encodings (see ProfileChecks/Certificate.lean):
  closure step: kind + 8 (d + 4 (x + 16 (y + 16 (k + 16 (a + 65536 b))))), with kind 0 base,
                1 row, 2 previous row, 3 column, 4 previous column;
  path step:    d + 4 a, using the fact at position a in direction d;
  state:        c_0 + 16 (c_1 + 16 c_2).
A certificate is a list of rows: [p_0, p_1, p_2, keep code, seed kind, seed argument], the image
start, the image closure steps, the image path steps, the bottom start, the bottom closure steps
and the bottom path steps.

Usage: python3 code/profile_checks_to_lean.py [--budget W] [--out DIR]
"""
import argparse
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lean/OpenTanuki/Additivity/ExplicitPair/ProfileChecks/StripData"
MODULE = "OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData"
NAMESPACE = "OpenTanuki.Additivity.ExplicitPair.ProfileCheck"

Q = 53
N = (12, 12, 13)
R = 26
JAC = {N: 1851, (8, 11, 25): 2200, (10, 10, 22): 2116}
ORDERS = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]


def ceildiv(a, b):
    return -(-a // b)


# ---------------------------------------------------------------------------------------------
# Pair tests (as in ProfileChecks/PairTests.lean)

@lru_cache(None)
def determinantal(a, b):
    return tuple(s * (a + b - s) for s in range(min(a, b) + 1))


@lru_cache(None)
def two_blocks(a, b, c, d):
    first, second = determinantal(a, b), determinantal(c, d)
    return tuple(max(first[i] + second[s - i]
                     for i in range(max(0, s - len(second) + 1), min(s + 1, len(first))))
                 for s in range(len(first) + len(second) - 1))


def first_index(raw, value):
    return next((i for i, d in enumerate(raw) if d >= value), len(raw))


def pair_test(q, area, lower, budget, raw, projected, separate=()):
    if q >= raw[-1]:
        return area
    lower = max(lower, area + q - raw[-1], *(p - max(0, d - q) for p, d in zip(projected, raw)))
    for r in range(lower, min(area, q)):
        missing = area - r
        s = first_index(raw, q + missing)
        extra = 0
        for block_area, block_raw in separate:
            c = block_area - r
            if c > 0:
                extra += min(c, first_index(block_raw, q + c))
        if (q - r) * max(min(missing, s), extra) <= budget:
            return r
    return min(area, q)


@lru_cache(None)
def elementary(q, a, b, budget):
    if not a or not b:
        return 0
    return next((r for r in range(min(a * b, q) + 1)
                 if (q - r) * ceildiv(a * b - r, max(a, b)) <= budget), min(a * b, q))


@lru_cache(None)
def ordinary(q, n, m, a, b, budget):
    return pair_test(q, a * b, elementary(q, a, b, budget), budget,
                     determinantal(n, m), determinantal(a, b))


@lru_cache(None)
def paired_difference(n, m, h, k, a, b, c, d):
    budget = a * (n - a) + b * (m - b) + c * (h - c) + d * (k - d)
    lower = max(ordinary(Q, n, m, a, b, a * (n - a) + b * (m - b)),
                ordinary(Q, h, k, c, d, c * (h - c) + d * (k - d)))
    return pair_test(Q, a * b + c * d, lower, budget, two_blocks(n, m, h, k), two_blocks(a, b, c, d),
                     ((a * b, determinantal(n, m)), (c * d, determinantal(h, k))))


@lru_cache(None)
def shifted(a, b, cap, source, drop, budget):
    projected = determinantal(a, b)
    raw = tuple(value + s * drop + min(s, cap) * (source + s - min(s, cap))
                for s, value in enumerate(projected))
    return pair_test(Q, a * b, elementary(Q, a, b, budget), budget, raw, projected)


@lru_cache(None)
def overlap_penalty(k, f, g):
    return max(0, *(alpha * beta - alpha * (f - k + alpha) - beta * (g - k + beta)
                    for alpha in range(max(0, k - f), k + 1)
                    for beta in range(max(0, k - g), k + 1)))


@lru_cache(None)
def augmented(n, m, n_other, m_other, p, r, a, b, lower, full):
    f, g = n - p, m - r
    height, width = f + a, g + b
    if not height or not width or (not full and (not a or not b)):
        return lower
    chart_cost = f * (p - a) + g * (r - b)
    if full:
        budget = p * (n + n_other - p) + r * (m + m_other - r)
        max_group = min(n, m, 8)
    else:
        budget = f * p + a * n_other + g * r + b * m_other
        max_group = min(a, b, 8)

    def quotient(k):
        return ordinary(Q - k, n - k, m - k, height - k, width - k, chart_cost)

    directions = a + b + 1 + quotient(1) - int(f == 0) - int(g == 0)
    s_max = min(Q, height * width)
    rho_two = quotient(2) if max_group >= 2 else None
    groups = [(k, quotient(k), overlap_penalty(k, f, g)) for k in range(2, max_group + 1)]
    limit = min(height * width, lower + Q, 2 * Q) if full else min(height * width, 2 * Q)
    for rank in range(lower, limit):
        remaining = Q - rank + lower
        standard = directions - rank
        gain = max(0, (rank - 2 * s_max + rho_two + 1) // 2) if rho_two is not None else 0
        conditions = (int(remaining > 0) * max(0, standard) +
                      max(0, remaining - 1) * max(0, standard + gain))
        for k, rho, penalty in groups:
            conditions = max(conditions, remaining // k * max(0, k * (a + b) + rho - rank - penalty))
        if conditions <= budget:
            return rank
    return limit


# ---------------------------------------------------------------------------------------------
# Closure of a table, with the closure steps that raise each entry

class Closure:
    """The closure of a table by sweeps along the rows index and then the columns index, as in
    closeTable. Each raise is recorded as an event that refers to the events of the entries it
    used, so that every final entry has a derivation from base entries in creation order."""

    def __init__(self, table):
        self.rows, self.cols = len(table), len(table[0])
        self.events = []
        self.cur = [[self.event(('base', x, y), table[x][y]) for y in range(self.cols)]
                    for x in range(self.rows)]
        while True:
            changed = self.sweep_rows() | self.sweep_cols()
            if not changed:
                break
        self.value = [[self.events[self.cur[x][y]][1] for y in range(self.cols)]
                      for x in range(self.rows)]

    def event(self, how, value):
        self.events.append((how, value))
        return len(self.events) - 1

    def val(self, x, y):
        return self.events[self.cur[x][y]][1]

    def sweep_rows(self):
        changed = False
        for x in range(1, self.rows):
            for y in range(self.cols):
                start = self.val(x - 1, y)
                gains = [(ceildiv(self.val(k, y) - start, k - x + 1), k) for k in range(x, self.rows)]
                gain, k = max(gains, key=lambda g: (g[0], -g[1]))
                new = start + max(0, gain)
                if new != self.val(x, y):
                    assert new > self.val(x, y)
                    how = (('row', x, y, k, self.cur[x - 1][y], self.cur[k][y]) if gain > 0
                           else ('rowPrev', x, y, self.cur[x - 1][y]))
                    self.cur[x][y] = self.event(how, new)
                    changed = True
        return changed

    def sweep_cols(self):
        changed = False
        for y in range(1, self.cols):
            for x in range(self.rows):
                start = self.val(x, y - 1)
                gains = [(ceildiv(self.val(x, k) - start, k - y + 1), k) for k in range(y, self.cols)]
                gain, k = max(gains, key=lambda g: (g[0], -g[1]))
                new = start + max(0, gain)
                if new != self.val(x, y):
                    assert new > self.val(x, y)
                    how = (('col', x, y, k, self.cur[x][y - 1], self.cur[x][k]) if gain > 0
                           else ('colPrev', x, y, self.cur[x][y - 1]))
                    self.cur[x][y] = self.event(how, new)
                    changed = True
        return changed

    def deps(self, e):
        how = self.events[e][0]
        if how[0] == 'base':
            return []
        if how[0] in ('rowPrev', 'colPrev'):
            return [how[3]]
        return [how[4], how[5]]


def other(i):
    return (1, 2) if i == 0 else (0, 2) if i == 1 else (0, 1)


def strips(nodes, paired, seed):
    """The strip recurrence with an optimal path: returns the value, the start state, the closures
    of the three tables, and the path as a list of (direction, state after the step)."""
    closures = []
    for i in range(3):
        j, k = other(i)
        closures.append(Closure([[paired(j, k, a, b) for b in nodes[k]] for a in nodes[j]]))
    ranks, arg = {}, {}
    for state in product(*(range(len(axis)) for axis in nodes)):
        widths = tuple(axis[c] for axis, c in zip(nodes, state))
        best, how = seed(widths), None
        for i in range(3):
            if state[i]:
                earlier = list(state)
                earlier[i] -= 1
                j, k = other(i)
                length = widths[i] - nodes[i][earlier[i]]
                value = ranks[tuple(earlier)] + length * closures[i].value[state[j]][state[k]]
                if value > best:
                    best, how = value, i
        ranks[state], arg[state] = best, how
    top = tuple(len(axis) - 1 for axis in nodes)
    path, s = [], top
    while arg[s] is not None:
        i = arg[s]
        path.append((i, s))
        s = tuple(c - 1 if m == i else c for m, c in enumerate(s))
    return ranks[top], s, closures, path[::-1]


def encode_strip(start, closures, path):
    """Closure steps and path steps of a strip certificate."""
    facts, index = [], {}

    def emit(d, e):
        if (d, e) in index:
            return index[(d, e)]
        cl = closures[d]
        for dep in cl.deps(e):
            emit(d, dep)
        how = cl.events[e][0]
        if how[0] == 'base':
            code = (0, d, how[1], how[2], 0, 0, 0)
        elif how[0] == 'row':
            code = (1, d, how[1], how[2], how[3], index[(d, how[4])], index[(d, how[5])])
        elif how[0] == 'rowPrev':
            code = (2, d, how[1], how[2], 0, index[(d, how[3])], 0)
        elif how[0] == 'col':
            code = (3, d, how[1], how[2], how[3], index[(d, how[4])], index[(d, how[5])])
        else:
            code = (4, d, how[1], how[2], 0, index[(d, how[3])], 0)
        kind, dd, x, y, k, a, b = code
        assert x < 16 and y < 16 and k < 16 and a < 65536
        facts.append(kind + 8 * (dd + 4 * (x + 16 * (y + 16 * (k + 16 * (a + 65536 * b))))))
        index[(d, e)] = len(facts) - 1
        return index[(d, e)]

    steps = []
    for i, s in path:
        j, k = other(i)
        a = emit(i, closures[i].cur[s[j]][s[k]])
        steps.append(i + 4 * a)
    assert all(c < 16 for c in start)
    return [start[0] + 16 * (start[1] + 16 * start[2])], facts, steps


# ---------------------------------------------------------------------------------------------
# The two recurrences (as in ProfileChecks/Recurrences.lean)

def bottom_system(p, widths, keep, source):
    def pair(i, j, a, b):
        if j == keep:
            i, j, a, b = j, i, b, a
        if i == keep:
            cap = min(a, p[i])
            return shifted(a, b, cap, source, p[j], cap * (a + source - cap) + b * p[j])
        return ordinary(Q, a + p[i], b + p[j], a, b, a * p[i] + b * p[j])

    def seed(box):
        raw = tuple(sorted(w + (source if i == keep else p[i]) for i, w in enumerate(box)))
        if raw in ((8, 11, 25), (10, 10, 22)):
            return max(0, JAC[raw] - prod(raw) + prod(box))
        return 0

    return tuple(range(w + 1) for w in widths), pair, seed


@lru_cache(None)
def bottom(p, widths, keep, source):
    return strips(*bottom_system(p, widths, keep, source))


def image_pair(p, i, j, a, b):
    f = tuple(n - r for n, r in zip(N, p))
    n, m = N[i], N[j]
    base = ordinary(Q, n, m, f[i] + a, f[j] + b, f[i] * (p[i] - a) + f[j] * (p[j] - b))
    separate = paired_difference(n, m, m, n, a, f[j], b, f[i])
    bounds = [base, ordinary(Q, n, m, f[i], f[j], f[i] * (n - f[i]) + f[j] * (m - f[j])) + separate,
              augmented(n, m, n, m, p[i], p[j], a, b, base, False)]
    if a == p[i] and b == p[j]:
        bounds.append(augmented(n, m, n, m, a, b, a, b, min(Q, n * m), True))
    return max(bounds)


def extra_seeds(p):
    f = tuple(n - r for n, r in zip(N, p))
    out = []
    for i, j, k in ORDERS:
        if j > k or f[i] > 2 or not f[j] or not f[k]:
            continue
        for step in (range(1, p[i]) if f[i] else range(p[i] + 1)):
            widths = tuple(f[m] + step if m == i else f[m] for m in range(3))
            caps = tuple(min(widths[i], p[i]) if m == i else p[m] for m in range(3))
            source = N[i] + p[i] - step if f[i] else N[i]
            state = tuple(step if m == i else 0 for m in range(3))
            out.append((state, caps, widths, i, source))
    return out


def threshold(p):
    return R * (sum(N) - 2) + sum(r * (2 * n - r) for n, r in zip(N, p))


def restricted_passes(p):
    f = tuple(n - r for n, r in zip(N, p))
    memberships = [Q if r == n else r for n, r in zip(N, p)]
    return (JAC[N] - Q * sum(f) + 2 * Q - sum(memberships) + max(memberships)) > threshold(p)


PROJECTION = [(0, 0, 0), (0, 0, 1), (0, 1, 0)]


def strip_profiles():
    return [p for p in product(range(13), range(13), range(14))
            if p[0] <= p[1] and p not in PROJECTION and not restricted_passes(p)]


def certify(p):
    """The certificate rows of profile p and the certified value."""
    f = tuple(n - r for n, r in zip(N, p))
    for keep in (None, 0, 1, 2):
        widths = tuple(N[i] if i == keep else f[i] for i in range(3))
        source = 0 if keep is None else N[keep]
        b_value, b_start, b_closures, b_path = bottom(p, widths, keep, source)
        nodes = tuple((r,) if i == keep else tuple(range(r + 1)) for i, r in enumerate(p))
        pair = lambda i, j, a, b: image_pair(p, i, j, a, b)
        if keep is None:
            tangent = max(0, JAC[N] - prod(N) + prod(f))
            inside = max(b_value, tangent)
            seeds = {(0, 0, 0): (inside, ('init',))}
            for idx, (state, caps, w, i, src) in enumerate(extra_seeds(p)):
                value = bottom(caps, w, i, src)[0]
                if value > seeds.get(state, (0, None))[0]:
                    seeds[state] = (value, ('extra', idx, caps, w, i, src))
            value, start, closures, path = strips(nodes, pair,
                                                  lambda w: seeds.get(w, (0, None))[0])
            dimension = value
        else:
            inside = b_value
            value, start, closures, path = strips(nodes, pair, lambda w: 0)
            dimension = inside + value
        project_cost = sum(r * (2 * n - r) if i == keep else r * (n - r)
                           for i, (n, r) in enumerate(zip(N, p)))
        projected = min(widths) > 0 and inside - project_cost > R * (sum(widths) - 2)
        if not dimension > threshold(p):
            # the checker certifies the full comparison; no profile needs the projected one
            assert not projected, (p, keep)
            continue
        image = encode_strip(start, closures, path)
        keep_code = 0 if keep is None else keep + 1
        if keep is None:
            seed_value, who = seeds.get(start, (0, None))
            if who is None or seed_value == 0:
                kind, arg, bottom_rows = 0, 0, [[], [], []]
            elif who[0] == 'init':
                if inside == tangent:
                    kind, arg, bottom_rows = 1, 0, [[], [], []]
                else:
                    kind, arg = 2, 0
                    bottom_rows = encode_strip(b_start, b_closures, b_path)
            else:
                _, idx, caps, w, i, src = who
                _, s2, cl2, path2 = bottom(caps, w, i, src)
                kind, arg = 3, idx
                bottom_rows = encode_strip(s2, cl2, path2)
        else:
            kind, arg = 0, 0
            bottom_rows = encode_strip(b_start, b_closures, b_path)
        rows = [[p[0], p[1], p[2], keep_code, kind, arg]] + list(image) + list(bottom_rows)
        return rows, keep, dimension
    raise AssertionError(f"profile {p} is not covered by a full strip comparison")


# ---------------------------------------------------------------------------------------------
# Lean output

def wrap_list(values, indent):
    """A Lean list literal of natural numbers, wrapped at 100 columns."""
    if not values:
        return "[]"
    tokens = [str(v) + ("," if idx + 1 < len(values) else "]") for idx, v in enumerate(values)]
    lines, line = [], "[" + tokens[0]
    for token in tokens[1:]:
        if indent + len(line) + 1 + len(token) > 100:
            lines.append(line)
            line = token
        else:
            line += " " + token
    lines.append(line)
    return ("\n" + " " * indent).join(lines)


def cert_literal(rows):
    """A certificate on one line if it fits, and otherwise one row per line."""
    flat = "[" + ", ".join(wrap_list(row, 1000) for row in rows) + "]"
    if 4 + len(flat) + 1 <= 100:
        return flat
    inner = [wrap_list(row, 8) for row in rows]
    return "[" + ",\n      ".join(inner) + "]"


def chunk_module(index, total, certs, first, last):
    name = f"Chunk{index:02d}"
    body = ",\n    ".join(cert_literal(rows) for rows, _, _ in certs)
    profiles = ", ".join(f"({r[0][0]}, {r[0][1]}, {r[0][2]})" for r, _, _ in certs)
    return f"""import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Certificate

/-! Certificates of the strip comparisons, part {index} of {total}: the strip profiles number
{first} to {last} in lexicographic order. Each certificate gives the retained mode, the kind of the
starting bound, and the closure steps and path steps of the recurrences it uses, encoded as in
`Certificate.lean`. -/

namespace {NAMESPACE}

/-- The certificates of the strip profiles number {first} to {last}. -/
noncomputable def strip{name} : List (List (List ℕ)) :=
  [{body}]

/-- The profiles of these certificates. -/
theorem strip{name}_profiles : strip{name}.map certProfile =
    [{profiles}] := by
  decide +kernel

/-- Every certificate of part {index} is accepted. -/
theorem strip{name}_check : strip{name}.all checkProfile = true := by
  decide +kernel

end {NAMESPACE}
"""


def weight(rows):
    """The kernel memory of a certificate, in units of about 9 MB: its base entries of the image
    recurrence, half its image closure steps, and a quarter of its base entries of the recurrence in
    quotient boxes (a fit of the peak memory of the checks)."""
    image_base = sum(1 for c in rows[2] if c % 8 == 0)
    bottom_base = sum(1 for c in rows[5] if c % 8 == 0)
    return image_base + len(rows[2]) / 2 + bottom_base / 4


def split(certs, budget):
    """Consecutive chunks of certificates of total weight at most `budget` (or one certificate)."""
    chunks, current, total = [], [], 0
    for cert in certs:
        w = weight(cert[0])
        if current and total + w > budget:
            chunks.append(current)
            current, total = [], 0
        current.append(cert)
        total += w
    chunks.append(current)
    return chunks


ASSEMBLY = """{imports}

/-!
# Profile checks: the strip comparisons for all strip profiles

The `1020` strip profiles are the profiles `p` with `p₀ ≤ p₁` that are neither projection profiles
nor pass the restricted tangent test with the Jacobian bound `1851`. For each of them a certificate
in the modules `StripData/Chunk*.lean` is accepted by `checkProfile`, so by `checkProfile_sound`
each strip profile passes the strip comparison whenever `J(n, q) ≥ 1851`,
`J((8, 11, 25), q) ≥ 2200` and `J((10, 10, 22), q) ≥ 2116` (`stripComparison_of_mem`). The
certificates use no retained mode for `1013` profiles, mode 1 for `(0, 8, 0)`, `(0, 9, 0)`,
`(0, 9, 1)` and `(1, 9, 0)`, and mode 2 for `(0, 0, 9)`, `(0, 0, 10)` and `(0, 1, 10)`.
-/

namespace {namespace}

/-- The certificates of all strip profiles, in lexicographic order of the profiles. -/
noncomputable def stripCertificates : List (List (List ℕ)) :=
  {chunks}

/-- The certificates are those of the strip profiles, in order. -/
theorem stripCertificates_profiles : stripCertificates.map certProfile = stripProfiles := by
  decide +kernel

/-- Every certificate is accepted. -/
theorem stripCertificates_check : stripCertificates.all checkProfile = true := by
  simp only [stripCertificates, List.all_append, {checks},
    Bool.and_self]

/-- Every strip profile passes the strip comparison whenever `J₀ ≥ 1851`, `J₁ ≥ 2200` and
`J₂ ≥ 2116`, where `J₀`, `J₁` and `J₂` are lower bounds for the transcendence degrees of the entries
of generic sums of `53` pure tensors in the formats `12 × 12 × 13`, `8 × 11 × 25` and
`10 × 10 × 22`. -/
theorem stripComparison_of_mem {{J₀ J₁ J₂ : ℕ}} (h₀ : 1851 ≤ J₀) (h₁ : 2200 ≤ J₁) (h₂ : 2116 ≤ J₂) :
    ∀ p ∈ stripProfiles, StripComparison J₀ J₁ J₂ p := by
  intro p hp
  rw [← stripCertificates_profiles] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact checkProfile_sound (List.all_eq_true.1 stripCertificates_check c hc) h₀ h₁ h₂

end {namespace}
"""


def join_wrapped(names, sep, indent):
    """Names joined by `sep`, wrapped at 100 columns."""
    lines, line = [], ""
    for idx, name in enumerate(names):
        piece = name + (sep.rstrip() if idx + 1 < len(names) else "")
        if line and indent + len(line) + 1 + len(piece) > 100:
            lines.append(line)
            line = piece
        else:
            line = piece if not line else line + " " + piece
    lines.append(line)
    return ("\n" + " " * indent).join(lines)


def assembly_module(count):
    names = [f"Chunk{i:02d}" for i in range(count)]
    return ASSEMBLY.format(
        imports="\n".join(f"import {MODULE}.{name}" for name in names),
        namespace=NAMESPACE,
        chunks=join_wrapped([f"strip{name}" for name in names], " ++", 2),
        checks=join_wrapped([f"strip{name}_check" for name in names], ",", 4))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--budget", type=float, default=420,
                        help="largest weight of the certificates of one module (see weight)")
    parser.add_argument("--out", type=Path, default=OUT,
                        help="the directory of the chunk modules; StripComparisons.lean goes to its parent")
    args = parser.parse_args()
    profiles = strip_profiles()
    assert len(profiles) == 1020
    certs = [certify(p) for p in profiles]
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    for old in out.glob("Chunk*.lean"):
        old.unlink()
    chunks = split(certs, args.budget)
    first = 0
    for index, chunk in enumerate(chunks):
        text = chunk_module(index, len(chunks), chunk, first, first + len(chunk) - 1)
        (out / f"Chunk{index:02d}.lean").write_text(text)
        first += len(chunk)
    (out.parent / "StripComparisons.lean").write_text(assembly_module(len(chunks)))
    keeps = {}
    for _, keep, _ in certs:
        keeps[keep] = keeps.get(keep, 0) + 1
    print(f"wrote {len(chunks)} modules for {len(certs)} profiles; retained modes {keeps}")
    print(f"minimum margin {min(d - threshold(p) for p, (_, _, d) in zip(profiles, certs))}")


if __name__ == "__main__":
    main()
