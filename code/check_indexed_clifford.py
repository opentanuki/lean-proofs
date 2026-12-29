"""Expand recognized coordinate programs in the blade basis.

Read the Lean sign and routing expressions as a unit, then enumerate the
ordered products and combinations without consulting the map or circuit ID.
"""

import re


REGRESSIVE = """private def bladeSign (i j : ℕ) : ℤ :=
  (-1 : ℤ) ^ Blade.swaps 4 i j

/-- The products of pairs whose complements are disjoint, with their orientation signs. -/
def program (R : Type*) [CommRing R] (u v : Fin 16 → R) : Fin 16 → R :=
  let c := ProjectiveGeometricAlgebra.complementIndex
  let input (w : Fin 16 → R) (i : Fin 16) :=
    (bladeSign (c i).val (15 - (c i).val) : R) * w (c i)
  fun k =>
    (bladeSign (15 - (c k).val) (c k).val : R) *
      ∑ i : Fin 16, ∑ j : Fin 16 with i.val &&& j.val = 0 ∧ i.val ||| j.val = (c k).val,
        (bladeSign i.val j.val : R) * input u i * input v j"""

SWAPS = """private def bladeSign (i j : Fin 32) : ℤ :=
  (-1 : ℤ) ^ Blade.swaps 5 i.val j.val"""

METRIC = SWAPS + """ *
    (-1) ^ (Finset.univ.filter fun s : Fin 5 => 4 ≤ s.val ∧ i.val.testBit s ∧ j.val.testBit s).card"""

LEFT = SWAPS + """ *
    (-1) ^ (Finset.univ.filter fun s : Fin 5 => 4 ≤ s.val ∧ i.val.testBit s).card"""

SANDWICH = METRIC + """

private def reverseSign (i : Fin 32) : ℤ :=
  let d := Blade.grade 5 i.val
  (-1) ^ (d * (d - 1) / 2)

/-- Multiply the even blades by the vector and retain the vector part after reversion. -/
def program (R : Type*) [CommRing R] (u : Fin 16 → R) (v : Fin 5 → R) : Fin 5 → R :=
  let e := Blade.evenIndex 5
  let mid := Vector.ofFn fun t : Fin 32 =>
    ∑ i : Fin 16, ∑ j : Fin 5 with (e i).val ^^^ (Blade.vector 5 j).val = t.val,
      (bladeSign (e i) (Blade.vector 5 j) : R) * u i * v j
  fun k =>
    ∑ i : Fin 16, ∑ t : Fin 32 with t.val ^^^ (e i).val = (Blade.vector 5 k).val,
      (bladeSign t (e i) : R) * mid[t] * (reverseSign (e i) : R) * u i"""

SQUARE = METRIC + """

/-- Combine the two occurrences of each off-diagonal monomial. -/
private def squareWeight (i j : Fin 32) : ℤ :=
  if i ≤ j then if i = j then bladeSign i j else bladeSign i j + bladeSign j i else 0

/-- The direct circuit with products grouped by their blade indices. -/
def program (R : Type*) [CommRing R] (u : Fin 32 → R) : Fin 32 → R :=
  fun k =>
    ∑ i : Fin 32, ∑ j : Fin 32 with
        i.val ^^^ j.val = k.val ∧ squareWeight i j ≠ 0,
      (squareWeight i j : R) * u i * u j"""


def expand(source):
    match = re.search(r"^private def bladeSign .*?^def program .*?(?=\n\n|\Z)", source, re.M | re.S)
    if not match:
        return None
    block = match[0]
    if block == REGRESSIVE:
        return regressive()
    if block == SANDWICH:
        return sandwich()
    if block == SQUARE:
        return multiplications("square")
    conditions = [(METRIC, "i.val ^^^ j.val = k.val", "product"),
                  (SWAPS, "i.val &&& j.val = 0 ∧ i.val ||| j.val = k.val", "outer"),
                  (LEFT, "i.val &&& j.val = i.val ∧ i.val ^^^ j.val = k.val", "left")]
    for sign, route, op in conditions:
        if block == sign + f"""

/-- The direct circuit with products grouped by their blade indices. -/
def program (R : Type*) [CommRing R] (u v : Fin 32 → R) : Fin 32 → R :=
  fun k =>
    ∑ i : Fin 32, ∑ j : Fin 32 with
        {route},
      (bladeSign i j : R) * u i * v j""":
            return multiplications(op)
    return None


def header(*sizes):
    lines = ["input " + " ".join(f"{v}{i}" for i in range(n)) for v, n in zip("ab", sizes)]
    return lines + ["output " + " ".join(f"o{k}" for k in range(sizes[-1]))]


def orientation(a, b):
    # Count a generator of the first blade preceding a lower one of the second.
    inversions = sum(1 for i in range(5) for j in range(i) if a & (1 << i) and b & (1 << j))
    return -1 if inversions % 2 else 1


def metric(a, b):
    return orientation(a, b) * (-1 if a >= 16 and b >= 16 else 1)


def combination(destination, terms):
    expression = []
    for coefficient, name in terms:
        if expression:
            expression.append(" - " if coefficient < 0 else " + ")
        elif coefficient < 0:
            expression.append("-")
        if abs(coefficient) != 1:
            expression.append(f"{abs(coefficient)}*")
        expression.append(name)
    return f"{destination} = " + "".join(expression)


def multiplications(op):
    square = op == "square"
    lines = header(32) if square else header(32, 32)
    weights = {}
    for i in range(32):
        for j in range(32):
            if op == "outer":
                if i & j:
                    continue
                k, sign = i | j, orientation(i, j)
            elif op == "left":
                if i & j != i:
                    continue
                k, sign = i ^ j, orientation(i, j) * (-1 if i >= 16 else 1)
            else:
                k, sign = i ^ j, metric(i, j)
            key = (k, min(i, j), max(i, j)) if square else (k, i, j)
            weights[key] = weights.get(key, 0) + sign
    for k in range(32):
        terms = []
        for (out, i, j), sign in sorted(weights.items()):
            if out != k or not sign:
                continue
            a, b = f"a{i}", f"a{j}" if square else f"b{j}"
            label = f"mo{k}_{a}_{b}"
            lines.append(f"{label} = {a} * {b}")
            terms.append((sign, label))
        lines.append(combination(f"o{k}", terms))
    return lines


def regressive():
    lines = header(16, 16)
    buckets = [[] for _ in range(16)]
    products = []
    for i in range(16):
        for j in range(16):
            if i & j:
                continue
            a, b, k = 15 - i, 15 - j, 15 - (i | j)
            sign = orientation(i, j) * orientation(a, i) * orientation(b, j) * orientation(k, i | j)
            products.append((a, b))
            buckets[k].append((sign, f"p{a}_{b}"))
    for a, b in sorted(products):
        lines.append(f"p{a}_{b} = a{a} * b{b}")
    for k, terms in enumerate(buckets):
        lines.append(combination(f"o{k}", sorted(terms, reverse=True)))
    return lines


def sandwich():
    lines = header(16, 5)
    even = [2 * i + i.bit_count() % 2 for i in range(16)]
    rows = [[] for _ in range(32)]
    for i, blade in enumerate(even):
        for j in range(5):
            rows[blade ^ (1 << j)].append((i, j, metric(blade, 1 << j)))
    for t, row in enumerate(rows):
        if not row:
            continue
        terms = []
        for i, j, sign in row:
            label = f"mu{t}_a{i}_b{j}"
            lines.append(f"{label} = a{i} * b{j}")
            terms.append((sign, label))
        lines.append(combination(f"u{t}", terms))
    for k in range(5):
        terms = []
        for i, blade in enumerate(even):
            d = blade.bit_count()
            rev = (-1) ** (d * (d - 1) // 2)
            for t in range(32):
                if t ^ blade == 1 << k:
                    label = f"mo{k}_u{t}_a{i}"
                    lines.append(f"{label} = u{t} * a{i}")
                    terms.append((metric(t, blade) * rev, label))
        lines.append(combination(f"o{k}", terms))
    return lines
