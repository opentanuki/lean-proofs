"""Recover gate order from the signed term indices of a Nichols algebra program."""

import ast
import re


def combination(lines, terms):
    out = []
    for symbol, value in terms:
        if not value:
            continue
        if abs(value) > 2:
            tmp = f"w{len(lines)}"
            lines.append(f"{tmp} = {abs(value)}*{symbol}")
            symbol = tmp
        elif abs(value) == 2:
            symbol = "2*" + symbol
        out.append(((" - " if value < 0 else " + ") if out else ("-" if value < 0 else "")) + symbol)
    return "".join(out)


def gates(data, op):
    if (len(data) != 72 or any(len(row) != 72 for row in data) or
            any(len(cell) % 3 for row in data for cell in row)):
        raise ValueError("invalid signed term table")
    coords = [{} for _ in range(72)]
    for i, row in enumerate(data):
        for j, cell in enumerate(row):
            for a in range(0, len(cell), 3):
                k, sign, magnitude = cell[a:a+3]
                if (not all(type(v) is int for v in (k, sign, magnitude)) or not 0 <= k < 72 or
                        sign not in (0, 1) or magnitude <= 0):
                    raise ValueError("invalid signed term")
                c = -magnitude if sign else magnitude
                target = coords[k]
                if op == "Squaring":
                    pair = min(i, j), max(i, j)
                else:
                    pair = i, j
                target[pair] = target.get(pair, 0) + c
                if op == "Commutator":
                    target[j, i] = target.get((j, i), 0) - c
    lines = []
    outputs = []
    if op == "Inverse":
        def degree(i):
            return i//24 + i//12%2 + i//6%2 + 2*(i//2%3) + i%2
        products = set()
        lines.append("z0 = 1 / a0")
        outputs = [f"z{k}" for k in range(72)]
        for k in sorted(range(1, 72), key=degree):
            terms = []
            for (i, j), c in coords[k].items():
                if not i:
                    continue
                if degree(j) >= degree(k):
                    raise ValueError("a product does not lower the recurrence index")
                name = f"p{i}_{j}"
                if name not in products:
                    lines.append(f"{name} = a{i} * z{j}")
                    products.add(name)
                terms.append((name, -c))
            expr = combination(lines, terms)
            name = f"w{len(lines)}"
            lines.extend([f"{name} = {expr}", f"z{k} = {name} / a0"])
    else:
        b = "a" if op == "Squaring" else "b"
        products = {}
        for i, j in sorted({p for row in coords for p, c in row.items() if c}):
            name = f"p{len(lines)}"
            products[i, j] = name
            lines.append(f"{name} = a{i} * {b}{j}")
        for k, row in enumerate(coords):
            expr = combination(lines, ((products[p], c) for p, c in row.items() if c))
            if not expr:
                if "zero" not in outputs:
                    name = f"w{len(lines)}"
                    lines.extend([f"{name} = p0", f"zero = p0 - {name}"])
                outputs.append("zero")
            elif re.fullmatch(r"p\d+", expr):
                outputs.append(expr)
            else:
                outputs.append(f"z{k}")
                lines.append(f"z{k} = {expr}")
    header = ["input " + " ".join(f"{x}{i}" for i in range(72))
              for x in ("ab" if op in ("Multiplication", "Commutator") else "a")]
    return [*header, "output " + " ".join(outputs), *lines]


EXPECTED_WEIGHT = """private def weight (R : Type*) [Field R] (i j k : Fin 72) : R :=
  let row := (signedRows.getD i.val []).getD j.val []
  let entries := (List.range (row.length / 3)).map fun t => (row.drop (3 * t)).take 3
  (((entries.filter fun t => t.head? = some (k : ℕ)).map fun t =>
    (-1 : R) ^ t.getD 1 0 * (t.getD 2 0 : R))).sum"""
STEPS = """private def degree (u : ℕ) : ℕ :=
  u / 24 + u / 12 % 2 + u / 6 % 2 + 2 * (u / 2 % 3) + u % 2

private def stage (R : Type*) [Field R] (x : Fin 72 → R) : ℕ → Vector R 72
  | 0 => Vector.replicate 72 0
  | n + 1 =>
    let u := stage R x n
    Vector.ofFn fun k =>
      if degree k.val = n then
        ((if k = 0 then 1 else 0) - ∑ i, ∑ j : Fin 72,
          if degree j.val < degree k.val then weight R i j k * x i * u[j.val] else 0) / x 0
      else u[k.val]

/-- Solve in increasing degree. Each stage fills one homogeneous part of the output. -/
def program (R : Type*) [Field R] (x : Fin 72 → R) : Fin 72 → R :=
  fun k => (stage R x 10)[k.val]"""
DIVISORS = """/-- Each of the 72 coordinates uses one division by the scalar component. -/
def divisors (R : Type*) [Field R] (x : Fin 72 → R) : Fin 72 → R :=
  fun _ => x 0"""
FORMS = {
    """def program (R : Type*) [Field R] (x y : Fin 72 → R) : Fin 72 → R :=
  fun k => ∑ i, ∑ j, weight R i j k * x i * y j""": "Multiplication",
    """def program (R : Type*) [Field R] (x y : Fin 72 → R) : Fin 72 → R :=
  fun k => ∑ i, ∑ j, (weight R i j k - weight R j i k) * x i * y j""": "Commutator",
    """def program (R : Type*) [Field R] (x : Fin 72 → R) : Fin 72 → R :=
  fun k => ∑ i, ∑ j, ((if i ≤ j then weight R i j k else 0) +
    (if i < j then weight R j i k else 0)) * x i * x j""": "Squaring",
}


COPRODUCT = """private def wireLetter (l : Fin 4) (j : Fin 72) : ℤ :=
  let e := fun (a : Fin 72) => if a = j then (1 : ℤ) else 0
  ![e 12, e 12 + e 24, e 6, e 1] l

private def wireStep (v : Vector ℤ 72) (l : Fin 4) : Vector ℤ 72 :=
  Vector.ofFn fun k => ∑ i : Fin 72, ∑ j, weight ℤ i j k * v[i.val] * wireLetter l j

private def wireWord (w : List (Fin 4)) : Vector ℤ 72 :=
  w.foldl wireStep (Vector.ofFn fun i => if (0 : Fin 72) = i then 1 else 0)

private def splits (i : Fin 72) : List (ℤ × List (Fin 4)) :=
  let n := TetrahedralNicholsAlgebra.exponents i.val
  TetrahedralNicholsAlgebra.expansion n.1 n.2.1 n.2.2.1 n.2.2.2.1 n.2.2.2.2

private def wireCoefficient (i j k : Fin 72) : ℤ :=
  ((splits i).map fun w => w.1 *
    ((TetrahedralNicholsAlgebra.coprodTerms [] w.2).map fun t =>
      t.1 * ((wireWord t.2.1)[j.val] * (wireWord t.2.2)[k.val])).sum).sum

/-- Collect signed occurrences of each input at the output indexed by a pair of basis elements. -/
def program (R : Type*) [Field R] (x : Fin 72 → R) : Fin 5184 → R :=
  fun o =>
    let p := (@finProdFinEquiv 72 72).symm o
    ∑ i, x i * (wireCoefficient i p.1 p.2 : R)"""


def expand(source):
    """Parse one entire program and reject additions or competing table definitions."""
    header = "private def signedRows : List (List (List ℕ)) :=\n"
    if (source.count(header) != 1 or source.count("\nprivate def weight ") != 1 or
            source.count("\ndef program ") != 1):
        return None
    tail = source.split(header)[1]
    row_text, separator, rest = tail.partition("\n\n")
    coproduct = "\nprivate def wireCoefficient " in rest
    weight = EXPECTED_WEIGHT.replace("[Field R]", "[CommRing R]") if coproduct else EXPECTED_WEIGHT
    if (not separator or not rest.startswith(weight + "\n\n") or
            not re.fullmatch(r"[\[\],0-9 \n]+", row_text)):
        return None
    data = ast.literal_eval(row_text.strip())
    body = "def program " + rest.split("\ndef program ", 1)[1].split("\n\n", 1)[0]
    if coproduct:
        if "\n" + COPRODUCT + "\n\n" not in rest:
            return None
        return coproduct_gates(data)
    if "\nprivate def stage " in source:
        if (source.count("\nprivate def stage ") != 1 or source.count("\nprivate def degree ") != 1 or
                source.count("\ndef divisors ") != 1 or "\n" + STEPS + "\n\n" not in rest or
                "\n" + DIVISORS + "\n\n" not in rest):
            return None
        if data[0] != [[j, 0, 1] for j in range(72)]:
            return None
        return gates(data, "Inverse")
    operation = FORMS.get(body)
    if operation is None:
        return None
    return gates(data, operation)


def coproduct_gates(data):
    """Evaluate signed word pairs over the integers before allocating any wires."""
    import functools
    import itertools

    letters = ((12,), (12, 24), (6,), (1,))
    action = ((0, 2, 3, 1), (3, 1, 0, 2), (1, 3, 2, 0), (2, 0, 1, 3))
    factors = (((1, (1,)), (-1, (0,))), ((1, (0,)),), ((1, (2,)),),
               ((1, (0, 2)), (1, (2, 1)), (1, (1, 0))), ((1, (3,)),))
    if len(data) != 72 or any(len(row) != 72 for row in data):
        raise ValueError("invalid signed term table")
    for row in data:
        for cell in row:
            if len(cell) % 3 or any(type(x) is not int for x in cell):
                raise ValueError("invalid signed cell")
            if any(not (0 <= k < 72 and s in (0, 1) and a > 0)
                   for k, s, a in zip(cell[::3], cell[1::3], cell[2::3])):
                raise ValueError("invalid signed term")

    @functools.lru_cache(maxsize=65536)
    def word(w):
        if not w:
            return ((0, 1),)
        out = {}
        for i, v in word(w[:-1]):
            for j in letters[w[-1]]:
                cell = data[i][j]
                for p in range(0, len(cell), 3):
                    k, s, a = cell[p:p + 3]
                    out[k] = out.get(k, 0) + (-1 if s else 1) * a * v
        return tuple((k, z) for k, z in out.items() if z)

    def split(w, a, b, c):
        if not w:
            yield a, b, c
            return
        l = w[0]
        yield from split(w[1:], a, b + (l,), c)
        for q in reversed(b):
            c = -c
            l = action[q][l]
        yield from split(w[1:], a + (l,), b, c)

    columns = [{} for _ in range(72 * 72)]
    for i in range(72):
        exponents = (i // 24, i // 12 % 2, i // 6 % 2, i // 2 % 3, i % 2)
        for selection in itertools.product(*(f for f, n in zip(factors, exponents) for _ in range(n))):
            sign, w = 1, ()
            for z, fragment in selection:
                sign *= z
                w += fragment
            for u, v, c in split(w, (), (), sign):
                for p, x in word(u):
                    for q, y in word(v):
                        row = columns[72 * p + q]
                        row[i] = row.get(i, 0) + x * y * c
    lines, outputs, shared = [], [], {}
    for k, row in enumerate(columns):
        terms = [(f"a{i}", c) for i, c in row.items() if c]
        if not terms:
            if "zero" not in outputs:
                name = f"w{len(lines)}"
                lines.extend([f"{name} = a0", f"zero = a0 - {name}"])
            outputs.append("zero")
        elif len(terms) == 1 and terms[0][1] == 1:
            outputs.append(terms[0][0])
        else:
            wires = []
            for name, z in terms:
                if abs(z) > 2:
                    key = (name, abs(z))
                    if key not in shared:
                        shared[key] = f"w{len(lines)}"
                        lines.append(f"{shared[key]} = {abs(z)}*{name}")
                    name, z = shared[key], 1 if z > 0 else -1
                wires.append((name, z))
            expr = combination(lines, wires)
            lines.append(f"z{k} = {expr}")
            outputs.append(f"z{k}")
    return ["input " + " ".join(f"a{i}" for i in range(72)), "output " + " ".join(outputs), *lines]
