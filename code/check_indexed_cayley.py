"""Expand signed, indexed Cayley-Dickson programs independently of the generator.

Read the bit rows and the exact Lean expression, then generate the ordered gates.
No catalogue file, map identifier, or generator table is used to recover a sign.
"""

import re


def expand(source):
    squares = re.search(
        r"^private def squareSum \(R : Type\*\) \[CommRing R\] \(u : Fin 32 → R\) : R :=\n"
        r"  ∑ i, u i \* u i\n\n(.*?)(?=\n\n|\Z)", source, re.M | re.S)
    if squares:
        if squares[1] == """/-- The circuit has one output, the sum of the squares. -/
def program (R : Type*) [CommRing R] (u : Fin 32 → R) : Fin 1 → R :=
  fun _ =>
    squareSum R u""":
            return norm_lines(False)
        if squares[1] == """/-- Multiply each conjugated coordinate by the same reciprocal. -/
def program (R : Type*) [Field R] (u : Fin 32 → R) : Fin 32 → R :=
  let r := 1 / squareSum R u
  fun k =>
    if k.val = 0 then u k * r else -(u k * r)""":
            return norm_lines(True)
        return None
    square = re.search(
        r"^private def squareSign \(i : Fin 32\) : ℤ := if i\.val = 0 then 1 else -1\n\n"
        r"/-- The direct circuit with products grouped by their output coordinates\. -/\n"
        r"def program \(R : Type\*\) \[CommRing R\] \(u : Fin 32 → R\) : Fin 32 → R :=\n"
        r"  fun k =>\n"
        r"    if k\.val = 0 then ∑ i : Fin 32, \(squareSign i : R\) \* \(u i \* u i\)\n"
        r"    else 2 \* \(u 0 \* u k\)(?=\n\n|\Z)", source, re.M)
    if square:
        return square_lines()
    indexed = re.search(
        r"^private def negativeRows : Fin (8|16|32) → ℕ :=\n"
        r"  !\[([0-9, \n]+)\]\n\n"
        r"private def twist \(i j : Fin \1\) : ℤ :=\n"
        r"  if \(negativeRows i\)\.testBit j\.val then -1 else 1\n\n"
        r"set_option maxRecDepth 8192 in\n"
        r"set_option maxHeartbeats 4000000 in\n"
        r"private theorem twist_eq : ∀ i j : Fin \1, OpenTanuki\.cdSign ([345]) i\.val j\.val = twist i j := by\n"
        r"  decide \+kernel\n\n"
        r"(.*?)"
        r"/-- The direct circuit with products grouped by their output coordinates\. -/\n"
        r"def program \(R : Type\*\) \[CommRing R\] \((u v|u v w) : Fin (7|8|15|16|31|32) → R\) : Fin \6 → R :=\n"
        r"(.*?)(?=\n\n|\Z)", source, re.M | re.S)
    if not indexed:
        return None
    size, raw, level, helper, params, width, body = indexed.groups()
    n, d = int(size), int(width)
    packed = raw.split(",")
    if n != 2 ** int(level) or len(packed) != n:
        return None
    if any(not re.fullmatch(r"0|[1-9][0-9]{0,9}", t.strip()) for t in packed):
        return None
    masks = list(map(int, packed))
    if any(m.bit_length() > n for m in masks):
        return None
    signs = [[1 - 2 * (m >> j & 1) for j in range(n)] for m in masks]
    if n == 8 and d == n and params == "u v w" and helper == """private def route (i j : Fin 8) : Fin 8 :=
  ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 3) i.isLt j.isLt⟩

""" and body == """  fun k =>
    let zn := -u 0
    let zero := u 0 + zn
    ∑ i : Fin 8, ∑ j : Fin 8, ∑ t : Fin 8,
      let c := twist i j * twist (route i j) t - twist j t * twist i (route j t)
      if route (route i j) t = k ∧ c ≠ 0 then (u i * v j) * w t * (c : R) else zero""":
        return triple_lines(signs)
    if helper or (n == 8 and d != 7):
        return None
    if params == "u v w" and d == n and body == f"""  let product (a b : Fin {n} → R) := Vector.ofFn fun o : Fin {n} =>
    ∑ i : Fin {n}, ∑ j : Fin {n} with i.val ^^^ j.val = o.val, a i * b j * (twist i j : R)
  let left := product u v
  let right := product v w
  let p := product (fun i => left[i]) w
  let q := product u (fun i => right[i])
  fun k =>
    p[k] - q[k]""":
        return dense_lines(signs, "associator", n == 16)
    if params != "u v":
        return None
    if n == 32 and d == n and body == """  fun k =>
    ∑ i : Fin 32, ∑ j : Fin 32 with i.val ^^^ j.val = k.val, u i * v j * (twist i j : R)""":
        return dense_lines(signs, "product", False)
    if d == n - 1 and body == f"""  fun k =>
    let extend (a : Fin {d} → R) (i : Fin {n}) : R :=
      if h : i.val = 0 then 0 else a ⟨i.val - 1, by omega⟩
    ∑ i : Fin {n}, ∑ j : Fin {n} with i.val ^^^ j.val = k.val + 1,
      (twist i j : R) * extend u i * extend v j""":
        return dense_lines(signs, "cross", n == 16)
    if n == 32 and d == n and body == """  fun k =>
    let p := u 1 * v 2
    let same := p
    if k.val = 0 then p - same else
      2 * (∑ i : Fin 32, ∑ j : Fin 32 with i.val ^^^ j.val = k.val ∧ i.val ≠ 0 ∧ j.val ≠ 0,
        u i * v j * (twist i j : R))""":
        return dense_lines(signs, "commutator", False)
    for label in ("w0", "zn"):
        if n == 16 and d == n and body == f"""  fun k =>
    let {label} := -u 0
    if k.val = 0 then u 0 + {label} else
      ∑ i : Fin 16, ∑ j : Fin 16 with i.val ^^^ j.val = k.val ∧ i.val ≠ 0 ∧ j.val ≠ 0,
        2 * (u i * v j) * (twist i j : R)""":
            return dense_lines(signs, "commutator", label == "w0")
    return None


def combination(terms):
    pieces = []
    for coeff, label in terms:
        sign = " - " if coeff < 0 else " + "
        scale = "" if abs(coeff) == 1 else f"{abs(coeff)}*"
        pieces.append(sign + scale + label)
    text = "".join(pieces)
    return ("-" if text.startswith(" - ") else "") + text[3:]


def square_lines():
    yield "input " + " ".join(f"x{i}" for i in range(32))
    yield "output " + " ".join(f"o{i}" for i in range(32))
    for i in range(32):
        yield f"s{i} = x{i} * x{i}"
    yield "o0 = " + " - ".join(f"s{i}" for i in range(32))
    for i in range(1, 32):
        yield f"o{i} = 2*x0*x{i}"


def triple_lines(signs):
    buckets = [[] for _ in range(8)]
    for a, row in enumerate(signs):
        for b, x in enumerate(row):
            for c, y in enumerate(signs[b]):
                coeff = x * signs[a ^ b][c] - y * row[b ^ c]
                if coeff:
                    buckets[a ^ b ^ c].append((coeff, a, b, c))
    if buckets[0] or not all(buckets[1:]):
        return None
    lines = ["input " + " ".join(f"{v}{i}" for i in range(8)) for v in "abc"]
    lines.extend(["output zero o1 o2 o3 o4 o5 o6 o7", "zn = -a0", "zero = a0 + zn"])
    seen = set()
    for k, triples in enumerate(buckets[1:], 1):
        terms = []
        for coeff, a, b, c in triples:
            p = f"m_a{a}_b{b}"
            q = f"{p}_c{c}"
            if p not in seen:
                seen.add(p)
                lines.append(f"{p} = a{a} * b{b}")
            lines.append(f"{q} = {p} * c{c}")
            terms.append((coeff, q))
        lines.append(f"o{k} = " + combination(terms))
    return lines


def dense_lines(signs, op, numbered):
    n = len(signs)
    variables = "xyz" if n == 32 else "abc"
    cols = variables if op == "associator" else variables[:2]
    wires = {v: [f"{v}{i}" for i in range(n)] for v in cols}
    start = int(op == "cross")
    lines = ["input " + " ".join(values[start:]) for values in wires.values()]
    gates, outputs = [], []
    partial = op in ("commutator", "cross")
    rows = [[] for _ in signs]
    for i, row in enumerate(signs):
        for j, coeff in enumerate(row):
            if partial and (not i or not j or i == j):
                continue
            rows[i ^ j].append((i, j, coeff))

    def emit(dest, expr):
        if numbered:
            dest = f"w{len(gates)}"
        gates.append(f"{dest} = {expr}")
        return dest

    if n == 16 and op == "commutator":
        neg = emit("zn", "-a0")
        outputs.append(emit("zero", f"a0 + {neg}"))
    operations = [(cols[0], cols[1], "m", "r" if op == "commutator" and n == 32 else "o")]
    if op == "associator":
        a, b, c = cols
        operations = [(a, b, "a", "u"), (b, c, "b", "v"), ("u", c, "c", "w"), (a, "v", "d", "q")]
    for left, right, prefix, dest in operations:
        names = []
        for k, row in enumerate(rows):
            if not row:
                continue
            terms = []
            if n == 8:
                row.sort(key=lambda t: (min(t[:2]), -t[2]))
            for i, j, coeff in row:
                product = f"m_a{i}_b{j}" if n == 16 else f"{prefix}{i}_{j}"
                if n == 8:
                    product = f"p{i}{j}"
                item = emit(product, f"{wires[left][i]} * {wires[right][j]}")
                factor = 2 if n == 16 and op == "commutator" else 1
                terms.append((factor * coeff, item))
            if n == 32:
                positive = next((v for v, t in enumerate(terms) if t[0] > 0), None)
                if positive is None:
                    return None
                terms[positive], terms[0] = terms[0], terms[positive]
            names.append(emit(f"{dest}{k}", combination(terms)))
        wires[dest] = names
    if op == "commutator" and n == 32:
        emit("same", "m1_2")
        outputs.append(emit("o0", "m1_2 - same"))
        for k, r in enumerate(wires["r"], 1):
            outputs.append(emit(f"o{k}", f"2*{r}"))
    elif op == "associator":
        for k, (a, b) in enumerate(zip(wires["w"], wires["q"])):
            outputs.append(emit(f"o{k}", f"{a} - {b}"))
    else:
        outputs.extend(wires["o"])
    return [*lines, "output " + " ".join(outputs), *gates]


def norm_lines(inverse):
    yield "input " + " ".join(f"x{i}" for i in range(32))
    yield "output " + (" ".join(f"o{i}" for i in range(32)) if inverse else "norm")
    for i in range(32):
        yield f"s{i} = x{i} * x{i}"
    yield "norm = " + " + ".join(f"s{i}" for i in range(32))
    if inverse:
        yield "r = 1 / norm"
        yield "o0 = x0 * r"
        for i in range(1, 32):
            yield f"o{i} = -x{i} * r"
