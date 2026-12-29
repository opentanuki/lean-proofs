"""Expand a recognized indexed Lean program to circuit-text lines for independent comparison.

The finite sums range over increasing natural indices. Each template fixes the wire names,
the order of evaluation, and the operations. No recognition depends on the circuit ID, the
catalogue map, or the claimed result of the proof.
"""

import re


UNARY = "def program (R : Type*) [CommRing R] (u : Fin 256 → R) : Fin 256 → R :=\n  fun k =>\n"
BINARY = "def program (R : Type*) [CommRing R] (u v : Fin 256 → R) : Fin 256 → R :=\n  fun k =>\n"
KEM = "    let z (i : ℕ) : ZMod 3329 := 17 ^ (2 * bitRev 7 i + 1)\n"
DSA = "    let z (i : ℕ) : ZMod 8380417 := 1753 ^ (2 * bitRev 8 i + 1)\n"


def headers(size=256, inputs="a", output="o"):
    for name in inputs:
        yield "input " + " ".join(f"{name}{i}" for i in range(size))
    yield "output " + " ".join(f"{output}{i}" for i in range(size))


def roots(modulus, base, bits):
    return [pow(base, 2 * int(f"{i:0{bits}b}"[::-1], 2) + 1, modulus) for i in range(2 ** bits)]


def matrix_rows(q, base, bits, inverse):
    yield from headers()
    powers = roots(q, base, bits)
    n = len(powers)
    for row in range(256):
        terms = []
        for col in range(256):
            if n == 128 and (row ^ col) & 1:
                continue
            a, b = row * n // 256, col * n // 256
            coeff = (pow(n * pow(powers[b], a, q), -1, q) if inverse else pow(powers[a], b, q))
            terms.append(("" if coeff == 1 else f"{coeff}*") + f"a{col}")
        yield f"o{row} = " + " + ".join(terms)


def quadratic_products():
    yield from headers(inputs="ab")
    for i, z in enumerate(roots(3329, 17, 7)):
        lo, hi = 2 * i, 2 * i + 1
        yield f"p{i}_0 = a{lo} * b{lo}"
        yield f"p{i}_1 = a{hi} * b{hi}"
        yield f"p{i}_2 = a{lo} * b{hi}"
        yield f"p{i}_3 = a{hi} * b{lo}"
        yield f"o{lo} = p{i}_0 + {z}*p{i}_1"
        yield f"o{hi} = p{i}_2 + p{i}_3"


def bit_sums():
    yield from headers(size=1600, output="b")
    for k in range(1600):
        lane, bit = divmod(k, 64)
        prev = ((lane + 4) % 5) * 64 + bit
        nxt = ((lane + 1) % 5) * 64 + (bit + 63) % 64
        inputs = [f"a{k}"] + [f"a{j}" for c in (prev, nxt) for j in range(c, 1600, 320)]
        yield f"b{k} = " + " + ".join(inputs)


def expand(source):
    """Read the complete program before matching a canonical template."""
    match = re.search(r"^def program .*?(?=\n\n|\Z)", source, re.M | re.S)
    if not match:
        return None
    text = match[0]
    if text == UNARY + KEM + """    ∑ j : Fin 256 with j.val % 2 = k.val % 2,
      ((z (k.val / 2) ^ (j.val / 2)).val : R) * u j""":
        return matrix_rows(3329, 17, 7, False)
    if text == UNARY + KEM + """    ∑ j : Fin 256 with k.val % 2 = j.val % 2,
      (((128 : ZMod 3329)⁻¹ * (z (j.val / 2))⁻¹ ^ (k.val / 2)).val : R) * u j""":
        return matrix_rows(3329, 17, 7, True)
    if text == UNARY + DSA + """    ∑ j : Fin 256,
      ((z k.val ^ j.val).val : R) * u j""":
        return matrix_rows(8380417, 1753, 8, False)
    if text == UNARY + DSA + """    ∑ j : Fin 256,
      (((256 : ZMod 8380417)⁻¹ * (z j.val)⁻¹ ^ k.val).val : R) * u j""":
        return matrix_rows(8380417, 1753, 8, True)
    if text == BINARY + KEM + """    if k.val % 2 = 0 then
      u k * v k + ((z (k.val / 2)).val : R) * (u (k + 1) * v (k + 1))
    else u (k - 1) * v k + u k * v (k - 1)""":
        return quadratic_products()
    if text == BINARY + """    ∑ i : Fin 256,
      if i.val ≤ k.val then u i * v (k - i) else -(u i * v (k - i))""":
        return wrapped_products()
    tail = """    let high (n : ℕ) : R :=
      if 128 ≤ n ∧ n < 255 then
        raw n - (if n + 126 < 255 then raw (n + 126) else 0) -
          (if n + 121 < 255 then raw (n + 121) else 0)
      else 0
    raw k.val - high (k.val + 128) - high (k.val + 127) -
      high (k.val + 126) - high (k.val + 121)"""
    if text == BINARY.replace("256", "128") + """    let raw (n : ℕ) : R :=
      ∑ i : Fin 128, ∑ j : Fin 128 with i.val + j.val = n,
        u i * v j
""" + tail:
        return reduced_convolution(False)
    if text == UNARY.replace("256", "128") + """    let raw (n : ℕ) : R :=
      ∑ i : Fin 128, ∑ j : Fin 128 with i.val + j.val = n ∧ i.val ≤ j.val,
        if i = j then u i * u j else 2 * (u i * u j)
""" + tail:
        return reduced_convolution(True)
    pos = "    let pos := (@finProdFinEquiv 4 8).symm\n"
    mult = BINARY.replace("256", "32") + pos + "    let powers : Fin 15 → ℕ := !["
    if text.startswith(mult):
        raw, sep, rest = text[len(mult):].partition("]\n")
        if sep and re.fullmatch(r"[0-9]+(?:, [0-9]+){14}", raw) and rest == """    ∑ i : Fin 32, ∑ j : Fin 32 with
      (pos i).1 + (pos j).1 = (pos k).1 ∧
      (powers ⟨(pos i).2.val + (pos j).2.val, by omega⟩).testBit (pos k).2.val,
      u i * v j""":
            return column_products(list(map(int, raw.split(", "))))
    matrix = UNARY.replace("256", "32") + pos + "    let image : Fin 4 → Fin 8 → ℕ :=\n      !["
    if text.startswith(matrix):
        raw, sep, rest = text[len(matrix):].partition("]\n")
        rows = raw.split(",\n        ")
        if sep and len(rows) == 4 and all(re.fullmatch(r"!\[[0-9]+(?:, [0-9]+){7}\]", r) for r in rows) and rest == """    ∑ j : Fin 32 with
      (image ((pos k).1 - (pos j).1) (pos j).2).testBit (pos k).2.val, u j""":
            return column_sums([list(map(int, row[2:-1].split(", "))) for row in rows])
    if text == UNARY.replace("256", "1600") + """    let x : Fin 5 := ⟨k.val / 64 % 5, by omega⟩
    let z : Fin 64 := ⟨k.val % 64, by omega⟩
    u k + ∑ y : Fin 5, u (keccakPosition (x - 1) y z) +
      ∑ y : Fin 5, u (keccakPosition (x + 1) y (z - 1))""":
        return bit_sums()
    return None


def wrapped_products():
    yield from headers(inputs="ab")
    for k in range(256):
        row = []
        for i in range(256):
            j = k - i
            if j < 0:
                j += 256
            yield f"p{i}_{j} = a{i} * b{j}"
            if i:
                row.append("+" if i + j == k else "-")
            row.append(f"p{i}_{j}")
        yield f"o{k} = " + " ".join(row)


def reduced_convolution(square):
    """Accumulate products by degree, then feed the high coefficients to lower degrees."""
    yield from headers(size=128, inputs="a" if square else "ab")
    by_degree = [[] for _ in range(255)]
    for i in range(128):
        for j in range(i if square else 0, 128):
            by_degree[i + j].append((i, j))
    reduce = [[] for _ in range(255)]
    for degree in reversed(range(255)):
        total = []
        for i, j in by_degree[degree]:
            p = f"p{i}_{j}"
            yield f"{p} = a{i} * " + ("a" if square else "b") + str(j)
            total.append(("2*" if square and i != j else "") + p)
        if degree >= 128:
            name = f"r{degree}"
            for offset in [0, 1, 2, 7]:
                reduce[degree - 128 + offset].append(name)
        else:
            name = f"o{degree}"
        yield f"{name} = " + " + ".join(total) + "".join(f" - {r}" for r in reduce[degree])


def column_products(powers):
    yield from headers(size=32, inputs="ab")
    terms = [[] for _ in range(32)]
    for left in range(32):
        for right in range(32):
            gate = f"p{left}_{right}"
            yield f"{gate} = a{left} * b{right}"
            power = powers[(left & 7) + (right & 7)]
            first = (((left >> 3) + (right >> 3)) & 3) << 3
            for bit in range(8):
                if power & (1 << bit):
                    terms[first + bit].append(gate)
    for i, row in enumerate(terms):
        yield f"o{i} = " + " + ".join(row)


def column_sums(image):
    yield from headers(size=32)
    for i in range(32):
        row = []
        for j in range(32):
            if image[(i // 8 - j // 8) % 4][j % 8] >> (i % 8) & 1:
                row.append(f"a{j}")
        yield f"o{i} = " + " + ".join(row)
