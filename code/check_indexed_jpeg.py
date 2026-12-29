"""Expand the two JPEG index schemes in first-use order for exact gate comparison."""

import re


FORM = """private def jpegIndex (u x : Fin 8) : Bool × ℕ :=
  if u.val = 0 then (false, 4) else
    let t := ((2 * x.val + 1) * u.val) % 32
    let r := min t (32 - t)
    (decide (8 < r), min r (16 - r))

private noncomputable def cosine (a : ℕ) : ℝ :=
  Real.cos ((a : ℝ) * Real.pi / 16)

private noncomputable def scaledProduct (i j : ℕ) (x : ℝ) : ℝ :=
  if i = 4 ∧ j = 4 then x / 8 else
    (cosine (min i j) * cosine (max i j) / 4) * x

private noncomputable def signedProduct (p q : Bool × ℕ) (x : ℝ) : ℝ :=
  if p.1 = q.1 then scaledProduct p.2 q.2 x else -scaledProduct p.2 q.2 x

/-- Products are indexed by the input and the sorted pair of folded angle indices.
The angle pair (4, 4) uses the rational scaling by one eighth. -/
noncomputable def program (a : Fin 64 → ℝ) : Fin 64 → ℝ :=
  fun k => ∑ i : Fin 64,
    let uv := (finProdFinEquiv.symm <uv> : Fin 8 × Fin 8)
    let xy := (finProdFinEquiv.symm <xy> : Fin 8 × Fin 8)
    signedProduct (jpegIndex uv.1 xy.1) (jpegIndex uv.2 xy.2) (a i)"""


def expand(source, constants):
    section = re.search(r"^private def jpegIndex .*?(?=\n\nprivate noncomputable def amplitude )",
                        source, re.M | re.S)
    if not section or len(re.findall(r"^noncomputable def program ", source, re.M)) != 1:
        return None
    for inverse in (False, True):
        form = FORM.replace("<uv>", "i" if inverse else "k").replace("<xy>", "k" if inverse else "i")
        if section[0] == form:
            return expand_gates(inverse, constants)
    return None


def expand_gates(inverse, constants):
    prefix = "w" if inverse else "k"
    yield "input " + " ".join(f"a{j}" for j in range(64))
    for i in range(1, 8):
        constants[f"c{i}"] = f"Real.cos ({i} * Real.pi / 16)"
        yield f"constant c{i} = real"
    for i in range(1, 8):
        for j in range(i, 8):
            if i == j == 4:
                continue
            name = f"{prefix}{i}{j}"
            constants[name] = f"c{i} * c{j} / 4"
            yield f"constant {name} = real"
    yield "output " + " ".join(f"o{j}" for j in range(64))

    def frequency(u, x):
        if not u:
            return 1, 4
        # The closest multiple of π determines the sign of the folded cosine.
        a = (2*x+1)*u
        q = (a+8)//16
        return (-1)**q, abs(a - 16*q)

    available = set()
    for o in range(64):
        terms = []
        for i in range(64):
            u, v = divmod(i if inverse else o, 8)
            x, y = divmod(o if inverse else i, 8)
            s, j = frequency(u, x)
            t, k = frequency(v, y)
            j, k = sorted((j, k))
            name = f"p{i}_{j}{k}" if inverse else f"m{j}{k}_{i}"
            if name not in available:
                available.add(name)
                rhs = f"a{i}/8" if j == k == 4 else f"{prefix}{j}{k} * a{i}"
                yield f"{name} = {rhs}"
            terms.append((" - " if s*t < 0 else " + " if i else "") + name)
        yield f"o{o} = " + "".join(terms)
