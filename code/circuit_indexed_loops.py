"""Transcribe regular loop-algebra circuits by their ordered routes through finite tables.

Products are enumerated row by row. A byte in the row records the output receiving that
product. A kernel-checked equality identifies this compact table with the corresponding
operation of the catalogue. The separate module checker reads only the generated source
and compares all products, signs, copies, and output wires with the original circuit.
"""

import re


FAMILIES = {
    "unitOctavianLoopAlgebra": ("OctavianUnitLoop", 240),
    "simpleBolLoopAlgebra": ("SimpleBolLoopOrder96", 96),
}
OPERATIONS = ("Multiplication", "LeftDivision", "RightDivision", "Squaring", "Commutator", "Associator")


def operation_rows(root, family, n, operation):
    op = {"LeftDivision": "ldiv", "RightDivision": "rdiv"}.get(operation, "mul")
    text = (root / "definitions" / "Catalogue" / (family + ".lean")).read_text(encoding="utf-8")
    header = f"def {op}Rows (i : ℕ) : ℕ :=\n"
    if header not in text:
        return None
    numeric = text.split(header, 1)[1].split("\n\n", 1)[0]
    packed = [int(line.strip()) for line in numeric.splitlines() if line.strip().isdigit()]
    if len(packed) != n or any(row >= 1 << (8 * n) for row in packed):
        return None
    rows = [[(row >> (8 * j)) & 255 for j in range(n)] for row in packed]
    return rows if all(sorted(row) == list(range(n)) for row in rows) else None


def packed_lines(rows, lo, hi, indent):
    """Write the destination indices of one row as successive bytes."""
    if hi == lo + 1:
        value = sum(k << (8 * j) for j, k in enumerate(rows[lo]))
        return [indent + str(value)]
    mid = (lo + hi) // 2
    return [f"{indent}if i < {mid} then", *packed_lines(rows, lo, mid, indent + "  "),
            indent + "else", *packed_lines(rows, mid, hi, indent + "  ")]


def wires(rows, op):
    """A stream of ordered gates. The terminal item gives the output names."""
    n = len(rows)
    counter = 0

    def name(prefix, index):
        nonlocal counter
        if n == 240:
            return prefix + str(index)
        counter += 1
        return f"w{counter - 1}"

    def block(left, right, prefix, destination, mode="Multiplication"):
        buckets = [[] for _ in rows]
        for i, line in enumerate(rows):
            for j, k in enumerate(line):
                l = rows[j][i]
                if (mode == "Squaring" and j < i) or (mode == "Commutator" and l == k):
                    continue
                p = name(prefix, i * n + j)
                yield p, left[i], right[j]
                if mode == "Squaring" and j != i:
                    if k == l:
                        buckets[k].append((2, p))
                    else:
                        buckets[k].append((1, p))
                        buckets[l].append((1, p))
                else:
                    buckets[k].append((1, p))
                    if mode == "Commutator":
                        buckets[l].append((-1, p))
        if mode == "Commutator":
            source = "p483" if n == 240 else "w0"
            copy = "copy" if n == 240 else name("c", 0)
            yield copy, ((1, source),)
            zero = ((1, source), (-1, copy))
            if n == 240:
                yield "zero", zero
                zero = ((1, "zero"),)
        outputs = []
        for k, terms in enumerate(buckets):
            o = name(destination, k)
            outputs.append(o)
            yield o, tuple(terms) if terms else zero
        return outputs

    a, b, c = ([f"{p}{i}" for i in range(n)] for p in "abc")
    if op == "Associator":
        d = yield from block(a, b, "p", "d")
        if n == 240:
            e = yield from block(b, c, "q", "e")
            f = yield from block(d, c, "r", "f")
        else:
            f = yield from block(d, c, "r", "f")
            e = yield from block(b, c, "q", "e")
        g = yield from block(a, e, "s", "g")
        outputs = []
        for k in range(n):
            item = name("o", k)
            outputs.append(item)
            yield item, ((1, f[k]), (-1, g[k]))
    else:
        outputs = yield from block(a, a if op == "Squaring" else b, "p", "o", op)
    return outputs


def matches(program, rows, op, args):
    n = len(rows)
    if program.inputs != [[f"{a}{j}" for j in range(n)] for a in args]:
        return False
    stream = wires(rows, op)
    for line in program.lines:
        gate = next(stream, None)
        if gate is None or line.name != gate[0]:
            return False
        if len(gate) == 3:
            if line.factors != gate[1:] or line.coefficient != 1:
                return False
        elif line.kind != "combination" or line.terms != gate[1]:
            return False
    try:
        next(stream)
    except StopIteration as end:
        return program.outputs == end.value
    return False


def body(n, op):
    if op == "Squaring":
        return [f"    ∑ i : Fin {n}, ∑ j : Fin {n} with i ≤ j,",
                "      if i = j then if wire i j = k then u i * u j else 0",
                "      else if wire i j = k then",
                "        if wire j i = k then 2 * (u i * u j) else u i * u j",
                "      else if wire j i = k then u i * u j else 0"]
    if op == "Commutator":
        p = "u 2 * v 3" if n == 240 else "u 1 * v 28"
        return [f"    let p := {p}", "    let copy := p", "    let zero := p - copy",
                f"    ∑ i : Fin {n}, ∑ j : Fin {n},",
                "      if wire i j = wire j i then zero",
                "      else if wire i j = k then u i * v j",
                "      else if wire j i = k then -(u i * v j) else zero"]
    if op == "Associator":
        # For each row and output, left division supplies the one contributing column.
        # Materialize the intermediate vectors once, as in the straight-line program.
        e, f = "  let e := product v w", "  let f := product (fun i => d[i]) w"
        return [f"  let product (a b : Fin {n} → R) := Vector.ofFn fun o : Fin {n} =>",
                f"    ∑ i : Fin {n}, a i * b (wire i o)",
                "  let d := product u v", *([e, f] if n == 240 else [f, e]),
                "  let g := product u (fun i => e[i])", "  fun k =>", "    f[k] - g[k]"]
    return [f"    ∑ i : Fin {n}, ∑ j : Fin {n} with wire i j = k, u i * v j"]


def commutator_lemma():
    return """
private theorem alternatingRows {n : ℕ} {R : Type*} [CommRing R] (route : Fin n → Fin n → Fin n)
    (x y : Fin n → R) (k : Fin n) :
    (∑ i, ∑ j, if route i j = route j i then 0
      else if route i j = k then x i * y j
      else if route j i = k then -(x i * y j) else 0) =
    (∑ i, ∑ j, if route i j = k then x i * y j else 0) -
      ∑ i, ∑ j, if route i j = k then y i * x j else 0 := by
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : route i j = route j i
  · simp only [h, ite_true]
    split_ifs <;> ring
  · rw [ite_eq_right h]
    by_cases hk : route i j = k
    · have hn : route j i ≠ k := fun e => h (hk.trans e.symm)
      simp only [hk, hn, ite_true, ite_false, sub_zero]
    · simp only [hk, ite_false, zero_sub]
      split_ifs <;> ring
""".splitlines()


def proof(inst, family, n, op):
    x = inst.circuit.args[0]
    a = f"{family}Algebra"
    e = f"{family}.equiv"
    if op == "Associator":
        return [
            f"  have hDiv (i o : Fin {n}) :",
            f"      {e} (Quasigroup.ldiv ({e}.symm i) ({e}.symm o)) =",
            "      wire i o := by rfl",
            f"  have hWire (i j o : Fin {n}) :",
            f"      {e} ({e}.symm i * {e}.symm j) = o ↔ j = wire i o := by",
            "    rw [← hDiv]",
            "    constructor",
            "    · intro h",
            "      rw [← h, Equiv.symm_apply_apply, Quasigroup.ldiv_mul, Equiv.apply_symm_apply]",
            "    · intro h",
            "      rw [h, Equiv.symm_apply_apply, Quasigroup.mul_ldiv, Equiv.apply_symm_apply]",
            f"  have hGet (v : Fin {n} → R) (i : Fin {n}) : (Vector.ofFn v)[i] = v i :=",
            "    Vector.getElem_ofFn (f := v) i.isLt",
            f"  simp only [program, hGet, {inst.name}, {a}.basis,",
            "    MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply, map_sub, Finsupp.sub_apply,",
            "    repr_mul_eq_structureTensor, Module.Basis.repr_sum_self, structureTensor_magmaAlgebra_basis,",
            "    tableTensor, hWire, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]",
        ]
    action = {"LeftDivision": "Quasigroup.ldiv", "RightDivision": "Quasigroup.rdiv"}.get(op)
    application = f"{action} ({e}.symm i) ({e}.symm j)" if action else f"{e}.symm i * {e}.symm j"
    result = [f"  have hWire (i j : Fin {n}) :",
              f"      {e} ({application}) = wire i j := by rfl"]
    if action:
        result += [
            f"  simp only [program, {inst.name}, quasigroup{op}, {a}.basis,",
            "    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, bilinearExtension_basis,",
            "    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,",
            "    Module.Basis.repr_self, Finsupp.single_apply, hWire, Finset.sum_filter,",
            "    mul_ite, mul_one, mul_zero]",
            "  conv_rhs =>",
            "    simp only [Finset.mul_sum, mul_ite, mul_zero]",
            "    rw [Finset.sum_comm]",
            "  simp only [mul_comm]",
        ]
        return result
    if op == "Squaring":
        result += [
            f"  let entry (i j : Fin {n}) := if wire i j = k then {x} i * {x} j else 0",
            f"  let extra (i j : Fin {n}) := if i < j then entry j i else 0",
            f"  have hPair (i j : Fin {n}) :",
            "      (if i ≤ j then",
            f"        if i = j then if wire i j = k then {x} i * {x} j else 0",
            "        else if wire i j = k then",
            f"          if wire j i = k then 2 * ({x} i * {x} j) else {x} i * {x} j",
            f"        else if wire j i = k then {x} i * {x} j else 0",
            "      else 0) = entry i j + extra i j - extra j i := by",
            "    dsimp only [extra, entry]",
            "    rcases lt_trichotomy i j with h | h | h",
            "    · simp only [h.le, h.ne, h, not_lt.mpr h.le, ite_true, ite_false]",
            "      split_ifs <;> ring",
            "    · subst j",
            "      simp",
            "    · simp [h, not_le.mpr h, not_lt.mpr h.le]",
            f"  rw [{inst.name}, Catalogue.MagmaAlgebra.eval_squaring]",
            "  simp only [program, Finset.sum_filter, hPair, Finset.sum_add_distrib,",
            "    Finset.sum_sub_distrib, hWire, ite_mul, one_mul, zero_mul]",
            "  rw [Finset.sum_comm (f := extra), add_sub_cancel_right]",
        ]
        return result
    theorem = {
        "Multiplication": "LinearMap.mul_apply'",
        "Commutator": "MagmaAlgebra.commutatorMap_apply",
    }[op]
    result += [
        f"  simp only [program, {inst.name}, {a}.basis,",
        f"    {theorem}, map_sub, Finsupp.sub_apply,",
        "    repr_mul_eq_structureTensor, Module.Basis.repr_sum_self, structureTensor_magmaAlgebra_basis,",
        "    tableTensor, hWire, mul_ite, mul_one, mul_zero, Finset.sum_filter, sub_self]",
    ]
    if op == "Commutator":
        result.append(f"  exact alternatingRows wire {x} {inst.circuit.args[1]} k")
    return result


def transcription(inst, root):
    circuit = inst.circuit
    if circuit.ring != "R" or circuit.primes or circuit.domain or circuit.program.constants or circuit.program.field:
        return None
    prefix = next((p for p in FAMILIES if inst.name.startswith(p)), None)
    if not prefix:
        return None
    op = inst.name[len(prefix):]
    if op not in OPERATIONS:
        return None
    family, n = FAMILIES[prefix]
    rows = operation_rows(root, family, n, op)
    args = {"Squaring": "a", "Associator": "abc"}.get(op, "ab")
    if not rows or not matches(circuit.program, rows, op, args):
        return None
    if op == "Associator":
        rows = [[line.index(k) for k in range(n)] for line in rows]
    params = " ".join("uvw"[:len(args)])
    lines = [
        "/-- Each row stores one wire index per byte. -/",
        "private def wireRows (i : ℕ) : ℕ :=",
        *packed_lines(rows, 0, n, "  "), "",
        "/-- Read the wire index at row i and column j. -/",
        f"private def wire (i j : Fin {n}) : Fin {n} :=",
        "  let p := finProdFinEquiv (i, j)",
        f"  ⟨(wireRows (p.val / {n}) >>> (8 * (p.val % {n}))) % 256 % {n}, by omega⟩", "",
        "/-- The direct circuit with its products routed by the byte table. -/",
        f"def program (R : Type*) [CommRing R] ({params} : Fin {n} → R) : Fin {n} → R :=",
        *([] if op == "Associator" else ["  fun k =>"]), *body(n, op),
    ]
    if op == "Commutator":
        lines += commutator_lemma()
    return lines, proof(inst, family, n, op)
