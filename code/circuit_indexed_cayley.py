"""Ordered Cayley-Dickson circuits and coordinate proofs over commutative rings.

One bit per input pair supplies the sign of each product. Lean checks the bits
against the doubling formula before using them to evaluate the catalogue map.
"""

from functools import lru_cache


MAPS = {
    "trigintaduonionMultiplication": (5, "product"),
    "cayleyDicksonCommutator": (4, "bracket"),
    "sedenionCommutator": (4, "bracket"),
    "trigintaduonionCommutator": (5, "bracket"),
    "sedenionAssociator": (4, "associator"),
    "trigintaduonionAssociator": (5, "associator"),
    "cayleyDicksonAssociator": (3, "triple"),
    "pureOctonionCrossProduct": (3, "cross"),
    "pureSedenionCrossProduct": (4, "cross"),
    "pureTrigintaduonionCrossProduct": (5, "cross"),
    "trigintaduonionSquaring": (5, "square"),
}


@lru_cache(maxsize=2048)
def sign(level, i, j):
    if level == 0:
        return 1
    half = 1 << (level - 1)
    if i < half:
        if j < half:
            return sign(level - 1, i, j)
        return sign(level - 1, j - half, i)
    if j < half:
        return (-1 if j else 1) * sign(level - 1, i - half, j)
    return (1 if j != half else -1) * sign(level - 1, j - half, i - half)


def ordered_gates(level, op, serial):
    """List products in output order and retain all copies and shared factors."""
    size = 1 << level
    inputs = "xyz" if size == 32 else "abc"
    arity = {"square": 1, "triple": 3, "associator": 3}.get(op, 2)
    first = int(op == "cross")
    groups = [[f"{v}{i}" for i in range(size)] for v in inputs[:arity]]
    gates = []
    outputs = []

    def label(base):
        return f"w{len(gates)}" if serial else base

    def mul(a, b, name, weight=1):
        dest = label(name)
        gates.append((dest, weight, a, b))
        return dest

    def add(terms, name):
        dest = label(name)
        gates.append((dest, tuple(terms)))
        return dest

    def block(a, b, prefix, out):
        partial = op in ("cross", "bracket")
        result = []
        for k in range(int(partial), size):
            terms = []
            indices = range(int(partial), size)
            if size == 8 and op == "cross":
                indices = []
                for i in range(1, size):
                    j = k ^ i
                    if i < j:
                        indices.extend((i, j) if sign(level, i, j) > 0 else (j, i))
            for i in indices:
                j = k ^ i
                if partial and not j:
                    continue
                name = {8: f"p{i}{j}", 16: f"m_a{i}_b{j}", 32: f"{prefix}{i}_{j}"}[size]
                weight = sign(level, i, j)
                if size == 16 and op == "bracket":
                    weight *= 2
                terms.append((weight, mul(a[i], b[j], name)))
            if size == 32 and terms[0][0] < 0:
                pos = next(i for i, t in enumerate(terms) if t[0] > 0)
                terms[0], terms[pos] = terms[pos], terms[0]
            result.append(add(terms, f"{out}{k}"))
        return result

    x = groups[0]
    if op == "triple" or (op == "bracket" and size == 16):
        neg = add([(-1, x[0])], "zn")
        outputs.append(add([(1, x[0]), (1, neg)], "zero"))
    if op == "square":
        terms = [(-1 if i else 1, mul(u, u, f"s{i}")) for i, u in enumerate(x)]
        outputs.append(add(terms, "o0"))
        outputs.extend(mul(x[0], x[k], f"o{k}", 2) for k in range(1, size))
    elif op == "triple":
        pairs = {}
        for k in range(1, size):
            terms = []
            for i in range(size):
                for j in range(size):
                    t = i ^ j ^ k
                    weight = (sign(level, i, j) * sign(level, i ^ j, t) -
                              sign(level, j, t) * sign(level, i, j ^ t))
                    if weight:
                        if (i, j) not in pairs:
                            pairs[i, j] = mul(x[i], groups[1][j], f"m_a{i}_b{j}")
                        p = pairs[i, j]
                        terms.append((weight, mul(p, groups[2][t], f"{p}_c{t}")))
            outputs.append(add(terms, f"o{k}"))
    elif op == "associator":
        _, y, z = groups
        u = block(x, y, "a", "u")
        v = block(y, z, "b", "v")
        w = block(u, z, "c", "w")
        q = block(x, v, "d", "q")
        outputs.extend(add([(1, w[k]), (-1, q[k])], f"o{k}") for k in range(size))
    elif op == "bracket" and size == 32:
        r = block(x, groups[1], "m", "r")
        same = add([(1, "m1_2")], "same")
        outputs.append(add([(1, "m1_2"), (-1, same)], "o0"))
        outputs.extend(add([(2, t)], f"o{k}") for k, t in enumerate(r, 1))
    else:
        outputs += block(x, groups[1], "m", "o")
    return [g[first:] for g in groups], outputs, gates


def matches(program, level, op, serial):
    groups, outputs, gates = ordered_gates(level, op, serial)
    if program.inputs != groups or program.outputs != outputs or len(program.lines) != len(gates):
        return False
    for line, gate in zip(program.lines, gates):
        if line.name != gate[0]:
            return False
        if len(gate) == 4:
            if line.kind != "product" or line.factors != gate[2:] or line.coefficient != gate[1]:
                return False
        elif line.kind != "combination" or line.terms != gate[1]:
            return False
    return True


def sign_table(level):
    n = 1 << level
    masks = [sum(1 << j for j in range(n) if sign(level, i, j) < 0) for i in range(n)]
    rows = [", ".join(map(str, masks[i:i + 4])) for i in range(0, n, 4)]
    return [
        "/-- Bit j in row i is set when the product of coordinates i and j has negative sign. -/",
        f"private def negativeRows : Fin {n} → ℕ :=",
        "  ![" + ",\n    ".join(rows) + "]", "",
        f"private def twist (i j : Fin {n}) : ℤ :=",
        "  if (negativeRows i).testBit j.val then -1 else 1", "",
        "set_option maxRecDepth 8192 in",
        "set_option maxHeartbeats 4000000 in",
        f"private theorem twist_eq : ∀ i j : Fin {n}, OpenTanuki.cdSign {level} i.val j.val = twist i j := by",
        "  decide +kernel", "",
    ]


def program(level, op, serial):
    n = 1 << level
    d = n - int(op == "cross")
    params = {"square": "u", "associator": "u v w", "triple": "u v w"}.get(op, "u v")
    head = (sign_table(level) if op != "square" else [
        "private def squareSign (i : Fin 32) : ℤ := if i.val = 0 then 1 else -1", ""])
    if op == "triple":
        head += [
            "private def route (i j : Fin 8) : Fin 8 :=",
            "  ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 3) i.isLt j.isLt⟩", ""]
    head += [
        "/-- The direct circuit with products grouped by their output coordinates. -/",
        f"def program (R : Type*) [CommRing R] ({params} : Fin {d} → R) : Fin {d} → R :="]
    if op == "associator":
        return head + [
            f"  let product (a b : Fin {n} → R) := Vector.ofFn fun o : Fin {n} =>",
            f"    ∑ i : Fin {n}, ∑ j : Fin {n} with i.val ^^^ j.val = o.val, a i * b j * (twist i j : R)",
            "  let left := product u v",
            "  let right := product v w",
            "  let p := product (fun i => left[i]) w",
            "  let q := product u (fun i => right[i])",
            "  fun k =>",
            "    p[k] - q[k]"]
    head.append("  fun k =>")
    if op == "square":
        return head + [
            "    if k.val = 0 then ∑ i : Fin 32, (squareSign i : R) * (u i * u i)",
            "    else 2 * (u 0 * u k)"]
    if op == "product":
        return head + [
            f"    ∑ i : Fin {n}, ∑ j : Fin {n} with i.val ^^^ j.val = k.val, u i * v j * (twist i j : R)"]
    if op == "cross":
        return head + [
            f"    let extend (a : Fin {d} → R) (i : Fin {n}) : R :=",
            "      if h : i.val = 0 then 0 else a ⟨i.val - 1, by omega⟩",
            f"    ∑ i : Fin {n}, ∑ j : Fin {n} with i.val ^^^ j.val = k.val + 1,",
            "      (twist i j : R) * extend u i * extend v j"]
    if op == "triple":
        return head + [
            "    let zn := -u 0",
            "    let zero := u 0 + zn",
            "    ∑ i : Fin 8, ∑ j : Fin 8, ∑ t : Fin 8,",
            "      let c := twist i j * twist (route i j) t - twist j t * twist i (route j t)",
            "      if route (route i j) t = k ∧ c ≠ 0 then (u i * v j) * w t * (c : R) else zero"]
    if n == 32:
        return head + [
            "    let p := u 1 * v 2",
            "    let same := p",
            "    if k.val = 0 then p - same else",
            "      2 * (∑ i : Fin 32, ∑ j : Fin 32 with i.val ^^^ j.val = k.val ∧ i.val ≠ 0 ∧ j.val ≠ 0,",
            "        u i * v j * (twist i j : R))"]
    neg = "w0" if serial else "zn"
    return head + [
        f"    let {neg} := -u 0",
        f"    if k.val = 0 then u 0 + {neg} else",
        "      ∑ i : Fin 16, ∑ j : Fin 16 with i.val ^^^ j.val = k.val ∧ i.val ≠ 0 ∧ j.val ≠ 0,",
        "        2 * (u i * v j) * (twist i j : R)"]


def square_proof(x):
    return f"""  have hx : (∑ i, {x} i • CayleyDicksonAlgebras.basis 5 R i) =
      (show CayleyDicksonAlgebras 5 R from {x}) := by
    exact (CayleyDicksonAlgebras.basis 5 R).sum_repr (show CayleyDicksonAlgebras 5 R from {x})
  rw [trigintaduonionSquaring, cayleyDicksonSquaring, eval_diagonalPolynomial_sum,
    LinearMap.mul_apply', hx, CayleyDicksonAlgebras.mul_self_eq,
    CayleyDicksonAlgebras.basis, StructAlg.basis_repr, StructAlg.sub_apply,
    StructAlg.smul_apply, StructAlg.smul_apply, StructAlg.basis_apply]
  change program R {x} k = 2 * {x} 0 * {x} k - (∑ i, {x} i ^ 2) * (if (0 : Fin 32) = k then 1 else 0)
  by_cases hk : k = 0
  · subst k
    have term (i : Fin 32) : (squareSign i : R) * ({x} i * {x} i) =
        (if i = 0 then 2 * {x} i * {x} i else 0) - {x} i ^ 2 := by
      by_cases hi : i = 0
      · subst i
        simp [squareSign]
        ring
      · have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [squareSign, hi, hi', pow_two]
    simp only [program, Fin.val_zero, ite_true, term, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, mul_one]
  · have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp only [program, hk', Ne.symm hk, ite_false, mul_zero, sub_zero, mul_assoc]""".splitlines()


def triple_proof():
    return """  have hMul (i j : Fin 8) :
      CayleyDicksonAlgebras.basis 3 R i * CayleyDicksonAlgebras.basis 3 R j =
        (twist i j : R) • CayleyDicksonAlgebras.basis 3 R (route i j) := by
    rw [← twist_eq, CayleyDicksonAlgebras.basis_mul_basis]
    rfl
  have hAssoc (i j t : Fin 8) :
      cayleyDicksonAssociator 3 R (CayleyDicksonAlgebras.basis 3 R i)
          (CayleyDicksonAlgebras.basis 3 R j) (CayleyDicksonAlgebras.basis 3 R t) =
        ((twist i j * twist (route i j) t - twist j t * twist i (route j t) : ℤ) : R) •
          CayleyDicksonAlgebras.basis 3 R (route (route i j) t) := by
    have hRoute : route i (route j t) = route (route i j) t := Fin.ext (Nat.xor_assoc _ _ _).symm
    simp only [cayleyDicksonAssociator, Hypercomplex.associatorMap_apply, hMul,
      smul_mul_assoc, mul_smul_comm, smul_smul, hRoute, Int.cast_sub, Int.cast_mul, sub_smul]
  simp only [program, add_neg_cancel, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, hAssoc, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun t _ => ?_
  generalize twist i j * twist (route i j) t - twist j t * twist i (route j t) = c
  by_cases h : route (route i j) t = k <;> by_cases hc : c = 0 <;> simp [h, hc, mul_assoc, mul_left_comm, mul_comm]""".splitlines()


def bracket_proof(level, x, y):
    n = 1 << level
    term = f"{x} i * {y} j * (OpenTanuki.cdSign {level} i.val j.val : R)"
    term = f"2 * ({term})" if n == 32 else f"2 * ({x} i * {y} j) * (OpenTanuki.cdSign 4 i.val j.val : R)"
    return f"""  have hRow : program R {x} {y} k =
      ∑ i : Fin {n}, ∑ j : Fin {n},
        if k.val ≠ 0 ∧ i.val ^^^ j.val = k.val ∧ i.val ≠ 0 ∧ j.val ≠ 0 then
          {term} else 0 := by
    by_cases hk : k.val = 0 <;>
      simp [program, hk, Finset.sum_filter, Finset.mul_sum, mul_ite, ← twist_eq]
  rw [hRow]""".splitlines()


def bracket_finish(level):
    return f"""  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.xor_comm j.val i.val]
  by_cases h : i.val ^^^ j.val = k.val
  · by_cases hij : i.val = j.val
    · have hk : k.val = 0 := by rw [← h, hij, Nat.xor_self]
      have e : i = j := Fin.ext hij
      subst j
      simp [hk, mul_comm]
    have hk : k.val ≠ 0 := by
      intro he
      have e := congrArg (fun t => t ^^^ j.val) (h.trans he)
      apply hij
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using e
    by_cases hi : i.val = 0
    · simp [hi, (cdSign_zero {level}).1, (cdSign_zero {level}).2, mul_comm]
    by_cases hj : j.val = 0
    · simp [hj, (cdSign_zero {level}).1, (cdSign_zero {level}).2, mul_comm]
    have hs := cdSign_anticomm {level} i.val j.val (Nat.pos_of_ne_zero hi)
      (Nat.pos_of_ne_zero hj) hij i.isLt j.isLt
    simp only [hk, h, hi, hj, hs, Int.cast_neg, ne_eq, not_false_eq_true, and_self, ite_true]
    ring
  · simp [h]""".splitlines()


def proof(inst, level, op):
    n = 1 << level
    args = inst.circuit.args
    if op == "square":
        return square_proof(args[0])
    if op == "triple":
        return triple_proof()
    if op == "cross":
        x, y = args
        return [
            f"  change program R {x} {y} k = (CayleyDicksonAlgebras.ofPure {level} R {x} *",
            f"    CayleyDicksonAlgebras.ofPure {level} R {y}) ⟨k.val + 1, by omega⟩",
            "  rw [StructAlg.mul_apply]",
            "  simp only [program, OpenTanuki.Tensor.cayleyDickson, twist_eq,",
            "    Finset.sum_filter, ite_mul, zero_mul]",
            "  rfl"]
    alias = "Sedenions" if level == 4 else "Trigintaduonions"
    terms = "" if inst.name.startswith("cayleyDickson") else f"{inst.name}, {alias}.basis, "
    lines = []
    if op == "associator":
        lines = [
            f"  have hGet (v : Fin {n} → R) (i : Fin {n}) : (Vector.ofFn v)[i] = v i :=",
            "    Vector.getElem_ofFn (f := v) i.isLt"]
        rules = ["    program, hGet, cayleyDicksonAssociator, Hypercomplex.associatorMap_apply,",
                 "    map_sub, Finsupp.sub_apply,"]
    elif op == "product":
        rules = ["    program, cayleyDicksonMultiplication, LinearMap.mul_apply',"]
    else:
        lines = bracket_proof(level, *args)
        rules = ["    cayleyDicksonCommutator, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.mul_apply',",
                 "    map_sub, Finsupp.sub_apply,"]
    basis = f"{alias}.basis R" if terms else f"CayleyDicksonAlgebras.basis {level} R"
    coords = ", ".join(f"hInput {a}" for a in args)
    lines += [
        f"  have hInput (a : Fin {n} → R) : (∑ i, a i • {basis} i) =",
        f"      (StructAlg.equivFun (T := OpenTanuki.Tensor.cayleyDickson R {level})).symm a := by",
        f"    exact structAlg_sum_smul_basis (T := OpenTanuki.Tensor.cayleyDickson R {level}) a",
        f"  rw [{coords}]",
        f"  simp only [{terms}CayleyDicksonAlgebras.basis,",
        *rules,
        "    repr_mul_eq_structureTensor, StructAlg.structureTensor_basis,",
        "    OpenTanuki.Tensor.cayleyDickson, mul_ite, mul_zero" +
        ("]" if op == "bracket" else ", twist_eq, Finset.sum_filter]"),
        "  simp only [StructAlg.basis_repr, structAlg_equivFun_symm_apply_apply]"]
    if op == "bracket":
        lines.extend(bracket_finish(level))
    else:
        # The catalogue sums have index type Fin (2 ^ level), definitionally Fin n.
        lines.append("  rfl")
    return lines


def transcription(inst):
    circuit = inst.circuit
    if circuit.ring != "R" or circuit.primes or circuit.domain or circuit.program.constants or circuit.program.field:
        return None
    if inst.name == "trigintaduonionNorm" and direct_norm(circuit.program):
        return norm_program(), [
            "  change program R x k = eval x (∑ i : Fin 32, X i ^ 2)",
            "  simp only [program, squareSum, map_sum, map_pow, map_mul, eval_X, pow_two]"]
    if inst.name not in MAPS:
        return None
    level, op = MAPS[inst.name]
    serial = inst.name.startswith(("sedenion", "pureSedenion"))
    if not matches(circuit.program, level, op, serial):
        return None
    return program(level, op, serial), proof(inst, level, op)


def direct_norm(program, inverse=False):
    """The direct sum of 32 squares, optionally followed by conjugation and division."""
    terms = [f"x{i}" for i in range(32)]
    if (program.inputs != [terms] or program.constants or program.field or
            len(program.lines) != (66 if inverse else 33)):
        return False
    for i, line in enumerate(program.lines[:32]):
        if (line.kind != "product" or line.name != f"s{i}" or line.coefficient != 1 or
                line.factors != (terms[i], terms[i])):
            return False
    norm = program.lines[32]
    if (norm.kind != "combination" or norm.name != "norm" or
            norm.terms != tuple((1, f"s{i}") for i in range(32))):
        return False
    if not inverse:
        return program.outputs == ["norm"]
    recip = program.lines[33]
    if recip.kind != "reciprocal" or recip.args != ("norm",) or recip.name != "r":
        return False
    for i, line in enumerate(program.lines[34:]):
        if (line.kind != "product" or line.name != f"o{i}" or line.coefficient != (-1 if i else 1) or
                line.factors != (terms[i], "r")):
            return False
    return program.outputs == [f"o{i}" for i in range(32)]


def norm_program(inverse=False):
    head = [
        "/-- The norm is the sum of the 32 coordinate squares. -/",
        "private def squareSum (R : Type*) [CommRing R] (u : Fin 32 → R) : R :=",
        "  ∑ i, u i * u i", ""]
    if inverse:
        return head + [
            "/-- Multiply each conjugated coordinate by the same reciprocal. -/",
            "def program (R : Type*) [Field R] (u : Fin 32 → R) : Fin 32 → R :=",
            "  let r := 1 / squareSum R u",
            "  fun k =>",
            "    if k.val = 0 then u k * r else -(u k * r)"]
    return head + [
        "/-- The circuit has one output, the sum of the squares. -/",
        "def program (R : Type*) [CommRing R] (u : Fin 32 → R) : Fin 1 → R :=",
        "  fun _ =>",
        "    squareSum R u"]


def inverse_proof():
    return [
        "  have h (y : Fin 32 → RatFun 32 R) :",
        "      program (RatFun 32 R) y k = (if k.val = 0 then y k else -y k) / ∑ i, y i ^ 2 := by",
        "    simp only [program, squareSum, pow_two, div_eq_mul_inv, one_mul, ite_mul, neg_mul]",
        "  exact h (vars 32 R)"]
