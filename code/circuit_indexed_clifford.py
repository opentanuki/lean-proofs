"""Coordinate circuits for products of blades in geometric algebras.

A blade index is the bit mask of its generators. Each circuit is recognized
by its entire list of gates before the corresponding coordinate proof is used.
"""


MAPS = {
    "projectiveGeometricAlgebraRegressiveProduct": "regressive",
    "conformalGeometricAlgebraProduct": "product",
    "conformalGeometricAlgebraSquaring": "square",
    "conformalGeometricAlgebraOuterProduct": "outer",
    "conformalGeometricAlgebraLeftContraction": "left",
    "conformalGeometricAlgebraRotorSandwichProduct": "rotor",
}


def sign(i, j, metric=True):
    swaps = sum((j & ((1 << s) - 1)).bit_count() for s in range(5) if i >> s & 1)
    if metric and i & j & 16:
        swaps += 1
    return (-1) ** swaps


def gates(op):
    """Record all products and combinations in the order of the direct circuit."""
    sizes = {"regressive": (16, 16), "square": (32,), "rotor": (16, 5)}.get(op, (32, 32))
    inputs = [[f"{v}{i}" for i in range(d)] for v, d in zip("ab", sizes)]
    outputs = [f"o{k}" for k in range(sizes[-1])]
    lines = []

    def product(name, a, b):
        lines.append((name, a, b))
        return name

    def add(name, terms):
        lines.append((name, tuple(terms)))

    a = inputs[0]
    b = inputs[-1]
    if op == "regressive":
        partial = [[] for _ in outputs]
        for i in range(16):
            for j in range(16):
                if i | j != 15:
                    continue
                k = i & j
                weight = sign(i, 15 - i) * sign(j, 15 - j) * sign(15 - i, 15 - j) * sign(k, 15 - k)
                partial[k].append((weight, product(f"p{i}_{j}", a[i], b[j])))
        for out, terms in zip(outputs, partial):
            add(out, sorted(terms, reverse=True))
    elif op == "rotor":
        even = [i for i in range(32) if i.bit_count() % 2 == 0]
        for t in range(32):
            if t in even:
                continue
            terms = []
            for i, blade in enumerate(even):
                v = blade ^ t
                if v.bit_count() == 1:
                    j = v.bit_length() - 1
                    terms.append((sign(blade, v), product(f"mu{t}_a{i}_b{j}", a[i], b[j])))
            add(f"u{t}", terms)
        for k, out in enumerate(outputs):
            terms = []
            for i, blade in enumerate(even):
                t = (1 << k) ^ blade
                rev = -1 if blade.bit_count() == 2 else 1
                terms.append((rev * sign(t, blade), product(f"mo{k}_u{t}_a{i}", f"u{t}", a[i])))
            add(out, terms)
    else:
        for k, out in enumerate(outputs):
            terms = []
            for i in range(32):
                j = i ^ k
                if op == "outer" and i & j or op == "left" and i & j != i:
                    continue
                weight = sign(i, j)
                if op == "square":
                    if i > j:
                        continue
                    if i < j:
                        weight += sign(j, i)
                    if not weight:
                        continue
                terms.append((weight, product(f"mo{k}_{a[i]}_{b[j]}", a[i], b[j])))
            add(out, terms)
    return inputs, outputs, lines


def matches(program, op):
    inputs, outputs, lines = gates(op)
    if program.inputs != inputs or program.outputs != outputs or len(program.lines) != len(lines):
        return False
    for line, expect in zip(program.lines, lines):
        if line.name != expect[0]:
            return False
        if len(expect) == 3:
            if line.kind != "product" or line.coefficient != 1 or line.factors != expect[1:]:
                return False
        elif line.kind != "combination" or line.terms != expect[1]:
            return False
    return True


def program(op):
    if op == "regressive":
        return regressive_program()
    result = [
        "/-- The sign of a pair of blades, with the metric factor when present. -/",
        "private def bladeSign (i j : Fin 32) : ℤ :=",
        "  (-1 : ℤ) ^ Blade.swaps 5 i.val j.val"]
    if op != "outer":
        result[-1] += " *"
        second = "" if op == "left" else " ∧ j.val.testBit s"
        result.append(f"    (-1) ^ (Finset.univ.filter fun s : Fin 5 => 4 ≤ s.val ∧ i.val.testBit s{second}).card")
    result.append("")
    if op == "rotor":
        return result + rotor_program()
    if op == "square":
        result += [
            "/-- Combine the two occurrences of each off-diagonal monomial. -/",
            "private def squareWeight (i j : Fin 32) : ℤ :=",
            "  if i ≤ j then if i = j then bladeSign i j else bladeSign i j + bladeSign j i else 0", ""]
    params = "u" if op == "square" else "u v"
    result += [
        "/-- The direct circuit with products grouped by their blade indices. -/",
        f"def program (R : Type*) [CommRing R] ({params} : Fin 32 → R) : Fin 32 → R :=",
        "  fun k =>",
        "    ∑ i : Fin 32, ∑ j : Fin 32 with"]
    if op == "square":
        return result + [
            "        i.val ^^^ j.val = k.val ∧ squareWeight i j ≠ 0,",
            "      (squareWeight i j : R) * u i * u j"]
    route = {
        "product": "i.val ^^^ j.val = k.val",
        "outer": "i.val &&& j.val = 0 ∧ i.val ||| j.val = k.val",
        "left": "i.val &&& j.val = i.val ∧ i.val ^^^ j.val = k.val",
    }[op]
    return result + [f"        {route},", "      (bladeSign i j : R) * u i * v j"]


def regressive_program():
    return """private def bladeSign (i j : ℕ) : ℤ :=
  (-1 : ℤ) ^ Blade.swaps 4 i j

/-- The products of pairs whose complements are disjoint, with their orientation signs. -/
def program (R : Type*) [CommRing R] (u v : Fin 16 → R) : Fin 16 → R :=
  let c := ProjectiveGeometricAlgebra.complementIndex
  let input (w : Fin 16 → R) (i : Fin 16) :=
    (bladeSign (c i).val (15 - (c i).val) : R) * w (c i)
  fun k =>
    (bladeSign (15 - (c k).val) (c k).val : R) *
      ∑ i : Fin 16, ∑ j : Fin 16 with i.val &&& j.val = 0 ∧ i.val ||| j.val = (c k).val,
        (bladeSign i.val j.val : R) * input u i * input v j""".splitlines()


def rotor_program():
    return """private def reverseSign (i : Fin 32) : ℤ :=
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
      (bladeSign t (e i) : R) * mid[t] * (reverseSign (e i) : R) * u i""".splitlines()


def rotor_proof():
    coords = ", ".join([*(f"x {i}" for i in range(16)), *(f"y {i}" for i in range(5))])
    return [f"  let z : Fin 21 → R := ![{coords}]"] + """  have hx : ∀ i : Fin (2 ^ (4 + 1 - 1)), z (Fin.castAdd (4 + 1) i) = x i := by
    intro i
    fin_cases i <;> rfl
  have hy : ∀ j : Fin (4 + 1), z (Fin.natAdd (2 ^ (4 + 1 - 1)) j) = y j := by
    intro j
    fin_cases j <;> rfl
  have collect {n : ℕ} (p : Fin n → Fin 32) (u : Fin n → R) (f : Fin 32 → R) :
      ∑ a, f a * (∑ i, if p i = a then u i else 0) = ∑ i, f (p i) * u i := by
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let T : Fin 32 → Fin 32 → Fin 32 → R := CliffordAlgebras.tensor 4 1 R
  let e : Fin 16 → Fin 32 := Blade.evenIndex 5
  let v : Fin 5 → Fin 32 := Blade.vector 5
  let a (p : Fin 32) := ∑ i, if e i = p then x i else 0
  let b (q : Fin 32) := ∑ j, if v j = q then y j else 0
  let first (t : Fin 32) := ∑ p, ∑ q, T p q t * a p * b q
  have hFirst (t : Fin 32) :
      first t = ∑ i, ∑ j, T (e i) (v j) t * x i * y j := by
    have inner (p : Fin 32) :
        ∑ q, T p q t * a p * b q = ∑ j, T p (v j) t * a p * y j :=
      collect v y (fun q => T p q t * a p)
    have outer (j : Fin 5) :
        ∑ p, T p (v j) t * a p * y j = ∑ i, T (e i) (v j) t * x i * y j := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, show ∑ p, T p (v j) t * a p =
        ∑ i, T (e i) (v j) t * x i from collect e x (fun p => T p (v j) t)]
    simp only [first, inner]
    rw [Finset.sum_comm]
    simp only [outer]
    rw [Finset.sum_comm]
  let r (p : Fin 32) := (-1 : R) ^ (Blade.grade 5 p.val * (Blade.grade 5 p.val - 1) / 2)
  have hLast (t : Fin 32) :
      ∑ p, T t p (v k) * first t * (r p * a p) =
        ∑ i, T t (e i) (v k) * first t * r (e i) * x i := by
    simp only [← mul_assoc]
    exact collect e x (fun p => T t p (v k) * first t * r p)
  have hGet (u : Fin 32 → R) (i : Fin 32) : (Vector.ofFn u)[i] = u i :=
    Vector.getElem_ofFn (f := u) i.isLt
  change program R x y k = eval z (cliffordRotorSandwichProduct 4 1 R k)
  refine Eq.trans ?_ (eval_cliffordRotorSandwichProduct (p := 4) (q := 1) z k).symm
  simp only [StructAlg.mul_apply, structAlg_equivFun_symm_apply_apply, hx, hy]
  change program R x y k = ∑ t, ∑ p, T t p (v k) * first t * (r p * a p)
  simp only [hLast]
  simp only [hFirst]
  rw [Finset.sum_comm]
  simp only [program, hGet, T, e, v, r, reverseSign, bladeSign, Blade.swaps,
    CliffordAlgebras.tensor, CliffordAlgebras.sign, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Finset.sum_filter, ite_mul, zero_mul]""".splitlines()


def input_lemma(op):
    alias = "ConformalGeometricAlgebra"
    d, tensor = 32, "CliffordAlgebras.tensor 4 1 R"
    if op == "regressive":
        alias = "ProjectiveGeometricAlgebra"
        d, tensor = 16, "DegenerateCliffordAlgebras.tensor 3 0 1 R"
    return [
        f"  have hInput (a : Fin {d} → R) : (∑ i, a i • {alias}.basis R i) =",
        f"      (StructAlg.equivFun (T := {tensor})).symm a := by",
        f"    exact structAlg_sum_smul_basis (T := {tensor}) a"]


def regressive_proof():
    return input_lemma("regressive") + """  rw [hInput x, hInput y, ProjectiveGeometricAlgebra.basis_repr]
  let c := ProjectiveGeometricAlgebra.complementIndex
  let w (a : Fin 16 → R) : ProjectiveGeometricAlgebra R :=
    ProjectiveGeometricAlgebra.complement R (StructAlg.equivFun.symm a)
  change program R x y k = ProjectiveGeometricAlgebra.complementInv R
    (projectiveGeometricAlgebraOuterProduct R (w x) (w y)) k
  rw [ProjectiveGeometricAlgebra.complementInv_apply]
  change program R x y k =
    (-1 : R) ^ Blade.swaps 4 (15 - (c k).val) (c k).val *
      ∑ i : Fin 16, ∑ j : Fin 16,
        (if i.val &&& j.val = 0 ∧ i.val ||| j.val = (c k).val then
          (-1 : R) ^ Blade.swaps 4 i.val j.val else 0) * w x i * w y j
  simp only [program, w, c, ProjectiveGeometricAlgebra.complement_apply,
    structAlg_equivFun_symm_apply_apply, bladeSign, Blade.swaps, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Finset.sum_filter, ite_mul, zero_mul] <;> rfl""".splitlines()


def finish(op):
    route = {"outer": "i.val &&& j.val = 0 ∧ i.val ||| j.val = k.val",
             "left": "i.val &&& j.val = i.val ∧ i.val ^^^ j.val = k.val"}.get(op, "i.val ^^^ j.val = k.val")
    sign = "(-1 : R) ^ Blade.swaps 5 i.val j.val"
    if op != "outer":
        second = "" if op == "left" else " ∧ j.val.testBit s"
        sign += " *\n          (-1) ^ (Finset.univ.filter fun s : Fin 5 => 4 ≤ s.val ∧ i.val.testBit s" + second + ").card"
    lhs = "(∑ i, ∑ j, entry i j)" if op == "square" else "program R x y k"
    term = "entry" if op == "square" else "program"
    rhs = "x" if op == "square" else "y"
    return [
        f"  change {lhs} =",
        "    ∑ i : Fin 32, ∑ j : Fin 32,",
        f"      (if {route} then",
        f"        {sign}",
        f"       else 0) * x i * {rhs} j",
        f"  simp only [{term}, bladeSign, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,",
        "    Finset.sum_filter, ite_mul, zero_mul]"]


def square_proof():
    return input_lemma("square") + """  let entry (i j : Fin 32) :=
    if i.val ^^^ j.val = k.val then (bladeSign i j : R) * x i * x j else 0
  let extra (i j : Fin 32) := if i < j then entry j i else 0
  have hPair (i j : Fin 32) :
      (if i.val ^^^ j.val = k.val ∧ squareWeight i j ≠ 0 then
        (squareWeight i j : R) * x i * x j else 0) = entry i j + extra i j - extra j i := by
    dsimp only [extra, entry]
    rw [Nat.xor_comm j.val i.val]
    by_cases h : i.val ^^^ j.val = k.val
    · have hz : (if squareWeight i j ≠ 0 then (squareWeight i j : R) * x i * x j else 0) =
          (squareWeight i j : R) * x i * x j := by
        by_cases hw : squareWeight i j = 0 <;> simp [hw]
      simp only [h, true_and, ite_true, hz]
      rcases lt_trichotomy i j with hij | hij | hij
      · simp only [squareWeight, hij.le, hij.ne, hij, not_lt.mpr hij.le, ite_true, ite_false,
          Int.cast_add]
        ring
      · subst j
        simp [squareWeight]
      · simp [squareWeight, hij, not_le.mpr hij, not_lt.mpr hij.le]
    · simp [h]
  rw [conformalGeometricAlgebraSquaring, eval_diagonalPolynomial_sum, LinearMap.mul_apply', hInput x]
  simp only [program, Finset.sum_filter, hPair, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := extra), add_sub_cancel_right]
""".splitlines() + finish("square")


def proof(op):
    if op == "square":
        return square_proof()
    if op == "rotor":
        return rotor_proof()
    if op == "regressive":
        return regressive_proof()
    return input_lemma(op) + ["  rw [hInput x, hInput y]"] + finish(op)


def transcription(inst):
    circuit = inst.circuit
    op = MAPS.get(inst.name)
    if (op is None or circuit.ring != "R" or circuit.primes or circuit.domain or
            circuit.program.constants or circuit.program.field or not matches(circuit.program, op)):
        return None
    return program(op), proof(op)
