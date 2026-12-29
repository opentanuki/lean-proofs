"""Coordinate proofs of rational formulas in algebras of blades.

For an output blade and each left input there is at most one possible right
input. The catalogue tensor over the integers certifies all signs, including
the zero entries at repeated null generators. Its change-of-scalars theorem
transports those entries to the coefficient field.
"""


class BladeRows:
    def __init__(self, kind, p, q, r=0):
        self.p, self.q, self.r = p, q, r
        self.kind = kind
        self.level = p + q + r - int(kind == "Even")
        self.n = 1 << self.level
        self.family = kind + "CliffordAlgebras"
        args = f"{p} {q}" + (f" {r}" if kind else "")
        self.tensor = f"{self.family}.tensor {args}"
        self.algebra = f"{self.family} {args}"
        self.arguments = f"(p := {p}) (q := {q})" + (f" (r := {r})" if kind else "")

    def blade(self, i):
        if self.kind == "Even":
            return 2 * i + i.bit_count() % 2
        return i

    def sign(self, a, b):
        i, j = self.blade(a), self.blade(b)
        if (i & j) % (1 << self.r):
            return 0
        swaps = sum((j % (1 << t)).bit_count() for t in range(self.p + self.q + self.r) if i >> t & 1)
        return (-1) ** (swaps + ((i & j) >> (self.p + self.r)).bit_count())

    def masks(self, value):
        masks = [sum(1 << k for k in range(self.n) if self.sign(i, i ^ k) == value) for i in range(self.n)]
        return "![" + ", ".join(map(str, masks)) + "]"

    def tensor_lemmas(self, g):
        n, t = self.n, self.tensor
        return [
            "-- The right blade is determined by the left blade and the output.",
            f"private def partner (i k : Fin {n}) : Fin {n} :=",
            f"  ⟨i.val ^^^ k.val, Nat.xor_lt_two_pow (n := {self.level}) i.isLt k.isLt⟩", "",
            f"private def signAt (i k : Fin {n}) : ℤ :=",
            g.wrap(f"  let pos : Fin {n} → ℕ := {self.masks(1)}", 4),
            g.wrap(f"  let neg : Fin {n} → ℕ := {self.masks(-1)}", 4),
            "  if (pos i).testBit k.val then 1 else if (neg i).testBit k.val then -1 else 0", "",
            "set_option maxHeartbeats 8000000 in",
            f"private theorem signAt_eq : ∀ i j k : Fin {n},",
            f"    {t} ℤ i j k = if partner i k = j then signAt i k else 0 := by",
            "  decide +kernel", "",
            f"private theorem bladeTensor (K : Type*) [Field K] (i j k : Fin {n}) :",
            f"    {t} K i j k = if partner i k = j then (signAt i k : K) else 0 := by",
            f"  refine Eq.trans ({self.family}.map_tensor {self.arguments}",
            "    (Int.castRingHom K) i j k).symm ?_",
            "  rw [signAt_eq i j k]",
            "  simp only [apply_ite (Int.castRingHom K), map_zero]",
            "  rfl", ""]

    def explicit(self, k):
        pieces = []
        for i in range(self.n):
            j = k ^ i
            s = self.sign(i, j)
            pieces.append(f"(({s} : ℤ) : K) * x {i} * y {j}")
        return " + (".join(pieces) + ")" * (self.n - 1)

    def product(self, g):
        n, t = self.n, self.tensor
        output = self.tensor_lemmas(g)
        output += [
            f"private def bladeProduct (K : Type*) [Field K] (x y : Fin {n} → K) : Fin {n} → K :=",
            "  ![" + ",\n    ".join(g.wrap(self.explicit(k), 6) for k in range(n)) + "]", "",
            "set_option maxHeartbeats 8000000 in",
            f"private theorem bladeProduct_eq (K : Type*) [Field K] (x y : Fin {n} → K) (k : Fin {n}) :",
            f"    (∑ i : Fin {n}, ∑ j : Fin {n}, {t} K i j k * x i * y j) =",
            "      bladeProduct K x y k := by",
            "  simp only [bladeTensor, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]",
            "  fin_cases k",
            "  all_goals simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]",
            "  all_goals rfl", "",
            f"private theorem readProduct {{K : Type*}} [Field K] (x y : {self.algebra} K) (k : Fin {n}) :",
            "    (x * y) k = bladeProduct K x y k :=",
            "  bladeProduct_eq K x y k", ""]
        return output

    def linear_sign(self, g, operation):
        n = self.n
        conj = operation == "conjugate"
        rev = operation == "reverse"
        mode = "cliffordConjugation" if conj else "cliffordReversion" if rev else "cliffordGradeInvolution"
        name = "CliffordAlgebras.cliffordReversion_apply" if rev else mode + "_apply"
        symbol = "+" if conj else "-"
        grade = f"Blade.grade {self.level} i.val"
        exponent = f"({grade} * ({grade} {symbol} 1) / 2)" if conj or rev else grade
        entries = []
        for i in range(n):
            d = i.bit_count()
            e = d * (d + 1) // 2 if conj else d * (d - 1) // 2 if rev else d
            entries.append(str((-1) ** e))
        values = "![" + ", ".join(entries) + "]"
        return [
            f"private theorem {operation}At {{K : Type*}} [Field K] (x : {self.algebra} K)",
            f"    (i : Fin {n}) : {mode} {self.p} {self.q} K x i =",
            f"      (({values} i : ℤ) : K) * x i := by",
            f"  have h : ∀ i : Fin {n}, (-1 : ℤ) ^ {exponent} =",
            f"      {values} i := by decide +kernel",
            f"  refine Eq.trans ({name} {self.arguments} x i) ?_",
            "  rw [← h i, Int.cast_pow, Int.cast_neg, Int.cast_one]",
            "  rfl", ""]


def stage(g, circuit, label, n, values, leaves):
    """Read a slice of gates using the same expressions as the complete program."""
    need = {v for v in values if v}
    steps = []
    for line in reversed(circuit.program.lines):
        if line.name not in need or line.name in leaves:
            continue
        if line.kind not in ("product", "combination"):
            return None
        need.remove(line.name)
        need.update(line.factors or (name for _, name in line.terms))
        steps.append(g.wrap(f"  let {g.lean_name(line.name)} := {g.line_text(line, [], 'K')}", 6))
    if not need.issubset(leaves):
        return None
    params = " ".join(sorted({leaves[v].split()[0] for v in need}))
    target = f"Fin {n} → K" if len(values) > 1 else "K"
    head = [f"private def {label} (K : Type*) [Field K] ({params} : Fin {n} → K) : {target} :="]
    head.extend(f"  let {g.lean_name(v)} := {expr}" for v, expr in leaves.items() if v in need)
    labels = [g.lean_name(v) if v else "0" for v in values]
    result = "![" + ", ".join(labels) + "]" if len(values) > 1 else labels[0]
    return [*head, *reversed(steps), g.wrap("  " + result, 4), ""]


def parts(g, circuit, n, sparse, first, second, divisor, pauli):
    inputs = {f"a{i}": f"x {i}" for i in range(n)}
    mid = [f"{first}{i}" if i in sparse else None for i in range(n)]
    numerators = [f"{second}{i}" for i in range(n)]
    nums = {name:f"z {i}" for i, name in enumerate(numerators)}
    cut = {name:f"z {i}" for i, name in enumerate(mid) if name}
    stages = [stage(g, circuit, "middle", n, mid, inputs),
              stage(g, circuit, "numerator", n, numerators, {**inputs, **cut}),
              stage(g, circuit, "denominator", n, [divisor], {**inputs, **nums} if pauli else cut)]
    if any(piece is None for piece in stages):
        return None
    return [line for piece in stages for line in piece]


def normalize(lemmas):
    common = ["bladeProduct", *lemmas, "structAlg_equivFun_symm_apply_apply", "Fin.zero_eta",
              "Fin.mk_one", "Fin.reduceFinMk", "Fin.isValue", "Matrix.cons_val", "Int.cast_one",
              "Int.cast_neg", "Int.cast_zero", "one_mul", "zero_mul", "mul_zero", "neg_mul",
              "add_zero", "zero_add"]
    return ", ".join(common)


def pauli_helpers(g, circuit, rows):
    forms = parts(g, circuit, 8, (0, 1, 2, 4), "h", "y", "d", True)
    if not forms:
        return None
    result = rows.product(g)
    for op in ("conjugate", "involute", "reverse"):
        result += rows.linear_sign(g, op)
    result += forms
    result += [
        "private def keep (K : Type*) [Field K] (z : Fin 8 → K) : Fin 8 → K :=",
        "  ![z 0, z 1, z 2, 0, z 4, 0, 0, 0]", "",
        "private theorem middle_eq (K : Type*) [Field K] (x : Fin 8 → K) :",
        "    let a : PauliAlgebra K := StructAlg.equivFun.symm x",
        "    cliffordConjugation 3 0 K a * cliffordGradeInvolution 3 0 K a =",
        "      StructAlg.equivFun.symm (keep K (middle K x)) := by",
        "  intro a",
        "  apply StructAlg.ext",
        "  intro i",
        "  rw [readProduct]",
        "  fin_cases i",
        g.wrap("  all_goals simp only [" + normalize(["middle", "keep", "conjugateAt", "involuteAt", "a"]) + "]", 4),
        "  all_goals ring", "",
        "private theorem numerator_eq (K : Type*) [Field K] (x z : Fin 8 → K) :",
        "    let a : PauliAlgebra K := StructAlg.equivFun.symm x",
        "    let b : PauliAlgebra K := StructAlg.equivFun.symm (keep K z)",
        "    b * cliffordReversion 3 0 K a = StructAlg.equivFun.symm (numerator K x z) := by",
        "  intro a b",
        "  apply StructAlg.ext",
        "  intro i",
        "  rw [readProduct]",
        "  fin_cases i",
        g.wrap("  all_goals simp only [" + normalize(["a", "b", "numerator", "keep", "reverseAt"]) + "]", 4),
        "  all_goals ring", "",
        "private theorem denominator_eq (K : Type*) [Field K] (x z : Fin 8 → K) :",
        "    let a : PauliAlgebra K := StructAlg.equivFun.symm x",
        "    let b : PauliAlgebra K := StructAlg.equivFun.symm z",
        "    (a * b) 0 = denominator K x z := by",
        "  intro a b",
        "  rw [readProduct]",
        g.wrap("  simp only [" + normalize(["a", "b", "denominator"]) + "]", 4),
        "  ring", "",
        "private theorem stages_eq (K : Type*) [Field K] (x : Fin 8 → K) (k : Fin 8) :",
        "    let z := numerator K x (middle K x)",
        "    program K x k = z k * (denominator K x z)⁻¹ := by",
        "  intro z",
        "  fin_cases k",
        "  all_goals simp only [program, z, numerator, middle, denominator, div_eq_mul_inv, one_mul,",
        "    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]", "",
        "private theorem formula_eq (K : Type*) [Field K] (x : Fin 8 → K) (k : Fin 8) :",
        "    program K x k = PauliAlgebra.inverseFormula K (StructAlg.equivFun.symm x) k := by",
        "  have hm := middle_eq K x",
        "  have hn := numerator_eq K x (middle K x)",
        "  have hd := denominator_eq K x (numerator K x (middle K x))",
        "  dsimp only at hm hn hd",
        "  rw [stages_eq, PauliAlgebra.inverseFormula]",
        "  rw [hm, hn, hd, StructAlg.smul_apply]",
        "  exact mul_comm _ _", ""]
    return result


def motor_helpers(g, rows):
    return rows.product(g) + [
        "private theorem reverseAt {K : Type*} [Field K] (x : MotorAlgebra K) (i : Fin 8) :",
        "    motorAlgebraReversion K x i =",
        "      ((![1, -1, -1, -1, -1, -1, -1, 1] i : ℤ) : K) * x i := by",
        "  have h : ∀ i : Fin 8, (-1 : ℤ) ^ (Blade.grade 4 (Blade.even 4 i.val) / 2) =",
        "      ![1, -1, -1, -1, -1, -1, -1, 1] i := by decide +kernel",
        "  refine Eq.trans (evenCliffordReversion_apply (p := 3) (q := 0) (r := 1) x i) ?_",
        "  rw [← h i, Int.cast_pow, Int.cast_neg, Int.cast_one]",
        "  rfl", "",
        "private theorem formula_eq (K : Type*) [Field K] (x : Fin 8 → K) (k : Fin 8) :",
        "    program K x k = MotorAlgebra.inverseFormula K (StructAlg.equivFun.symm x) k := by",
        "  simp only [MotorAlgebra.inverseFormula, StructAlg.smul_apply, readProduct]",
        "  fin_cases k",
        g.wrap("  all_goals simp only [" + normalize(["program", "reverseAt", "div_eq_mul_inv", "pow_two"]) + "]", 4),
        "  all_goals ring", ""]


def signed_diagonal(rows, grade_change):
    """Two diagonal maps in the coordinate formulas of the four-generator algebras."""
    if grade_change:
        name = "changeGrades"
        body = "if Blade.grade 4 i.val = 3 ∨ Blade.grade 4 i.val = 4 then (-1 : K) else 1"
        signs = [-1 if i.bit_count() in (3, 4) else 1 for i in range(16)]
    else:
        name = "conjugate"
        body = "(-1 : K) ^ (Blade.grade 4 i.val * (Blade.grade 4 i.val + 1) / 2)"
        signs = [(-1) ** (i.bit_count() * (i.bit_count() + 1) // 2) for i in range(16)]
    entries = "![" + ", ".join(map(str, signs)) + "]"
    lines = [
        f"private def {name} {{K : Type*}} [Field K] (x : {rows.algebra} K) :",
        f"    {rows.algebra} K :=",
        "  StructAlg.diagMap (fun i : Fin 16 =>",
        f"    {body}) x", "",
        f"private theorem {name}At {{K : Type*}} [Field K] (x : {rows.algebra} K)",
        f"    (i : Fin 16) : {name} x i =",
        f"      (({entries} i : ℤ) : K) * x i := by",
        "  have h : ∀ i : Fin 16,",
        f"      ({body.replace(' : K', ' : ℤ')}) =",
        f"        {entries} i := by decide +kernel",
        f"  rw [{name}, StructAlg.diagMap_apply, ← h i]"]
    if grade_change:
        lines += ["  split_ifs <;> simp"]
    else:
        lines += ["  rw [Int.cast_pow, Int.cast_neg, Int.cast_one]"]
    return [*lines, ""]


def spacetime_helpers(g, circuit, name):
    projective = name == "projectiveGeometricAlgebraInverse"
    if projective:
        rows = BladeRows("Degenerate", 3, 0, 1)
        alias, prefix, num, den = "ProjectiveGeometricAlgebra", "y", "r", "g0"
        bar = "conjugate"
    else:
        rows = BladeRows("", 1, 3)
        alias, den = "SpacetimeAlgebra", "den"
        prefix, num = ("q", "c") if name == "spacetimeAlgebraInverse" else ("y", "n")
        bar = "cliffordConjugation 1 3 K"
    sparse = (0, 7, 11, 13, 14, 15)
    forms = parts(g, circuit, 16, sparse, prefix, num, den, False)
    if not forms:
        return None
    result = rows.product(g)
    result += signed_diagonal(rows, False) if projective else rows.linear_sign(g, "conjugate")
    result += signed_diagonal(rows, True)
    values = ", ".join(f"z {i}" if i in sparse else "0" for i in range(16))
    result += forms + [
        "private def keep (K : Type*) [Field K] (z : Fin 16 → K) : Fin 16 → K :=",
        f"  ![{values}]", "",
        "private theorem middle_eq (K : Type*) [Field K] (x : Fin 16 → K) :",
        f"    let a : {alias} K := StructAlg.equivFun.symm x",
        f"    a * {bar} a = StructAlg.equivFun.symm (keep K (middle K x)) := by",
        "  intro a",
        "  apply StructAlg.ext",
        "  intro i",
        "  rw [readProduct]",
        "  fin_cases i",
        g.wrap("  all_goals simp only [" + normalize(["middle", "keep", "conjugateAt", "a"]) + "]", 4),
        "  all_goals ring", "",
        "private theorem numerator_eq (K : Type*) [Field K] (x z : Fin 16 → K) :",
        f"    let a : {alias} K := StructAlg.equivFun.symm x",
        f"    let b : {alias} K := StructAlg.equivFun.symm (keep K z)",
        f"    {bar} a * changeGrades b = StructAlg.equivFun.symm (numerator K x z) := by",
        "  intro a b",
        "  apply StructAlg.ext",
        "  intro i",
        "  rw [readProduct]",
        "  fin_cases i",
        g.wrap("  all_goals simp only [" + normalize(["a", "b", "numerator", "keep",
                                                      "conjugateAt", "changeGradesAt"]) + "]", 4),
        "  all_goals ring", "",
        "private theorem denominator_eq (K : Type*) [Field K] (z : Fin 16 → K) :",
        f"    let b : {alias} K := StructAlg.equivFun.symm (keep K z)",
        "    (b * changeGrades b) 0 = denominator K z := by",
        "  intro b",
        "  rw [readProduct]",
        g.wrap("  simp only [" + normalize(["b", "keep", "denominator", "changeGradesAt"]) + "]", 4),
        "  ring", "",
        "private theorem stages_eq (K : Type*) [Field K] (x : Fin 16 → K) (k : Fin 16) :",
        "    let z := middle K x",
        "    program K x k = numerator K x z k * (denominator K z)⁻¹ := by",
        "  intro z",
        "  fin_cases k",
        "  all_goals simp only [program, z, numerator, middle, denominator, div_eq_mul_inv, one_mul,",
        "    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]", "",
        "private theorem formula_eq (K : Type*) [Field K] (x : Fin 16 → K) (k : Fin 16) :",
        f"    program K x k = {alias}.inverseFormula K (StructAlg.equivFun.symm x) k := by",
        f"  let a : {alias} K := StructAlg.equivFun.symm x",
        f"  let c := {bar} a",
        "  let b := a * c",
        "  have hm : b = StructAlg.equivFun.symm (keep K (middle K x)) := middle_eq K x",
        "  have hn := numerator_eq K x (middle K x)",
        "  have hd := denominator_eq K (middle K x)",
        "  dsimp only at hn hd",
        "  change program K x k = (((b * changeGrades b) 0)⁻¹ • (c * changeGrades b)) k",
        "  rw [stages_eq, hm, hn, hd, StructAlg.smul_apply]",
        "  exact mul_comm _ _", ""]
    return result


def rational_from_rows(g, rows):
    n = rows.n
    basis = rows.tensor.replace(".tensor", ".basis")
    structure = rows.family + ".structureTensor_basis" + ("" if rows.kind else "'")
    return rows.product(g) + [
        f"private theorem unitBlade (K : Type*) [Field K] (o : Fin {n}) :",
        f"    ({basis} K).repr 1 o = if o = 0 then 1 else 0 := by",
        f"  have h : ∀ i : Fin {n}, partner 0 i = i ∧ signAt 0 i = 1 := by decide +kernel",
        f"  refine repr_one_eq ({basis} K)",
        "    (fun i => if i = 0 then 1 else 0) ?_ o",
        "  intro j k",
        "  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]",
        f"  rw [{structure}]",
        "  rw [bladeTensor K 0 j k, (h k).1, (h k).2, Int.cast_one]",
        "  simp only [eq_comm]", "",
        "private theorem mappedProduct {K L : Type*} [Field K] [Field L] (f : K →+* L)",
        f"    (x y : Fin {n} → L) (k : Fin {n}) :",
        f"    (∑ i, ∑ j, f (structureTensor ({basis} K) i j k) * x i * y j) =",
        "      bladeProduct L x y k := by",
        f"  simp only [{structure}]",
        f"  simp only [{rows.family}.map_tensor]",
        "  exact bladeProduct_eq L x y k", "",
        f"private theorem rationalFromRows (K : Type*) [Field K] (y : Fin {n} → RatFun {n} K)",
        f"    (h : ∀ k, bladeProduct _ (vars {n} K) y k = if k = 0 then 1 else 0) :",
        f"    inverseRational ({basis} K) = y := by",
        "  refine inverseRational_eq_of_mul _ _ (fun k => ?_)",
        f"  refine Eq.trans (mappedProduct (algebraMap K (RatFun {n} K)) (vars {n} K) y k) ?_",
        "  refine Eq.trans (h k) ?_",
        "  rw [unitBlade K k]",
        "  split <;> simp", ""]


def common_denominator(g, circuit, rows):
    """Check the numerator product before substituting the shared reciprocal."""
    n, p = rows.n, circuit.program
    divisions = [line for line in p.lines if line.divides]
    if len(divisions) != 1 or not divisions[0].is_reciprocal or len(circuit.hypotheses) != 1:
        return None
    lines = {line.name:line for line in p.lines}
    targets = []
    for label in p.outputs:
        line = lines.get(label)
        if (not line or not line.is_product or line.coefficient != 1 or
                line.factors[1] != divisions[0].name):
            return None
        targets.append(line.factors[0])
    inputs = {v:f"x {i}" for i,v in enumerate(p.inputs[0])}
    forms = stage(g, circuit, "adjugate", n, targets, inputs)
    if forms is None:
        return None
    result = rational_from_rows(g, rows)
    result += forms + [
        f"private theorem factored (K : Type*) [Field K] (x : Fin {n} → K) :",
        "    program K x = fun k => adjugate K x k * (1 / divisors K x 0) := by",
        "  funext k",
        "  fin_cases k <;> rfl", "",
        f"private theorem scaleProduct (K : Type*) [Field K] (x y : Fin {n} → K) (a : K)",
        f"    (k : Fin {n}) :",
        "    bladeProduct K x (fun i => y i * a) k = bladeProduct K x y k * a := by",
        "  rw [← bladeProduct_eq, ← bladeProduct_eq]",
        "  simp only [Finset.sum_mul, mul_assoc]", ""]
    for k in range(n):
        rhs = "0" if k else "divisors K x 0"
        terms = ["adjugate"] if k else ["adjugate", "divisors"]
        result.extend([
            f"private theorem cofactor{k} (K : Type*) [Field K] (x : Fin {n} → K) :",
            f"    bladeProduct K x (adjugate K x) {k} = {rhs} := by",
            "  simp only [bladeProduct, Matrix.cons_val, Int.cast_one, Int.cast_neg, one_mul, neg_mul]",
            g.wrap("  simp only [" + ", ".join(terms) + ", Matrix.cons_val]", 4),
            "  ring", ""])
    result.extend([
        f"private theorem cofactorProduct (K : Type*) [Field K] (x : Fin {n} → K) (k : Fin {n}) :",
        "    bladeProduct K x (adjugate K x) k = if k = 0 then divisors K x 0 else 0 := by",
        "  fin_cases k",
        "  all_goals simp +decide only [ite_true, ite_false]"])
    result += [f"  · exact cofactor{k} K x" for k in range(n)]
    result.extend([
        "",
        f"private theorem inverseProduct (K : Type*) [Field K] (x : Fin {n} → K)",
        f"    (h : divisors K x 0 ≠ 0) (k : Fin {n}) :",
        "    bladeProduct K x (program K x) k = if k = 0 then 1 else 0 := by",
        "  rw [factored, scaleProduct, cofactorProduct]",
        "  split",
        "  · rw [one_div, mul_inv_cancel₀ h]",
        "  · exact zero_mul _", ""])
    proof = [
        f"  have hd : divisors _ (vars {n} R) 0 ≠ 0 :=",
        f"    divisors_ne_zero _ (vars {n} R) (nonvanishing R) 0",
        f"  exact (congrFun (rationalFromRows R (program _ (vars {n} R))",
        f"    (inverseProduct _ (vars {n} R) hd)) k).symm"]
    return result, proof


def direct_proof(rows, haves, closings):
    n = rows.n
    return [*haves,
            f"  have h : ∀ o : Fin {n}, bladeProduct (RatFun {n} R) (vars {n} R)",
            f"      (program _ (vars {n} R)) o = if o = 0 then 1 else 0 := by",
            "    intro o",
            "    fin_cases o",
            "    all_goals simp +decide only [program, bladeProduct, div_eq_mul_inv, Fin.zero_eta,",
            "      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Int.cast_neg,",
            "      Int.cast_one, Int.cast_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add, neg_mul,",
            "      ite_true, ite_false]",
            *["  " + line.replace("  case «", "  try case «") for line in closings],
            f"  exact (congrFun (rationalFromRows R (program _ (vars {n} R)) h) k).symm"]


def formula_outputs(program, name, size):
    """Limit the staged formulas to the outputs with the corresponding intermediate wires."""
    layouts = {
        "pauliAlgebraInverse": ("y", "d", True),
        "spacetimeAlgebraInverse": ("c", "den", True),
        "diracAlgebraInverse": ("n", "den", False),
        "projectiveGeometricAlgebraInverse": ("r", "g0", False),
        "motorAlgebraInverse": ("w", "den", False),
    }
    if name not in layouts or program.inputs != [[f"a{i}" for i in range(size)]]:
        return False
    prefix, denominator, reciprocal = layouts[name]
    wires = {line.name:line for line in program.lines}
    if len(program.outputs) != size:
        return False
    if reciprocal:
        r = wires.get("r")
        if not r or not r.is_reciprocal or r.args != (denominator,):
            return False
    for i, label in enumerate(program.outputs):
        line = wires.get(label)
        top = "u0" if i == 0 and name == "motorAlgebraInverse" else f"{prefix}{i}"
        if line is None:
            return False
        if reciprocal:
            if not line.is_product or line.coefficient != 1 or line.factors != (top, "r"):
                return False
        elif not line.is_quotient or line.args != (top, denominator):
            return False
    return True


def build(g, circuit, name, n, inverse, haves, closings):
    if circuit.ring != "R" or circuit.primes or circuit.assumed or circuit.domain or circuit.program.constants:
        return None
    setup = ["set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000",
             "set_option Elab.async false", "set_option linter.unusedSimpArgs false", ""]
    if inverse is not None:
        parameters = {k: circuit.values.get(k, 0) for k in ("p", "q", "r")}
        kind = {"cliffordInverse": "", "degenerateCliffordInverse": "Degenerate",
                "evenCliffordInverse": "Even"}.get(name)
        if (kind is None or n not in (8, 16) or n == 8 and kind in ("Even", "Degenerate") or
                inverse["identity"] != [1] + [0] * (n - 1)):
            return None
        rows = BladeRows(kind, **parameters)
        if n != rows.n:
            return None
        if name == "cliffordInverse":
            factored = common_denominator(g, circuit, rows)
            if factored is not None:
                helpers, proof = factored
                return [*setup, *helpers], proof
        return [*setup, *rational_from_rows(g, rows)], direct_proof(rows, haves, closings)
    if not formula_outputs(circuit.program, name, n):
        return None
    if name == "pauliAlgebraInverse" and n == 8:
        result = pauli_helpers(g, circuit, BladeRows("", 3, 0))
    elif name in ("spacetimeAlgebraInverse", "diracAlgebraInverse", "projectiveGeometricAlgebraInverse") \
            and n == 16:
        result = spacetime_helpers(g, circuit, name)
    elif name == "motorAlgebraInverse" and n == 8:
        result = motor_helpers(g, BladeRows("Even", 3, 0, 1))
    else:
        return None
    if result is None:
        return None
    return [*setup, *result], [f"  exact formula_eq _ (vars {n} R) k"]


def polynomial_certificate(g, expression):
    point = "![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]"
    return [
        "set_option Elab.async false",
        "set_option maxHeartbeats 2000000", "",
        "private def quartic (K : Type*) [CommRing K] (x : Fin 16 → K) : K :=",
        g.wrap("  " + expression, 4), "",
        "private theorem mapQuartic {K L : Type*} [CommRing K] [CommRing L]",
        "    (f : K →+* L) (x : Fin 16 → K) :",
        "    f (quartic K x) = quartic L (fun i => f (x i)) := by",
        "  simp only [quartic, map_add, map_sub, map_mul, map_pow, map_ofNat]", "",
        "set_option linter.unusedSimpArgs false in",
        "private theorem quarticAtUnit (K : Type*) [CommRing K] :",
        f"    quartic K {point} = 1 := by",
        "  simp [quartic, Matrix.cons_val]", "",
        "private theorem genericQuartic (K : Type*) [Field K] :",
        "    quartic _ (vars 16 K) ≠ 0 := by",
        "  have h : quartic (MvPolynomial (Fin 16) K) MvPolynomial.X ≠ 0 := by",
        "    intro h₀",
        f"    let a : Fin 16 → K := {point}",
        "    have bad := congrArg (MvPolynomial.eval a) h₀",
        "    rw [mapQuartic, map_zero] at bad",
        "    simp only [MvPolynomial.eval_X] at bad",
        "    exact one_ne_zero ((quarticAtUnit K).symm.trans bad)",
        "  have hn := (IsFractionRing.injective (MvPolynomial (Fin 16) K) (RatFun 16 K)).ne h",
        "  simp only [mapQuartic, map_zero] at hn",
        "  exact hn", ""]


def common_quartic():
    return [
        "private theorem firstDivisor (K : Type*) [Field K] (x : Fin 16 → K) :",
        "    divisors K x 0 = quartic K x := by",
        "  simp only [divisors, Matrix.cons_val, quartic]",
        "  ring", ""]
