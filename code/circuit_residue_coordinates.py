"""Coordinate proofs of maps over residue rings or fields of specified characteristic."""


def proof(g, inst, ring):
    """Prove the original catalogue equations using their coordinate and evaluation lemmas."""
    if inst.name == "additionInTheKaplanskyTypeFourLieAlgebras":
        n = inst.circuit.sizes[-1]
        point = "![" + ", ".join(inst.circuit.labels) + "]"
        return [f"  have hAdd (v : Fin {2*n} → {ring}) :",
                f"      eval v (X (Fin.castAdd {n} k) + X (Fin.natAdd {n} k)) =",
                f"      v (Fin.castAdd {n} k) + v (Fin.natAdd {n} k) := by",
                "    rw [map_add, eval_X, eval_X]",
                g.wrap(f"  refine Eq.trans ?_ (hAdd {point}).symm", 4),
                "  fin_cases k <;> rfl"]
    if inst.name == "galoisRingFrobenius":
        return frobenius(g, inst, ring)
    if inst.name == "kaplanskyTypeFourLieBracket" and (inst.values["m"], inst.values["a"]) == ("2", "0"):
        return kaplansky(g, inst, ring)
    if inst.name == "vectorTypeJordanSuperalgebraMultiplication":
        return jordan(g, inst, ring)
    if inst.name in ("orthogonalLiePMap", "specialLinearLiePMap"):
        return restricted_power(g, inst, ring)
    return None


def product(inst, ring, basis, tensor):
    x, y = inst.circuit.args
    n = inst.circuit.sizes[-1]
    return [
        f"  simp only [{inst.name}, {basis}.basis, LinearMap.mul_apply',",
        "    structAlg_sum_smul_basis, StructAlg.basis_repr, StructAlg.mul_apply,",
        "    structAlg_equivFun_symm_apply_apply]",
        f"  change program {ring} {x} {y} k =",
        f"    ∑ i : Fin {n}, ∑ j : Fin {n}, {tensor} i j k * {x} i * {y} j",
    ]


def kaplansky(g, inst, ring):
    """Verify the polar factors in characteristic two before extending the scalars."""
    name = "KaplanskyTypeFourLieAlgebras"
    table = []
    labels = [t for t in range(16) if (((t >> 3) & (t >> 1)) ^ ((t >> 2) & t)) & 1]
    for i in labels:
        row = ["![" + ", ".join(str(int((i ^ j) == k)) for k in labels) + "]" for j in labels]
        table.append("![" + ", ".join(row) + "]")
    lines = [
        "  let coeff : OpenTanuki.Tensor 6 6 6 (ZMod 2) := fun i j l =>",
        f"    let v (a : Fin 6) := {name}.vec 2 (({name}.gamma 2 0).getD a 0)",
        f"    if v l = v i + v j then {name}.polar 2 0 (v i) (v j) else 0",
        "  let values : OpenTanuki.Tensor 6 6 6 (ZMod 2) :=",
        g.wrap("    ![" + ", ".join(table) + "]", 6),
        "  have hTable : ∀ i j l, coeff i j l = values i j l := by",
        "    unfold coeff values",
        "    decide +kernel",
        "  have hCoeff (i j l : Fin 6) :",
        f"      {name}.tensor 2 0 {ring} i j l =",
        f"        ZMod.castHom (dvd_refl 2) {ring} (values i j l) := by",
        "    rw [← hTable]",
        f"    simp only [{name}.tensor, coeff, apply_ite (ZMod.castHom (dvd_refl 2) {ring}), map_zero]",
        f"  have coord (t : OpenTanuki.Tensor 6 6 6 {ring}) :",
        f"      let b : Module.Basis (Fin 6) {ring} (StructAlg {ring} t) := StructAlg.basis",
        f"      b.repr ((∑ i, {inst.circuit.args[0]} i • b i) * (∑ i, {inst.circuit.args[1]} i • b i)) k =",
        f"        ∑ i, ∑ j, t i j k * {inst.circuit.args[0]} i * {inst.circuit.args[1]} j := by",
        "    simp only [structAlg_sum_smul_basis, StructAlg.basis_repr, StructAlg.mul_apply,",
        "      structAlg_equivFun_symm_apply_apply]",
        f"  refine Eq.trans ?_ (coord ({name}.tensor 2 0 {ring})).symm",
        "  simp only [hCoeff, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]",
        "  fin_cases k",
        "  all_goals simp [program, values]",
        "  all_goals ring1",
    ]
    return lines


def jordan(g, inst, ring):
    """Split each basis index into its parity and degree before simplifying the derivatives."""
    p = int(inst.values["p"])
    name = "JordanSuperalgebrasVectorType"
    positions = ", ".join(f"({i // p}, {i % p})" for i in range(2 * p))
    return [
        f"  have hPair (i : Fin {2 * p}) : (@finProdFinEquiv 2 {p}).symm i =",
        g.wrap(f"      (![{positions}] : Fin {2 * p} → Fin 2 × Fin {p}) i := by", 8),
        "    fin_cases i <;> decide",
        *product(inst, ring, name, f"{name}.tensor {p} {ring}"),
        "  fin_cases k",
        f"  all_goals simp +decide [program, Fin.sum_univ_succ, {name}.tensor,",
        f"    {name}.coeff, truncMulCoeff, truncDerivMulCoeff, hPair]",
        "  all_goals ring1",
    ]


def restricted_power(g, inst, ring):
    """Evaluate the restricted power through a checked matrix and its coordinate function."""
    n = int(inst.values["n"])
    x, = inst.circuit.args
    ortho = inst.name == "orthogonalLiePMap"
    name = "OrthogonalLieAlgebras" if ortho else "SpecialLinearLieAlgebras"
    d = n * (n - 1) // 2 if ortho else n * n - 1
    if inst.circuit.sizes != [d, d] or n < 2 or n > 6:
        return None
    matrix = [["0"] * n for _ in range(n)]
    positions = [(i, j) for i in range(n) for j in range(n) if (i < j if ortho else i != j)]
    coords = []
    for a, (i, j) in enumerate(positions):
        matrix[i][j] = f"{x} {a}"
        coords.append(f"M {i} {j}")
        if ortho:
            matrix[j][i] = f"-{x} {a}"
    if ortho:
        pairs = ", ".join(f"({i}, {j})" for i, j in positions)
        facts = [f"  have hPos (a : Fin {d}) : {name}.pair {n} a =",
                 g.wrap(f"      (![{pairs}] : Fin {d} → Fin {n} × Fin {n}) a := by", 8),
                 "    fin_cases a <;> decide"]
        special = ["hPos", "Matrix.single_apply", "Matrix.sub_apply"]
    else:
        for a in range(n):
            i = len(positions) + a
            matrix[a][a] = f"{x} {i}" if not a else (
                f"-{x} {i - 1}" if a + 1 == n else f"{x} {i} - {x} {i - 1}")
            if a + 1 < n:
                coords.append(" + ".join(f"M {j} {j}" for j in range(a + 1)))
        pairs = ", ".join(f"({i}, {j})" for i, j in positions)
        facts = [g.wrap(f"  have hPos : OpenTanuki.Tensor.offDiagonalPositions {n} = [{pairs}] := by decide", 6)]
        special = ["hPos", "OpenTanuki.Tensor.slBasis", "Matrix.map_apply"]
    body = "!![" + "; ".join(", ".join(row) for row in matrix) + "]"
    return [
        f"  erw [eval_{inst.name} (n := {n}) (p := {inst.values['p']}) "
        + ("(hp := by decide) " if ortho else "") + f"{x} k]",
        *facts,
        f"  have hMatrix : (∑ i, {x} i • {name}.basisMatrix {n} {ring} i) =",
        g.wrap(f"      {body} := by", 8),
        "    ext i j",
        "    fin_cases i <;> fin_cases j",
        g.wrap_list("    all_goals simp +decide [", [f"{name}.basisMatrix", "Fin.sum_univ_succ",
                    "Matrix.smul_apply", "Matrix.add_apply", "smul_eq_mul", *special], "]", 6),
        "    all_goals ring1",
        f"  have hRead (M : Matrix (Fin {n}) (Fin {n}) {ring}) (a : Fin {d}) :",
        g.wrap(f"      {name}.coord {n} {ring} M a = ![{', '.join(coords)}] a := by", 8),
        "    fin_cases a",
        f"    all_goals simp +decide [{name}.coord, hPos, Fin.sum_univ_succ]",
        "    all_goals ring1",
        "  rw [hMatrix, hRead]",
        "  fin_cases k",
        "  all_goals simp [program, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]",
        "  all_goals first | ring1 | (apply sub_eq_zero.mp; ring_nf; reduce_mod_char!; all_goals ring1)",
    ]


def frobenius(g, inst, ring):
    """Apply the defining linear map to basis elements and verify their root powers by division."""
    obj = inst.circuit.objects[0]
    polynomial, space, _ = inst.quotient_polynomial(obj)
    d = len(polynomial) - 1
    p = int(inst.values["p"])
    if p * (d - 1) > 64:
        return None
    powers = [p * i for i in range(d)]
    terms, names = g.quotient_power_facts(polynomial, inst.basis(obj, space), powers)
    return [
        *terms,
        g.wrap("  simp only [basisPowCoord, map_pow, AdjoinRoot.mk_X, map_one, pow_zero, pow_one] at "
               + " ".join(names), 4),
        "  simp only [galoisRingFrobenius, map_sum, map_smul, Module.Basis.constr_basis,",
        "    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]",
        "  fin_cases k",
        g.wrap_list("  all_goals simp [", ["program", "Fin.sum_univ_succ", *names], "]", 4),
        "  all_goals first | ring1 | (apply sub_eq_zero.mp; ring_nf; all_goals reduce_mod_char; all_goals ring1)",
    ]


def binary_inverse_rows(g, circuit, inverse):
    """Prove the equations of an inverse with one common divisor before inserting generic points."""
    program = circuit.program
    divisions = [line for line in program.lines if line.divides]
    n = len(program.outputs)
    if n < 6 or len(divisions) != n or any(not line.is_quotient for line in divisions) or \
            len({line.args[-1] for line in divisions}) != 1 or \
            [line.name for line in divisions] != program.outputs or len(circuit.hypotheses) != 1 or \
            circuit.assumed or inverse["identity"] != [1] + [0] * (n - 1):
        return None
    tensor = inverse["tensor"]
    facts, closings = [], []
    for k in range(n):
        terms = [f"x {i} * program R x {j}" for i in range(n) for j in range(n) if tensor[i][j][k] % 2]
        nz = ["    (h : divisors R x 0 ≠ 0) :"] if k == 0 else []
        facts += [
            "set_option linter.unusedSimpArgs false in",
            f"private theorem inverseRow{k} (R : Type*) [Field R] [CharP R 2] (x : Fin {n} → R)" +
            ("" if nz else " :"),
            *nz,
            g.wrap("    " + " + ".join(terms) + f" = {1 if k == 0 else 0} := by", 6),
            "  simp only [program, Matrix.cons_val, ← mul_div_assoc, ← add_div]",
        ]
        if k == 0:
            facts += ["  refine (div_eq_iff h).mpr ?_", "  rw [one_mul]",
                      "  simp only [divisors, Matrix.cons_val]",
                      "  grind only"]
        else:
            facts += ["  refine div_eq_zero_iff.mpr (Or.inl ?_)", "  grind only"]
        facts += [""]
        h = f" (divisors_ne_zero _ _ (nonvanishing (ZMod 2)) 0)" if nz else ""
        closings += [f"  case «{k}» =>",
                     "    simpa only [add_assoc, hNeg, sub_eq_add_neg] using",
                     f"      inverseRow{k} _ (vars {n} (ZMod 2)){h}"]
    have = [f"  have hNeg (a : RatFun {n} (ZMod 2)) : -a = a := by",
            "    apply neg_eq_iff_add_eq_zero.mpr",
            "    rw [← two_mul]",
            f"    have h : (2 : RatFun {n} (ZMod 2)) = 0 := by",
            f"      exact_mod_cast CharP.cast_eq_zero (RatFun {n} (ZMod 2)) 2",
            "    rw [h, zero_mul]"]
    return facts, have, closings
