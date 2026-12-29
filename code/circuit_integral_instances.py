"""Coordinate proofs for integral orders and low-degree number fields."""

import ast


def cyclotomic(inst):
    """Evaluate powers in the catalogue's fifth cyclotomic field."""
    conj = inst.name == "cyclotomicComplexConjugation"
    a = -1 if conj else inst.circuit.values["a"]
    if a >= 0 or inst.circuit.values["n"] != 5:
        return None
    model = "OpenTanuki.FieldTheory.CycModel"
    linear = inst.name + " 5" + ("" if conj else f" ({a})")
    lines = [
        "  let B : Module.Basis (Fin 4) ℚ (CyclotomicFields 5) := CyclotomicFields.basis 5",
        f"  let f := {linear}",
        f"  let w := {model}.root 5",
        "  have hB (i : Fin 4) : B i = w ^ i.val :=",
        f"    ({model}.powerBasis 5).basis_eq_pow i",
        f"  have hw := {model}.root_isPrimitive 5",
        "  have hp : w ^ 5 = 1 := hw.pow_eq_one",
        "  have hi : w⁻¹ = w ^ 4 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hp)",
        "  have hmod (m : ℕ) : w ^ m = w ^ (m % 5) := by",
        "    conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hp, one_pow, one_mul]",
        "  have h4 : w ^ 4 = -(B 0 + B 1 + B 2 + B 3) := by",
        "    have h : ∑ i ∈ Finset.range 5, w ^ i = 0 := hw.geom_sum_eq_zero (by decide)",
        "    rw [hB, hB, hB, hB]",
        "    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,",
        "      Finset.sum_range_succ, Finset.sum_range_one] at h",
        "    exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h))",
    ]
    if conj:
        lines += [
            "  have hf (i : Fin 4) : f (B i) = (w⁻¹) ^ i.val := by",
            "    rw [hB]",
            f"    change ({model}.conjugation 5) (w ^ i.val) = _",
            "    rw [map_pow]",
            f"    exact congrArg (fun x : CyclotomicFields 5 => x ^ i.val) ({model}.conjugate_root 5)",
        ]
    else:
        lines += [
            f"  have hf (i : Fin 4) : f (B i) = w ^ (({a} : ℤ) * (i.val : ℤ)) := by",
            "    exact Module.Basis.constr_basis _ _ _ _",
        ]
    labels = []
    for i in range(4):
        e = (-a)*i
        target = (-e) % 5
        image = f"B {target}" if target != 4 else "-(B 0 + B 1 + B 2 + B 3)"
        fact = f"(hB {target}).symm" if target != 4 else "h4"
        labels.append(f"hf{i}")
        lines.extend([f"  have hf{i} : f (B {i}) = {image} := by", "    rw [hf]"])
        if not conj:
            lines += [f"    change w ^ (-(({e} : ℕ) : ℤ)) = _",
                      "    rw [zpow_neg, zpow_natCast, ← inv_pow]"]
        lines += ["    rw [hi, ← pow_mul]", f"    exact (hmod (4 * {e})).trans {fact}"]
    return lines + [
        "  change program ℚ z k = B.repr (f (∑ i, z i • B i)) k",
        "  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, map_add, map_smul]",
        "  fin_cases k",
        "  all_goals simp +decide [program, " + ", ".join(labels) + ", Finsupp.single_apply]",
        "  all_goals ring",
    ]


def integral_product(inst, family, n, wrap):
    source = inst.index.decls[f"Catalogue.{family}.tensor"][1].split(":=", 1)[1]
    array = ast.literal_eval(source.strip().replace("!", ""))
    formula = []
    for k in range(n):
        terms = []
        for i in range(n):
            for j in range(n):
                c = array[i][j][k]
                if c:
                    terms.append(("" if c == 1 else "-" if c == -1 else f"({c}) * ") + f"a {i} * b {j}")
        formula.append(" + ".join(terms).replace("+ -", "- "))
    return [
        f"  have hProduct (a b : {family}) (j : Fin {n}) :",
        wrap("      (a * b) j = ![" + ", ".join(formula) + "] j := by", 8),
        "    rw [StructAlg.mul_apply]",
        f"    fin_cases j <;> simp [{family}.tensor, Fin.sum_univ_succ] <;> ring",
    ]


def proof(inst, wrap, wrap_list):
    name = inst.name
    if name == "integerMultiplication":
        return [
            "  fin_cases k",
            "  simp [program, integerMultiplication, Integers.basis, Fin.sum_univ_succ]",
        ]
    if name == "quadraticFieldConjugation":
        d = inst.circuit.values["d"]
        return [
            "  rw [QuadraticFields.basis, structAlg_sum_smul_basis, StructAlg.basis_repr]",
            "  change program ℚ z k =",
            f"    (OpenTanuki.FieldTheory.MultiQuadModel.flipRoot ![((({d}) : ℤ) : ℚ)] 0)",
            "      (StructAlg.equivFun.symm z) k",
            "  rw [OpenTanuki.FieldTheory.MultiQuadModel.flipRoot_apply]",
            "  fin_cases k <;> simp +decide [program, structAlg_equivFun_symm_apply_apply] <;> rfl",
        ]
    if name in ("cyclotomicGaloisAutomorphism", "cyclotomicComplexConjugation"):
        return cyclotomic(inst)
    if name.startswith("hurwitzQuaternion"):
        family, n = "HurwitzQuaternions", 4
    elif name.startswith("octavian"):
        family, n = "CayleyIntegralOctonions", 8
    else:
        return None
    if not name.endswith(("Multiplication", "Squaring", "Conjugation", "Trace", "Associator")):
        return None
    lines = [
        f"  have hInput (u : Fin {n} → ℤ) : ∑ i, u i • {family}.basis i =",
        f"      (StructAlg.equivFun.symm u : {family}) := structAlg_sum_smul_basis u",
    ]
    if not name.endswith("Trace"):
        lines += [f"  have hOutput (u : {family}) (j : Fin {n}) :",
                  f"      {family}.basis.repr u j = u j := StructAlg.basis_repr u j"]
    laws = ["program", "structAlg_equivFun_symm_apply_apply"]
    if name.endswith(("Multiplication", "Squaring", "Associator")):
        lines += integral_product(inst, family, n, wrap)
        if name.endswith("Squaring"):
            lines.extend([f"  rw [{name}]", "  erw [eval_diagonalPolynomial_sum]"])
        lines.extend([f"  simp only [hOutput, hInput, {name}, LinearMap.mul_apply',",
                      "    Catalogue.associatorMap_apply]"])
        laws += ["hProduct", "StructAlg.sub_apply", "Fin.zero_eta", "Fin.mk_one",
                 "Fin.reduceFinMk", "Fin.isValue", "Matrix.cons_val"]
        return lines + ["  fin_cases k", wrap_list("  all_goals simp only [", laws, "]", 4),
                        "  all_goals ring"]
    else:
        lines.append("  rw [hInput" + (", hOutput" if not name.endswith("Trace") else "") + "]")
        x = inst.circuit.args[0]
        matrix = family + ".conjugationMatrix"
        if name.endswith("Trace"):
            row = "2, 0, 0, 1" + (", 0, 1, 0, 1" if n == 8 else "")
            matrix = f"(Matrix.of ![![{row}]] : Matrix (Fin 1) (Fin {n}) ℤ)"
        lines.append(wrap(f"  change program ℤ {x} k = Matrix.mulVec {matrix} {x} k", 4))
        laws += ["Matrix.mulVec", "Matrix.of_apply", "dotProduct",
                 "Fin.sum_univ_succ", family + ".conjugationMatrix"]
    return lines + ["  fin_cases k", wrap_list("  all_goals simp [", laws, "]", 4), "  all_goals ring"]
