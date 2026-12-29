"""Small finite sums and polynomial identities for catalogue coordinate maps."""

import itertools


def polynomials():
    return """  nontriviality R
  let p : Polynomial (MvPolynomial (Fin 7) R) :=
    ∑ i : Fin 4, Polynomial.monomial i (X (Fin.castAdd 3 i))
  let low (f : Fin 3 → MvPolynomial (Fin 7) R) :=
    ∑ i : Fin 3, Polynomial.monomial i (f i)
  have hlow (f : Fin 3 → MvPolynomial (Fin 7) R) :
      (low f).degree < (3 : ℕ) := by
    simpa only [low, Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.degree_sum_fin_lt f
  let g : Fin 3 → MvPolynomial (Fin 7) R := fun i => X (Fin.natAdd 4 i)
  let q : Polynomial (MvPolynomial (Fin 7) R) := Polynomial.C (X 3)
  let r := low (fun i => X (Fin.castAdd 4 i) - X 3 * g i)
  let d := Polynomial.X ^ 3 + low g
  have hd : d.degree = (3 : ℕ) := by
    unfold d
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact hlow g
  have hu := Polynomial.div_modByMonic_unique (f := p) (g := d) q r
    (Polynomial.monic_X_pow_add (hlow g)) (by
      constructor
      · simp only [p, d, q, r, low, g, Fin.sum_univ_succ, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_sub, map_mul]
        simp [Fin.castAdd, Fin.natAdd, Fin.succ]
        ring
      · rw [hd]
        exact hlow _)
  have he (j : Fin 4) : polynomialDivisionWithRemainder 1 3 R j =
      if j.val < 1 then q.coeff j else r.coeff (j.val - 1) := by
    rw [← hu.1, ← hu.2]
    rfl
  rw [he]
  fin_cases k
  all_goals simp [program, r, low, q, g, Fin.sum_univ_succ, Polynomial.coeff_monomial,
    Polynomial.coeff_C, Fin.castAdd, Fin.natAdd]
  all_goals ring""".splitlines()


def symmetric(n, wrap):
    lines = []
    for k in range(1, n + 1):
        subsets = ", ".join("{" + ", ".join(map(str, s)) + "}" for s in itertools.combinations(range(n), k))
        lines.append(wrap(f"  have h{k} : Finset.powersetCard {k} (Finset.univ : Finset (Fin {n})) = "
                          f"{{{subsets}}} := by decide +kernel", 6))
    return lines + [
        "  fin_cases k",
        "  all_goals simp +decide [program, elementarySymmetricPolynomials, MvPolynomial.esymm,",
        "    " + ", ".join(f"h{j}" for j in range(1, n+1)) + ", Fin.sum_univ_succ, Fin.prod_univ_succ]",
        "  all_goals ring",
    ]


def proof(inst, wrap, wrap_list):
    name, values = inst.name, inst.circuit.values
    if name == "polynomialDivisionWithRemainder" and values == {"m": 1, "n": 3}:
        return polynomials()
    if name == "elementarySymmetricPolynomials" and 1 <= values["n"] <= 4:
        return symmetric(values["n"], wrap)
    if name == "structureConstantMultiplication" and any("nilpotentTable" in item
                                                          for item in inst.parameter_definitions):
        return [
            "  simp only [structureConstantMultiplication, LinearMap.mul_apply',",
            "    AlgebrasWithStructureConstants.basis, structAlg_sum_smul_basis, StructAlg.basis_repr,",
            "    StructAlg.mul_apply, structAlg_equivFun_symm_apply_apply]",
            "  fin_cases k",
            "  all_goals simp +decide [program, nilpotentTable, Fin.sum_univ_succ]",
            "  all_goals ring",
        ]
    if name == "permanent3Polarization":
        return [
            "  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =",
            "      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,",
            "        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by",
            "    symm",
            "    apply Finset.eq_univ_of_card",
            "    rw [Fintype.card_perm, Fintype.card_fin]",
            "    decide +kernel",
            "  fin_cases k",
            "  all_goals simp +decide [program, permanent3Polarization, h, finProdFinEquiv_symm_apply,",
            "    finProdFinEquiv, Finset.filter_insert, Finset.filter_singleton, Fin.divNat, Fin.modNat,",
            "    Equiv.swap_apply_def]",
            "  all_goals ring",
        ]
    return None
