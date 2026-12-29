"""Coordinate lemmas for the symmetric and Hermitian matrix maps."""

import itertools

HERMITIAN = {"symmetricMatrixJordan": ("JordanAlgebrasSymmetricMatrices", 1),
             "hermitianMatrixJordan": ("JordanAlgebrasComplexHermitianMatrices", 2),
             "quaternionHermitianMatrixJordan": ("JordanAlgebrasQuaternionHermitianMatrices", 4)}


def coordinates(name, n):
    """The coefficient order is the diagonal followed by the strict upper triangle, one unit at a time."""
    for prefix, (family, components) in HERMITIAN.items():
        if name not in (prefix + "Determinant", prefix + "Inverse"):
            continue
        if n not in (2, 3) or (components == 4 and n != 2):
            continue
        pairs = list(itertools.combinations(range(n), 2))

        def entry(i, j):
            if i == j:
                terms = [f"v {i}"] + ["0"] * (components - 1)
            else:
                k = pairs.index(tuple(sorted((i, j))))
                terms = [("-" if i > j and q else "") + f"v {n + k + q * len(pairs)}"
                         for q in range(components)]
            return terms[0] if components == 1 else "⟨" + ", ".join(terms) + "⟩"

        rows = [", ".join(entry(i, j) for j in range(n)) for i in range(n)]
        width = n + len(pairs) * components
        extra = []
        if components == 2:
            extra = [family + ".unit", "QuadraticAlgebra.ext_iff",
                     "QuadraticAlgebra.re_one", "QuadraticAlgebra.im_one"]
        if components == 4:
            extra = [family + ".unit", "QuaternionAlgebra.ext_iff"]
        proof = [
            f"private theorem jordanMatrix (S : Type*) [CommRing S] (v : Fin {width} → S) :",
            f"    {family}.toMatrix {n} S v =",
            "      !![" + ";\n        ".join(rows) + "] := by",
            "  refine Matrix.ext fun i j => ?_",
            "  fin_cases i <;> fin_cases j <;>",
            f"    simp +decide [{family}.toMatrix, Fintype.linearCombination_apply,",
            f"      {family}.basisMatrix, hermitianBasisMatrix, Fin.sum_univ_succ" +
            (",\n      " + ", ".join(extra) if extra else "") + "]",
            "",
        ]
        if components == 4:
            proof.extend(MOORE_TWO.splitlines())
        return family, components, proof
    return None


def determinant(name, dim, components):
    det = "mooreTwo" if components == 4 else "Matrix.det_fin_two" if dim == 2 else "Matrix.det_fin_three"
    return [
        f"  rw [{name}, jordanMatrix]",
        "  fin_cases k",
        f"  all_goals simp [program, {det}]",
        "  all_goals ring",
    ]


def inverse(name, dim, family, components, ring):
    size = "two" if dim == 2 else "three"
    if components != 4:
        extra = f"{family}.component, " if components == 2 else ""
        return [
            f"  rw [{name}, {family}.inverseOf]",
            "  dsimp only",
            f"  rw [jordanMatrix, Matrix.det_fin_{size}, Matrix.adjugate_fin_{size}]",
            "  fin_cases k",
            f"  all_goals simp +decide [program, {family}.coord,",
            f"    {extra}hermitianCoord, hermitianPosition, upperPairs,",
            "    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ, div_eq_mul_inv]",
            "  all_goals ring",
        ]
    return [f"  let v := vars 6 {ring}",
            "  let D := v 0 * v 1 - v 2 ^ 2 - v 3 ^ 2 - v 4 ^ 2 - v 5 ^ 2",
            *QUATERNION_INVERSE.replace("RatFun 6 F", f"RatFun 6 {ring}").splitlines()]



# The two permutations and their cycles in the catalogue formula for the Moore determinant.
MOORE_TWO = """open JordanAlgebrasQuaternionHermitianMatrices Finset Quaternion

private theorem mooreTwo {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) ℍ[R]) :
    mooreDet M = (M 0 0).re * (M 1 1).re - (M 0 1 * M 1 0).re := by
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1 : univ.filter (IsCycleMin (1 : Equiv.Perm (Fin 2))) = univ := by decide
  have h2 : univ.filter (IsCycleMin (Equiv.swap (0 : Fin 2) 1)) = {0} := by decide
  have hl1 : ∀ i, cycleLength (1 : Equiv.Perm (Fin 2)) i = 1 := by decide
  have hl2 : cycleLength (Equiv.swap (0 : Fin 2) 1) 0 = 2 := by decide
  have hs : (Equiv.swap (0 : Fin 2) 1 ^ 2) 0 = 0 := by decide
  rw [mooreDet, huniv, sum_pair (by decide), h1, h2]
  simp [cycleProduct, hl1, hl2, hs, Fin.prod_univ_two, List.range_succ]
  ring

"""

QUATERNION_INVERSE = """  have hχ : mooreDet ((Polynomial.X : Polynomial (OpenTanuki.StraightLine.Division.RatFun 6 F)) •
      (1 : Matrix (Fin 2) (Fin 2) ℍ[Polynomial (OpenTanuki.StraightLine.Division.RatFun 6 F)]) -
      JordanAlgebrasQuaternionHermitianMatrices.toMatrix 2 _ fun a => Polynomial.C (v a)) =
      Polynomial.X ^ 2 - Polynomial.C (v 0 + v 1) * Polynomial.X + Polynomial.C D := by
    rw [jordanMatrix, mooreTwo]
    simp [D]
    ring
  have hD : mooreDet (JordanAlgebrasQuaternionHermitianMatrices.toMatrix 2 _ v) = D := by
    rw [jordanMatrix, mooreTwo]
    simp [D]
    ring
  rw [quaternionHermitianMatrixJordanInverse]
  dsimp only
  rw [hχ, hD, jordanMatrix]
  have hc (a : RatFun 6 F) (j : ℕ) :
      (Polynomial.C a ^ 2).coeff j = if j = 0 then a ^ 2 else 0 := by
    rw [← map_pow, Polynomial.coeff_C]
  fin_cases k <;>
    simp (config := { decide := true }) [program, JordanAlgebrasQuaternionHermitianMatrices.coord,
      JordanAlgebrasQuaternionHermitianMatrices.component, hermitianCoord, hermitianPosition,
      upperPairs, Fin.sum_univ_succ, Finset.sum_range_succ, Matrix.one_apply,
      Polynomial.coeff_C, hc, div_eq_inv_mul, D, v] <;>
    ring
  all_goals simp"""
