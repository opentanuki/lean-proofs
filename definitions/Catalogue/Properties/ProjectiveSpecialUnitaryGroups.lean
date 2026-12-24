import Catalogue.ProjectiveSpecialUnitaryGroupAlgebras
import Catalogue.Properties.Support.UnprovedSimpleGroupsClassical
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.CharP.Lemmas

/-! The properties of the projective special unitary groups `²A_n(q²) = PSU_{n+1}(q)` that the record
O000511 asserts and that follow from two elements whose images modulo the center do not commute,
and the corresponding claim of the group algebras (record O000555).

* The signed permutation matrices `P`, of the cycle `e_0 ↦ e_1 ↦ e_2 ↦ e_0`, and `H`, with
  `e_0 ↔ e_1` and `e_2 ↦ -e_2`, have determinant `1` and entries fixed by `x ↦ x^q`, and satisfy
  `PᵀP = HᵀH = 1`, so acting on three coordinates of `𝔽_{q²}^{n+1}` they lie in `SU_{n+1}(q)` for
  `n ≥ 2`. Their commutator `[P, H] = PHP⁻¹H⁻¹` does not commute with `H`, so the images of `P`
  and `H` in `PSU_{n+1}(q)` do not commute. Hence `²A_n(q²)` is not abelian (`not_isCommutative`)
  and not cyclic (`not_isCyclicGroup`), and its group algebra over a nonzero commutative ring is
  not commutative (`groupAlgebra_not_isCommutative`). -/

namespace Catalogue.ProjectiveSpecialUnitaryGroups

open Matrix Catalogue.Properties Catalogue.Properties.UnprovedSimpleGroups
open GroupAndRepresentationAlgebras
open scoped commutatorElement

section Embed

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The matrix that acts as the `3 × 3` matrix `M` on the last three coordinates and as the
identity on the others. -/
def embed3 (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R :=
  (fromBlocks 1 0 0 M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem embed3_mul (M N : Matrix (Fin 3) (Fin 3) R) :
    embed3 (m := m) (M * N) = embed3 M * embed3 N := by
  simp [embed3, submatrix_mul_equiv, fromBlocks_multiply]

theorem embed3_one : embed3 (m := m) (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  simp [embed3, fromBlocks_one, submatrix_one_equiv]

theorem det_embed3 (M : Matrix (Fin 3) (Fin 3) R) : (embed3 (m := m) M).det = M.det := by
  simp [embed3, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem embed3_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    (embed3 (m := m) M)ᵀ = embed3 Mᵀ := by
  simp [embed3, transpose_submatrix, fromBlocks_transpose]

theorem embed3_map (M : Matrix (Fin 3) (Fin 3) R) (g : R → R) (g0 : g 0 = 0) (g1 : g 1 = 1) :
    (embed3 (m := m) M).map g = embed3 (M.map g) := by
  rw [embed3, embed3, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_one g g0 g1,
    Matrix.map_zero g g0, Matrix.map_zero g g0]

theorem embed3_apply (M : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3) :
    embed3 (m := m) M (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) = M a b := by
  simp [embed3]

end Embed

section Matrices

variable {R : Type*} [CommRing R]

/-- The permutation matrix of the cycle `e_0 ↦ e_1 ↦ e_2 ↦ e_0`. -/
def permP : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The signed permutation matrix with `e_0 ↔ e_1` and `e_2 ↦ -e_2`. -/
def permH : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 1, 0, 0; 0, 0, -1]

theorem det_permP : (permP : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  simp [permP, det_fin_three]

theorem det_permH : (permH : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  simp [permH, det_fin_three]

theorem permP_transpose_mul : (permP : Matrix (Fin 3) (Fin 3) R)ᵀ * permP = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permP, Matrix.mul_apply, Fin.sum_univ_three]

theorem permH_transpose_mul : (permH : Matrix (Fin 3) (Fin 3) R)ᵀ * permH = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permH, Matrix.mul_apply, Fin.sum_univ_three]

theorem permP_cube : (permP : Matrix (Fin 3) (Fin 3) R) * (permP * permP) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permP, Matrix.mul_apply, Fin.sum_univ_three]

theorem permH_sq : (permH : Matrix (Fin 3) (Fin 3) R) * permH = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permH, Matrix.mul_apply, Fin.sum_univ_three]

/-- The entry `(0, 0)` of `[P, H] H` is `-1`, while that of `H [P, H]` is `0`, where
`[P, H] = PHP²H` since `P⁻¹ = P²` and `H⁻¹ = H`. -/
theorem commutator_entries :
    (permP * permH * (permP * permP) * permH * permH : Matrix (Fin 3) (Fin 3) R) 0 0 = -1 ∧
      (permH * (permP * permH * (permP * permP) * permH) : Matrix (Fin 3) (Fin 3) R) 0 0 = 0 := by
  constructor <;> simp [permP, permH, Matrix.mul_apply, Fin.sum_univ_three]

end Matrices

variable {n p f : ℕ} [Fact p.Prime]

theorem map_permP : (permP : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * f))).map (· ^ p ^ f) =
    permP := by
  have hq : p ^ f ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [permP, zero_pow hq]

theorem map_permH : (permH : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * f))).map (· ^ p ^ f) =
    permH := by
  have hq : p ^ f ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [permH, zero_pow hq, neg_one_pow_char_pow (GaloisField p (2 * f)) p f]

/-- The element of `SU_{m+3}(q)` that acts as a `3 × 3` matrix `M` of determinant `1` with
`(M^{[q]})ᵀ M = 1` on the last three coordinates and as the identity on the others. -/
noncomputable def suElement (m : ℕ) (M : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * f))) (hdet : M.det = 1)
    (hu : (M.map (· ^ p ^ f))ᵀ * M = 1) : ↥(specialUnitary (m + 2) p f) :=
  ⟨⟨embed3 (m := m) M, by rw [det_embed3, hdet]⟩, Subgroup.subset_closure (by
    have hq : p ^ f ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    show ((embed3 (m := m) M).map (· ^ p ^ f))ᵀ * embed3 M = 1
    rw [embed3_map _ _ (zero_pow hq : (0 : GaloisField p (2 * f)) ^ p ^ f = 0)
      (one_pow (p ^ f) : (1 : GaloisField p (2 * f)) ^ p ^ f = 1), embed3_transpose, ← embed3_mul, hu,
      embed3_one])⟩

theorem coe_suElement (m : ℕ) (M : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * f))) (hdet hu) :
    (suElement m M hdet hu).1.1 = embed3 (m := m) M := rfl

/-- The element `P` of `SU_{m+3}(q)`. -/
noncomputable def elemP (m : ℕ) : ↥(specialUnitary (m + 2) p f) :=
  suElement m permP det_permP (by rw [map_permP, permP_transpose_mul])

/-- The element `H` of `SU_{m+3}(q)`. -/
noncomputable def elemH (m : ℕ) : ↥(specialUnitary (m + 2) p f) :=
  suElement m permH det_permH (by rw [map_permH, permH_transpose_mul])

theorem elemP_inv (m : ℕ) : (elemP (p := p) (f := f) m)⁻¹ = elemP m * elemP m := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; apply Subtype.ext
  show embed3 (m := m) permP * (embed3 permP * embed3 permP) = 1
  rw [← embed3_mul, ← embed3_mul, permP_cube, embed3_one]

theorem elemH_inv (m : ℕ) : (elemH (p := p) (f := f) m)⁻¹ = elemH m := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; apply Subtype.ext
  show embed3 (m := m) permH * embed3 permH = 1
  rw [← embed3_mul, permH_sq, embed3_one]

/-- Let `n ≥ 2`, let `p` be a prime, and let `q = p^f`. Then `²A_n(q²) = PSU_{n+1}(q)` has two
elements that do not commute. -/
theorem exists_mul_ne (hn : 2 ≤ n) :
    ∃ g h : ProjectiveSpecialUnitaryGroups n p f, g * h ≠ h * g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨QuotientGroup.mk (elemP m), QuotientGroup.mk (elemH m),
    Siegel.mk_mul_ne_of_commutator (k := elemH m) fun e => ?_⟩
  have e' := congrArg (fun x : ↥(specialUnitary (m + 2) p f) => x.1.1
    (finSumFinEquiv (m := m) (n := 3) (Sum.inr 0)) (finSumFinEquiv (m := m) (n := 3) (Sum.inr 0))) e
  simp only [commutatorElement_def, elemP_inv, elemH_inv] at e'
  change (embed3 (m := m) permP * embed3 permH * (embed3 permP * embed3 permP) * embed3 permH *
      embed3 permH : Matrix (Fin (m + 3)) (Fin (m + 3)) (GaloisField p (2 * f))) _ _ =
    (embed3 (m := m) permH * (embed3 permP * embed3 permH * (embed3 permP * embed3 permP) *
      embed3 permH) : Matrix (Fin (m + 3)) (Fin (m + 3)) (GaloisField p (2 * f))) _ _ at e'
  simp only [← embed3_mul] at e'
  rw [embed3_apply, embed3_apply] at e'
  rw [(commutator_entries (R := GaloisField p (2 * f))).1,
    (commutator_entries (R := GaloisField p (2 * f))).2] at e'
  exact one_ne_zero (neg_eq_zero.mp e')

/-- Let `n ≥ 2`, let `p` be a prime, and let `q = p^f`. Then `²A_n(q²)` is not abelian. -/
theorem not_isCommutative (hn : 2 ≤ n) :
    ¬ IsCommutative (ProjectiveSpecialUnitaryGroups n p f) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (p := p) (f := f) hn
  exact SimpleGroups.not_isCommutative_of_mul_ne hgh

/-- Let `n ≥ 2`, let `p` be a prime, and let `q = p^f`. Then `²A_n(q²)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 2 ≤ n) :
    ¬ IsCyclicGroup (ProjectiveSpecialUnitaryGroups n p f) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative hn)

/-- Let `n ≥ 2`, let `p` be a prime, let `q = p^f`, and let `R` be a nonzero commutative ring.
Then the group algebra `R[²A_n(q²)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (ProjectiveSpecialUnitaryGroupAlgebras n p f R) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (p := p) (f := f) hn
  exact monoidAlgebra_not_isCommutative R _ hgh

end Catalogue.ProjectiveSpecialUnitaryGroups
