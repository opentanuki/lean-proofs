import Catalogue.SpecialOrthogonalGroups
import Catalogue.OrthogonalLieAlgebras
import Catalogue.Properties.Families.OrthogonalGroups
import OpenTanuki.AlgebraicGroups.ClassicalLie
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the special orthogonal groups `SO_n` that the record O000854 asserts, and
the identification of their Lie algebra with the record O000201.

* `SO_n` is abelian for `n ≤ 2` (`isAbelianAlgGroup`): its points over `S` for `n = 2` are the
  matrices `[[a, -b], [b, a]]` with `a² + b² = 1` (`apply_one_one`, `apply_zero_one`). It is not
  abelian over a nonzero commutative ring for `n ≥ 3` (`not_isAbelianAlgGroup`).
* `SO_n` over `ℝ` is compact (`isCompactAlgGroup`).
* The Lie algebra of `SO_n` over a field of characteristic other than `2` is `so_n(F)`
  (`nonempty_lieAlgebraEquiv`).
* `SO_n` over a field of characteristic other than `2` is reductive (`isReductiveAlgGroup`): for
  `n ≥ 3` the products of two coordinate reflections and the quarter turns act irreducibly over an
  algebraically closed field, and for `n ≤ 2` the only unipotent point is the identity.

The claim that `SO_n` is connected over a field of characteristic other than `2` is not proved
here. -/

namespace Catalogue.SpecialOrthogonalGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.OrthogonalGroups Matrix

universe u v

section TwoByTwo

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

theorem transpose_mul_self_and_det {n : ℕ} (g : (SpecialOrthogonalGroups.{u, v} n R).points S) :
    ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)ᵀ * (g : GL (Fin n) S) = 1 ∧
      ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S).det = 1 := by
  have h := (MatrixAlgGroup.mem_points_specialFormIsometry_one S).mp g.property
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at h
  exact h

/-- Let `g` be a point of `SO_2` over a commutative `R`-algebra `S`. Then the entries `(1, 1)`
and `(0, 0)` of `g` are equal. -/
theorem apply_one_one (g : (SpecialOrthogonalGroups.{u, v} 2 R).points S) :
    ((g : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) 1 1 = (g : GL (Fin 2) S) 0 0 ∧
      ((g : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) 0 1 = -(g : GL (Fin 2) S) 1 0 := by
  obtain ⟨hO, hdet⟩ := transpose_mul_self_and_det g
  set A : Matrix (Fin 2) (Fin 2) S := ((g : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S)
  have hu : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hadj : Aᵀ = A.adjugate :=
    calc Aᵀ = Aᵀ * (A * A.adjugate) := by rw [hu, Matrix.mul_one]
      _ = A.adjugate := by rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have e00 := congrFun (congrFun hadj 0) 0
  have e10 := congrFun (congrFun hadj 1) 0
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e10
  exact ⟨e00.symm, e10⟩

end TwoByTwo

/-- Let `n ≤ 2`, and let `R` be a commutative ring. Then the special orthogonal group `SO_n` over
`R` is abelian. -/
theorem isAbelianAlgGroup {n : ℕ} (hn : n ≤ 2) (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (SpecialOrthogonalGroups.{u, v} n R) := by
  interval_cases n
  · intro S _ _
    refine ⟨⟨fun g h => Subtype.ext (Units.ext ?_)⟩⟩
    ext i
    exact i.elim0
  · exact isAbelianAlgGroup_of_one _
  · intro S _ _
    refine ⟨⟨fun g h => Subtype.ext (Units.ext ?_)⟩⟩
    obtain ⟨a1, a2⟩ := apply_one_one g
    obtain ⟨b1, b2⟩ := apply_one_one h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, b1, b2] <;> ring

/-- Let `n ≥ 3`, and let `R` be a nonzero commutative ring. Then the special orthogonal group
`SO_n` over `R` is not abelian: the quarter turns in the planes of the first two and of the second
and third coordinates have determinant `1` and do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 3 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (SpecialOrthogonalGroups.{u, u} n R) := by
  have h1 : ∀ k : Fin n, (fun _ => (1 : R)) k * (fun _ => (1 : R)) k = 1 := fun _ => one_mul 1
  obtain ⟨i, j, k, -, -, -, hij, hjk, hik⟩ := exists_three_distinct hn
  rw [SpecialOrthogonalGroups, one_eq_diagonal]
  refine not_isAbelianAlgGroup_of_mem
    (formUnit_mem_specialFormIsometry _ h1 _ (quarterTurn_form i j _ rfl) (det_quarterTurn hij))
    (formUnit_mem_specialFormIsometry _ h1 _ (quarterTurn_form j k _ rfl) (det_quarterTurn hjk))
    fun h => quarterTurn_mul_quarterTurn_ne (S := R) hij hjk hik ?_
  simpa using congrArg (fun g : GL (Fin n) R => (g : Matrix (Fin n) (Fin n) R)) h

/-- The real points of `SO_n` are the real matrices `A` with `AᵀA = 1` and `det A = 1`. -/
theorem realPoints_eq (n : ℕ) :
    realPoints (SpecialOrthogonalGroups.{0, 0} n ℝ) = {A | Aᵀ * A = 1 ∧ A.det = 1} := by
  ext A
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact transpose_mul_self_and_det ⟨g, hg⟩
  · rintro ⟨hA, hdet⟩
    have hA' : Aᵀ * diagonal (fun _ => (1 : ℝ)) * A = diagonal fun _ => 1 := by
      rw [← one_eq_diagonal, Matrix.mul_one]
      exact hA
    refine ⟨formUnit _ (fun _ => one_mul 1) A hA', ?_, rfl⟩
    rw [SpecialOrthogonalGroups, one_eq_diagonal]
    exact formUnit_mem_specialFormIsometry _ _ _ _ hdet

/-- The special orthogonal group `SO_n` over `ℝ` is compact. -/
theorem isCompactAlgGroup (n : ℕ) : IsCompactAlgGroup (SpecialOrthogonalGroups.{0, 0} n ℝ) := by
  refine isCompactAlgGroup_of_isClosed ?_ 1 ?_
  · rw [realPoints_eq]
    exact (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
      continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  · rw [realPoints_eq]
    intro A hA i j
    exact abs_apply_le_one hA.1 i j

/-- Let `F` be a field of characteristic other than `2`. Then the Lie algebra of the special
orthogonal group `SO_n` over `F` is isomorphic to the orthogonal Lie algebra `so_n(F)`. -/
theorem nonempty_lieAlgebraEquiv (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    Nonempty ((SpecialOrthogonalGroups.{u, u} n F).lieAlgebra F ≃ₗ⁅F⁆ OrthogonalLieAlgebras n F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialOrthogonal n F h2⟩

/-- Let `F` be a field, let `K` be a field containing `F`, and let `i` and `j` be indices. Then the
product of the reflections `reflDiag i` and `reflDiag j` is a point of `SO_n` over `K`. -/
theorem reflDiagGL_mul_mem {n : ℕ} {F : Type u} [Field F] {K : Type u} [Field K] [Algebra F K]
    (i j : Fin n) :
    reflDiagGL i * reflDiagGL j ∈ (SpecialOrthogonalGroups.{u, u} n F).points K := by
  refine (MatrixAlgGroup.mem_points_specialFormIsometry_one K).mpr
    (Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) K).mpr ?_, ?_⟩)
  · rw [Units.val_mul, reflDiagGL_val, reflDiagGL_val, Matrix.transpose_mul, transpose_reflDiag,
      transpose_reflDiag, Matrix.mul_assoc, ← Matrix.mul_assoc (reflDiag i), reflDiag_mul_self,
      Matrix.one_mul, reflDiag_mul_self]
  · rw [Units.val_mul, reflDiagGL_val, reflDiagGL_val, Matrix.det_mul, det_reflDiag, det_reflDiag]
    ring

/-- Let `n ≥ 0` and let `F` be a field of characteristic other than `2`. Then the special
orthogonal group `SO_n` over `F` is reductive. For `n ≥ 3`, over every algebraically closed field
`K` containing `F` the products of two coordinate reflections and the quarter turns leave no
subspace of `Kⁿ` invariant other than `0` and `Kⁿ`, so by Kolchin's theorem every unipotent normal
subgroup is trivial; for `n ≤ 2` the identity is the only point `g` with `g - 1` nilpotent. -/
theorem isReductiveAlgGroup (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsReductiveAlgGroup (SpecialOrthogonalGroups.{u, u} n F) := by
  rcases le_or_gt 3 n with hn | hn
  · refine isReductiveAlgGroup_of_irreducible _ fun K _ _ _ W hW => ?_
    refine eq_bot_or_eq_top_of_rotations (two_ne_zero_of_algebra h2) hn W
      (fun i j hij v hv => ?_) (fun i j hij v hv => hW (quarterTurnGL hij) (quarterTurnGL_mem hij) v hv)
    have := hW _ (reflDiagGL_mul_mem (F := F) i j) v hv
    rwa [Units.val_mul, reflDiagGL_val, reflDiagGL_val] at this
  · refine isReductiveAlgGroup_of_unipotent_eq_one _ fun K _ _ _ g hg hu => ?_
    obtain ⟨ho, hd⟩ := transpose_mul_self_and_det (⟨g, hg⟩ : (SpecialOrthogonalGroups.{u, u} n F).points K)
    interval_cases n
    · exact Subsingleton.elim g 1
    · refine Units.ext (Matrix.ext fun i j => ?_)
      fin_cases i
      fin_cases j
      simpa [Matrix.det_unique] using hd
    · exact Units.ext (eq_one_of_specialOrthogonal_two (two_ne_zero_of_algebra h2) _ ho hd hu)

end Catalogue.SpecialOrthogonalGroups
