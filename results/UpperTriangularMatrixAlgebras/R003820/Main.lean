import Catalogue.UpperTriangularMatrixAlgebras
import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Over every field, multiplication of upper triangular `n × n` matrices has tensor rank at least
`n²`. The strictly upper triangular matrices form a nilpotent two-sided ideal of dimension
`n(n - 1)/2` with quotient `F^n`, and passing to the quotient by a nilpotent ideal lowers the rank
by at least twice its dimension, so the rank is at least `n + n(n - 1) = n²`; here `n = 4`. -/

namespace UpperTriangularMatrixAlgebras.R003820
open OpenTanuki Catalogue Module

section

variable (n : ℕ) (F : Type*) [Field F]

/-- The diagonal `x ↦ (x_11, …, x_nn)` of an upper triangular matrix is multiplicative. -/
noncomputable def diagHom : UpperTriangularMatrixAlgebras n F →ₐ[F] (Fin n → F) where
  toFun x i := x.1 i i
  map_one' := by ext i; simp
  map_mul' x y := by
    ext i
    change (x.1 * y.1) i i = x.1 i i * y.1 i i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [x.2 (show id l < id i from h), zero_mul]
      · rw [y.2 (show id i < id l from h), mul_zero]
    · simp
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp
  commutes' c := by ext i; simp [Algebra.algebraMap_eq_smul_one]

theorem diagHom_surjective : Function.Surjective (diagHom n F) := by
  intro v
  refine ⟨⟨Matrix.diagonal v, ?_⟩, ?_⟩
  · intro i j h
    exact Matrix.diagonal_apply_ne _ (ne_of_lt h).symm
  · ext i; simp [diagHom]

/-- The kernel of the diagonal, the strictly upper triangular matrices, is nilpotent: products of
`k` of its elements vanish on the first `k` superdiagonals. -/
theorem ker_pow_apply (k : ℕ) :
    ∀ x ∈ (RingHom.ker (diagHom n F)) ^ k, ∀ i j : Fin n, (j : ℕ) < i + k → x.1 i j = 0 := by
  induction k with
  | zero =>
    intro x _ i j h
    exact x.2 (show id j < id i from Fin.lt_def.mpr (by simpa using h))
  | succ k ih =>
    intro x hx
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs i j h
      change (r.1 * s.1) i j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (l : ℕ) < i + k
      · rw [ih r hr i l hl, zero_mul]
      · have hjl : (j : ℕ) ≤ l := by omega
        rcases Nat.lt_or_eq_of_le hjl with h' | h'
        · rw [s.2 (show id j < id l from Fin.lt_def.mpr h'), mul_zero]
        · have hs' : diagHom n F s = 0 := hs
          have := congrFun hs' l
          rw [show j = l from Fin.ext h'] 
          change r.1 i l * s.1 l l = 0
          rw [show s.1 l l = 0 from this, mul_zero]
    · intro x y hx hy i j h
      change (x.1 + y.1) i j = 0
      rw [Matrix.add_apply, hx i j h, hy i j h, add_zero]

theorem ker_isNilpotent : IsNilpotent (RingHom.ker (diagHom n F)) := by
  refine ⟨n, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  ext i j
  exact ker_pow_apply n F n x hx i j (by omega)

/-- Over every field, multiplication of upper triangular `n × n` matrices has tensor rank at least
`n²`: the quotient by the strictly upper triangular matrices is `F^n`. -/
theorem sq_le_bilinearRank : n * n ≤ bilinearRank (upperTriangularMatrixMultiplication n F) := by
  let I := RingHom.ker (diagHom n F)
  have h := algebraRank_quotient_add_two_finrank_le F I (ker_isNilpotent n F)
  have e := Ideal.quotientKerAlgEquivOfSurjective (diagHom_surjective n F)
  have hdimQ : finrank F (UpperTriangularMatrixAlgebras n F ⧸ I) = n := by
    rw [e.toLinearEquiv.finrank_eq]; simp
  have hdim := (I.restrictScalars F).finrank_quotient_add_finrank
  change finrank F (UpperTriangularMatrixAlgebras n F ⧸ I) + finrank F (I.restrictScalars F) =
    finrank F (UpperTriangularMatrixAlgebras n F) at hdim
  rw [finrank_eq_of_basis (UpperTriangularMatrixAlgebras.basis n F)] at hdim
  have hQ := finrank_le_algebraRank F (UpperTriangularMatrixAlgebras n F ⧸ I)
  have hn : n * (n + 1) / 2 * 2 = n * (n + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  change n * n ≤ algebraRank F (UpperTriangularMatrixAlgebras n F)
  nlinarith

end

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    16 ≤ OpenTanuki.bilinearRank (Catalogue.upperTriangularMatrixMultiplication 4 R) := by
  have _ := hcard
  exact le_trans (by norm_num) (sq_le_bilinearRank 4 R)

end UpperTriangularMatrixAlgebras.R003820