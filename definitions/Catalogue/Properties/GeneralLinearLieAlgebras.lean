import Catalogue.GeneralLinearLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the general linear Lie algebras `gl_n(R)` that the record O000320 asserts.

The map `x ↦ ∑ a, x_a E_a` to the matrices, where `E_a` is the matrix unit at the index `a`, is
injective and carries the bracket to the commutator `XY - YX` (`toMatrix_injective`,
`toMatrix_mul`). The element `1_n` with the coordinates of the identity matrix
(`identity`) maps to the identity matrix, so its bracket with every element vanishes
(`identity_lie`).

* Over every commutative ring `R`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* For `n ≤ 1`, matrices of size `n` commute, so the bracket vanishes and `gl_n(R)` is nilpotent
  (`isNilpotentLie`); for `n ≥ 2` over a nonzero ring, `[E_11, E_12] = E_12`, so it is not
  nilpotent (`not_isNilpotentLie`).
* The multiples of `1_n` form an ideal (`scalars`) whose elements have zero brackets with each
  other.
  Over every commutative ring, `gl_n(R)` is not simple (`not_isSimpleLie`): if the ideal of
  multiples of `1_n` were everything the bracket would vanish, and if it were zero then `1_n = 0`,
  which happens only for `n = 0` or the zero ring, where the bracket also vanishes. For `n ≥ 1`
  over every nonzero commutative ring, `gl_n(R)` is not semisimple (`not_isSemisimpleLie`). -/

namespace Catalogue

open OpenTanuki Properties

namespace GeneralLinearLieAlgebras

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The bracket of `gl_n(R)` is alternating. -/
private theorem mul_self' (x : GeneralLinearLieAlgebras n R) : x * x = 0 :=
  StructAlg.mul_self_of_commutator _ tensor_commutator
    (MatrixAlgebras.basis n R).linearIndependent x

/-- The bracket of `gl_n(R)` satisfies the Jacobi identity in Leibniz form. -/
private theorem leibniz' (x y z : GeneralLinearLieAlgebras n R) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_commutator _ tensor_commutator (MatrixAlgebras.basis n R).linearIndependent
    x y z

/-- The bracket of `gl_n(R)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (n : ℕ) (R : Type*) [CommRing R] : IsLie (GeneralLinearLieAlgebras n R) :=
  isLie_of_leibniz mul_self' leibniz'

/-- The bracket of `gl_n(R)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (n : ℕ) (R : Type*) [CommRing R] :
    IsAnticommutative (GeneralLinearLieAlgebras n R) :=
  mul_self'

/-- The map `x ↦ ∑ a, x_a E_a` from `gl_n(R)` to the `n × n` matrices. -/
noncomputable def toMatrix : GeneralLinearLieAlgebras n R →ₗ[R] Matrix (Fin n) (Fin n) R :=
  StructAlg.sumSMul (MatrixAlgebras.basis n R)

/-- The map to matrices carries the bracket to the commutator. -/
theorem toMatrix_mul (x y : GeneralLinearLieAlgebras n R) :
    toMatrix (x * y) = toMatrix x * toMatrix y - toMatrix y * toMatrix x :=
  StructAlg.sumSMul_mul _ tensor_commutator x y

/-- The map to matrices is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n) (R := R)) :=
  StructAlg.sumSMul_injective (MatrixAlgebras.basis n R).linearIndependent

/-- The map to matrices sends the basis element `E_{ij}` to the matrix unit `E_{ij}`. -/
private theorem toMatrix_basis (i j : Fin n) :
    toMatrix (basis n R (finProdFinEquiv (i, j))) = Matrix.single i j 1 := by
  rw [toMatrix, StructAlg.sumSMul_apply, ← MatrixAlgebras.basis_apply]
  simp [basis, StructAlg.basis_apply]

/-- The element `1_n` of `gl_n(R)` with the coordinates of the identity matrix. -/
noncomputable def identity (n : ℕ) (R : Type*) [CommRing R] : GeneralLinearLieAlgebras n R :=
  StructAlg.equivFun.symm ((MatrixAlgebras.basis n R).repr 1)

/-- The map to matrices sends `1_n` to the identity matrix. -/
private theorem toMatrix_identity : toMatrix (identity n R) = 1 := by
  rw [toMatrix, StructAlg.sumSMul_apply]
  exact (MatrixAlgebras.basis n R).sum_repr 1

/-- The bracket of `1_n` with every element vanishes. -/
theorem identity_lie (y : GeneralLinearLieAlgebras n R) : identity n R * y = 0 :=
  toMatrix_injective (by rw [toMatrix_mul, toMatrix_identity, map_zero, one_mul, mul_one, sub_self])

/-- For `n ≤ 1`, `gl_n(R)` is nilpotent, since its bracket vanishes. -/
theorem isNilpotentLie (n : ℕ) (hn : n ≤ 1) (R : Type*) [CommRing R] :
    IsNilpotentLie (GeneralLinearLieAlgebras n R) := by
  have hcomm : ∀ X Y : Matrix (Fin n) (Fin n) R, X * Y = Y * X := by
    intro X Y
    ext i j
    have hi : i = j := Fin.ext (by omega)
    subst hi
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k = i := Fin.ext (by omega)
    rw [hk, mul_comm]
  have : LieModule.IsTrivial (GeneralLinearLieAlgebras n R) (GeneralLinearLieAlgebras n R) :=
    ⟨fun x y => toMatrix_injective (show toMatrix (x * y) = toMatrix 0 by
      rw [toMatrix_mul, hcomm, sub_self, map_zero])⟩
  exact LieModule.trivialIsNilpotent _ _

/-- For `n ≥ 2` over a nonzero commutative ring, `gl_n(R)` is not nilpotent:
`[E_11, E_12] = E_12`. -/
theorem not_isNilpotentLie (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsNilpotentLie (GeneralLinearLieAlgebras n R) := by
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => by simp [i, j, Fin.ext_iff] at h
  refine not_isNilpotentLie_of_lie_eq_self (basis n R (finProdFinEquiv (i, i)))
    (basis n R (finProdFinEquiv (i, j))) ((basis n R).ne_zero _) (toMatrix_injective ?_)
  show toMatrix (_ * _) = _
  rw [toMatrix_mul, toMatrix_basis, toMatrix_basis, Matrix.single_mul_single_same, one_mul,
    Matrix.single_mul_single_of_ne (h := hij.symm), sub_zero]

/-- The multiples of `1_n`: an ideal of `gl_n(R)`. -/
noncomputable def scalars (n : ℕ) (R : Type*) [CommRing R] :
    LieIdeal R (GeneralLinearLieAlgebras n R) where
  carrier := {x | ∃ c : R, x = c • identity n R}
  add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [hc, hd, add_smul]⟩
  zero_mem' := ⟨0, by rw [zero_smul]⟩
  smul_mem' := fun r _ ⟨c, hc⟩ => ⟨r * c, by rw [hc, smul_smul]⟩
  lie_mem := fun {y _} ⟨c, hc⟩ => ⟨0, by
    rw [hc, zero_smul, lie_smul, ← lie_skew]
    show c • -(identity n R * y) = 0
    rw [identity_lie, neg_zero, smul_zero]⟩

/-- The elements of the ideal of multiples of `1_n` have zero brackets with each other. -/
private theorem lie_scalars {x y : GeneralLinearLieAlgebras n R} (hx : x ∈ scalars n R) :
    ⁅x, y⁆ = 0 := by
  obtain ⟨c, rfl⟩ := hx
  rw [smul_lie]
  show c • (identity n R * y) = 0
  rw [identity_lie, smul_zero]

/-- Over every commutative ring `R`, `gl_n(R)` is not simple. -/
theorem not_isSimpleLie (n : ℕ) (R : Type*) [CommRing R] :
    ¬ IsSimpleLie R (GeneralLinearLieAlgebras n R) := by
  intro h
  have hs : LieAlgebra.IsSimple R (GeneralLinearLieAlgebras n R) := h
  rcases hs.eq_bot_or_eq_top (scalars n R) with hbot | htop
  · -- `1_n = 0`, so `n = 0` or `R` is the zero ring, and the bracket vanishes
    have h0 : identity n R = 0 := by
      have : identity n R ∈ scalars n R := ⟨1, by rw [one_smul]⟩
      rwa [hbot, LieSubmodule.mem_bot] at this
    apply hs.non_abelian
    refine ⟨fun x y => ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact StructAlg.ext fun k => k.elim0
    · have h1 : (1 : R) = 0 := by
        have := congrFun h0 (finProdFinEquiv (⟨0, hn⟩, ⟨0, hn⟩))
        simpa [identity, MatrixAlgebras.basis_repr] using this
      exact StructAlg.ext fun k => by
        rw [StructAlg.zero_apply, ← one_mul (⁅x, y⁆ k), h1, zero_mul]
  · apply hs.non_abelian
    exact ⟨fun x y => lie_scalars (htop ▸ LieSubmodule.mem_top x)⟩

/-- For `n ≥ 1` over every nonzero commutative ring `R`, `gl_n(R)` is not semisimple: the multiples
of `1_n` form a nonzero ideal whose elements have zero brackets with each other. -/
theorem not_isSemisimpleLie (n : ℕ) (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSemisimpleLie R (GeneralLinearLieAlgebras n R) := by
  refine not_isSemisimpleLie_of_ideal (scalars n R) (fun x hx y _ => lie_scalars hx)
    (identity n R) ⟨1, by rw [one_smul]⟩ fun h0 => ?_
  have := congrFun h0 (finProdFinEquiv (⟨0, hn⟩, ⟨0, hn⟩))
  simp [identity, MatrixAlgebras.basis_repr] at this

end GeneralLinearLieAlgebras

end Catalogue
