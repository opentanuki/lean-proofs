import Catalogue.UnitaryGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesAffine
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.Commutator.Basic

/-! The properties of the unitary groups `U_n(q)` that the record O000737 asserts for `n = 1`: the
group `U_1(q)` of the elements of norm one of `𝔽_{q^2}^×` is abelian, cyclic, nilpotent, and solvable.
In Lean `U_n(q)` is a subgroup of `GL_n(𝔽_{q^2})`, so `U_1(q)` is a subgroup of the abelian group
`GL_1(𝔽_{q^2})`, which is cyclic since `𝔽_{q^2}` is finite. -/

namespace Catalogue.UnitaryGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesAffine

variable (p f : ℕ) [Fact p.Prime]

/-- Let `p` be a prime and `q ≔ p^f`. Then `U_1(q)` is abelian, as a subgroup of `GL_1(𝔽_{q^2})`. -/
theorem isCommutative_one : IsCommutative (UnitaryGroupsOverFiniteFields 1 p f) :=
  isCommutative_of_comm fun a b => Subtype.ext (gl_one_comm a.1 b.1)

/-- Let `p` be a prime and `q ≔ p^f`. Then `U_1(q)` is cyclic, as a subgroup of the cyclic group
`GL_1(𝔽_{q^2})`. -/
theorem isCyclicGroup_one : IsCyclicGroup (UnitaryGroupsOverFiniteFields 1 p f) :=
  have : IsCyclic (GL (Fin 1) (GaloisField p (2 * f))) := isCyclic_gl_one
  isCyclic_of_injective (Subgroup.subtype _) Subtype.val_injective

/-- Let `p` be a prime and `q ≔ p^f`. Then `U_1(q)` is nilpotent. -/
theorem isNilpotentGroup_one : IsNilpotentGroup (UnitaryGroupsOverFiniteFields 1 p f) :=
  isNilpotentGroup_of_comm (IsCommutative.comm (isCommutative_one p f))

/-- Let `p` be a prime and `q ≔ p^f`. Then `U_1(q)` is solvable. -/
theorem isSolvableGroup_one : IsSolvableGroup (UnitaryGroupsOverFiniteFields 1 p f) :=
  isSolvableGroup_of_comm (IsCommutative.comm (isCommutative_one p f))

end Catalogue.UnitaryGroupsOverFiniteFields

/-! ### `n ≥ 2` and the determinant -/

namespace Catalogue.UnitaryGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Matrix

open scoped commutatorElement

variable (p f : ℕ) [Fact p.Prime]

/-- The field `𝔽_{q^2}` for `q ≔ p^f`. -/
local notation "L" => GaloisField p (2 * f)

/-- The automorphism `x ↦ x^q` of `𝔽_{q^2}`. -/
local notation "σ" => iterateFrobenius (GaloisField p (2 * f)) p f

/-- Let `p` be a prime and `f ≥ 1`, and `q ≔ p^f`. Then some unit `λ ≠ 1` of `𝔽_{q^2}` has
`λ^{q+1} = 1`: Cauchy's theorem gives an element of prime order `r` for a prime `r` dividing `q + 1`,
which divides the order `q^2 - 1` of the group of units. -/
theorem exists_norm_one (hf : 1 ≤ f) : ∃ u : Lˣ, u ^ (p ^ f + 1) = 1 ∧ u ≠ 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ f := le_trans hp (Nat.le_self_pow (by omega) p)
  have hcard : Nat.card Lˣ = (p ^ f + 1) * (p ^ f - 1) := by
    rw [Nat.card_units, GaloisField.card p (2 * f) (by omega), pow_mul']
    zify [Nat.one_le_pow 2 (p ^ f) (by omega), (by omega : 1 ≤ p ^ f)]
    ring
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : p ^ f + 1 ≠ 1)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Lˣ) r
    (hcard ▸ dvd_mul_of_dvd_left hrd _)
  refine ⟨u, orderOf_dvd_iff_pow_eq_one.1 (hu ▸ hrd), fun h => ?_⟩
  rw [h, orderOf_one] at hu
  exact hr.one_lt.ne hu

/-- The diagonal matrices with unit entries, as a homomorphism `(Fin n → 𝔽_{q^2}ˣ) → GL_n(𝔽_{q^2})`. -/
noncomputable def diagHom (n : ℕ) : (Fin n → Lˣ) →* GL (Fin n) L :=
  (Units.map (diagonalRingHom (Fin n) L).toMonoidHom).comp (MulEquiv.piUnits).symm.toMonoidHom

/-- The matrix of `diagHom v` is the diagonal matrix of the entries of `v`. -/
theorem diagHom_val (n : ℕ) (v : Fin n → Lˣ) : (diagHom p f n v).val = diagonal fun i => (v i).val :=
  rfl

/-- A diagonal matrix whose entries `x` satisfy `x̄ x = 1` is unitary. -/
theorem diagHom_mem (n : ℕ) (v : Fin n → Lˣ) (hv : ∀ i, σ (v i).val * (v i).val = 1) :
    diagHom p f n v ∈ UnitaryGroupsOverFiniteFields.unitary n L σ := by
  change ((diagHom p f n v).val.map σ)ᵀ * (diagHom p f n v).val = 1
  rw [diagHom_val, diagonal_map (map_zero σ), diagonal_transpose, diagonal_mul_diagonal]
  rw [show (fun i => σ (v i).val * (v i).val) = fun _ => 1 from funext hv, diagonal_one]

/-- The permutation matrix of the transposition of `0` and `1`, as an element of `GL_n(𝔽_{q^2})`. -/
noncomputable def swapGL (n : ℕ) (hn : 2 ≤ n) : GL (Fin n) L :=
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  ⟨τ.permMatrix L, τ.permMatrix L, by rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one],
    by rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]⟩

/-- The permutation matrix of a transposition is unitary: its entries are `0` and `1`. -/
theorem swapGL_mem (n : ℕ) (hn : 2 ≤ n) :
    swapGL p f n hn ∈ UnitaryGroupsOverFiniteFields.unitary n L σ := by
  change ((swapGL p f n hn).val.map σ)ᵀ * (swapGL p f n hn).val = 1
  have hmap : (swapGL p f n hn).val.map σ = (swapGL p f n hn).val := by
    ext i j
    simp only [swapGL, map_apply, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  rw [hmap]
  simp only [swapGL, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

variable {p f}

/-- The unit vector `(λ, 1, …, 1)`. -/
noncomputable def vec (n : ℕ) (hn : 1 ≤ n) (u : Lˣ) : Fin n → Lˣ := Pi.mulSingle ⟨0, by omega⟩ u

/-- The diagonal matrix `diag(λ, 1, …, 1)` for a unit `λ` with `λ^{q+1} = 1`, as an element of
`U_n(q)`. -/
noncomputable def d (n : ℕ) (hn : 1 ≤ n) (u : Lˣ) (hu : u ^ (p ^ f + 1) = 1) : UnitaryGroupsOverFiniteFields n p f :=
  ⟨diagHom p f n (vec n hn u), diagHom_mem p f n _ fun i => by
    have h1 : σ u.val * u.val = 1 := by
      rw [iterateFrobenius_def, ← pow_succ, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simpa [vec] using h1
    · simp [vec, Pi.mulSingle_eq_of_ne hi]⟩

/-- The determinant of `diag(λ, 1, …, 1)` is `λ`. -/
theorem det_d (n : ℕ) (hn : 1 ≤ n) (u : Lˣ) (hu : u ^ (p ^ f + 1) = 1) :
    Matrix.GeneralLinearGroup.det (d n hn u hu).val = u := by
  apply Units.ext
  simp only [d, Matrix.GeneralLinearGroup.val_det_apply, diagHom_val, det_diagonal, vec]
  rw [← Units.coe_prod, Finset.prod_pi_mulSingle']
  simp

/-- The permutation matrix of the transposition of `0` and `1`, as an element of `U_n(q)`. -/
noncomputable def s (n : ℕ) (hn : 2 ≤ n) : UnitaryGroupsOverFiniteFields n p f :=
  ⟨swapGL p f n hn, swapGL_mem p f n hn⟩

/-- Let `λ ≠ 1`. Then `diag(λ, 1, …, 1)` and the transposition matrix do not commute: the entries in
row `0` and column `1` of their products are `λ` and `1`. -/
theorem d_mul_s_ne (n : ℕ) (hn : 2 ≤ n) (u : Lˣ) (hu : u ^ (p ^ f + 1) = 1) (hu1 : u ≠ 1) :
    d n (by omega) u hu * s n hn ≠ s n hn * d n (by omega) u hu := by
  intro h
  have := congrArg (fun g : UnitaryGroupsOverFiniteFields n p f =>
    (g.val.val : Matrix (Fin n) (Fin n) L) ⟨0, by omega⟩ ⟨1, by omega⟩) h
  simp only [Subgroup.coe_mul, Units.val_mul, d, s, diagHom_val, swapGL, diagonal_mul, mul_diagonal,
    vec] at this
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by simp [Fin.ext_iff])] at this
  simp [PEquiv.toMatrix_apply] at this
  exact hu1 this

/-- Let `n ≥ 2`, `p` a prime, `f ≥ 1`, and `q ≔ p^f`. Then `U_n(q)` is not abelian. -/
theorem not_isCommutative (n : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f) :
    ¬ IsCommutative (UnitaryGroupsOverFiniteFields n p f) := by
  obtain ⟨u, hu, hu1⟩ := exists_norm_one p f hf
  exact not_isCommutative_of_mul_ne (d_mul_s_ne n hn u hu hu1)

/-- Let `n ≥ 2`, `p` a prime, `f ≥ 1`, and `q ≔ p^f`. Then `U_n(q)` is not cyclic. -/
theorem not_isCyclicGroup (n : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f) :
    ¬ IsCyclicGroup (UnitaryGroupsOverFiniteFields n p f) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative n hn hf)

/-- The determinant `U_n(q) → 𝔽_{q^2}ˣ`. -/
noncomputable def det (n : ℕ) : UnitaryGroupsOverFiniteFields n p f →* Lˣ :=
  Matrix.GeneralLinearGroup.det.comp (Subgroup.subtype _)

/-- Let `n ≥ 1`, `p` a prime, `f ≥ 1`, and `q ≔ p^f`. Then `U_n(q)` is not perfect: the determinant
maps `diag(λ, 1, …, 1)` to `λ ≠ 1` in the abelian group `𝔽_{q^2}ˣ`. -/
theorem not_isPerfectGroup (n : ℕ) (hn : 1 ≤ n) (hf : 1 ≤ f) :
    ¬ IsPerfectGroup (UnitaryGroupsOverFiniteFields n p f) := by
  obtain ⟨u, hu, hu1⟩ := exists_norm_one p f hf
  exact not_isPerfectGroup_of_hom (det n) mul_comm (g := d n hn u hu) (by
    rw [det, MonoidHom.comp_apply]; exact (det_d n hn u hu).trans_ne hu1)

/-- Let `n ≥ 2`, `p` a prime, `f ≥ 1`, and `q ≔ p^f`. Then `U_n(q)` is not simple: the kernel of the
determinant is a proper normal subgroup, and it contains the commutator of `diag(λ, 1, …, 1)` and the
transposition matrix, which is not the identity. -/
theorem not_isSimpleGroup (n : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f) :
    ¬ IsSimpleGroup (UnitaryGroupsOverFiniteFields n p f) := by
  obtain ⟨u, hu, hu1⟩ := exists_norm_one p f hf
  refine not_isSimpleGroup_of_hom (det n) (g := ⁅d n (by omega) u hu, s n hn⁆)
    (g' := d n (by omega) u hu) ?_ ?_ ?_
  · rw [Ne, commutatorElement_eq_one_iff_mul_comm]
    exact d_mul_s_ne n hn u hu hu1
  · rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  · rw [det, MonoidHom.comp_apply]; exact (det_d n (by omega) u hu).trans_ne hu1

end Catalogue.UnitaryGroupsOverFiniteFields
