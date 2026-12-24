import Catalogue.Properties.Transfer

/-! Helpers for the properties of the Lie algebras: the Lie algebras, the nilpotent, classical,
and modular Lie algebras, the Lie superalgebras, and the Lie algebras of physics and robotics.

* A Lie ring in which some `ad x` is not nilpotent on a nonzero element is not nilpotent
  (`not_isNilpotentLie_of_lie_lie`, `not_isNilpotentLie_of_lie_eq_self`).
* An ideal that contains a basis is everything (`lieIdeal_eq_top_of_basis`); a Lie algebra over a
  field is simple when its bracket is not zero and every ideal with a nonzero element is everything
  (`isSimpleLie_of_mem`), and it is not simple when it has an ideal other than `0` and itself
  (`not_isSimpleLie_of_ideal`) or when its bracket vanishes (`not_isSimpleLie_of_lie_eq_zero`).
  It is semisimple when every abelian ideal is zero (`isSemisimpleLie_of_abelian`), and not
  semisimple when it has a nonzero abelian ideal (`not_isSemisimpleLie_of_ideal`).
* A product that an injective additive map carries to the commutator of a ring has the property
  `lie` (`isLie_of_commutator`), and it is nilpotent when the ring is a matrix ring and the images
  are strictly upper triangular (`isNilpotentAlgebra_of_strictUpper`).
* An algebra with `xy = y` for some `y ≠ 0` is not nilpotent
  (`not_isNilpotentAlgebra_of_mul_eq_self`), and one with `xy = yx = v` for some `v` with
  `v + v ≠ 0` is not anticommutative (`not_isAnticommutative_of_mul_eq`).
* For `StructAlg R T`, the product is nilpotent when the products of basis elements raise the
  index (`StructAlg.isNilpotentAlgebra_of_lt`) or when they are central
  (`StructAlg.isNilpotentAlgebra_of_central`), and the coordinates of `e_i x` are
  `∑ m, T i m l x_m` (`StructAlg.basis_mul_apply_eq_sum`). The map `x ↦ ∑ a, x_a B_a` to an
  algebra carries the product to the commutator when the structure constants express the
  commutators of the family `B` (`StructAlg.combination_mul`), and it is injective when `B` is
  linearly independent (`StructAlg.combination_injective`).

The module imports neither `Catalogue.Support.LeibnizNilpotent` nor `Catalogue.Support.CliffordLie`,
which declare some of the same names, so that the properties of every Lie algebra can use it. -/

namespace Catalogue

open OpenTanuki Finset Module

namespace Properties

/-! ### Nilpotency of Lie rings -/

section LieRing

variable {L : Type*} [LieRing L]

/-- A Lie ring with elements `x` and `y ≠ 0` such that `[x, [x, y]] = -y` is not nilpotent: the
powers of `ad x` send `y` to `±y`, so no power of `ad x` vanishes. -/
theorem not_isNilpotentLie_of_lie_lie (x y : L) (hy : y ≠ 0) (h : ⁅x, ⁅x, y⁆⁆ = -y) :
    ¬ IsNilpotentLie L := by
  intro hN
  have : LieModule.IsNilpotent L L := hN
  obtain ⟨k, hk⟩ := LieModule.exists_forall_pow_toEnd_eq_zero ℤ L L
  have key : ∀ j : ℕ, (LieModule.toEnd ℤ L L x ^ (2 * j)) y = (-1 : ℤ) ^ j • y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 + 2 * j by ring, pow_add, Module.End.mul_apply, ih, map_zsmul,
        pow_two, Module.End.mul_apply, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply, h,
        pow_succ, mul_neg_one, neg_smul, smul_neg]
  have h0 := key k
  rw [pow_mul', hk x, zero_pow two_ne_zero, LinearMap.zero_apply] at h0
  apply hy
  have h1 := congrArg (fun v => (-1 : ℤ) ^ k • v) h0
  simp only [smul_zero, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul] at h1
  exact h1.symm

/-- A Lie ring with elements `x` and `y ≠ 0` such that `[x, y] = y` is not nilpotent: every power
of `ad x` fixes `y`. -/
theorem not_isNilpotentLie_of_lie_eq_self (x y : L) (hy : y ≠ 0) (h : ⁅x, y⁆ = y) :
    ¬ IsNilpotentLie L := by
  intro hN
  have : LieModule.IsNilpotent L L := hN
  obtain ⟨k, hk⟩ := LieModule.exists_forall_pow_toEnd_eq_zero ℤ L L
  have key : ∀ j : ℕ, (LieModule.toEnd ℤ L L x ^ j) y = y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Module.End.mul_apply, LieModule.toEnd_apply_apply, h, ih]
  have h0 := key k
  rw [hk x, LinearMap.zero_apply] at h0
  exact hy h0.symm

end LieRing

/-! ### Ideals, simplicity, and semisimplicity -/

section Ideals

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An ideal that contains every element of a basis is the whole Lie algebra. -/
theorem lieIdeal_eq_top_of_basis {ι : Type*} (b : Basis ι R L) (I : LieIdeal R L)
    (h : ∀ i, b i ∈ I) : I = ⊤ := by
  rw [← LieSubmodule.toSubmodule_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i

/-- A Lie algebra with an ideal other than `0` and itself is not simple. -/
theorem not_isSimpleLie_of_ideal (I : LieIdeal R L) (hbot : I ≠ ⊥) (htop : I ≠ ⊤) :
    ¬ IsSimpleLie R L := fun h =>
  ((show LieAlgebra.IsSimple R L from h).eq_bot_or_eq_top I).elim hbot htop

/-- A Lie algebra whose bracket vanishes is not simple. -/
theorem not_isSimpleLie_of_lie_eq_zero (h : ∀ x y : L, ⁅x, y⁆ = 0) : ¬ IsSimpleLie R L :=
  fun hs => (show LieAlgebra.IsSimple R L from hs).non_abelian ⟨h⟩

/-- A Lie algebra with a nonzero bracket, in which every ideal containing a nonzero element is the
whole algebra, is simple. -/
theorem isSimpleLie_of_mem (hna : ∃ x y : L, ⁅x, y⁆ ≠ 0)
    (h : ∀ I : LieIdeal R L, ∀ x ∈ I, x ≠ 0 → I = ⊤) : IsSimpleLie R L := by
  refine ⟨fun I => ?_, fun hab => ?_⟩
  · by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hI ((LieSubmodule.eq_bot_iff I).2 hc)
      exact h I x hx hx0
  · obtain ⟨x, y, hxy⟩ := hna
    exact hxy (hab.trivial x y)

/-- A Lie algebra with a nonzero ideal `I` whose elements have zero brackets with each other is not
semisimple. -/
theorem not_isSemisimpleLie_of_ideal (I : LieIdeal R L) (habel : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0)
    (x : L) (hx : x ∈ I) (hx0 : x ≠ 0) : ¬ IsSemisimpleLie R L := by
  intro h
  have h' : LieAlgebra.HasTrivialRadical R L := h
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals] at h'
  have hab : IsLieAbelian I := ⟨fun a b => Subtype.ext (habel a a.2 b b.2)⟩
  have := h' I hab
  rw [this] at hx
  exact hx0 ((LieSubmodule.mem_bot x).1 hx)

/-- A Lie algebra in which every ideal whose elements have zero brackets with each other is zero is
semisimple. -/
theorem isSemisimpleLie_of_abelian
    (h : ∀ I : LieIdeal R L, (∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) → ∀ x ∈ I, x = 0) :
    IsSemisimpleLie R L := by
  show LieAlgebra.HasTrivialRadical R L
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  refine (LieSubmodule.eq_bot_iff I).2 (h I fun x hx y hy => ?_)
  exact congrArg Subtype.val (hI.trivial ⟨x, hx⟩ ⟨y, hy⟩)

/-- An element `x` of an ideal lies in it after multiplication by a scalar `c`; over a field the
converse holds for `c ≠ 0`. -/
theorem lieIdeal_mem_of_smul_mem {F : Type*} [Field F] [LieAlgebra F L] (I : LieIdeal F L)
    {c : F} (hc : c ≠ 0) {x : L} (h : c • x ∈ I) : x ∈ I := by
  have := I.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

end Ideals

/-! ### Failures of identities and of nilpotency of products -/

section Failures

variable {A : Type*}

/-- An algebra with elements `x` and `y ≠ 0` such that `xy = y` is not nilpotent: `x(x(⋯(xy)))`
is a nonzero product of any number of elements. -/
theorem not_isNilpotentAlgebra_of_mul_eq_self [Mul A] [Zero A] (x y : A) (hy : y ≠ 0)
    (h : x * y = y) : ¬ IsNilpotentAlgebra A := by
  rintro ⟨n, hn, h0⟩
  have key : ∀ k, IsProductOf Set.univ (k + 1) y := by
    intro k
    induction k with
    | zero => exact .single (Set.mem_univ y)
    | succ k ih =>
      have := IsProductOf.mul (IsProductOf.single (Set.mem_univ x)) ih
      rw [h, show 1 + (k + 1) = k + 1 + 1 by omega] at this
      exact this
  exact hy (h0 y (by have := key (n - 1); rwa [Nat.sub_add_cancel hn] at this))

/-- An algebra with elements `x` and `y` such that `xy = v` and `yx = v` for some `v` with
`v + v ≠ 0` is not anticommutative, since `xx = 0` for every `x` forces `xy = -yx`. -/
theorem not_isAnticommutative_of_mul_eq [NonUnitalNonAssocRing A] (x y v : A) (hxy : x * y = v)
    (hyx : y * x = v) (hv : v + v ≠ 0) : ¬ IsAnticommutative A := by
  intro h
  have := h (x + y)
  rw [add_mul, mul_add, mul_add, h x, h y, zero_add, add_zero, hxy, hyx] at this
  exact hv this

end Failures

/-! ### Products carried to commutators -/

section Commutator

variable {L A : Type*} [NonUnitalNonAssocRing L] [Ring A]

/-- A product that an injective additive map `φ` carries to the commutator, `φ(xy) = φ(x) φ(y) -
φ(y) φ(x)`, has the property `lie`. -/
theorem isLie_of_commutator (φ : L →+ A) (hφ : Function.Injective φ)
    (h : ∀ x y, φ (x * y) = φ x * φ y - φ y * φ x) : IsLie L := by
  refine ⟨fun x => hφ (by rw [h, sub_self, map_zero]), fun x y z => hφ ?_⟩
  simp only [map_add, h, map_zero, mul_sub, sub_mul, mul_assoc]
  abel

/-- A product that an injective additive map `φ` to the `n × n` matrices carries to the commutator
is nilpotent when every `φ(x)` is strictly upper triangular: a product of `k` elements maps to a
matrix whose entries `(r, s)` with `s < r + k` vanish. -/
theorem isNilpotentAlgebra_of_strictUpper {n : ℕ} {R : Type*} [CommRing R]
    (φ : L →+ Matrix (Fin n) (Fin n) R) (hφ : Function.Injective φ)
    (h : ∀ x y, φ (x * y) = φ x * φ y - φ y * φ x)
    (hup : ∀ x r s, s ≤ r → φ x r s = 0) : IsNilpotentAlgebra L := by
  -- the matrices whose entries `(r, s)` with `s < r + m` vanish
  let U : ℕ → Matrix (Fin n) (Fin n) R → Prop := fun m M => ∀ r s : Fin n, (s : ℕ) < r + m →
    M r s = 0
  have hmul : ∀ {m₁ m₂ M N}, U m₁ M → U m₂ N → U (m₁ + m₂) (M * N) := by
    intro m₁ m₂ M N hM hN r s hrs
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (k : ℕ) < r + m₁
    · rw [hM r k hk, zero_mul]
    · rw [hN k s (by omega), mul_zero]
  have key : ∀ k (y : L), IsProductOf Set.univ k y → U k (φ y) := by
    intro k y hy
    induction hy with
    | single _ => exact fun r s hrs => hup _ r s (by rw [Fin.le_def]; omega)
    | @mul i j u v _ _ ihu ihv =>
      intro r s hrs
      rw [h, Matrix.sub_apply, hmul ihu ihv r s hrs, hmul ihv ihu r s (by omega), sub_zero]
  refine ⟨n + 1, Nat.succ_pos n, fun y hy => hφ ?_⟩
  rw [map_zero]
  ext r s
  exact key _ y hy r s (by omega)

end Commutator

end Properties

/-! ### Nilpotent products of structure constants -/

namespace StructAlg

open Properties

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The linear map `x ↦ ∑ a, x_a B_a` from `StructAlg R T` to an `R`-module, for a family `B`. -/
noncomputable def combination {A : Type*} [AddCommGroup A] [Module R A] (B : Fin d → A) :
    StructAlg R T →ₗ[R] A :=
  (Fintype.linearCombination R B).comp (equivFun : StructAlg R T ≃ₗ[R] _).toLinearMap

/-- The value of `combination B` at `x` is `∑ a, x_a B_a`. -/
theorem combination_apply {A : Type*} [AddCommGroup A] [Module R A] (B : Fin d → A)
    (x : StructAlg R T) : combination B x = ∑ a, x a • B a :=
  Fintype.linearCombination_apply R B x

/-- If the structure constants express the commutators of a family `B` in an `R`-algebra,
`∑ c, T a b c • B c = B a B b - B b B a`, then `x ↦ ∑ a, x_a B_a` carries the product to the
commutator. -/
theorem combination_mul {A : Type*} [Ring A] [Algebra R A] (B : Fin d → A)
    (hB : ∀ a b, ∑ c, T a b c • B c = B a * B b - B b * B a) (x y : StructAlg R T) :
    combination B (x * y) = combination B x * combination B y -
      combination B y * combination B x := by
  have hL : combination B (x * y) = ∑ a, ∑ b, (x a * y b) • ∑ c, T a b c • B c := by
    rw [combination_apply]
    simp only [mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [show T a b c * x a * y b = x a * y b * T a b c by ring]
  have hR : combination B x * combination B y - combination B y * combination B x =
      ∑ a, ∑ b, (x a * y b) • (B a * B b - B b * B a) := by
    simp only [combination_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib, smul_sub, mul_comm (y _) (x _)]
    exact Finset.sum_comm
  rw [hL, hR]
  simp only [hB]

/-- The map `x ↦ ∑ a, x_a B_a` is injective for a linearly independent family `B`. -/
theorem combination_injective {A : Type*} [AddCommGroup A] [Module R A] {B : Fin d → A}
    (hind : LinearIndependent R B) : Function.Injective (combination (T := T) B) := fun _ _ h =>
  equivFun.injective ((linearIndependent_iff_injective_fintypeLinearCombination.mp hind) h)

/-- `StructAlg R T` is nilpotent when every product of basis elements `e_i e_j` is a combination
of basis elements `e_k` with `k > i` and `k > j`: with the weights `2^i`, the product does not
lower weights. -/
theorem isNilpotentAlgebra_of_lt (hT : ∀ i j k, T i j k ≠ 0 → i < k ∧ j < k) :
    IsNilpotentAlgebra (StructAlg R T) := by
  refine isNilpotentAlgebra_of_weight (fun i => 2 ^ (i : ℕ)) (fun i => Nat.one_le_two_pow)
    (fun i j k h => ?_) (2 ^ d) (fun k => Nat.pow_le_pow_right (by norm_num) k.2.le)
  obtain ⟨hik, hjk⟩ := hT i j k h
  have hi : 2 ^ (i : ℕ) ≤ 2 ^ ((k : ℕ) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj : 2 ^ (j : ℕ) ≤ 2 ^ ((k : ℕ) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk : 2 ^ (k : ℕ) = 2 ^ ((k : ℕ) - 1) + 2 ^ ((k : ℕ) - 1) := by
    rw [← two_mul, ← pow_succ']
    congr 1
    have : (i : ℕ) < k := hik
    omega
  omega

/-- `StructAlg R T` is nilpotent, with every product of three elements zero, when every basis
element `e_c` occurring in a product of basis elements brackets to zero with every basis element on
either side. -/
theorem isNilpotentAlgebra_of_central
    (h : ∀ a b c, T a b c ≠ 0 → ∀ k l, T c k l = 0 ∧ T k c l = 0) :
    IsNilpotentAlgebra (StructAlg R T) := by
  classical
  refine isNilpotentAlgebra_of_weight (fun c => if ∃ a b, T a b c ≠ 0 then 2 else 1)
    (fun c => by split_ifs <;> norm_num) (fun i j k hijk => ?_) 2
    (fun k => by split_ifs <;> norm_num)
  have hk : ∃ a b, T a b k ≠ 0 := ⟨i, j, hijk⟩
  have hi : ¬ ∃ a b, T a b i ≠ 0 := fun ⟨a, b, hab⟩ => hijk (h a b i hab j k).1
  have hj : ¬ ∃ a b, T a b j ≠ 0 := fun ⟨a, b, hab⟩ => hijk (h a b j hab i k).2
  simp only [hk, hi, hj, ↓reduceIte]
  norm_num

/-- The coordinates of `e_i x` are `∑ m, T i m l * x m`. -/
theorem basis_mul_apply_eq_sum (i : Fin d) (x : StructAlg R T) (l : Fin d) :
    ((basis i : StructAlg R T) * x) l = ∑ m, T i m l * x m := by
  rw [mul_apply, Finset.sum_eq_single i (fun a _ ha => by simp [basis_apply, Ne.symm ha])
    (by simp)]
  simp [basis_apply]

end StructAlg

end Catalogue
