import Catalogue.LorentzLieAlgebra
import Catalogue.Properties.Support.Lie

/-! The properties of the Lorentz Lie algebra `so(1,3)_R` that the record O000325 asserts, in the
basis `J_1, J_2, J_3, K_1, K_2, K_3`, here `e_0, …, e_5`.

* Over every commutative ring `R`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* Over every nonzero commutative ring, `so(1,3)_R` is not nilpotent (`not_isNilpotentLie`), since
  `[J_1, [J_1, J_2]] = -J_2`.
* For every `x` and every `a`, `x + [J_a, [J_a, x]]` is the part `x_a J_a + x_{a+3} K_a` of `x`.
  For `u = α J_a + β K_a`, with `(a, b, c)` a cyclic permutation of `(1, 2, 3)`, `[J_b, u]` and
  `[K_b, u]` lie in the span of `J_c` and `K_c`, and `[u, [J_b, u]] = (α^2 - β^2) J_b + 2αβ K_b`.
* Over every field in which `2 ≠ 0`, `so(1,3)_F` is semisimple (`isSemisimpleLie`): in an ideal
  whose elements have zero brackets with each other, every element `x` gives such a `u` with
  `α = x_a` and `β = x_{a+3}`, and `α^2 - β^2 = 2αβ = 0` forces `α = β = 0`.
* Over every field in which `-1` is not a square, such as `ℝ`, `so(1,3)_F` is simple
  (`isSimpleLie`): a nonzero element of an ideal gives such a `u ≠ 0`, and
  `-α [J_b, u] + β [K_b, u] = (α^2 + β^2) J_c` with `α^2 + β^2 ≠ 0`, so the ideal contains `J_c`
  and hence every basis element.
* Over every commutative ring with an element `i` such that `i^2 = -1`, such as `ℂ`, `so(1,3)_R` is
  not simple (`not_isSimpleLie`): the elements with `x_{a+3} = i x_a` for `a = 1, 2, 3`, the span of
  the `J_a + i K_a`, form an ideal (`selfDualIdeal`) other than `0` and `so(1,3)_R`. -/

namespace Catalogue

open OpenTanuki Properties

namespace LorentzLieAlgebra

variable {R : Type*} [CommRing R]

/-- The bracket of `so(1,3)_R` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (R : Type*) [CommRing R] : IsLie (LorentzLieAlgebra R) :=
  isLie_of_leibniz
    (StructAlg.mul_self_of_tensor (fun i j k => (tensor_lie R).2.1 j i k) (tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (tensor_lie R).2.2)

/-- The bracket of `so(1,3)_R` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (R : Type*) [CommRing R] : IsAnticommutative (LorentzLieAlgebra R) :=
  (isLie R).1

/-- The coordinates of a bracket. -/
private theorem lie_apply (x y : LorentzLieAlgebra R) (k : Fin 6) :
    (⁅x, y⁆ : LorentzLieAlgebra R) k = ∑ a, ∑ b, tensor R a b k * x a * y b :=
  StructAlg.mul_apply x y k

/-- The coordinates of a basis element. -/
private theorem basis_apply' (i k : Fin 6) : basis R i k = if i = k then 1 else 0 :=
  StructAlg.basis_apply i k

/-- The brackets of basis elements, as the structure constants. -/
private theorem lie_basis_apply (i j k : Fin 6) :
    (⁅basis R i, basis R j⁆ : LorentzLieAlgebra R) k = tensor R i j k :=
  StructAlg.basis_mul_basis_apply i j k

/-- An element is the combination of the basis elements with its coordinates. -/
private theorem eq_sum (x : LorentzLieAlgebra R) : x = ∑ n, x n • basis R n :=
  (StructAlg.basis.sum_repr x).symm

/-- The tactic for identities between brackets of basis elements. -/
local macro "lorentz_basis" : tactic =>
  `(tactic| (
    refine StructAlg.ext fun k => ?_
    rw [lie_basis_apply]
    fin_cases k <;> simp [tensor, component, So3LieAlgebra.tensor, basis_apply']))

/-- `[J_1, J_2] = J_3`. -/
private theorem lie_01 : (⁅basis R 0, basis R 1⁆ : LorentzLieAlgebra R) = basis R 2 := by
  lorentz_basis
/-- `[J_1, J_3] = -J_2`. -/
private theorem lie_02 : (⁅basis R 0, basis R 2⁆ : LorentzLieAlgebra R) = -basis R 1 := by
  lorentz_basis
/-- `[J_1, K_1] = 0`. -/
private theorem lie_03 : (⁅basis R 0, basis R 3⁆ : LorentzLieAlgebra R) = 0 := by
  lorentz_basis
/-- `[J_1, K_2] = K_3`. -/
private theorem lie_04 : (⁅basis R 0, basis R 4⁆ : LorentzLieAlgebra R) = basis R 5 := by
  lorentz_basis
/-- `[J_1, K_3] = -K_2`. -/
private theorem lie_05 : (⁅basis R 0, basis R 5⁆ : LorentzLieAlgebra R) = -basis R 4 := by
  lorentz_basis
/-- `[J_2, J_1] = -J_3`. -/
private theorem lie_10 : (⁅basis R 1, basis R 0⁆ : LorentzLieAlgebra R) = -basis R 2 := by
  lorentz_basis
/-- `[J_2, J_3] = J_1`. -/
private theorem lie_12 : (⁅basis R 1, basis R 2⁆ : LorentzLieAlgebra R) = basis R 0 := by
  lorentz_basis
/-- `[J_2, K_1] = -K_3`. -/
private theorem lie_13 : (⁅basis R 1, basis R 3⁆ : LorentzLieAlgebra R) = -basis R 5 := by
  lorentz_basis
/-- `[J_2, K_2] = 0`. -/
private theorem lie_14 : (⁅basis R 1, basis R 4⁆ : LorentzLieAlgebra R) = 0 := by
  lorentz_basis
/-- `[J_2, K_3] = K_1`. -/
private theorem lie_15 : (⁅basis R 1, basis R 5⁆ : LorentzLieAlgebra R) = basis R 3 := by
  lorentz_basis
/-- `[J_3, J_1] = J_2`. -/
private theorem lie_20 : (⁅basis R 2, basis R 0⁆ : LorentzLieAlgebra R) = basis R 1 := by
  lorentz_basis
/-- `[J_3, J_2] = -J_1`. -/
private theorem lie_21 : (⁅basis R 2, basis R 1⁆ : LorentzLieAlgebra R) = -basis R 0 := by
  lorentz_basis
/-- `[J_3, K_1] = K_2`. -/
private theorem lie_23 : (⁅basis R 2, basis R 3⁆ : LorentzLieAlgebra R) = basis R 4 := by
  lorentz_basis
/-- `[J_3, K_2] = -K_1`. -/
private theorem lie_24 : (⁅basis R 2, basis R 4⁆ : LorentzLieAlgebra R) = -basis R 3 := by
  lorentz_basis
/-- `[J_3, K_3] = 0`. -/
private theorem lie_25 : (⁅basis R 2, basis R 5⁆ : LorentzLieAlgebra R) = 0 := by
  lorentz_basis
/-- `[K_1, J_1] = 0`. -/
private theorem lie_30 : (⁅basis R 3, basis R 0⁆ : LorentzLieAlgebra R) = 0 := by
  lorentz_basis
/-- `[K_1, J_2] = K_3`. -/
private theorem lie_31 : (⁅basis R 3, basis R 1⁆ : LorentzLieAlgebra R) = basis R 5 := by
  lorentz_basis
/-- `[K_1, J_3] = -K_2`. -/
private theorem lie_32 : (⁅basis R 3, basis R 2⁆ : LorentzLieAlgebra R) = -basis R 4 := by
  lorentz_basis
/-- `[K_1, K_2] = -J_3`. -/
private theorem lie_34 : (⁅basis R 3, basis R 4⁆ : LorentzLieAlgebra R) = -basis R 2 := by
  lorentz_basis
/-- `[K_1, K_3] = J_2`. -/
private theorem lie_35 : (⁅basis R 3, basis R 5⁆ : LorentzLieAlgebra R) = basis R 1 := by
  lorentz_basis
/-- `[K_2, J_1] = -K_3`. -/
private theorem lie_40 : (⁅basis R 4, basis R 0⁆ : LorentzLieAlgebra R) = -basis R 5 := by
  lorentz_basis
/-- `[K_2, J_2] = 0`. -/
private theorem lie_41 : (⁅basis R 4, basis R 1⁆ : LorentzLieAlgebra R) = 0 := by
  lorentz_basis
/-- `[K_2, J_3] = K_1`. -/
private theorem lie_42 : (⁅basis R 4, basis R 2⁆ : LorentzLieAlgebra R) = basis R 3 := by
  lorentz_basis
/-- `[K_2, K_1] = J_3`. -/
private theorem lie_43 : (⁅basis R 4, basis R 3⁆ : LorentzLieAlgebra R) = basis R 2 := by
  lorentz_basis
/-- `[K_2, K_3] = -J_1`. -/
private theorem lie_45 : (⁅basis R 4, basis R 5⁆ : LorentzLieAlgebra R) = -basis R 0 := by
  lorentz_basis
/-- `[K_3, J_1] = K_2`. -/
private theorem lie_50 : (⁅basis R 5, basis R 0⁆ : LorentzLieAlgebra R) = basis R 4 := by
  lorentz_basis
/-- `[K_3, J_2] = -K_1`. -/
private theorem lie_51 : (⁅basis R 5, basis R 1⁆ : LorentzLieAlgebra R) = -basis R 3 := by
  lorentz_basis
/-- `[K_3, J_3] = 0`. -/
private theorem lie_52 : (⁅basis R 5, basis R 2⁆ : LorentzLieAlgebra R) = 0 := by
  lorentz_basis
/-- `[K_3, K_1] = -J_2`. -/
private theorem lie_53 : (⁅basis R 5, basis R 3⁆ : LorentzLieAlgebra R) = -basis R 1 := by
  lorentz_basis
/-- `[K_3, K_2] = J_1`. -/
private theorem lie_54 : (⁅basis R 5, basis R 4⁆ : LorentzLieAlgebra R) = basis R 0 := by
  lorentz_basis


/-- The brackets of basis elements, as rewriting rules. -/
private theorem lie_table : (⁅basis R 0, basis R 0⁆ : LorentzLieAlgebra R) = 0 ∧
    (⁅basis R 1, basis R 1⁆ : LorentzLieAlgebra R) = 0 ∧
    (⁅basis R 2, basis R 2⁆ : LorentzLieAlgebra R) = 0 ∧
    (⁅basis R 3, basis R 3⁆ : LorentzLieAlgebra R) = 0 ∧
    (⁅basis R 4, basis R 4⁆ : LorentzLieAlgebra R) = 0 ∧
    (⁅basis R 5, basis R 5⁆ : LorentzLieAlgebra R) = 0 :=
  ⟨lie_self _, lie_self _, lie_self _, lie_self _, lie_self _, lie_self _⟩

/-- Over a nonzero commutative ring, `so(1,3)_R` is not nilpotent: `[J_1, [J_1, J_2]] = -J_2`. -/
theorem not_isNilpotentLie (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsNilpotentLie (LorentzLieAlgebra R) := by
  refine not_isNilpotentLie_of_lie_lie (basis R 0) (basis R 1) ((basis R).ne_zero 1) ?_
  rw [lie_01, lie_02]

/-- The tactic for identities between linear combinations of brackets of basis elements. -/
local macro "lorentz_lin" : tactic =>
  `(tactic| (
    simp only [lie_add, add_lie, lie_sub, sub_lie, lie_neg, neg_lie, lie_smul, smul_lie,
      lie_01, lie_02, lie_03, lie_04, lie_05, lie_10, lie_12, lie_13, lie_14, lie_15,
      lie_20, lie_21, lie_23, lie_24, lie_25, lie_30, lie_31, lie_32, lie_34, lie_35,
      lie_40, lie_41, lie_42, lie_43, lie_45, lie_50, lie_51, lie_52, lie_53, lie_54, lie_self,
      smul_zero, smul_neg, neg_zero, add_zero, zero_add]
    module))

/-- The part of `x` along `J_1` and `K_1`: `x + [J_1, [J_1, x]] = x_1 J_1 + x_4 K_1` (indices from
`1`). -/
private theorem proj_0 (x : LorentzLieAlgebra R) :
    x + ⁅basis R 0, ⁅basis R 0, x⁆⁆ = x 0 • basis R 0 + x 3 • basis R 3 := by
  conv_lhs => rw [eq_sum x]
  simp only [Fin.sum_univ_six]
  lorentz_lin

/-- The part of `x` along `J_2` and `K_2`. -/
private theorem proj_1 (x : LorentzLieAlgebra R) :
    x + ⁅basis R 1, ⁅basis R 1, x⁆⁆ = x 1 • basis R 1 + x 4 • basis R 4 := by
  conv_lhs => rw [eq_sum x]
  simp only [Fin.sum_univ_six]
  lorentz_lin

/-- The part of `x` along `J_3` and `K_3`. -/
private theorem proj_2 (x : LorentzLieAlgebra R) :
    x + ⁅basis R 2, ⁅basis R 2, x⁆⁆ = x 2 • basis R 2 + x 5 • basis R 5 := by
  conv_lhs => rw [eq_sum x]
  simp only [Fin.sum_univ_six]
  lorentz_lin

/-- The facts about one cyclic permutation `(a, b, c)` of `(1, 2, 3)` that the proofs of
semisimplicity and simplicity use, for the rotations `J_a = e_a`, `J_b = e_b`, `J_c = e_c` and the
boosts `K_a = e_{a'}`, `K_b = e_{b'}`, `K_c = e_{c'}`. -/
private structure Cyclic (R : Type*) [CommRing R] (a a' b b' c c' : Fin 6) : Prop where
  proj : ∀ x : LorentzLieAlgebra R,
    x + ⁅basis R a, ⁅basis R a, x⁆⁆ = x a • basis R a + x a' • basis R a'
  lie_J : ∀ α β : R, ⁅basis R b, α • basis R a + β • basis R a'⁆ =
    -(α • basis R c + β • basis R c')
  lie_K : ∀ α β : R, ⁅basis R b', α • basis R a + β • basis R a'⁆ =
    β • basis R c - α • basis R c'
  lie_lie : ∀ α β : R, ⁅α • basis R a + β • basis R a', -(α • basis R c + β • basis R c')⁆ =
    (α * α - β * β) • basis R b + (2 * α * β) • basis R b'
  coord_b : ∀ α β : R, (α • basis R b + β • basis R b' : LorentzLieAlgebra R) b = α
  coord_b' : ∀ α β : R, (α • basis R b + β • basis R b' : LorentzLieAlgebra R) b' = β

/-- The cyclic permutation `(1, 2, 3)`. -/
private theorem cyclic_0 : Cyclic R 0 3 1 4 2 5 :=
  ⟨proj_0, fun α β => by lorentz_lin, fun α β => by lorentz_lin, fun α β => by lorentz_lin,
    fun α β => by simp [basis_apply'], fun α β => by simp [basis_apply']⟩

/-- The cyclic permutation `(2, 3, 1)`. -/
private theorem cyclic_1 : Cyclic R 1 4 2 5 0 3 :=
  ⟨proj_1, fun α β => by lorentz_lin, fun α β => by lorentz_lin, fun α β => by lorentz_lin,
    fun α β => by simp [basis_apply'], fun α β => by simp [basis_apply']⟩

/-- The cyclic permutation `(3, 1, 2)`. -/
private theorem cyclic_2 : Cyclic R 2 5 0 3 1 4 :=
  ⟨proj_2, fun α β => by lorentz_lin, fun α β => by lorentz_lin, fun α β => by lorentz_lin,
    fun α β => by simp [basis_apply'], fun α β => by simp [basis_apply']⟩

/-- In an ideal whose elements have zero brackets with each other, over a field in which `2 ≠ 0`,
every element `x` has `x_a = x_{a'} = 0` for each cyclic permutation. -/
private theorem coord_eq_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a a' b b' c c' : Fin 6} (hc : Cyclic F a a' b b' c c') (I : LieIdeal F (LorentzLieAlgebra F))
    (habel : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) {x : LorentzLieAlgebra F} (hx : x ∈ I) :
    x a = 0 ∧ x a' = 0 := by
  set α := x a
  set β := x a'
  have hu : α • basis F a + β • basis F a' ∈ I := by
    rw [← hc.proj]
    exact I.add_mem hx (I.lie_mem (I.lie_mem hx))
  have hw := I.lie_mem (x := basis F b) hu
  rw [hc.lie_J] at hw
  have h0 := habel _ hu _ hw
  rw [hc.lie_lie] at h0
  have c1 := hc.coord_b (α * α - β * β) (2 * α * β)
  have c2 := hc.coord_b' (α * α - β * β) (2 * α * β)
  rw [h0, StructAlg.zero_apply] at c1 c2
  have hab : α * β = 0 := by
    have : 2 * (α * β) = 0 := by rw [← mul_assoc]; exact c2.symm
    exact (mul_eq_zero.mp this).resolve_left h2
  have hsq : α * α = β * β := sub_eq_zero.mp c1.symm
  rcases mul_eq_zero.mp hab with h | h
  · rw [h, zero_mul] at hsq
    exact ⟨h, mul_self_eq_zero.mp hsq.symm⟩
  · rw [h, mul_zero] at hsq
    exact ⟨mul_self_eq_zero.mp hsq, h⟩

/-- Over a field in which `2 ≠ 0`, `so(1,3)_F` is semisimple: an ideal whose elements have zero
brackets with each other is zero. -/
theorem isSemisimpleLie (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    IsSemisimpleLie F (LorentzLieAlgebra F) := by
  refine isSemisimpleLie_of_abelian fun I habel x hx => ?_
  have h0 := coord_eq_zero h2 cyclic_0 I habel hx
  have h1 := coord_eq_zero h2 cyclic_1 I habel hx
  have h2 := coord_eq_zero h2 cyclic_2 I habel hx
  refine StructAlg.ext fun k => ?_
  fin_cases k
  exacts [h0.1, h1.1, h2.1, h0.2, h1.2, h2.2]

/-- Over a field, an ideal containing `J_1`, `J_2`, and `J_3` contains every basis element. -/
private theorem basis_mem_of_J {F : Type*} [Field F] (I : LieIdeal F (LorentzLieAlgebra F))
    (h0 : basis F 0 ∈ I) (h1 : basis F 1 ∈ I) (h2 : basis F 2 ∈ I) (k : Fin 6) :
    basis F k ∈ I := by
  have h3 : basis F 3 ∈ I := by have := I.lie_mem (x := basis F 4) h2; rwa [lie_42] at this
  have h4 : basis F 4 ∈ I := by have := I.lie_mem (x := basis F 5) h0; rwa [lie_50] at this
  have h5 : basis F 5 ∈ I := by have := I.lie_mem (x := basis F 3) h1; rwa [lie_31] at this
  fin_cases k <;> assumption

/-- The negative of an element of an ideal is in the ideal. -/
private theorem mem_of_neg_mem {F : Type*} [Field F] (I : LieIdeal F (LorentzLieAlgebra F))
    {v : LorentzLieAlgebra F} (hv : -v ∈ I) : v ∈ I := by
  simpa using I.neg_mem hv

/-- Over a field, an ideal containing `J_1` contains every basis element. -/
private theorem basis_mem_of_J0 {F : Type*} [Field F] (I : LieIdeal F (LorentzLieAlgebra F))
    (hc : basis F 0 ∈ I) (k : Fin 6) : basis F k ∈ I :=
  basis_mem_of_J I hc (by have := I.lie_mem (x := basis F 2) hc; rwa [lie_20] at this)
    (by have := I.lie_mem (x := basis F 1) hc; rw [lie_10] at this; exact mem_of_neg_mem I this) k

/-- Over a field, an ideal containing `J_2` contains every basis element. -/
private theorem basis_mem_of_J1 {F : Type*} [Field F] (I : LieIdeal F (LorentzLieAlgebra F))
    (hc : basis F 1 ∈ I) (k : Fin 6) : basis F k ∈ I :=
  basis_mem_of_J I
    (by have := I.lie_mem (x := basis F 2) hc; rw [lie_21] at this; exact mem_of_neg_mem I this) hc
    (by have := I.lie_mem (x := basis F 0) hc; rwa [lie_01] at this) k

/-- Over a field, an ideal containing `J_3` contains every basis element. -/
private theorem basis_mem_of_J2 {F : Type*} [Field F] (I : LieIdeal F (LorentzLieAlgebra F))
    (hc : basis F 2 ∈ I) (k : Fin 6) : basis F k ∈ I :=
  basis_mem_of_J I (by have := I.lie_mem (x := basis F 1) hc; rwa [lie_12] at this)
    (by have := I.lie_mem (x := basis F 0) hc; rw [lie_02] at this; exact mem_of_neg_mem I this)
    hc k

/-- Over a field in which `-1` is not a square, an ideal with an element `x` with `x_a ≠ 0` or
`x_{a'} ≠ 0` for a cyclic permutation contains `J_c`. -/
private theorem mem_of_coord_ne_zero {F : Type*} [Field F] (h : ∀ t : F, t * t ≠ -1)
    {a a' b b' c c' : Fin 6} (hc : Cyclic F a a' b b' c c') (I : LieIdeal F (LorentzLieAlgebra F))
    {x : LorentzLieAlgebra F} (hx : x ∈ I) (hx0 : x a ≠ 0 ∨ x a' ≠ 0) : basis F c ∈ I := by
  set α := x a
  set β := x a'
  have hu : α • basis F a + β • basis F a' ∈ I := by
    rw [← hc.proj]
    exact I.add_mem hx (I.lie_mem (I.lie_mem hx))
  have hw := I.lie_mem (x := basis F b) hu
  have hw' := I.lie_mem (x := basis F b') hu
  rw [hc.lie_J] at hw
  rw [hc.lie_K] at hw'
  have hsum : (α * α + β * β) • basis F c ∈ I := by
    have key : (α * α + β * β) • basis F c = (-α) • -(α • basis F c + β • basis F c') +
        β • (β • basis F c - α • basis F c') := by module
    rw [key]
    exact I.add_mem (I.smul_mem (-α) hw) (I.smul_mem β hw')
  have hne : α * α + β * β ≠ 0 := by
    intro h0
    by_cases hb : β = 0
    · rw [hb, mul_zero, add_zero] at h0
      rcases hx0 with ha | ha
      · exact ha (mul_self_eq_zero.mp h0)
      · exact ha hb
    · apply h (α / β)
      field_simp
      linear_combination h0
  exact lieIdeal_mem_of_smul_mem I hne hsum

/-- Over a field in which `-1` is not a square, such as `ℝ`, `so(1,3)_F` is simple: its bracket is
not zero, and its only ideals are `0` and `so(1,3)_F`. -/
theorem isSimpleLie (F : Type*) [Field F] (h : ∀ a : F, a * a ≠ -1) :
    IsSimpleLie F (LorentzLieAlgebra F) := by
  refine isSimpleLie_of_mem ⟨basis F 0, basis F 1, by
    rw [lie_01]; exact (basis F).ne_zero 2⟩ fun I x hx hx0 => ?_
  have hne : x 0 ≠ 0 ∨ x 3 ≠ 0 ∨ x 1 ≠ 0 ∨ x 4 ≠ 0 ∨ x 2 ≠ 0 ∨ x 5 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hx0
    refine StructAlg.ext fun k => ?_
    fin_cases k
    exacts [hc.1, hc.2.2.1, hc.2.2.2.2.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.2]
  refine lieIdeal_eq_top_of_basis (basis F) I fun k => ?_
  rcases hne with h0 | h0 | h0 | h0 | h0 | h0
  · exact basis_mem_of_J2 I (mem_of_coord_ne_zero h cyclic_0 I hx (Or.inl h0)) k
  · exact basis_mem_of_J2 I (mem_of_coord_ne_zero h cyclic_0 I hx (Or.inr h0)) k
  · exact basis_mem_of_J0 I (mem_of_coord_ne_zero h cyclic_1 I hx (Or.inl h0)) k
  · exact basis_mem_of_J0 I (mem_of_coord_ne_zero h cyclic_1 I hx (Or.inr h0)) k
  · exact basis_mem_of_J1 I (mem_of_coord_ne_zero h cyclic_2 I hx (Or.inl h0)) k
  · exact basis_mem_of_J1 I (mem_of_coord_ne_zero h cyclic_2 I hx (Or.inr h0)) k

/-- For `i` with `i^2 = -1`, the elements `x` with `x_{a+3} = i x_a` for `a = 1, 2, 3`, the span of
`J_a + i K_a`: an ideal. -/
def selfDualIdeal (R : Type*) [CommRing R] (i : R) (hi : i * i = -1) :
    LieIdeal R (LorentzLieAlgebra R) where
  carrier := {x | x 3 = i * x 0 ∧ x 4 = i * x 1 ∧ x 5 = i * x 2}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, StructAlg.add_apply] at hx hy ⊢
    exact ⟨by linear_combination hx.1 + hy.1, by linear_combination hx.2.1 + hy.2.1,
      by linear_combination hx.2.2 + hy.2.2⟩
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, StructAlg.smul_apply] at hx ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [hx.1]; ring
    · rw [hx.2.1]; ring
    · rw [hx.2.2]; ring
  lie_mem := fun {y x} hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨h3, h4, h5⟩ := hx
    simp only [lie_apply, Fin.sum_univ_six]
    simp [tensor, component, So3LieAlgebra.tensor, h3, h4, h5]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-x 1 * y 5 + x 2 * y 4) * hi
    · linear_combination (x 0 * y 5 - x 2 * y 3) * hi
    · linear_combination (-x 0 * y 4 + x 1 * y 3) * hi

/-- Over every commutative ring with an element `i` such that `i^2 = -1`, such as `ℂ`, `so(1,3)_R`
is not simple. Over a nonzero ring the span of the `J_a + i K_a` is an ideal other than `0` and
`so(1,3)_R`, and over the zero ring the bracket vanishes. -/
theorem not_isSimpleLie (R : Type*) [CommRing R] (i : R) (hi : i * i = -1) :
    ¬ IsSimpleLie R (LorentzLieAlgebra R) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact not_isSimpleLie_of_lie_eq_zero fun x y => StructAlg.ext fun k => Subsingleton.elim _ _
  · have hi0 : i ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hi
      exact zero_ne_one (neg_eq_zero.mp hi.symm).symm
    refine not_isSimpleLie_of_ideal (selfDualIdeal R i hi) (fun h => ?_) (fun h => ?_)
    · have hmem : basis R 0 + i • basis R 3 ∈ selfDualIdeal R i hi := by
        show _ ∧ _ ∧ _
        simp [basis_apply']
      rw [h, LieSubmodule.mem_bot] at hmem
      have := congrFun hmem 0
      simp [basis_apply'] at this
    · have h0 : basis R 0 ∈ selfDualIdeal R i hi := h ▸ LieSubmodule.mem_top _
      have := h0.1
      simp [basis_apply'] at this
      exact hi0 this.symm

end LorentzLieAlgebra

end Catalogue
