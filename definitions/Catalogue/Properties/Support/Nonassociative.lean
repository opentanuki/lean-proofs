import Catalogue.Properties.Transfer

/-! Helpers for the properties of the nonassociative algebras: the Jordan algebras and
superalgebras, the axial, Norton, and genetic algebras, the Leibniz, Zinbiel, and pre-Lie algebras,
the quandle algebras, and the standalone algebras of the same share.

* In a field in which `2` is invertible, `1/2 + 1/2 = 1` (`inv_two_add_inv_two`).
* The coordinates of `x e_k` are `∑ m, T m k l * x_m` (`mul_basis_apply`), and those of `e_i x`
  are `∑ m, T i m l * x_m` (`basis_mul_apply`).
* An element `u = ∑ i, u_i e_i` of `StructAlg R T` is a two-sided identity when
  `∑ i, u_i T i j k` and `∑ i, u_i T j i k` are `1` for `j = k` and `0` otherwise
  (`isUnital_of_tensor_sum`).
* Commutativity and associativity of `StructAlg R T` fail as soon as one equation between the
  structure constants fails (`not_isCommutative_of_tensor`, `not_isAssociative_of_tensor`), and
  anticommutativity fails as soon as a basis element has a nonzero square
  (`not_isAnticommutative_of_tensor`).
* The symmetrized product `x ∘ y := c (xy + yx)` of an associative algebra satisfies the Jordan
  identity for every scalar `c`, so an algebra with an injective map `f` into an associative
  algebra with `f(xy) = c (f(x) f(y) + f(y) f(x))` has the property `jordan`
  (`isJordan_of_symmetrized`). -/

namespace Catalogue.Properties.Nonassoc

open OpenTanuki Finset Properties

/-! ### Halves -/

/-- In a field in which `2` is invertible, `1/2 + 1/2 = 1`. -/
theorem inv_two_add_inv_two (F : Type*) [Field F] [Invertible (2 : F)] : (2 : F)⁻¹ + 2⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ (Invertible.ne_zero 2)]

/-! ### Algebras given by structure constants -/

section StructAlg

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The element `u = ∑ i, u_i e_i` of `StructAlg R T` is a two-sided identity, so that the algebra
is unital, when `∑ i, u_i T i j k` and `∑ i, u_i T j i k` are `1` for `j = k` and `0`
otherwise. -/
theorem isUnital_of_tensor_sum (u : Fin d → R)
    (hl : ∀ j k, ∑ i, u i * T i j k = if j = k then 1 else 0)
    (hr : ∀ j k, ∑ i, u i * T j i k = if j = k then 1 else 0) :
    Properties.IsUnital (StructAlg R T) := by
  refine ⟨⟨StructAlg.equivFun.symm u, fun x =>
    ⟨StructAlg.ext fun k => ?_, StructAlg.ext fun k => ?_⟩⟩⟩
  · rw [StructAlg.mul_apply, Finset.sum_comm]
    simp only [StructAlg.equivFun_symm_apply]
    calc ∑ j, ∑ i, T i j k * u i * x j = ∑ j, (∑ i, u i * T i j k) * x j :=
          sum_congr rfl fun j _ => by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ = x k := by
          simp only [hl, ite_mul, one_mul, zero_mul]
          exact Fintype.sum_ite_eq' k fun j => x j
  · rw [StructAlg.mul_apply]
    simp only [StructAlg.equivFun_symm_apply]
    calc ∑ j, ∑ i, T j i k * x j * u i = ∑ j, (∑ i, u i * T j i k) * x j :=
          sum_congr rfl fun j _ => by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ = x k := by
          simp only [hr, ite_mul, one_mul, zero_mul]
          exact Fintype.sum_ite_eq' k fun j => x j

/-- The coordinates of `x e_k` are `(x e_k)_l = ∑ m, T m k l * x_m`. -/
theorem mul_basis_apply (x : StructAlg R T) (k l : Fin d) :
    (x * (StructAlg.basis k : StructAlg R T)) l = ∑ m, T m k l * x m := by
  rw [StructAlg.mul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single k (fun b _ hb => by rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hb),
    mul_zero]) (fun h => absurd (mem_univ k) h), StructAlg.basis_apply, ite_eq_left rfl, mul_one,
    mul_comm]

/-- The coordinates of `e_i x` are `(e_i x)_l = ∑ m, T i m l * x_m`. -/
theorem basis_mul_apply (i : Fin d) (x : StructAlg R T) (l : Fin d) :
    ((StructAlg.basis i : StructAlg R T) * x) l = ∑ m, T i m l * x m := by
  rw [StructAlg.mul_apply, sum_eq_single i (fun a _ ha => sum_eq_zero fun b _ => by
    rw [StructAlg.basis_apply, ite_eq_right (Ne.symm ha), mul_zero, zero_mul])
    (fun h => absurd (mem_univ i) h)]
  refine sum_congr rfl fun m _ => ?_
  rw [StructAlg.basis_apply, ite_eq_left rfl, mul_one]

/-- `StructAlg R T` is not commutative when `T i j k ≠ T j i k` for some `i`, `j`, and `k`. -/
theorem not_isCommutative_of_tensor (i j k : Fin d) (h : T i j k ≠ T j i k) :
    ¬IsCommutative (StructAlg R T) :=
  fun hc => h (StructAlg.isCommutative_iff_tensor.1 hc i j k)

/-- `StructAlg R T` is not associative when the associativity equation
`∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l` fails for some `i`, `j`, `k`, and `l`, that is,
when `((e_i e_j) e_k)_l ≠ (e_i (e_j e_k))_l`. -/
theorem not_isAssociative_of_tensor (i j k l : Fin d)
    (h : ∑ m, T i j m * T m k l ≠ ∑ m, T j k m * T i m l) :
    ¬IsAssociative (StructAlg R T) :=
  fun ha => h (StructAlg.isAssociative_iff_tensor.1 ha i j k l)

/-- `StructAlg R T` is not anticommutative when some basis element has a nonzero square,
`T i i k ≠ 0`. -/
theorem not_isAnticommutative_of_tensor (i k : Fin d) (h : T i i k ≠ 0) :
    ¬IsAnticommutative (StructAlg R T) :=
  fun ha => h ((StructAlg.isAnticommutative_iff_tensor.1 ha).1 i k)

end StructAlg

/-! ### Symmetrized products -/

/-- Let `A` be an associative algebra over a commutative ring `S`, let `c ∈ S`, and let `f : B → A`
be an injective map with `f(xy) = c (f(x) f(y) + f(y) f(x))`. Then `B` has the property `jordan`:
the product of `B` is commutative and satisfies the Jordan identity `(xy)(xx) = x(y(xx))`. Both
sides of the identity are carried by `f` to `2c^3 (aba^2 + ba^3 + a^3b + a^2ba)` for `a := f(x)` and
`b := f(y)`, whatever `c` is. -/
theorem isJordan_of_symmetrized {S A B : Type*} [CommRing S] [Ring A] [Module S A]
    [IsScalarTower S A A] [SMulCommClass S A A] [Mul B] (c : S) (f : B → A)
    (hf : Function.Injective f) (hmul : ∀ x y, f (x * y) = c • (f x * f y + f y * f x)) :
    IsJordan B := by
  refine ⟨fun x y => hf (by rw [hmul, hmul, add_comm]), fun x y => hf ?_⟩
  simp only [hmul, smul_mul_assoc, mul_smul_comm, smul_add, mul_add, add_mul, smul_smul, mul_assoc]
  module

end Catalogue.Properties.Nonassoc
