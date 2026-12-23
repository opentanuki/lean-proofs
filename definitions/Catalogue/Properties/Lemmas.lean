import Catalogue.Properties.Basic
import Catalogue.Support.Hypercomplex
import Mathlib.Algebra.Ring.IsFormallyReal

/-! Lemmas about the properties of `Catalogue.Properties.Basic` that the proofs for every family
can use.

* `isCommutative_iff` and `isAssociative_iff` restate commutativity and associativity as
  identities.
* Commutativity, associativity, and alternativity pass to subalgebras: they pass from `A` to `B`
  along every injective map `f : B → A` with `f(xy) = f(x) f(y)` (`IsCommutative.of_injective`,
  `IsAssociative.of_injective`, `IsAlternative.of_injective`).
* A division algebra has no zero divisors
  (`IsDivisionAlgebra.eq_zero_or_eq_zero_of_mul_eq_zero`).
* For an algebra over a commutative ring with a basis `b`, commutativity, associativity, and
  alternativity follow from identities between products of basis elements
  (`isCommutative_of_basis`, `isAssociative_of_basis`, `isAlternative_of_basis`).
* In a formally real commutative ring, a sum of squares vanishes only when each term does
  (`eq_zero_of_sum_sq_eq_zero`). -/

namespace Catalogue.Properties

open Finset Module

/-! ### Identities and subalgebras -/

section Transfer

variable {A B : Type*}

/-- Commutativity is the identity `xy = yx`. -/
theorem isCommutative_iff [Mul A] : IsCommutative A ↔ ∀ x y : A, x * y = y * x := by
  unfold IsCommutative
  exact isMulCommutative_iff

/-- Associativity is the identity `(xy)z = x(yz)`. -/
theorem isAssociative_iff [Mul A] : IsAssociative A ↔ ∀ x y z : A, x * y * z = x * (y * z) := by
  unfold IsAssociative
  exact ⟨fun h => h.assoc, fun h => ⟨h⟩⟩

/-- Commutativity passes along an injective multiplicative map `f : B → A`. -/
theorem IsCommutative.of_injective [Mul A] [Mul B] {f : B → A} (hf : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x * f y) (h : IsCommutative A) : IsCommutative B := by
  rw [isCommutative_iff] at h ⊢
  exact fun x y => hf (by rw [hmul, hmul, h])

/-- Associativity passes along an injective multiplicative map `f : B → A`. -/
theorem IsAssociative.of_injective [Mul A] [Mul B] {f : B → A} (hf : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x * f y) (h : IsAssociative A) : IsAssociative B := by
  rw [isAssociative_iff] at h ⊢
  exact fun x y z => hf (by simp only [hmul, h])

/-- Alternativity passes along an injective multiplicative map `f : B → A`. -/
theorem IsAlternative.of_injective [Mul A] [Mul B] {f : B → A} (hf : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x * f y) (h : IsAlternative A) : IsAlternative B := by
  unfold IsAlternative at h ⊢
  exact fun x y => ⟨hf (by simp only [hmul, (h (f x) (f y)).1]),
    hf (by simp only [hmul, (h (f x) (f y)).2])⟩

/-- A division algebra has no zero divisors: `ab = 0` forces `a = 0` or `b = 0`. -/
theorem IsDivisionAlgebra.eq_zero_or_eq_zero_of_mul_eq_zero [MulZeroClass A]
    (h : IsDivisionAlgebra A) {a b : A} (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  obtain ⟨-, hdiv⟩ := h
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr ((hdiv a ha).1.1 (show a * b = a * 0 by rw [hab, mul_zero]))

end Transfer

/-! ### Identities on a basis -/

section Basis

variable {R A ι : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- In a module over a commutative ring, `∑ i, c_i ∑ j, c_j v_ij = 0` when `v_ii = 0` and
`v_ij + v_ji = 0` for all `i` and `j`. -/
private theorem sum_smul_sum_smul_eq_zero {M : Type*} [Fintype ι] [AddCommGroup M] [Module R M]
    (c : ι → R) (v : ι → ι → M) (hd : ∀ i, v i i = 0) (ho : ∀ i j, v i j + v j i = 0) :
    ∑ i, c i • ∑ j, c j • v i j = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp => ?_)
    (fun p _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun p _ => rfl)
  · dsimp only
    rw [mul_comm (c p.2), ← smul_add, ho, smul_zero]
  · intro hp'
    apply hp
    have h12 : p.2 = p.1 := congrArg Prod.fst hp'
    rw [h12, hd, smul_zero]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
/-- A bilinear map `G` expands in a finite basis `b` as
`G(x, x') = ∑ i, x_i ∑ j, x'_j G(e_i, e_j)`, where `x_i` and `x'_j` are coordinates in `b`. -/
private theorem bilin_expand [Fintype ι] (b : Basis ι R A) {M : Type*} [AddCommGroup M]
    [Module R M] (G : A →ₗ[R] A →ₗ[R] M) (x x' : A) :
    G x x' = ∑ i, b.repr x i • ∑ j, b.repr x' j • G (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  congr 1
  conv_lhs => rw [← b.sum_repr x']
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

/-- An algebra is commutative when its basis elements commute. -/
theorem isCommutative_of_basis (b : Basis ι R A) (h : ∀ i j, b i * b j = b j * b i) :
    IsCommutative A := by
  let C : A →ₗ[R] A →ₗ[R] A := LinearMap.mul R A - (LinearMap.mul R A).flip
  have hC : ∀ u v, C u v = u * v - v * u := fun u v => by
    simp only [C, LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply]
  have h0 : C = 0 := b.ext fun i => b.ext fun j => by
    rw [hC, h i j, sub_self, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [isCommutative_iff]
  intro x y
  rw [← sub_eq_zero, ← hC, h0, LinearMap.zero_apply, LinearMap.zero_apply]

/-- An algebra is associative when its basis elements associate. -/
theorem isAssociative_of_basis (b : Basis ι R A)
    (h : ∀ i j k, b i * b j * b k = b i * (b j * b k)) : IsAssociative A := by
  have h0 : Hypercomplex.associatorMap R A = 0 := b.ext fun i => b.ext fun j => b.ext fun k => by
    rw [Hypercomplex.associatorMap_apply, h i j k, sub_self, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply]
  rw [isAssociative_iff]
  intro x y z
  have hxyz : Hypercomplex.associatorMap R A x y z = 0 := by
    rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  rwa [Hypercomplex.associatorMap_apply, sub_eq_zero] at hxyz

/-- An algebra with a finite basis is alternative when the associator `(x, y, z) ↦ (xy)z - x(yz)`
vanishes on basis elements `(e_i, e_i, e_k)` and `(e_k, e_i, e_i)` and changes sign when the
basis elements in its first two or in its last two arguments are exchanged. -/
theorem isAlternative_of_basis [Fintype ι] (b : Basis ι R A)
    (hl : ∀ i k, b i * (b i * b k) = b i * b i * b k)
    (hl' : ∀ i j k, b i * (b j * b k) + b j * (b i * b k) = b i * b j * b k + b j * b i * b k)
    (hr : ∀ i k, b k * b i * b i = b k * (b i * b i))
    (hr' : ∀ i j k, b k * b i * b j + b k * b j * b i = b k * (b i * b j) + b k * (b j * b i)) :
    IsAlternative A := by
  let F := Hypercomplex.associatorMap R A
  have hF : ∀ u v w, F u v w = u * v * w - u * (v * w) := Hypercomplex.associatorMap_apply
  have ld : ∀ i y, F (b i) (b i) y = 0 := by
    intro i y
    rw [hF, ← b.sum_repr y]
    simp only [Finset.mul_sum, mul_smul_comm, hl i, sub_self]
  have lo : ∀ i j y, F (b i) (b j) y + F (b j) (b i) y = 0 := by
    intro i j y
    rw [hF, hF, ← b.sum_repr y]
    simp only [Finset.mul_sum, mul_smul_comm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← smul_sub, ← smul_sub, ← smul_add, sub_add_sub_comm, ← hl' i j k, sub_self, smul_zero]
  have rd : ∀ i y, F y (b i) (b i) = 0 := by
    intro i y
    rw [hF, ← b.sum_repr y]
    simp only [Finset.sum_mul, smul_mul_assoc, hr i, sub_self]
  have ro : ∀ i j y, F y (b i) (b j) + F y (b j) (b i) = 0 := by
    intro i j y
    rw [hF, hF, ← b.sum_repr y]
    simp only [Finset.sum_mul, smul_mul_assoc]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← smul_sub, ← smul_sub, ← smul_add, sub_add_sub_comm, hr' i j k, sub_self, smul_zero]
  have left : ∀ x y, F x x y = 0 := by
    intro x y
    rw [bilin_expand b F x x]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_smul_sum_smul_eq_zero (fun i => b.repr x i) (fun i j => F (b i) (b j) y)
      (fun i => ld i y) (fun i j => lo i j y)
  have right : ∀ x y, F y x x = 0 := by
    intro x y
    rw [bilin_expand b (F y) x x]
    exact sum_smul_sum_smul_eq_zero (fun i => b.repr x i) (fun i j => F y (b i) (b j))
      (fun i => rd i y) (fun i j => ro i j y)
  intro x y
  have hl0 := left x y
  have hr0 := right x y
  rw [hF, sub_eq_zero] at hl0 hr0
  exact ⟨hl0.symm, hr0⟩

end Basis

/-! ### Sums of squares -/

/-- In a formally real commutative ring, `∑ i, a_i^2 = 0` forces every `a_j` to vanish. -/
theorem eq_zero_of_sum_sq_eq_zero {R ι : Type*} [CommRing R] [IsFormallyReal R] [Fintype ι]
    {a : ι → R} (h : ∑ i, a i ^ 2 = 0) (j : ι) : a j = 0 := by
  classical
  have hs := Finset.add_sum_erase Finset.univ (fun i => a i ^ 2) (Finset.mem_univ j)
  rw [h] at hs
  have h1 : IsSumSq (a j ^ 2) := by
    rw [sq]
    exact IsSumSq.mul_self (a j)
  have h2 : IsSumSq (∑ i ∈ Finset.univ.erase j, a i ^ 2) := IsSumSq.sum_sq _ _
  have hj : a j ^ 2 = 0 := IsFormallyReal.eq_zero_of_add_right h1 h2 hs
  exact IsNilpotent.eq_zero ⟨2, hj⟩

end Catalogue.Properties
