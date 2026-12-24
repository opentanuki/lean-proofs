import Catalogue.Properties.Basic
import Catalogue.Support.Hypercomplex
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleRing.Field

/-! Lemmas about the properties of `Catalogue.Properties.Basic` that the proofs for every family
can use. The transfer of the properties along embeddings and isomorphisms is in
`Catalogue.Properties.Transfer`, which imports this module.

* `isCommutative_iff` and `isAssociative_iff` restate commutativity and associativity as
  identities.
* Commutativity, associativity, and alternativity pass to subalgebras: they pass from `A` to `B`
  along every injective map `f : B → A` with `f(xy) = f(x) f(y)` (`IsCommutative.of_injective`,
  `IsAssociative.of_injective`, `IsAlternative.of_injective`).
* A division algebra has no zero divisors
  (`IsDivisionAlgebra.eq_zero_or_eq_zero_of_mul_eq_zero`).
* Some properties imply others: an associative algebra is alternative and flexible
  (`IsAssociative.isAlternative`, `IsAssociative.isFlexible`), a field is simple
  (`IsField.isSimple`), a simple Lie algebra is semisimple (`IsSimpleLie.isSemisimpleLie`), and a
  Lie algebra whose bracket is a nilpotent product is nilpotent
  (`IsNilpotentAlgebra.isNilpotentLie`).
* The property `lie` is equivalent to `xx = 0` together with the Leibniz form
  `x(yz) = (xy)z + y(xz)` of the Jacobi identity, which `StructAlg.lieRing` takes (`IsLie.leibniz`,
  `isLie_of_leibniz`).
* An algebra is power-associative when each element lies in a subset closed under the product on
  which the product is associative (`isPowerAssociative_of_subset`), in particular when it is
  associative (`IsAssociative.isPowerAssociative`), and a unital algebra in which every square is a
  linear combination of the element and the identity is power-associative
  (`isPowerAssociative_of_mul_self_eq`).
* For an algebra of finite dimension over a field, one of the two nondegeneracy conditions of the
  property `frobenius` implies the other (`isFrobenius_of_left`, `isFrobenius_of_right`).
* For an algebra over a commutative ring with a basis `b`, commutativity, associativity,
  alternativity, flexibility, anticommutativity, and the property `lie` follow from identities
  between products of basis elements (`isCommutative_of_basis`, `isAssociative_of_basis`,
  `isAlternative_of_basis`, `isFlexible_of_basis`, `isAnticommutative_of_basis`,
  `isLie_of_basis`).
* For `StructAlg R T`, commutativity, associativity, and anticommutativity are equations between
  the structure constants (`StructAlg.isCommutative_iff_tensor`,
  `StructAlg.isAssociative_iff_tensor`, `StructAlg.isAnticommutative_iff_tensor`), flexibility and
  the property `lie` follow from such equations (`StructAlg.isFlexible_of_tensor`,
  `StructAlg.isLie_of_tensor`), a basis element whose rows and columns of structure constants are
  identity matrices is an identity (`StructAlg.isUnital_of_tensor`), and the algebra is nilpotent
  when weights on the basis are not lowered by the product (`StructAlg.isNilpotentAlgebra_of_weight`).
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

/-! ### Relations between properties -/

section Relations

variable {A : Type*}

/-- An associative algebra is alternative. -/
theorem IsAssociative.isAlternative [Mul A] (h : IsAssociative A) : IsAlternative A := by
  rw [isAssociative_iff] at h
  exact fun x y => ⟨(h x x y).symm, h y x x⟩

/-- An associative algebra is flexible. -/
theorem IsAssociative.isFlexible [Mul A] (h : IsAssociative A) : IsFlexible A := by
  rw [isAssociative_iff] at h
  exact fun x y => h x y x

/-- A field is simple: its only ideals are `0` and itself. -/
theorem IsField.isSimple [CommRing A] (h : IsField A) : IsSimple A :=
  (isSimpleRing_iff_isField A).2 h

/-- A simple Lie algebra is semisimple. -/
theorem IsSimpleLie.isSemisimpleLie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h : IsSimpleLie R L) : IsSemisimpleLie R L := by
  have : LieAlgebra.IsSimple R L := h
  exact (inferInstance : LieAlgebra.HasTrivialRadical R L)

/-- A Lie ring `L` with a product equal to its bracket, `xy = [x, y]`, is a nilpotent Lie algebra
when the product is nilpotent. -/
theorem IsNilpotentAlgebra.isNilpotentLie {L : Type*} [LieRing L] [Mul L]
    (hmul : ∀ x y : L, x * y = ⁅x, y⁆) (h : IsNilpotentAlgebra L) : IsNilpotentLie L := by
  obtain ⟨n, hn, h0⟩ := h
  -- a product of `i + 1` elements lies in the `j`-th term of the upper central series when
  -- `i + j + 1 = n`
  have key : ∀ j i (y : L), i + j + 1 = n → IsProductOf Set.univ (i + 1) y →
      y ∈ (⊥ : LieSubmodule ℤ L L).ucs j := by
    intro j
    induction j with
    | zero =>
      intro i y hij hy
      rw [LieSubmodule.ucs_zero, LieSubmodule.mem_bot]
      exact h0 y (by rwa [← hij])
    | succ j ih =>
      intro i y hij hy
      rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
      intro x
      rw [← hmul]
      have hxy := IsProductOf.mul (IsProductOf.single (Set.mem_univ x)) hy
      rw [show 1 + (i + 1) = i + 1 + 1 by omega] at hxy
      exact ih (i + 1) (x * y) (by omega) hxy
  unfold IsNilpotentLie LieRing.IsNilpotent
  refine (LieModule.isNilpotent_iff_exists_ucs_eq_top ℤ).2 ⟨n - 1, ?_⟩
  rw [eq_top_iff]
  intro y _
  exact key (n - 1) 0 y (by omega) (IsProductOf.single (Set.mem_univ y))

/-- In an algebra with `xx = 0`, `yx = -(xy)`. -/
private theorem mul_swap_of_mul_self [NonUnitalNonAssocRing A] (h : ∀ x : A, x * x = 0)
    (x y : A) : y * x = -(x * y) := by
  have hxy := h (x + y)
  rw [add_mul, mul_add, mul_add, h x, h y, zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_right hxy

/-- The property `lie` gives the Leibniz form `x(yz) = (xy)z + y(xz)` of the Jacobi identity, which
`StructAlg.lieRing` takes. -/
theorem IsLie.leibniz [NonUnitalNonAssocRing A] (h : IsLie A) (x y z : A) :
    x * (y * z) = x * y * z + y * (x * z) := by
  rw [mul_swap_of_mul_self h.1 z (x * y), mul_swap_of_mul_self h.1 z x, mul_neg, ← sub_eq_zero]
  have e : x * (y * z) - (-(z * (x * y)) + -(y * (z * x))) =
      x * (y * z) + y * (z * x) + z * (x * y) := by abel
  rw [e]
  exact h.2 x y z

/-- An alternating product, `xx = 0`, that satisfies the Leibniz form `x(yz) = (xy)z + y(xz)` of
the Jacobi identity has the property `lie`. -/
theorem isLie_of_leibniz [NonUnitalNonAssocRing A] (hself : ∀ x : A, x * x = 0)
    (hleib : ∀ x y z : A, x * (y * z) = x * y * z + y * (x * z)) : IsLie A := by
  refine ⟨hself, fun x y z => ?_⟩
  rw [hleib x y z, mul_swap_of_mul_self hself z x, mul_swap_of_mul_self hself (x * y) z, mul_neg]
  abel

/-- `A` is power-associative when every element `x` lies in a subset `S` that is closed under the
product and on which the product is associative, such as an associative subalgebra containing
`x`. -/
theorem isPowerAssociative_of_subset [Mul A]
    (h : ∀ x : A, ∃ S : Set A, x ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b * c = a * (b * c)) :
    IsPowerAssociative A := by
  intro x n y z hy hz
  obtain ⟨S, hxS, hmul, hassoc⟩ := h x
  -- the left-normed powers `p k = x^(k + 1)`
  let p : ℕ → A := fun k => Nat.rec x (fun _ q => q * x) k
  have hpS : ∀ k, p (k + 1) = p k * x := fun k => rfl
  have pmem : ∀ k, p k ∈ S := by
    intro k
    induction k with
    | zero => exact hxS
    | succ k ih => rw [hpS]; exact hmul _ ih _ hxS
  have padd : ∀ i j, p i * p j = p (i + j + 1) := by
    intro i j
    induction j with
    | zero => rfl
    | succ j ih => rw [hpS j, ← hassoc _ (pmem i) _ (pmem j) _ hxS, ih]; rfl
  -- a product of `k` copies of `x` is `p (k - 1)`
  have key : ∀ k w, IsProductOf {x} k w → w = p (k - 1) ∧ 0 < k := by
    intro k w hw
    induction hw with
    | single hw => exact ⟨hw, Nat.one_pos⟩
    | @mul i j u v _ _ ihu ihv =>
      obtain ⟨rfl, hi⟩ := ihu
      obtain ⟨rfl, hj⟩ := ihv
      refine ⟨?_, by omega⟩
      rw [padd]
      exact congrArg p (show i - 1 + (j - 1) + 1 = i + j - 1 by omega)
  rw [(key n y hy).1, (key n z hz).1]

/-- An associative algebra is power-associative. -/
theorem IsAssociative.isPowerAssociative [Mul A] (h : IsAssociative A) : IsPowerAssociative A :=
  isPowerAssociative_of_subset fun x =>
    ⟨Set.univ, Set.mem_univ x, fun _ _ _ _ => Set.mem_univ _,
      fun a _ b _ c _ => isAssociative_iff.1 h a b c⟩

/-- A unital algebra `A` over `R`, with identity `e`, in which the square of every element `x` is
a linear combination `t x + s e`, as in every Cayley-Dickson algebra, is power-associative. -/
theorem isPowerAssociative_of_mul_self_eq {R : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (e : A)
    (he : ∀ x : A, e * x = x ∧ x * e = x) (h : ∀ x : A, ∃ t s : R, x * x = t • x + s • e) :
    IsPowerAssociative A := by
  refine isPowerAssociative_of_subset fun x => ?_
  obtain ⟨t, s, hx⟩ := h x
  -- the elements `a e + b x` multiply as in `R[X] / (X^2 - tX - s)`
  have hprod : ∀ a b c d : R, (a • e + b • x) * (c • e + d • x) =
      (a * c + b * d * s) • e + (a * d + b * c + b * d * t) • x := by
    intro a b c d
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (he e).1, (he x).1, (he x).2, hx,
      smul_add, smul_smul]
    module
  refine ⟨{y | ∃ a b : R, y = a • e + b • x}, ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩,
    ?_, ?_⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, hprod a b c d⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨f, g, rfl⟩
    simp only [hprod]
    module

end Relations

/-! ### Frobenius algebras -/

section Frobenius

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A]
  [SMulCommClass F A A] [FiniteDimensional F A]

/-- For an algebra `A` of finite dimension over a field `F`, the bilinear form `(a, b) ↦ φ(ab)` of a
linear form `φ` is nondegenerate as soon as `φ(ab) = 0` for every `b` forces `a = 0`, so that `A`
is then Frobenius. -/
theorem isFrobenius_of_left (φ : A →ₗ[F] F) (h : ∀ a : A, (∀ b : A, φ (a * b) = 0) → a = 0) :
    IsFrobenius F A := by
  let Φ : A →ₗ[F] Module.Dual F A := (LinearMap.mul F A).compr₂ φ
  have hΦ : ∀ a b, Φ a b = φ (a * b) := fun a b => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact h a fun b => by rw [← hΦ, ha, LinearMap.zero_apply]
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj
  refine ⟨inferInstance, φ, h, fun b hb => (Module.forall_dual_apply_eq_zero_iff F b).1 fun ψ => ?_⟩
  obtain ⟨a, rfl⟩ := hsurj ψ
  exact hb a

/-- For an algebra `A` of finite dimension over a field `F`, the bilinear form `(a, b) ↦ φ(ab)` of a
linear form `φ` is nondegenerate as soon as `φ(ab) = 0` for every `a` forces `b = 0`, so that `A`
is then Frobenius. -/
theorem isFrobenius_of_right (φ : A →ₗ[F] F) (h : ∀ b : A, (∀ a : A, φ (a * b) = 0) → b = 0) :
    IsFrobenius F A := by
  let Φ : A →ₗ[F] Module.Dual F A := (LinearMap.mul F A).flip.compr₂ φ
  have hΦ : ∀ b a, Φ b a = φ (a * b) := fun b a => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    exact h b fun a => by rw [← hΦ, hb, LinearMap.zero_apply]
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj
  refine ⟨inferInstance, φ, fun a ha => (Module.forall_dual_apply_eq_zero_iff F a).1 fun ψ => ?_, h⟩
  obtain ⟨b, rfl⟩ := hsurj ψ
  exact ha b

end Frobenius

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

/-- An algebra with a finite basis is flexible when the associator `(x, y, z) ↦ (xy)z - x(yz)`
vanishes on basis elements `(e_i, e_j, e_i)` and changes sign when the basis elements in its first
and last arguments are exchanged. -/
theorem isFlexible_of_basis [Fintype ι] (b : Basis ι R A)
    (hd : ∀ i j, b i * b j * b i = b i * (b j * b i))
    (ho : ∀ i j k, b i * b j * b k + b k * b j * b i = b i * (b j * b k) + b k * (b j * b i)) :
    IsFlexible A := by
  let F := Hypercomplex.associatorMap R A
  have hF : ∀ u v w, F u v w = u * v * w - u * (v * w) := Hypercomplex.associatorMap_apply
  have ld : ∀ i y, F (b i) y (b i) = 0 := by
    intro i y
    rw [hF, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hd i, sub_self]
  have lo : ∀ i k y, F (b i) y (b k) + F (b k) y (b i) = 0 := by
    intro i k y
    rw [hF, hF, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← smul_sub, ← smul_sub, ← smul_add, sub_add_sub_comm, ho i j k, sub_self, smul_zero]
  intro x y
  have hx : F x y x = 0 := by
    have hexp := bilin_expand b (F.flip y) x x
    simp only [LinearMap.flip_apply] at hexp
    rw [hexp]
    exact sum_smul_sum_smul_eq_zero (fun i => b.repr x i) (fun i j => F (b i) y (b j))
      (fun i => ld i y) (fun i k => lo i k y)
  rw [hF, sub_eq_zero] at hx
  exact hx

/-- An algebra with a finite basis is anticommutative, `xx = 0`, when `e_i e_i = 0` and
`e_i e_j + e_j e_i = 0` for all basis elements `e_i` and `e_j`. -/
theorem isAnticommutative_of_basis [Fintype ι] (b : Basis ι R A) (hd : ∀ i, b i * b i = 0)
    (ho : ∀ i j, b i * b j + b j * b i = 0) : IsAnticommutative A := by
  intro x
  have hexp := bilin_expand b (LinearMap.mul R A) x x
  simp only [LinearMap.mul_apply'] at hexp
  rw [hexp]
  exact sum_smul_sum_smul_eq_zero (fun i => b.repr x i) (fun i j => b i * b j) hd ho

/-- The Jacobi sum `(x, y, z) ↦ x(yz) + y(zx) + z(xy)` as a trilinear map. -/
private def jacobiMap (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x := LinearMap.mk₂ R (fun y z => x * (y * z) + y * (z * x) + z * (x * y))
    (fun y y' z => by simp only [mul_add, add_mul]; abel)
    (fun c y z => by simp only [mul_smul_comm, smul_mul_assoc, smul_add])
    (fun y z z' => by simp only [mul_add, add_mul]; abel)
    (fun c y z => by simp only [mul_smul_comm, smul_mul_assoc, smul_add])
  map_add' x x' := by
    ext y z
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, mul_add, add_mul]
    abel
  map_smul' c x := by
    ext y z
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply, mul_smul_comm,
      smul_mul_assoc, smul_add]

private theorem jacobiMap_apply (x y z : A) :
    jacobiMap R A x y z = x * (y * z) + y * (z * x) + z * (x * y) := rfl

/-- An algebra with a finite basis has the property `lie` when `e_i e_i = 0`,
`e_i e_j + e_j e_i = 0`, and the Jacobi identity holds for all basis elements. -/
theorem isLie_of_basis [Fintype ι] (b : Basis ι R A) (hd : ∀ i, b i * b i = 0)
    (ho : ∀ i j, b i * b j + b j * b i = 0)
    (hj : ∀ i j k, b i * (b j * b k) + b j * (b k * b i) + b k * (b i * b j) = 0) : IsLie A := by
  refine ⟨isAnticommutative_of_basis b hd ho, fun x y z => ?_⟩
  have h0 : jacobiMap R A = 0 := b.ext fun i => b.ext fun j => b.ext fun k => by
    rw [jacobiMap_apply, hj, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  have hxyz : jacobiMap R A x y z = 0 := by
    rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  rwa [jacobiMap_apply] at hxyz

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

/-! ### Structure tensors -/

namespace Catalogue.StructAlg

open OpenTanuki Properties

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The coordinates of `(e_i e_j) e_k` are `((e_i e_j) e_k)_l = ∑ m, T i j m * T m k l`. -/
theorem basis_mul_basis_mul_basis_apply (i j k l : Fin d) :
    (basis i * basis j * basis k : StructAlg R T) l = ∑ m, T i j m * T m k l := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single k (fun b _ hb => by rw [basis_apply, ite_eq_right (Ne.symm hb), mul_zero])
    (fun h => absurd (Finset.mem_univ k) h), basis_apply, ite_eq_left rfl, mul_one,
    basis_mul_basis_apply, mul_comm]

/-- The coordinates of `e_i (e_j e_k)` are `(e_i (e_j e_k))_l = ∑ m, T j k m * T i m l`. -/
theorem basis_mul_basis_mul_basis_apply' (i j k l : Fin d) :
    (basis i * (basis j * basis k) : StructAlg R T) l = ∑ m, T j k m * T i m l := by
  rw [mul_apply, Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by
    rw [basis_apply, ite_eq_right (Ne.symm ha), mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [basis_apply, ite_eq_left rfl, mul_one, basis_mul_basis_apply, mul_comm]

/-- `StructAlg R T` is commutative exactly when `T i j k = T j i k` for all `i`, `j`, and `k`. -/
theorem isCommutative_iff_tensor :
    IsCommutative (StructAlg R T) ↔ ∀ i j k, T i j k = T j i k := by
  constructor
  · intro h i j k
    rw [← basis_mul_basis_apply (T := T) i j k, ← basis_mul_basis_apply (T := T) j i k,
      Properties.isCommutative_iff.1 h]
  · intro h
    exact isCommutative_of_basis basis fun i j => ext fun k => by
      rw [basis_mul_basis_apply, basis_mul_basis_apply, h]

/-- `StructAlg R T` is associative exactly when its structure constants satisfy the associativity
equations `∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l` for all `i`, `j`, `k`, and `l`. -/
theorem isAssociative_iff_tensor : IsAssociative (StructAlg R T) ↔
    ∀ i j k l, ∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l := by
  constructor
  · intro h i j k l
    rw [← basis_mul_basis_mul_basis_apply (T := T) i j k l,
      ← basis_mul_basis_mul_basis_apply' (T := T) i j k l, Properties.isAssociative_iff.1 h]
  · intro h
    exact Properties.isAssociative_iff.2 (mul_assoc_of_tensor h)

/-- `StructAlg R T` is anticommutative, `xx = 0`, exactly when `T i i k = 0` and
`T i j k + T j i k = 0` for all `i`, `j`, and `k`. -/
theorem isAnticommutative_iff_tensor : IsAnticommutative (StructAlg R T) ↔
    (∀ i k, T i i k = 0) ∧ ∀ i j k, T i j k + T j i k = 0 := by
  constructor
  · intro h
    refine ⟨fun i k => ?_, fun i j k => ?_⟩
    · rw [← basis_mul_basis_apply (T := T) i i k, h (basis i), zero_apply]
    · have hij := h (basis i + basis j)
      rw [add_mul, mul_add, mul_add, h (basis i), h (basis j), zero_add, add_zero] at hij
      rw [← basis_mul_basis_apply (T := T) i j k, ← basis_mul_basis_apply (T := T) j i k,
        ← add_apply, hij, zero_apply]
  · rintro ⟨hd, ho⟩
    exact isAnticommutative_of_basis basis
      (fun i => ext fun k => by rw [basis_mul_basis_apply, hd, zero_apply])
      (fun i j => ext fun k => by
        rw [add_apply, basis_mul_basis_apply, basis_mul_basis_apply, ho, zero_apply])

/-- `StructAlg R T` is flexible when its structure constants satisfy the equations of the flexible
law on basis elements, `((e_i e_j) e_i)_l = (e_i (e_j e_i))_l` and
`((e_i e_j) e_k + (e_k e_j) e_i)_l = (e_i (e_j e_k) + e_k (e_j e_i))_l`. -/
theorem isFlexible_of_tensor
    (hd : ∀ i j l, ∑ m, T i j m * T m i l = ∑ m, T j i m * T i m l)
    (ho : ∀ i j k l, ∑ m, T i j m * T m k l + ∑ m, T k j m * T m i l =
      ∑ m, T j k m * T i m l + ∑ m, T j i m * T k m l) : IsFlexible (StructAlg R T) :=
  isFlexible_of_basis basis
    (fun i j => ext fun l => by
      rw [basis_mul_basis_mul_basis_apply, basis_mul_basis_mul_basis_apply', hd])
    (fun i j k => ext fun l => by
      rw [add_apply, add_apply, basis_mul_basis_mul_basis_apply, basis_mul_basis_mul_basis_apply,
        basis_mul_basis_mul_basis_apply', basis_mul_basis_mul_basis_apply', ho])

/-- `StructAlg R T` has the property `lie` when `T i i k = 0`, `T i j k + T j i k = 0`, and the
structure constants satisfy the Jacobi equations
`∑ m, (T j k m * T i m l + T k i m * T j m l + T i j m * T k m l) = 0`. -/
theorem isLie_of_tensor (hd : ∀ i k, T i i k = 0) (ho : ∀ i j k, T i j k + T j i k = 0)
    (hj : ∀ i j k l,
      ∑ m, T j k m * T i m l + ∑ m, T k i m * T j m l + ∑ m, T i j m * T k m l = 0) :
    IsLie (StructAlg R T) :=
  isLie_of_basis basis (fun i => ext fun k => by rw [basis_mul_basis_apply, hd, zero_apply])
    (fun i j => ext fun k => by
      rw [add_apply, basis_mul_basis_apply, basis_mul_basis_apply, ho, zero_apply])
    (fun i j k => ext fun l => by
      rw [add_apply, add_apply, basis_mul_basis_mul_basis_apply', basis_mul_basis_mul_basis_apply',
        basis_mul_basis_mul_basis_apply', hj, zero_apply])

/-- The basis element `e_{i₀}` of `StructAlg R T` is a two-sided identity, so that the algebra is
unital, when `T i₀ j k` and `T j i₀ k` are `1` for `j = k` and `0` otherwise. -/
theorem isUnital_of_tensor (i₀ : Fin d) (hl : ∀ j k, T i₀ j k = if j = k then 1 else 0)
    (hr : ∀ i k, T i i₀ k = if i = k then 1 else 0) : Properties.IsUnital (StructAlg R T) :=
  ⟨⟨basis i₀, fun x => ⟨basis_mul_of_tensor hl x, mul_basis_of_tensor hr x⟩⟩⟩

/-- `StructAlg R T` is nilpotent when its basis carries weights `w i ≥ 1` that the product does not
lower, in the sense that `T i j k ≠ 0` forces `w i + w j ≤ w k`: every product of `n + 1`
elements is then zero, for an `n` greater than or equal to every weight. -/
theorem isNilpotentAlgebra_of_weight (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k) (n : ℕ) (hn : ∀ k, w k ≤ n) :
    IsNilpotentAlgebra (StructAlg R T) := by
  -- the coordinates of a product of `m` elements vanish at the basis elements of weight below `m`
  have key : ∀ m (y : StructAlg R T), IsProductOf Set.univ m y → ∀ k, w k < m → y k = 0 := by
    intro m y hy
    induction hy with
    | single _ => intro k hk; have := hw k; omega
    | @mul i j u v _ _ ihu ihv =>
      intro k hk
      rw [mul_apply]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hac : T a c k = 0
      · rw [hac, zero_mul, zero_mul]
      · have hle := hT a c k hac
        by_cases ha : w a < i
        · rw [ihu a ha, mul_zero, zero_mul]
        · rw [ihv c (by omega), mul_zero]
  exact ⟨n + 1, Nat.succ_pos n, fun y hy => ext fun k =>
    key (n + 1) y hy k (Nat.lt_succ_of_le (hn k))⟩

end Catalogue.StructAlg
