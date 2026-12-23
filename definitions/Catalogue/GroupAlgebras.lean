import Catalogue.DihedralGroupAlgebras

/-! The group algebras of finite groups and their maps: O000124 (Group algebras), M000324 (Group
algebra multiplication), M000685 (Group algebra squaring), M000686 (Group algebra commutator),
M000687 (Group algebra involution), M000688 (Group algebra Fourier transform), M001006
(Extraspecial group algebra multiplication), and M001007 (Dihedral group algebra multiplication).

The group algebra `R[G]` of a finite group `G` is Mathlib's `MonoidAlgebra R G`, and the record's
fixed order of the elements of `G` is a numbering `e : G ≃ Fin N`, which gives the basis
`e_{g_0}, …, e_{g_{N-1}}`. The structure tensor in this basis is the library's group algebra
tensor. The Fourier transform takes values in the product of matrix algebras
`M_{n_1}(F) × ⋯ × M_{n_k}(F)`, written as the family of matrices `(l : Fin k) → M_{n_l}(F)`.

The extraspecial group of order `p^{2m+1}` and exponent `p` is realized as the Heisenberg group
`ExtraspecialGroup p m` of triples `(a, b, c)` with `a, b ∈ 𝔽_p^m` and `c ∈ 𝔽_p`. The record
fixes no order of its elements; they are ordered here lexicographically in
`(a_1, …, a_m, b_1, …, b_m, c)` with entries `0, …, p - 1`. The dihedral group algebra
multiplication acts on the algebra of O000358 with its basis order. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G]` of a finite group `G` over a commutative ring `R`: the free
`R`-module with basis `e_g` for `g ∈ G` and product `e_g e_h := e_{gh}`. -/
abbrev GroupAlgebras (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R G

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[G]` for the elements of `G` listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def GroupAlgebras.basis (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R]
    {N : ℕ} (e : G ≃ Fin N) : Basis (Fin N) R (GroupAlgebras G R) :=
  (MonoidAlgebra.basis G R).reindex e

/-- The basis element of index `i` is `e_g` for `g = e⁻¹ i`. -/
theorem GroupAlgebras.basis_apply (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R]
    {N : ℕ} (e : G ≃ Fin N) (i : Fin N) :
    GroupAlgebras.basis G R e i = MonoidAlgebra.single (e.symm i) 1 :=
  reindexBasis_apply e i

/-- The structure tensor of `R[G]` in the basis listed by `e` is the library's group algebra
tensor of `e`. -/
theorem GroupAlgebras.structureTensor_basis (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (R : Type*) [CommRing R] {N : ℕ} (e : G ≃ Fin N) :
    structureTensor (GroupAlgebras.basis G R e) = Tensor.groupAlgebra e :=
  structureTensor_monoidAlgebra R e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def groupAlgebraMultiplication (G : Type*) [Group G] [Fintype G] (R : Type*)
    [CommRing R] : GroupAlgebras G R →ₗ[R] GroupAlgebras G R →ₗ[R] GroupAlgebras G R :=
  LinearMap.mul R (GroupAlgebras G R)

/-- Squaring `x ↦ x^2 := xx` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the
coordinates of `x^2` in the basis listed by `e` as polynomials in the coordinates of `x`. -/
noncomputable def groupAlgebraSquaring (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R]
    {N : ℕ} (e : G ≃ Fin N) : Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (GroupAlgebras.basis G R e) (GroupAlgebras.basis G R e)
    (LinearMap.mul R (GroupAlgebras G R))

/-- The commutator `(x, y) ↦ xy - yx` in `R[G]`, whose coordinates are
`z_h := ∑ g, (x_g y_{g⁻¹h} - y_g x_{g⁻¹h})`. -/
noncomputable def groupAlgebraCommutator (G : Type*) [Group G] [Fintype G] (R : Type*)
    [CommRing R] : GroupAlgebras G R →ₗ[R] GroupAlgebras G R →ₗ[R] GroupAlgebras G R :=
  LinearMap.mul R (GroupAlgebras G R) - (LinearMap.mul R (GroupAlgebras G R)).flip

/-- The involution `x ↦ x^* := ∑ g, x_g e_{g⁻¹}` of `R[G]`, the linear map that sends each basis
element `e_g` to `e_{g⁻¹}`. -/
noncomputable def groupAlgebraInvolution (G : Type*) [Group G] [Fintype G] (R : Type*)
    [CommRing R] : GroupAlgebras G R →ₗ[R] GroupAlgebras G R :=
  (MonoidAlgebra.mapDomainLinearEquiv R R (Equiv.inv G)).toLinearMap

/-- The Fourier transform `x ↦ (ρ_1(x), …, ρ_k(x))` of `R[G]` over a field `F` for matrix
representations `ρ_l : G → M_{n_l}(F)`, with `ρ_l(x) := ∑ g, x_g ρ_l(g)`. The record takes the
`ρ_l` to be pairwise nonisomorphic irreducible representations that make `F[G]` split
semisimple; the definition applies to every family of representations and agrees with the
record under these conditions. -/
noncomputable def groupAlgebraFourierTransform (G : Type*) [Group G] [Fintype G] (F : Type*)
    [Field F] (k : ℕ) (n : Fin k → ℕ) (ρ : (l : Fin k) → G →* Matrix (Fin (n l)) (Fin (n l)) F) :
    GroupAlgebras G F →ₗ[F] ((l : Fin k) → Matrix (Fin (n l)) (Fin (n l)) F) :=
  matrixValuesExtension n fun l g => ρ l g

/-! ### The extraspecial groups of exponent `p` -/

/-- The Heisenberg group of the triples `(a, b, c)` with `a, b ∈ 𝔽_p^m` and `c ∈ 𝔽_p`, with the
product `(a, b, c)(a', b', c') := (a + a', b + b', c + c' + a · b')`. Its order is `p^{2m+1}`
(`ExtraspecialGroup.card_eq`), its commutators are `(0, 0, a · b' - a' · b)`
(`ExtraspecialGroup.commutator_eq`), its center consists of the elements `(0, 0, c)`
(`ExtraspecialGroup.mem_center_iff`), and for an odd prime `p` its elements have order dividing
`p` (`ExtraspecialGroup.pow_prime_eq_one`). For `m ≥ 1` these are the defining properties of the
extraspecial group of order `p^{2m+1}` and exponent `p`. -/
@[ext]
structure ExtraspecialGroup (p m : ℕ) where
  /-- The first vector `a ∈ 𝔽_p^m`. -/
  a : Fin m → ZMod p
  /-- The second vector `b ∈ 𝔽_p^m`. -/
  b : Fin m → ZMod p
  /-- The central coordinate `c ∈ 𝔽_p`. -/
  c : ZMod p

namespace ExtraspecialGroup

variable {p m : ℕ}

/-- The product `(a, b, c)(a', b', c') := (a + a', b + b', c + c' + a · b')`. -/
instance : Mul (ExtraspecialGroup p m) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + ∑ i, x.a i * y.b i⟩⟩

/-- The identity `(0, 0, 0)`. -/
instance : One (ExtraspecialGroup p m) := ⟨⟨0, 0, 0⟩⟩

/-- The inverse `(a, b, c)⁻¹ := (-a, -b, -c + a · b)`. -/
instance : Inv (ExtraspecialGroup p m) := ⟨fun x => ⟨-x.a, -x.b, -x.c + ∑ i, x.a i * x.b i⟩⟩

/-- The first vector of a product. -/
@[simp] theorem mul_a (x y : ExtraspecialGroup p m) : (x * y).a = x.a + y.a := rfl

/-- The second vector of a product. -/
@[simp] theorem mul_b (x y : ExtraspecialGroup p m) : (x * y).b = x.b + y.b := rfl

/-- The central coordinate of a product. -/
@[simp] theorem mul_c (x y : ExtraspecialGroup p m) :
    (x * y).c = x.c + y.c + ∑ i, x.a i * y.b i := rfl

/-- The first vector of the identity. -/
@[simp] theorem one_a : (1 : ExtraspecialGroup p m).a = 0 := rfl

/-- The second vector of the identity. -/
@[simp] theorem one_b : (1 : ExtraspecialGroup p m).b = 0 := rfl

/-- The central coordinate of the identity. -/
@[simp] theorem one_c : (1 : ExtraspecialGroup p m).c = 0 := rfl

/-- The first vector of an inverse. -/
@[simp] theorem inv_a (x : ExtraspecialGroup p m) : x⁻¹.a = -x.a := rfl

/-- The second vector of an inverse. -/
@[simp] theorem inv_b (x : ExtraspecialGroup p m) : x⁻¹.b = -x.b := rfl

/-- The central coordinate of an inverse. -/
@[simp] theorem inv_c (x : ExtraspecialGroup p m) : x⁻¹.c = -x.c + ∑ i, x.a i * x.b i := rfl

/-- The Heisenberg group is a group. -/
instance : Group (ExtraspecialGroup p m) where
  mul_assoc x y z := by
    ext i <;> simp only [mul_a, mul_b, mul_c, Pi.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib, add_assoc]
    ring
  one_mul x := by ext i <;> simp
  mul_one x := by ext i <;> simp
  inv_mul_cancel x := by
    ext i <;> simp only [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c, one_a, one_b, one_c,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_cancel, neg_mul, Finset.sum_neg_distrib]
    ring

/-- The commutator `g h g⁻¹ h⁻¹` of `g = (a, b, c)` and `h = (a', b', c')` is
`(0, 0, a · b' - a' · b)`. -/
theorem commutator_eq (g h : ExtraspecialGroup p m) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, ∑ i, (g.a i * h.b i - h.a i * g.b i)⟩ := by
  ext i
  · simp
  · simp
  · simp only [mul_a, mul_c, inv_a, inv_b, inv_c, Pi.add_apply, Pi.neg_apply,
      Finset.sum_sub_distrib, add_mul, neg_mul, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring

/-- The powers `(a, b, c)^k = (k a, k b, k c + (k(k - 1)/2) a · b)`. -/
theorem pow_eq (g : ExtraspecialGroup p m) (k : ℕ) :
    g ^ k = ⟨k • g.a, k • g.b, k • g.c + ((k * (k - 1) / 2 : ℕ) : ZMod p) * ∑ i, g.a i * g.b i⟩ := by
  induction k with
  | zero => ext i <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i
    · simp [add_smul]
    · simp [add_smul]
    · simp only [mul_c, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Nat.triangle_succ,
        Nat.cast_add, Nat.cast_succ]
      rw [show ∑ x, (k : ZMod p) * g.a x * g.b x = (k : ZMod p) * ∑ i, g.a i * g.b i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      ring

/-- For an odd prime `p`, every element has order dividing `p`. -/
theorem pow_prime_eq_one [Fact p.Prime] (hp : p ≠ 2) (g : ExtraspecialGroup p m) : g ^ p = 1 := by
  have htri : ((p * (p - 1) / 2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.mul_div_assoc _ ((Fact.out : p.Prime).even_sub_one hp).two_dvd, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  rw [pow_eq]
  ext i <;> simp [htri, nsmul_eq_mul]

end ExtraspecialGroup

namespace ExtraspecialGroup

variable {p m : ℕ}

/-- The triple `(a, b, c)` of an element. -/
def equivTriple : ExtraspecialGroup p m ≃ (Fin m → ZMod p) × (Fin m → ZMod p) × ZMod p where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equality of elements is decided on their triples. -/
instance : DecidableEq (ExtraspecialGroup p m) := fun x y =>
  decidable_of_iff (equivTriple x = equivTriple y) equivTriple.injective.eq_iff

/-- The Heisenberg group over `ZMod p` with `p ≠ 0` is finite. -/
instance [NeZero p] : Fintype (ExtraspecialGroup p m) := Fintype.ofEquiv _ equivTriple.symm

/-- The Heisenberg group has order `p^{2m+1}`. -/
theorem card_eq (p m : ℕ) [NeZero p] : Fintype.card (ExtraspecialGroup p m) = p ^ (2 * m + 1) := by
  rw [Fintype.card_congr equivTriple, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  ring

/-- An element commutes with every element exactly when it is `(0, 0, c)`. -/
theorem mem_center_iff (g : ExtraspecialGroup p m) :
    (∀ h : ExtraspecialGroup p m, g * h = h * g) ↔ g.a = 0 ∧ g.b = 0 := by
  constructor
  · intro H
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have h := congrArg ExtraspecialGroup.c (H ⟨0, Pi.single i 1, 0⟩)
      simp only [mul_c, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
      simpa using h
    · have h := congrArg ExtraspecialGroup.c (H ⟨Pi.single i 1, 0, 0⟩)
      simp only [mul_c, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
      simpa [eq_comm] using h
  · rintro ⟨ha, hb⟩ h
    ext i <;> simp [ha, hb, add_comm]

/-- The numbering of the vectors `a ∈ 𝔽_p^m`, with entries `0, …, p - 1`, in lexicographic
order. -/
def vectorIndex (p m : ℕ) [NeZero p] : (Fin m → ZMod p) ≃ Fin (p ^ m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) (ZMod.finEquiv p).toEquiv.symm).trans
    (Tensor.powerIndex p m).symm

/-- The numbering of the elements `(a, b, c)` in lexicographic order of
`(a_1, …, a_m, b_1, …, b_m, c)`, with entries `0, …, p - 1`. -/
def order (p m : ℕ) [NeZero p] : ExtraspecialGroup p m ≃ Fin (p ^ (2 * m + 1)) :=
  equivTriple.trans <|
    ((vectorIndex p m).prodCongr ((vectorIndex p m).prodCongr (ZMod.finEquiv p).toEquiv.symm)).trans <|
      ((Equiv.refl _).prodCongr finProdFinEquiv).trans <|
        finProdFinEquiv.trans (finCongr (by ring))

end ExtraspecialGroup

/-- Multiplication `(x, y) ↦ xy` in the group algebra `R[G]` of the extraspecial group `G` of
order `p^{2m+1}` and exponent `p`, for an odd prime `p` and `m ≥ 1`, with the coordinates
`z_h := ∑ g, x_g y_{g⁻¹h}` in the basis `GroupAlgebras.basis G R (ExtraspecialGroup.order p m)`. -/
noncomputable def extraspecialGroupAlgebraMultiplication (p m : ℕ) [Fact p.Prime] (_hp : p ≠ 2)
    (_hm : 0 < m) (R : Type*) [CommRing R] :
    GroupAlgebras (ExtraspecialGroup p m) R →ₗ[R] GroupAlgebras (ExtraspecialGroup p m) R →ₗ[R]
      GroupAlgebras (ExtraspecialGroup p m) R :=
  LinearMap.mul R (GroupAlgebras (ExtraspecialGroup p m) R)

/-- Multiplication `(x, y) ↦ xy` in the group algebra `R[D_N]` of the dihedral group
`C_N ⋊ C_2` of order `2N`, with the coordinates `z_h := ∑ g, x_g y_{g⁻¹h}` in the basis
`DihedralGroupAlgebras.basis N R`. -/
noncomputable def dihedralGroupAlgebraMultiplication (N : ℕ) [NeZero N] (R : Type*) [CommRing R] :
    DihedralGroupAlgebras N R →ₗ[R] DihedralGroupAlgebras N R →ₗ[R] DihedralGroupAlgebras N R :=
  LinearMap.mul R (DihedralGroupAlgebras N R)

end Catalogue
