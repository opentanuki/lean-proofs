import Catalogue.Basic
import Mathlib.Algebra.Quaternion

/-! Helpers shared by the definitions of the hypercomplex algebras and their maps.

* `associatorMap R A` is the associator `(x, y, z) ↦ (xy)z - x(yz)` of an algebra `A` over `R`,
  as a trilinear map.
* `diagonalMap b s` is the linear map that multiplies each basis element `b a` by the scalar
  `s a`, the form of the conjugations of the hypercomplex algebras.
* `tensorOfBilin B` is the structure tensor `T i j k := B e_i e_j k` of a bilinear product `B` on
  `Fin d → R`, and the product of `StructAlg R (tensorOfBilin B)` is `B` (`mul_eq_bilin`).
* `structAlgLinear f` is a linear map of `Fin d → R` seen as a linear map of `StructAlg R T`,
  whose elements are their coordinate vectors.
* `quaternionMap f` applies a linear map `f : S → S` to the four coordinates of a quaternion over
  `S`.
* `sum_mul_mul_of_antisymm`: a quadratic form `∑ i j, a i j x_i x_j` whose off-diagonal
  coefficients cancel in pairs is `∑ i, a i i x_i^2`, over every commutative ring. -/

namespace Catalogue.Hypercomplex

open OpenTanuki Finset Module

/-- The associator `(x, y, z) ↦ (xy)z - x(yz)` of an algebra `A` over `R`, as a trilinear
map. -/
def associatorMap (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x := LinearMap.mk₂ R (fun y z => x * y * z - x * (y * z))
    (fun y y' z => by simp only [mul_add, add_mul]; abel)
    (fun c y z => by simp only [mul_smul_comm, smul_mul_assoc, smul_sub])
    (fun y z z' => by simp only [mul_add]; abel)
    (fun c y z => by simp only [mul_smul_comm, smul_sub])
  map_add' x x' := by
    ext y z
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, add_mul]
    abel
  map_smul' c x := by
    ext y z
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply, smul_mul_assoc,
      smul_sub]

/-- The value of the associator map is `(xy)z - x(yz)`. -/
@[simp] theorem associatorMap_apply {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x y z : A) :
    associatorMap R A x y z = x * y * z - x * (y * z) := rfl

/-- The linear map that multiplies each basis element `b a` by the scalar `s a`. -/
noncomputable def diagonalMap {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Basis ι R A) (s : ι → R) : A →ₗ[R] A :=
  b.constr R fun a => s a • b a

/-- The coordinate `a` of `diagonalMap b s x` is `s a` times that of `x`. -/
theorem diagonalMap_repr {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Fintype ι]
    (b : Basis ι R A) (s : ι → R) (x : A) (a : ι) :
    b.repr (diagonalMap b s x) a = s a * b.repr x a := by
  classical
  rw [diagonalMap, Basis.constr_apply_fintype]
  simp only [Basis.equivFun_apply, smul_smul, map_sum, map_smul, Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- The image of a basis element under `diagonalMap b s` is `s a • b a`. -/
theorem diagonalMap_basis {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Basis ι R A) (s : ι → R) (a : ι) : diagonalMap b s (b a) = s a • b a := by
  rw [diagonalMap, Basis.constr_basis]

/-- On an algebra given by structure constants, `diagonalMap` multiplies the coordinate `k` by
`s k`. -/
theorem diagonalMap_structAlg_apply {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (s : Fin d → R) (x : StructAlg R T) (k : Fin d) :
    diagonalMap (StructAlg.basis : Basis (Fin d) R (StructAlg R T)) s x k = s k * x k := by
  rw [← StructAlg.basis_repr (diagonalMap _ s x), diagonalMap_repr, StructAlg.basis_repr]

/-- The structure tensor `T i j k := B e_i e_j k` of a bilinear product `B` on `Fin d → R`,
where `e_i` is the `i`-th standard basis vector. -/
def tensorOfBilin {R : Type*} [CommRing R] {d : ℕ}
    (B : (Fin d → R) →ₗ[R] (Fin d → R) →ₗ[R] (Fin d → R)) : Tensor d d d R :=
  fun i j k => B (Pi.single i 1) (Pi.single j 1) k

/-- The product of the algebra with structure tensor `tensorOfBilin B` is `B`. -/
theorem mul_eq_bilin {R : Type*} [CommRing R] {d : ℕ}
    (B : (Fin d → R) →ₗ[R] (Fin d → R) →ₗ[R] (Fin d → R)) (x y : StructAlg R (tensorOfBilin B)) :
    x * y = B x y := by
  refine StructAlg.ext fun k => ?_
  have hx : (x : Fin d → R) = ∑ i, x i • Pi.single i 1 := by
    conv_lhs => rw [← Finset.univ_sum_single (x : Fin d → R)]
    exact sum_congr rfl fun i _ => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have hy : (y : Fin d → R) = ∑ j, y j • Pi.single j 1 := by
    conv_lhs => rw [← Finset.univ_sum_single (y : Fin d → R)]
    exact sum_congr rfl fun j _ => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [StructAlg.mul_apply]
  change _ = B (x : Fin d → R) (y : Fin d → R) k
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, tensorOfBilin, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A linear map of `Fin d → R` as a linear map of `StructAlg R T`, whose elements are their
coordinate vectors. -/
def structAlgLinear {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (f : (Fin d → R) →ₗ[R] (Fin d → R)) : StructAlg R T →ₗ[R] StructAlg R T :=
  f

/-- The value of `structAlgLinear f` is that of `f`. -/
theorem structAlgLinear_apply {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (f : (Fin d → R) →ₗ[R] (Fin d → R)) (x : StructAlg R T) (k : Fin d) :
    structAlgLinear f x k = f x k := rfl

/-- The linear map of quaternions over `S` that applies `f` to each of the four coordinates. -/
def quaternionMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : S →ₗ[R] S) :
    Quaternion S →ₗ[R] Quaternion S where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- A quadratic form `∑ i j, a i j x_i x_j` with `a i j + a j i = 0` for `i ≠ j` is
`∑ i, a i i x_i^2`, over every commutative ring. -/
theorem sum_mul_mul_of_antisymm {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : ι → ι → R) (x : ι → R) (h : ∀ i j, i ≠ j → a i j + a j i = 0) :
    ∑ i, ∑ j, a i j * x i * x j = ∑ i, a i i * x i ^ 2 := by
  have hsplit : ∀ i j, a i j * x i * x j =
      (if i = j then a i i * x i ^ 2 else 0) + (if i = j then 0 else a i j * x i * x j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; ring
    · simp only [hij, ite_false, zero_add]
  have hoff : ∑ i, ∑ j, (if i = j then 0 else a i j * x i * x j) = 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp => ?_)
      (fun p _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun p _ => rfl)
    · by_cases hp : p.1 = p.2
      · simp [hp]
      · simp only [hp, Ne.symm hp, ite_false]
        linear_combination (x p.1 * x p.2) * h p.1 p.2 hp
    · intro hp'
      apply hp
      have h12 : p.1 = p.2 := by simpa using (congrArg Prod.fst hp').symm
      simp [h12]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
  simp only [Finset.sum_add_distrib, hoff, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Catalogue.Hypercomplex
