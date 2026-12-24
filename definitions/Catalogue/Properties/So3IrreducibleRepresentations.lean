import Catalogue.So3IrreducibleRepresentations
import Catalogue.Su2IrreducibleRepresentations
import Catalogue.So3LieAlgebra
import Catalogue.Maps.So3WignerDMatrix
import Catalogue.Properties.Support.Representations

/-! The properties of the irreducible representations `V_l` of SO(3) (record O001050) and the
main theorems behind its maps, the Clebsch-Gordan tensors (M003400, M003401, M003402), the
Clebsch-Gordan decomposition (M003405), the Gaunt product (M003407), and the Wigner D-matrix
(M003409).

* `finrank_eq`: `V_l` has dimension `2l + 1` over every field of characteristic zero.
* `isIrreducible`: over every field `K` of characteristic zero, `V_l` is irreducible both as a
  module of the Lie algebra so(3) of skew-symmetric matrices and as a representation of the group
  `SO(3, K)`. The framework proves the first statement when `K` contains a square root of `-1`;
  the descent to all `K` and the passage from the group to the Lie algebra are in
  `Catalogue.Properties.Support.Representations`.
* `isIrreducible_so3LieAlgebra`: the same for the Lie algebra so(3)_K of the record O000321,
  acting through `u ↦ [u]_× = u₁ L₁ + u₂ L₂ + u₃ L₃` (`toSkew`).
* `nonempty_lieModuleEquiv_binaryForms`: over a field with a square root of `-1`, `V_l` is
  isomorphic to the binary forms of degree `2l` as an sl₂ module.
* The maps: equivariance and nonvanishing of the Clebsch-Gordan tensor, bijectivity of the
  decomposition over every field of characteristic zero, the equivalences of the Condon-Shortley
  and real orthonormal tensors with the rational one, the Gaunt product as a rational multiple of
  the Clebsch-Gordan tensor that is nonzero exactly when `l + m + k` is even and the triangle
  inequalities hold, and the multiplicativity and homogeneity of the Wigner D-matrix. -/

namespace Catalogue

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial Module LieAlgebra.Orthogonal
open LieAlgebra.SpecialLinear Catalogue.Properties.Representations
open scoped TensorProduct DirectSum Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

namespace So3IrreducibleRepresentations

/-- The representation `V_l` of SO(3) has dimension `2l + 1` over every field of characteristic
zero. -/
theorem finrank_eq (K : Type*) [Field K] [CharZero K] (l : ℕ) :
    finrank K (So3IrreducibleRepresentations K l) = 2 * l + 1 :=
  SO3Rep.finrank_eq K l

/-- Over every field `K` of characteristic zero, the harmonic polynomials of degree `l` form an
irreducible module of the Lie algebra so(3) of skew-symmetric `3 × 3` matrices over `K` and an
irreducible representation of the special orthogonal group `SO(3, K)`, acting by
`(g · p)(v) = p(gᵀ v)`. -/
theorem isIrreducible (K : Type*) [Field K] [CharZero K] (l : ℕ) :
    LieModule.IsIrreducible K (so (Fin 3) K) (So3IrreducibleRepresentations K l) ∧
      Representation.IsIrreducible (representation K l) := by
  have hLie := So3.isIrreducible_of_charZero K l
  exact ⟨hLie, isIrreducible_of_lie (L := so (Fin 3) K) _ fun W hW A v hv =>
    SO3Rep.lie_mem_of_forall_representation_mem W hW A hv⟩

section CrossProduct

variable (K : Type*) [Field K] [CharZero K]

/-- The skew-symmetric matrix `[u]_× = u₁ L₁ + u₂ L₂ + u₃ L₃` of an element `u` of the Lie algebra
so(3)_K of the record O000321, where `L₁, L₂, L₃` generate the rotations about the coordinate
axes; as a map of Lie algebras into the skew-symmetric matrices. -/
noncomputable def toSkew : So3LieAlgebra K →ₗ⁅K⁆ so (Fin 3) K where
  toFun u := ⟨u 0 • So3.gen₁ K + u 1 • So3.gen₂ K + u 2 • So3.gen₃ K, (mem_so _ _ _).mpr (by
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_smul, So3.gen₁_transpose, So3.gen₂_transpose, So3.gen₃_transpose]
    simp only [smul_neg, neg_add])⟩
  map_add' u v := Subtype.ext (by
    change (u + v) 0 • So3.gen₁ K + (u + v) 1 • So3.gen₂ K + (u + v) 2 • So3.gen₃ K =
      (u 0 • So3.gen₁ K + u 1 • So3.gen₂ K + u 2 • So3.gen₃ K) +
        (v 0 • So3.gen₁ K + v 1 • So3.gen₂ K + v 2 • So3.gen₃ K)
    simp only [StructAlg.add_apply, add_smul]
    abel)
  map_smul' c u := Subtype.ext (by
    change (c • u) 0 • So3.gen₁ K + (c • u) 1 • So3.gen₂ K + (c • u) 2 • So3.gen₃ K =
      c • (u 0 • So3.gen₁ K + u 1 • So3.gen₂ K + u 2 • So3.gen₃ K)
    simp only [StructAlg.smul_apply, smul_add, smul_smul])
  map_lie' {u v} := Subtype.ext (by
    change (u * v) 0 • So3.gen₁ K + (u * v) 1 • So3.gen₂ K + (u * v) 2 • So3.gen₃ K = _
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [StructAlg.mul_apply, So3LieAlgebra.tensor, Fin.sum_univ_three, So3.gen₁, So3.gen₂,
        So3.gen₃] <;> ring)

/-- The Lie algebra so(3)_K of the record O000321 acts on `V_l` through `u ↦ [u]_×`. -/
noncomputable instance (l : ℕ) :
    LieRingModule (So3LieAlgebra K) (So3IrreducibleRepresentations K l) :=
  LieRingModule.compLieHom _ (toSkew K)

/-- The action of so(3)_K on `V_l` through `u ↦ [u]_×` is a Lie module over `K`. -/
noncomputable instance (l : ℕ) :
    LieModule K (So3LieAlgebra K) (So3IrreducibleRepresentations K l) :=
  LieModule.compLieHom _ (toSkew K)

/-- The element `u` of so(3)_K acts on `V_l` as the skew-symmetric matrix `[u]_×`. -/
theorem lie_eq (l : ℕ) (u : So3LieAlgebra K) (p : So3IrreducibleRepresentations K l) :
    ⁅u, p⁆ = ⁅toSkew K u, p⁆ := rfl

/-- Every skew-symmetric matrix is `[u]_×` for an element `u` of so(3)_K. -/
theorem toSkew_surjective : Function.Surjective (toSkew K) := fun A => by
  refine ⟨StructAlg.equivFun.symm ![A.val 2 1, A.val 0 2, A.val 1 0], Subtype.ext ?_⟩
  change A.val 2 1 • So3.gen₁ K + A.val 0 2 • So3.gen₂ K + A.val 1 0 • So3.gen₃ K = A.val
  exact (So3.eq_gen_of_transpose_eq_neg ((mem_so _ _ A.val).mp A.property)).symm

/-- Over every field `K` of characteristic zero, the harmonic polynomials of degree `l` form an
irreducible module of the Lie algebra so(3)_K of the record O000321, the vectors with three
coordinates under the cross product, acting through `u ↦ [u]_×`. -/
theorem isIrreducible_so3LieAlgebra (l : ℕ) :
    LieModule.IsIrreducible K (So3LieAlgebra K) (So3IrreducibleRepresentations K l) := by
  have hLie := So3.isIrreducible_of_charZero K l
  have _ := So3.nontrivial K l
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  let N' : LieSubmodule K (so (Fin 3) K) (So3IrreducibleRepresentations K l) :=
    { N.toSubmodule with
      lie_mem := fun {A v} hv => by
        obtain ⟨u, rfl⟩ := toSkew_surjective K A
        exact N.lie_mem (x := u) hv }
  have hN' : N' ≠ ⊥ := by
    intro h
    apply hN
    rw [LieSubmodule.eq_bot_iff] at h ⊢
    exact h
  have htop := (IsSimpleOrder.eq_bot_or_eq_top N').resolve_left hN'
  rw [← LieSubmodule.toSubmodule_eq_top]
  exact (LieSubmodule.toSubmodule_eq_top N').mpr htop

end CrossProduct

/-- Over a field `K` of characteristic zero with an element `i` such that `i² = -1`, the harmonic
polynomials of degree `l`, on which sl₂(K) acts through the isomorphism `soEquivSl2` of so(3)
with sl₂ (the module `AsSl2`), are isomorphic as an sl₂ module to the binary forms of degree
`2l`. -/
theorem nonempty_lieModuleEquiv_binaryForms {K : Type*} [Field K] [CharZero K] (i : K)
    (hi : i * i = -1) (l : ℕ) :
    Nonempty (Su2IrreducibleRepresentations K (2 * l) ≃ₗ⁅K, sl (Fin 2) K⁆ SO3Rep.AsSl2 i hi l) :=
  ⟨SO3Rep.binaryFormsEquiv i hi l⟩

end So3IrreducibleRepresentations

section Maps

variable (K : Type*) [Field K] [CharZero K]

/-- The Clebsch-Gordan tensor `V_l × V_m → V_k` of SO(3) is equivariant for so(3):
`C(A·u, v) + C(u, A·v) = A·C(u, v)` for every skew-symmetric matrix `A`. -/
theorem so3ClebschGordanTensor_lie (l m k : ℕ) (A : so (Fin 3) K)
    (u : So3IrreducibleRepresentations K l) (v : So3IrreducibleRepresentations K m) :
    so3ClebschGordanTensor K l m k ⁅A, u⁆ v + so3ClebschGordanTensor K l m k u ⁅A, v⁆ =
      ⁅A, so3ClebschGordanTensor K l m k u v⁆ :=
  SO3Rep.isLieEquivariant_cgBilin l m k A u v

/-- The Clebsch-Gordan tensor `V_l × V_m → V_k` of SO(3) is nonzero exactly when `l, m, k`
satisfy the triangle inequalities `k ≤ l + m`, `l ≤ m + k`, `m ≤ l + k`. -/
theorem so3ClebschGordanTensor_ne_zero_iff (l m k : ℕ) :
    so3ClebschGordanTensor K l m k ≠ 0 ↔ SO3Rep.Triangle l m k := by
  refine ⟨fun h => ?_, fun h => SO3Rep.cgBilin_ne_zero h⟩
  by_contra hT
  apply h
  have h0 : clebschGordan l m k = 0 := not_not.mp (mt (SO3Rep.clebschGordan_ne_zero_iff l m k).mp hT)
  refine (SO3Rep.tensorBilin_eq_zero_iff _).mpr ?_
  funext i j o
  simp [SO3Rep.castTensor, h0]

/-- The tensor product of two bilinear maps' curried form: lifting the curried form of a linear
map on `M ⊗ N` gives the map back. -/
private theorem lift_curry {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] (f : M ⊗[R] N →ₗ[R] P) :
    TensorProduct.lift (TensorProduct.curry f) = f :=
  TensorProduct.ext' fun _ _ => by simp

/-- Over every field `K` of characteristic zero, the Clebsch-Gordan decomposition of SO(3) induces
a linear bijection from `V_l ⊗ V_m` onto `⊕ V_(l+m-r)`, `r = 0, …, 2 min(l, m)`. -/
theorem so3TensorProductDecomposition_bijective (l m : ℕ) :
    Function.Bijective (TensorProduct.lift (so3TensorProductDecomposition K l m)) := by
  rw [so3TensorProductDecomposition]
  have h := lift_curry (SO3Rep.cgSum K l m).toLinearMap
  rw [h]
  exact So3.bijective_cgSum_of_charZero K l m

/-- When `l, m, k` satisfy the triangle inequalities, the Condon-Shortley Clebsch-Gordan tensor of
SO(3) over `ℂ` and the rational Clebsch-Gordan tensor of SO(3) cast to `ℂ` are equivalent: each is
obtained from the other by linear maps on its three factors. -/
theorem so3CondonShortley_equivalent {l m k : ℕ} (hT : SO3Rep.Triangle l m k) :
    Equivalent (fun i j o => (CondonShortley.condonShortleySO3 l m k i j o : ℂ))
      (SO3Rep.castTensor ℂ (clebschGordan l m k)) :=
  CondonShortley.condonShortleySO3_equivalent hT

/-- When `l, m, k` satisfy the triangle inequalities, the real orthonormal Clebsch-Gordan tensor of
SO(3) and the rational Clebsch-Gordan tensor of SO(3) cast to `ℝ` are equivalent. -/
theorem so3RealClebschGordan_equivalent {l m k : ℕ} (hT : SO3Rep.Triangle l m k) :
    Equivalent (SO3Rep.realClebschGordan l m k) (SO3Rep.castTensor ℝ (clebschGordan l m k)) :=
  SO3Rep.realClebschGordan_equivalent hT

/-- Over a field `K` of characteristic zero with an element `i` such that `i² = -1`, when
`l, m, k` satisfy the triangle inequalities, the Clebsch-Gordan tensor of SU(2) for the degrees
`2l, 2m, 2k` and that of SO(3) for `l, m, k` are equivalent. -/
theorem so3ClebschGordan_su2_equivalent {i : K} (hi : i * i = -1) {l m k : ℕ}
    (hT : SO3Rep.Triangle l m k) :
    Equivalent (SO3Rep.castTensor K (clebschGordanSU2 (2 * l) (2 * m) (2 * k)))
      (SO3Rep.castTensor K (clebschGordan l m k)) :=
  SO3Rep.clebschGordanSU2_equivalent i hi hT

/-- The bilinear map of a tensor in the bases of solid harmonics is linear in the tensor. -/
private theorem tensorBilin_smul (l m k : ℕ) (c : K)
    (T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) K) :
    OpenTanuki.RepresentationTheory.tensorBilin (SO3Rep.basis K l) (SO3Rep.basis K m)
        (SO3Rep.basis K k) (c • T) =
      c • OpenTanuki.RepresentationTheory.tensorBilin (SO3Rep.basis K l) (SO3Rep.basis K m)
        (SO3Rep.basis K k) T := by
  refine (SO3Rep.basis K l).ext fun i => (SO3Rep.basis K m).ext fun j => ?_
  simp only [LinearMap.smul_apply, OpenTanuki.RepresentationTheory.tensorBilin_basis,
    Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- The Gaunt product `V_l × V_m → V_k` is a rational multiple of the Clebsch-Gordan tensor of
SO(3). -/
theorem gauntProduct_eq_smul (l m k : ℕ) :
    ∃ t : ℚ, gauntProduct K l m k = (t : K) • so3ClebschGordanTensor K l m k := by
  obtain ⟨t, ht⟩ := SO3Rep.gaunt_eq_smul l m k
  refine ⟨t, ?_⟩
  rw [gauntProduct, so3ClebschGordanTensor, SO3Rep.cgBilin, ← tensorBilin_smul]
  congr 1
  funext i j o
  have hw : SO3Rep.weight k o ≠ 0 := (SO3Rep.weight_pos k o).ne'
  have hg : SO3Rep.gaunt l m k i j o = t * (SO3Rep.weight k o * clebschGordan l m k i j o) := by
    rw [ht, SO3Rep.gram_eq_diagonal]
    simp [Tensor.mapThird, Matrix.diagonal_apply]
  simp only [SO3Rep.castTensor, Pi.smul_apply, smul_eq_mul, hg]
  field_simp
  push_cast
  ring

/-- The Gaunt product `V_l × V_m → V_k` is nonzero exactly when `l + m + k` is even and `l, m, k`
satisfy the triangle inequalities. -/
theorem gauntProduct_ne_zero_iff (l m k : ℕ) :
    gauntProduct K l m k ≠ 0 ↔ Even (l + m + k) ∧ SO3Rep.Triangle l m k := by
  rw [← SO3Rep.gaunt_ne_zero_iff, not_iff_not.symm, not_not, not_not, gauntProduct,
    SO3Rep.tensorBilin_eq_zero_iff]
  constructor
  · intro h
    funext i j o
    have h1 := congrFun (congrFun (congrFun h i) j) o
    simp only [SO3Rep.castTensor, Pi.zero_apply, Rat.cast_eq_zero, div_eq_zero_iff] at h1
    exact h1.resolve_right (SO3Rep.weight_pos k o).ne'
  · intro h
    funext i j o
    simp [SO3Rep.castTensor, h]

/-- The value at a quaternion `q = a + bi + cj + dk` of the Wigner D-matrix of SO(3) for degree
`l`: the matrix whose entry `(s, t)` is the entry `(s, t)` of `so3WignerDMatrix K l` evaluated at
`(a, b, c, d)`. -/
noncomputable def so3WignerDMatrixAt (l : ℕ) (q : ℍ[K]) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
  Matrix.of fun s t => eval ![q.re, q.imI, q.imJ, q.imK] (so3WignerDMatrix K l (finProdFinEquiv (s, t)))

theorem so3WignerDMatrixAt_eq (l : ℕ) (q : ℍ[K]) :
    so3WignerDMatrixAt K l q = (wignerSO3Quat l).map (aeval ![q.re, q.imI, q.imJ, q.imK]) := by
  ext s t
  simp [so3WignerDMatrixAt, so3WignerDMatrix, vecOfMatrix, MvPolynomial.eval_map,
    MvPolynomial.aeval_def]

/-- For unit quaternions `q` and `r` over a field of characteristic zero, the Wigner D-matrix of
SO(3) is multiplicative: `D(qr) = D(q) D(r)`. -/
theorem so3WignerDMatrixAt_mul (l : ℕ) {q r : ℍ[K]} (hq : q * star q = 1) (hr : r * star r = 1) :
    so3WignerDMatrixAt K l (q * r) = so3WignerDMatrixAt K l q * so3WignerDMatrixAt K l r := by
  simp only [so3WignerDMatrixAt_eq]
  exact aeval_wignerSO3Quat_mul l hq hr

/-- For a unit quaternion `q`, the Wigner D-matrix of SO(3) at `q` is the matrix, in the basis of
real solid harmonics, of the action of the rotation `R(q)` on `V_l`. -/
theorem so3WignerDMatrixAt_eq_toMatrix (l : ℕ) {q : ℍ[K]} (hq : q * star q = 1) :
    so3WignerDMatrixAt K l q =
      LinearMap.toMatrix (So3IrreducibleRepresentations.basis K l)
        (So3IrreducibleRepresentations.basis K l)
        (representation K l ⟨AlgebraicGroups.Spin3.rotation q, rotation_mem_specialOrthogonalGroup hq⟩) := by
  rw [so3WignerDMatrixAt_eq, aeval_wignerSO3Quat_eq l hq]
  rfl

/-- The entries of the Wigner D-matrix of SO(3) for degree `l` are homogeneous polynomials of
degree `2l` in the coordinates of the quaternion. -/
theorem so3WignerDMatrix_isHomogeneous (l : ℕ) (t : Fin ((2 * l + 1) * (2 * l + 1))) :
    (so3WignerDMatrix K l t).IsHomogeneous (2 * l) := by
  have h := (isHomogeneous_wignerSO3Quat l (finProdFinEquiv.symm t).1
    (finProdFinEquiv.symm t).2).map (algebraMap ℚ K)
  exact h

end Maps

end Catalogue
