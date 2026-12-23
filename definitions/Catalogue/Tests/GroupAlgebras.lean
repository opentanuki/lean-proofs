import Catalogue.GroupAlgebras
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of O000124, M000324, M000685, M000686, M000687, M000688, M001006,
and M001007 against the records, with values computed outside Lean from the records' formulas
for the dihedral group `D_3` listed as in O000358: the coordinates `z_h = ∑ g, x_g y_{g⁻¹h}` of a
product, the squaring polynomials, a commutator, the involution, and the Fourier transform for
the two-dimensional representation of `D_3` over `ZMod 7`, which agrees with the factor `ρ_1` of
the dihedral Fourier transform, and the products of basis elements under the multiplication of
M001007. For the extraspecial groups of orders `27` and `125` they check the order, the exponent
`p`, and the center, and for the group of order `3^5` the commutators, the numbering, in which
`a_1` is the most significant digit, and the products `e_g e_h = e_{gh}` and `e_h e_g = e_{hg}`
of two basis elements with `a · b' ≠ a' · b`. -/

namespace Catalogue.Tests.GroupAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The product has the coordinates `z_h = ∑ g, x_g y_{g⁻¹h}`, and the commutator
`z_h = ∑ g, (x_g y_{g⁻¹h} - y_g x_{g⁻¹h})`. -/

example (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R] (x y : GroupAlgebras G R)
    (h : G) : (groupAlgebraMultiplication G R x y).coeff h = ∑ g, x.coeff g * y.coeff (g⁻¹ * h) :=
  MonoidAlgebra.coeff_mul_eq_sum x y h

example (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R] (x y : GroupAlgebras G R)
    (h : G) : (groupAlgebraCommutator G R x y).coeff h =
      ∑ g, (x.coeff g * y.coeff (g⁻¹ * h) - y.coeff g * x.coeff (g⁻¹ * h)) := by
  simp only [groupAlgebraCommutator, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_mul_eq_sum,
    Finset.sum_sub_distrib]

/-- The product of `(1, …, 6)` and `(7, …, 12)` in `ℤ[D_3]` is `(216, 213, 210, 189, 186, 183)`. -/
example : (structureTensor (GroupAlgebras.basis (DihedralGroup 3) ℤ (DihedralGroupAlgebras.order 3))).eval
    ![1, 2, 3, 4, 5, 6] ![7, 8, 9, 10, 11, 12] = ![216, 213, 210, 189, 186, 183] := by
  rw [GroupAlgebras.structureTensor_basis]
  decide

/-! Squaring in `R[D_3]`: the coordinates of `e_r` and `e_s`. -/

/-- The multiplication table of `D_3` in the order of O000358. -/
def table3 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], ![3, 5, 4, 0, 2, 1],
    ![4, 3, 5, 1, 0, 2], ![5, 4, 3, 2, 1, 0]]

/-- The products of the listed elements of `D_3` follow `table3`. -/
theorem element_table3 (s t : Fin 6) : DihedralGroupAlgebras.element 3 s *
    DihedralGroupAlgebras.element 3 t = DihedralGroupAlgebras.element 3 (table3 s t) := by
  revert s t
  decide

/-- The dihedral group algebra multiplication of M001007 on the basis of O000358 follows the
table of `D_3`. -/
example (R : Type*) [CommRing R] (s t : Fin 6) :
    dihedralGroupAlgebraMultiplication 3 R (DihedralGroupAlgebras.basis 3 R s)
        (DihedralGroupAlgebras.basis 3 R t) = DihedralGroupAlgebras.basis 3 R (table3 s t) := by
  simp only [dihedralGroupAlgebraMultiplication, LinearMap.mul_apply',
    DihedralGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul, element_table3]

/-- The structure tensor of `R[D_3]` in the listed basis is given by `table3`. -/
theorem tensor_D3 (R : Type*) [CommRing R] :
    structureTensor (GroupAlgebras.basis (DihedralGroup 3) R (DihedralGroupAlgebras.order 3)) =
      fun i j o => if table3 i j = o then 1 else 0 := by
  rw [GroupAlgebras.structureTensor_basis]
  funext i j o
  simp only [Tensor.groupAlgebra, Tensor.twistedGroup, DihedralGroupAlgebras.order_symm_apply,
    element_table3]
  congr 1
  apply propext
  revert i j o
  decide

example (R : Type*) [CommRing R] :
    groupAlgebraSquaring (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) 1 =
      2 * X 0 * X 1 + X 2 ^ 2 + X 3 * X 4 + X 3 * X 5 + X 4 * X 5 := by
  simp only [groupAlgebraSquaring, diagonalPolynomial]
  change ∑ i, ∑ j, C (structureTensor (GroupAlgebras.basis (DihedralGroup 3) R
    (DihedralGroupAlgebras.order 3)) i j 1) * X i * X j = _
  rw [tensor_D3]
  simp [Fin.sum_univ_six, table3]
  ring

example (R : Type*) [CommRing R] :
    groupAlgebraSquaring (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) 3 =
      2 * X 0 * X 3 + X 1 * X 4 + X 1 * X 5 + X 2 * X 4 + X 2 * X 5 := by
  simp only [groupAlgebraSquaring, diagonalPolynomial]
  change ∑ i, ∑ j, C (structureTensor (GroupAlgebras.basis (DihedralGroup 3) R
    (DihedralGroupAlgebras.order 3)) i j 3) * X i * X j = _
  rw [tensor_D3]
  simp [Fin.sum_univ_six, table3]
  ring

/-! The commutator `[e_r, e_s] = e_{rs} - e_{sr} = e_{rs} - e_{r^2 s}` in `R[D_3]`. -/

example (R : Type*) [CommRing R] :
    groupAlgebraCommutator (DihedralGroup 3) R
        (GroupAlgebras.basis (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) 1)
        (GroupAlgebras.basis (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) 3) =
      GroupAlgebras.basis (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) 4 -
        GroupAlgebras.basis (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) 5 := by
  simp only [groupAlgebraCommutator, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, GroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul,
    DihedralGroupAlgebras.order_symm_apply]
  congr 2

/-! The involution sends `e_g` to `e_{g⁻¹}`; on `D_3` it exchanges `e_r` and `e_{r^2}` and fixes
the other basis elements, and `(x^*)_g = x_{g⁻¹}`. -/

example (R : Type*) [CommRing R] (t : Fin 6) :
    groupAlgebraInvolution (DihedralGroup 3) R
        (GroupAlgebras.basis (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) t) =
      GroupAlgebras.basis (DihedralGroup 3) R (DihedralGroupAlgebras.order 3) (![0, 2, 1, 3, 4, 5] t) := by
  simp only [groupAlgebraInvolution, LinearEquiv.coe_coe, GroupAlgebras.basis_apply,
    MonoidAlgebra.mapDomainLinearEquiv_single, Equiv.inv_apply,
    DihedralGroupAlgebras.order_symm_apply]
  congr 1
  revert t
  decide

example (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R] (x : GroupAlgebras G R)
    (g : G) : (groupAlgebraInvolution G R x).coeff g = x.coeff g⁻¹ := by
  simp [groupAlgebraInvolution, MonoidAlgebra.coeff_mapDomainLinearEquiv]

/-! The Fourier transform for the two-dimensional representation `ρ_1` of `D_3` over `ZMod 7`,
with `ω = 2`. -/

/-- `7` is prime. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The values `ρ_1(r^a s^b) = diag(ω^a, ω^{-a}) (0 1; 1 0)^b` on the listed elements of `D_3`. -/
def rho3 : Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  ![!![1, 0; 0, 1], !![2, 0; 0, 4], !![4, 0; 0, 2], !![0, 1; 1, 0], !![0, 2; 4, 0], !![0, 4; 2, 0]]

/-- `ρ_1` as a representation of `D_3`. -/
noncomputable def rho3Hom : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) (ZMod 7) where
  toFun g := rho3 (DihedralGroupAlgebras.order 3 g)
  map_one' := by
    rw [show (1 : DihedralGroup 3) = DihedralGroupAlgebras.element 3 0 by decide,
      ← DihedralGroupAlgebras.order_symm_apply, Equiv.apply_symm_apply]
    decide
  map_mul' g h := by
    obtain ⟨s, rfl⟩ := (DihedralGroupAlgebras.order 3).symm.surjective g
    obtain ⟨t, rfl⟩ := (DihedralGroupAlgebras.order 3).symm.surjective h
    simp only [DihedralGroupAlgebras.order_symm_apply, element_table3]
    simp only [← DihedralGroupAlgebras.order_symm_apply, Equiv.apply_symm_apply]
    revert s t
    decide

/-- The transform of `x = ∑ t, (t + 1) e_t` is `∑ t, (t + 1) ρ_1(g_t) = (3 3; 1 1)`. -/
example : groupAlgebraFourierTransform (DihedralGroup 3) (ZMod 7) 1 (fun _ => 2) (fun _ => rho3Hom)
    (∑ t : Fin 6, ((t : ℕ) + 1 : ZMod 7) •
      GroupAlgebras.basis (DihedralGroup 3) (ZMod 7) (DihedralGroupAlgebras.order 3) t) 0 =
      !![3, 3; 1, 1] := by
  simp only [groupAlgebraFourierTransform, map_sum, map_smul, GroupAlgebras.basis_apply,
    Finset.sum_apply, Pi.smul_apply, matrixValuesExtension_single, one_smul]
  simp only [rho3Hom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.apply_symm_apply, Fin.sum_univ_six]
  decide

/-- On the basis, this transform agrees with the factor `ρ_1` of the dihedral Fourier transform
of M001280. -/
example (t : Fin 6) (i j : Fin 2) :
    groupAlgebraFourierTransform (DihedralGroup 3) (ZMod 7) 1 (fun _ => 2) (fun _ => rho3Hom)
        (GroupAlgebras.basis (DihedralGroup 3) (ZMod 7) (DihedralGroupAlgebras.order 3) t) 0 i j =
      DihedralGroupAlgebras.twoDimRep (2 : ZMod 7) 1 ((t : ℕ) % 3) ((t : ℕ) / 3) i j := by
  simp only [groupAlgebraFourierTransform, GroupAlgebras.basis_apply, matrixValuesExtension_single,
    one_smul, rho3Hom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.apply_symm_apply,
    DihedralGroupAlgebras.twoDimRep, ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide)]
  have h : ∀ t : Fin 6, rho3 t = !![2 ^ (1 * ((t : ℕ) % 3)), 0; 0, 4 ^ (1 * ((t : ℕ) % 3))] *
      !![0, 1; 1, 0] ^ ((t : ℕ) / 3) := by
    decide
  rw [h]

/-! The extraspecial group of order `3^3` and exponent `3`. -/

example : Fintype.card (ExtraspecialGroup 3 1) = 3 ^ 3 := by
  simp [Fintype.card_congr ExtraspecialGroup.equivTriple]

/-- Every element has order dividing `3`. -/
example : ∀ a b c : ZMod 3, (⟨![a], ![b], c⟩ : ExtraspecialGroup 3 1) ^ 3 = 1 := by
  decide

/-- The center is `{(0, 0, c)}`, of order `3`, so the group is not abelian. -/
example : ∀ a b c : ZMod 3, (∀ a' b' c' : ZMod 3,
    (⟨![a], ![b], c⟩ : ExtraspecialGroup 3 1) * ⟨![a'], ![b'], c'⟩ =
      ⟨![a'], ![b'], c'⟩ * ⟨![a], ![b], c⟩) ↔ a = 0 ∧ b = 0 := by
  decide

/-- Every element of the group of order `5^3` has order dividing `5`. -/
example : ∀ a b c : ZMod 5, (⟨![a], ![b], c⟩ : ExtraspecialGroup 5 1) ^ 5 = 1 := by
  decide

/-- The commutators for `m = 2` are `(0, 0, a · b' - a' · b)`. -/
example (a b a' b' : Fin 2 → ZMod 3) (c c' : ZMod 3) :
    let g : ExtraspecialGroup 3 2 := ⟨a, b, c⟩
    let h : ExtraspecialGroup 3 2 := ⟨a', b', c'⟩
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, ∑ i, (a i * b' i - a' i * b i)⟩ := by
  intro g h
  ext i
  · simp [g, h]
  · simp [g, h]
  · simp only [ExtraspecialGroup.mul_c, ExtraspecialGroup.inv_c, ExtraspecialGroup.mul_a,
      ExtraspecialGroup.inv_a, ExtraspecialGroup.inv_b, Fin.sum_univ_two,
      Pi.add_apply, Pi.neg_apply, g, h]
    ring

/-- The element `(a, b, c) = (1, 2, 0)` of the group of order `27` has the number
`1 · 9 + 2 · 3 + 0 = 15` in lexicographic order. -/
example : ExtraspecialGroup.order 3 1 ⟨![1], ![2], 0⟩ = 15 := by
  decide

/-! The extraspecial group of order `3^5` (`m = 2`): numbering and a product of basis elements,
computed outside Lean from the lexicographic order of `(a_1, a_2, b_1, b_2, c)` and the product
`(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a · b')`. -/

/-- `3` is prime. -/
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The elements with `a = (1, 0)` and `a = (0, 1)` have the numbers `81` and `27`, so `a_1` is the
most significant digit, and `((0, 0), (0, 1), 2)` has the number `5`. -/
example : (ExtraspecialGroup.order 3 2 ⟨![1, 0], ![0, 0], 0⟩ : ℕ) = 81 ∧
    (ExtraspecialGroup.order 3 2 ⟨![0, 1], ![0, 0], 0⟩ : ℕ) = 27 ∧
    (ExtraspecialGroup.order 3 2 ⟨![0, 0], ![0, 1], 2⟩ : ℕ) = 5 := by
  decide +kernel

/-- The elements of numbers `81`, `18`, `101`, and `99`. -/
theorem order_symm_81_18_101_99 :
    (ExtraspecialGroup.order 3 2).symm ⟨81, by decide⟩ = ⟨![1, 0], ![0, 0], 0⟩ ∧
      (ExtraspecialGroup.order 3 2).symm ⟨18, by decide⟩ = ⟨![0, 0], ![2, 0], 0⟩ ∧
      (ExtraspecialGroup.order 3 2).symm ⟨101, by decide⟩ = ⟨![1, 0], ![2, 0], 2⟩ ∧
      (ExtraspecialGroup.order 3 2).symm ⟨99, by decide⟩ = ⟨![1, 0], ![2, 0], 0⟩ := by
  decide +kernel

/-- With `g = ((1, 0), (0, 0), 0)` and `h = ((0, 0), (2, 0), 0)`, the product `e_g e_h` is `e_{gh}`
with `gh = ((1, 0), (2, 0), a · b') = ((1, 0), (2, 0), 2)` of number `101`, while `e_h e_g` is
`e_{hg}` with `hg = ((1, 0), (2, 0), 0)` of number `99`. -/
example (R : Type*) [CommRing R] :
    let e := GroupAlgebras.basis (ExtraspecialGroup 3 2) R (ExtraspecialGroup.order 3 2)
    extraspecialGroupAlgebraMultiplication 3 2 (by decide) (by decide) R (e ⟨81, by decide⟩)
        (e ⟨18, by decide⟩) = e ⟨101, by decide⟩ ∧
      extraspecialGroupAlgebraMultiplication 3 2 (by decide) (by decide) R (e ⟨18, by decide⟩)
        (e ⟨81, by decide⟩) = e ⟨99, by decide⟩ := by
  intro e
  obtain ⟨s1, s2, s3, s4⟩ := order_symm_81_18_101_99
  simp only [e, extraspecialGroupAlgebraMultiplication, LinearMap.mul_apply',
    GroupAlgebras.basis_apply, s1, s2, s3, s4, MonoidAlgebra.single_mul_single, one_mul]
  constructor <;> congr 1 <;> decide +kernel

end Catalogue.Tests.GroupAlgebras
