import OpenTanuki.RepresentationTheory.ClebschGordan

/-! Checks of the normalized Clebsch–Gordan tensors of SO(3) and SU(2) against tensors
computed independently from the equivariance equations, with the generator matrices obtained
by differentiating polynomials, and validated against the Condon–Shortley tables of sympy by
`validate_cg.py`. Each value is proved by the uniqueness of normalized equivariant tensors. -/

namespace OpenTanuki.Tests.ClebschGordan

open OpenTanuki OpenTanuki.RepresentationTheory

/-- A tensor from its entries in the lexicographic order of `(i, j, o)`. -/
def tensorOfList (m n k : ℕ) (L : List ℚ) : Tensor m n k ℚ :=
  fun i j o => L.getD ((i.val * n + j.val) * k + o.val) 0

set_option maxRecDepth 100000 in
theorem clebschGordan_0_0_0 : clebschGordan 0 0 0 =
    tensorOfList 1 1 1 [1] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_0_0_1 : clebschGordan 0 0 1 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

theorem clebschGordan_0_0_2 : clebschGordan 0 0 2 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

theorem clebschGordan_0_1_0 : clebschGordan 0 1 0 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_0_1_1 : clebschGordan 0 1 1 =
    tensorOfList 1 3 3 [1, 0, 0, 0, 1, 0, 0, 0, 1] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_0_1_2 : clebschGordan 0 1 2 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

theorem clebschGordan_0_2_0 : clebschGordan 0 2 0 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

theorem clebschGordan_0_2_1 : clebschGordan 0 2 1 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_0_2_2 : clebschGordan 0 2 2 =
    tensorOfList 1 5 5 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_1_0_0 : clebschGordan 1 0 0 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_1_0_1 : clebschGordan 1 0 1 =
    tensorOfList 3 1 3 [1, 0, 0, 0, 1, 0, 0, 0, 1] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_1_0_2 : clebschGordan 1 0 2 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_1_1_0 : clebschGordan 1 1 0 =
    tensorOfList 3 3 1 [1, 0, 0, 0, 1, 0, 0, 0, 1] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_1_1_1 : clebschGordan 1 1 1 =
    tensorOfList 3 3 3 [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_1_1_2 : clebschGordan 1 1 2 =
    tensorOfList 3 3 5 [0, 0, 2, 0, 3, 0, -6, 0, 0, 0, -3, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -6, 0, -3, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 2, 0, -3] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_1_2_0 : clebschGordan 1 2 0 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_1_2_1 : clebschGordan 1 2 1 =
    tensorOfList 3 5 3 [0, 0, 2, 0, 1, 0, -1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 2] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_1_2_2 : clebschGordan 1 2 2 =
    tensorOfList 3 5 5 [0, 4, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 2, 0, -1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -2, 0, -1, 0, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_2_0_0 : clebschGordan 2 0 0 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

theorem clebschGordan_2_0_1 : clebschGordan 2 0 1 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_2_0_2 : clebschGordan 2 0 2 =
    tensorOfList 5 1 5 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_2_1_0 : clebschGordan 2 1 0 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_2_1_1 : clebschGordan 2 1 1 =
    tensorOfList 5 3 3 [0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_2_1_2 : clebschGordan 2 1 2 =
    tensorOfList 5 3 5 [0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -4, 0, -1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, -1, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 2, 0, -1, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 4, 0, 0, 0] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_2_2_0 : clebschGordan 2 2 0 =
    tensorOfList 5 5 1 [4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_2_2_1 : clebschGordan 2 2 1 =
    tensorOfList 5 5 3 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 8, 0, -2, 0, 0, 0, 0, 0, 0, 0, -3, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 3, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 3, 0, 0, 0, 0, 0, -2, 0, 0, 0, -8, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_2_2_2 : clebschGordan 2 2 2 =
    tensorOfList 5 5 5 [0, 0, 16, 0, 0, 0, 0, 0, -12, 0, 12, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, -2, 0, 3, 0, -6, 0, 0, 0, -3, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 12, 0, -12, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, -2, 0, -3, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, -12, 0, 0, 0, 16, 0, 0] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_1_2_3 : clebschGordan 1 2 3 =
    tensorOfList 3 5 7 [0, 0, 0, 0, 4, 0, 5, 0, 0, 0, 2, 0, 5, 0, 0, 0, -12, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, -5, 0, -4, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, -10, 0, -5, 0, 4, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 2, 0, -5, 0, 0, 0, 0, 0, 4, 0, -5] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_2_1_3 : clebschGordan 2 1 3 =
    tensorOfList 5 3 7 [0, 0, 0, 0, 4, 0, 5, 0, -10, 0, 0, 0, 0, 0, -5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 0, 0, 0, -8, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 2, 0, -5, 0, -5, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 4, 0, -5] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordan_2_2_3 : clebschGordan 2 2 3 =
    tensorOfList 5 5 7 [0, 0, 0, 0, 0, 0, 0, 5, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, -12, 0, 5, 0, 0, 0, 8, 0, 0, 0, -5, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -12, 0, -5, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -5, 0, 0, 0, 4, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, -12, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 12, 0, 5, 0, -30, 0, 0, 0, 0, 0, -5, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

theorem clebschGordan_1_1_3 : clebschGordan 1 1 3 = 0 :=
  SO3Rep.clebschGordan_of_not_triangle (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordan_0_3_3 : clebschGordan 0 3 3 =
    tensorOfList 1 7 7 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  (SO3Rep.eq_clebschGordan ((SO3Rep.isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_0_0_0 : clebschGordanSU2 0 0 0 =
    tensorOfList 1 1 1 [1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_0_0_1 : clebschGordanSU2 0 0 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 0 1).mp h) (by decide)

theorem clebschGordanSU2_0_0_2 : clebschGordanSU2 0 0 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 0 2).mp h) (by decide)

theorem clebschGordanSU2_0_0_3 : clebschGordanSU2 0 0 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 0 3).mp h) (by decide)

theorem clebschGordanSU2_0_1_0 : clebschGordanSU2 0 1 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 1 0).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_0_1_1 : clebschGordanSU2 0 1 1 =
    tensorOfList 1 2 2 [1, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_0_1_2 : clebschGordanSU2 0 1 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 1 2).mp h) (by decide)

theorem clebschGordanSU2_0_1_3 : clebschGordanSU2 0 1 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 1 3).mp h) (by decide)

theorem clebschGordanSU2_0_2_0 : clebschGordanSU2 0 2 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 2 0).mp h) (by decide)

theorem clebschGordanSU2_0_2_1 : clebschGordanSU2 0 2 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 2 1).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_0_2_2 : clebschGordanSU2 0 2 2 =
    tensorOfList 1 3 3 [1, 0, 0, 0, 1, 0, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_0_2_3 : clebschGordanSU2 0 2 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 2 3).mp h) (by decide)

theorem clebschGordanSU2_0_3_0 : clebschGordanSU2 0 3 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 3 0).mp h) (by decide)

theorem clebschGordanSU2_0_3_1 : clebschGordanSU2 0 3 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 3 1).mp h) (by decide)

theorem clebschGordanSU2_0_3_2 : clebschGordanSU2 0 3 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 0 3 2).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_0_3_3 : clebschGordanSU2 0 3 3 =
    tensorOfList 1 4 4 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_1_0_0 : clebschGordanSU2 1 0 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 0 0).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_1_0_1 : clebschGordanSU2 1 0 1 =
    tensorOfList 2 1 2 [1, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_1_0_2 : clebschGordanSU2 1 0 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 0 2).mp h) (by decide)

theorem clebschGordanSU2_1_0_3 : clebschGordanSU2 1 0 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 0 3).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_1_1_0 : clebschGordanSU2 1 1 0 =
    tensorOfList 2 2 1 [0, 1, -1, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_1_1_1 : clebschGordanSU2 1 1 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 1 1).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_1_1_2 : clebschGordanSU2 1 1 2 =
    tensorOfList 2 2 3 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_1_1_3 : clebschGordanSU2 1 1 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 1 3).mp h) (by decide)

theorem clebschGordanSU2_1_2_0 : clebschGordanSU2 1 2 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 2 0).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_1_2_1 : clebschGordanSU2 1 2 1 =
    tensorOfList 2 3 2 [0, 0, 1, 0, 0, 2, -2, 0, 0, -1, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_1_2_2 : clebschGordanSU2 1 2 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 2 2).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_1_2_3 : clebschGordanSU2 1 2 3 =
    tensorOfList 2 3 4 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_1_3_0 : clebschGordanSU2 1 3 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 3 0).mp h) (by decide)

theorem clebschGordanSU2_1_3_1 : clebschGordanSU2 1 3 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 3 1).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_1_3_2 : clebschGordanSU2 1 3 2 =
    tensorOfList 2 4 3 [0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, -3, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_1_3_3 : clebschGordanSU2 1 3 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 1 3 3).mp h) (by decide)

theorem clebschGordanSU2_2_0_0 : clebschGordanSU2 2 0 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 0 0).mp h) (by decide)

theorem clebschGordanSU2_2_0_1 : clebschGordanSU2 2 0 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 0 1).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_2_0_2 : clebschGordanSU2 2 0 2 =
    tensorOfList 3 1 3 [1, 0, 0, 0, 1, 0, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_2_0_3 : clebschGordanSU2 2 0 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 0 3).mp h) (by decide)

theorem clebschGordanSU2_2_1_0 : clebschGordanSU2 2 1 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 1 0).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_2_1_1 : clebschGordanSU2 2 1 1 =
    tensorOfList 3 2 2 [0, 0, 2, 0, -1, 0, 0, 1, 0, -2, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_2_1_2 : clebschGordanSU2 2 1 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 1 2).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_2_1_3 : clebschGordanSU2 2 1 3 =
    tensorOfList 3 2 4 [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_2_2_0 : clebschGordanSU2 2 2 0 =
    tensorOfList 3 3 1 [0, 0, 2, 0, -1, 0, 2, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_2_2_1 : clebschGordanSU2 2 2 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 2 1).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_2_2_2 : clebschGordanSU2 2 2 2 =
    tensorOfList 3 3 3 [0, 0, 0, 1, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 0, -1, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_2_2_3 : clebschGordanSU2 2 2 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 2 3).mp h) (by decide)

theorem clebschGordanSU2_2_3_0 : clebschGordanSU2 2 3 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 3 0).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_2_3_1 : clebschGordanSU2 2 3 1 =
    tensorOfList 3 4 2 [0, 0, 0, 0, 1, 0, 0, 3, 0, 0, -1, 0, 0, -1, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_2_3_2 : clebschGordanSU2 2 3 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 2 3 2).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_2_3_3 : clebschGordanSU2 2 3 3 =
    tensorOfList 3 4 4 [0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, -6, 0, 0, 0, 0, -4, 0, 0, 0, 0, -2, 0, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_3_0_0 : clebschGordanSU2 3 0 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 0 0).mp h) (by decide)

theorem clebschGordanSU2_3_0_1 : clebschGordanSU2 3 0 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 0 1).mp h) (by decide)

theorem clebschGordanSU2_3_0_2 : clebschGordanSU2 3 0 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 0 2).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_3_0_3 : clebschGordanSU2 3 0 3 =
    tensorOfList 4 1 4 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_3_1_0 : clebschGordanSU2 3 1 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 1 0).mp h) (by decide)

theorem clebschGordanSU2_3_1_1 : clebschGordanSU2 3 1 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 1 1).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_3_1_2 : clebschGordanSU2 3 1 2 =
    tensorOfList 4 2 3 [0, 0, 0, 3, 0, 0, -1, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 1, 0, 0, -3, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_3_1_3 : clebschGordanSU2 3 1 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 1 3).mp h) (by decide)

theorem clebschGordanSU2_3_2_0 : clebschGordanSU2 3 2 0 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 2 0).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_3_2_1 : clebschGordanSU2 3 2 1 =
    tensorOfList 4 3 2 [0, 0, 0, 0, 3, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 3, 0, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_3_2_2 : clebschGordanSU2 3 2 2 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 2 2).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_3_2_3 : clebschGordanSU2 3 2 3 =
    tensorOfList 4 3 4 [0, 0, 0, 0, 3, 0, 0, 0, 0, 6, 0, 0, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, -6, 0, 0, 0, 0, -3, 0, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_3_3_0 : clebschGordanSU2 3 3 0 =
    tensorOfList 4 4 1 [0, 0, 0, 3, 0, 0, -1, 0, 0, 1, 0, 0, -3, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_3_3_1 : clebschGordanSU2 3 3 1 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 3 1).mp h) (by decide)

set_option maxRecDepth 100000 in
theorem clebschGordanSU2_3_3_2 : clebschGordanSU2 3 3 2 =
    tensorOfList 4 4 3 [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 9, 0, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 3, 3, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 9, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] :=
  (SU2Rep.eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

theorem clebschGordanSU2_3_3_3 : clebschGordanSU2 3 3 3 = 0 := by
  by_contra h
  exact absurd ((SU2Rep.clebschGordanSU2_ne_zero_iff 3 3 3).mp h) (by decide)

/-- The border rank bound for the Clebsch–Gordan tensor `V_1 × V_1 → V_2`. -/
example : 5 ≤ borderRank (clebschGordan 1 1 2) :=
  le_trans (by decide) (SO3Rep.le_borderRank_clebschGordan (by decide))

end OpenTanuki.Tests.ClebschGordan
