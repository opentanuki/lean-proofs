import Catalogue.ZeroSchurAlgebras

/-! Checks of the 0-Schur definitions against the records O000264, M000514, M000814, and M000815.
The open orbits were computed outside Lean from the record's text: all `n`-step flags in `F_2^r`
were enumerated, the orbits of pairs recorded by the dimensions of the intersections, and for
each composable pair of orbits `A` and `B` the orbits of the composites `(F, F'')` collected; among
them a unique one has the largest dimension `r^2 - ∑_{k ≤ i, l ≤ j} C_ij C_kl` (that of the
general linear group minus that of the stabilizer of a pair of flags), which is `A * B`. The
Python model also checks that the product is associative and that the sum of the `e_D` for the
diagonal matrices `D` is the identity. -/

namespace Catalogue.Tests.ZeroSchurAlgebras

open Catalogue OpenTanuki MvPolynomial Module ZeroSchurAlgebras

/-! The open orbits `A * B` of all composable pairs for `(n, r) = (2, 2)`, listed by `A` and then `B`
in the order of the basis, with `[]` for the pairs that are not composable. -/

example : ((List.range 10).flatMap fun a => (List.range 10).map fun b =>
    let A := (SchurAlgebras.matrices 2 2).getD a []
    let B := (SchurAlgebras.matrices 2 2).getD b []
    if colSums 2 A = rowSums 2 B then star 2 A B else []) =
    [[0, 0, 0, 2], [0, 0, 1, 1], [0, 0, 2, 0], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 2], [0, 0, 1, 1], [], [0, 0, 1, 1], [0, 0, 2, 0], [], [], [], [], [], [], [], [0, 0, 0, 2], [], [], [0, 0, 1, 1], [0, 0, 2, 0], [0, 1, 0, 1], [0, 1, 1, 0], [1, 0, 1, 0], [], [], [], [], [], [], [], [], [], [], [0, 1, 0, 1], [0, 1, 1, 0], [], [0, 1, 1, 0], [1, 0, 1, 0], [], [], [0, 2, 0, 0], [1, 1, 0, 0], [2, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [0, 1, 0, 1], [0, 1, 1, 0], [], [1, 0, 0, 1], [1, 0, 1, 0], [], [], [], [], [], [], [], [0, 1, 0, 1], [], [], [0, 1, 1, 0], [1, 0, 1, 0], [], [], [], [0, 2, 0, 0], [1, 1, 0, 0], [], [1, 1, 0, 0], [2, 0, 0, 0], [], [], [], [], [], [], [], [0, 2, 0, 0], [], [], [1, 1, 0, 0], [2, 0, 0, 0]] := by
  decide

/-! The open orbits `A * B` of all composable pairs for `(n, r) = (2, 3)`, listed by `A` and then `B`
in the order of the basis, with `[]` for the pairs that are not composable. -/

set_option maxRecDepth 100000 in
example : ((List.range 20).flatMap fun a => (List.range 20).map fun b =>
    let A := (SchurAlgebras.matrices 2 3).getD a []
    let B := (SchurAlgebras.matrices 2 3).getD b []
    if colSums 2 A = rowSums 2 B then star 2 A B else []) =
    [[0, 0, 0, 3], [0, 0, 1, 2], [0, 0, 2, 1], [0, 0, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 3], [0, 0, 1, 2], [0, 0, 2, 1], [], [], [], [0, 0, 1, 2], [0, 0, 2, 1], [0, 0, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 3], [0, 0, 1, 2], [], [], [], [], [0, 0, 1, 2], [0, 0, 2, 1], [], [0, 0, 2, 1], [0, 0, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 3], [], [], [], [], [], [0, 0, 1, 2], [], [], [0, 0, 2, 1], [0, 0, 3, 0], [0, 1, 0, 2], [0, 1, 1, 1], [0, 1, 2, 0], [1, 0, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 0, 2], [0, 1, 1, 1], [0, 1, 2, 0], [], [], [], [0, 1, 1, 1], [0, 1, 2, 0], [1, 0, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 0, 2], [0, 1, 1, 1], [], [], [], [], [0, 1, 1, 1], [0, 1, 2, 0], [], [0, 1, 2, 0], [1, 0, 2, 0], [], [], [0, 2, 0, 1], [0, 2, 1, 0], [1, 1, 1, 0], [2, 0, 1, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 2, 0, 1], [0, 2, 1, 0], [1, 1, 1, 0], [], [], [], [0, 2, 1, 0], [1, 1, 1, 0], [2, 0, 1, 0], [], [], [], [], [], [], [], [0, 3, 0, 0], [1, 2, 0, 0], [2, 1, 0, 0], [3, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 0, 2], [0, 1, 1, 1], [0, 1, 2, 0], [], [], [], [1, 0, 0, 2], [1, 0, 1, 1], [1, 0, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 0, 2], [0, 1, 1, 1], [], [], [], [], [0, 1, 1, 1], [0, 1, 2, 0], [], [1, 0, 1, 1], [1, 0, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 0, 2], [], [], [], [], [], [0, 1, 1, 1], [], [], [0, 1, 2, 0], [1, 0, 2, 0], [], [], [], [], [0, 2, 0, 1], [0, 2, 1, 0], [1, 1, 1, 0], [], [], [], [1, 1, 0, 1], [1, 1, 1, 0], [2, 0, 1, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 2, 0, 1], [0, 2, 1, 0], [], [], [], [], [0, 2, 1, 0], [1, 1, 1, 0], [], [1, 1, 1, 0], [2, 0, 1, 0], [], [], [], [], [], [], [0, 3, 0, 0], [1, 2, 0, 0], [2, 1, 0, 0], [], [], [], [1, 2, 0, 0], [2, 1, 0, 0], [3, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 2, 0, 1], [0, 2, 1, 0], [], [], [], [], [1, 1, 0, 1], [1, 1, 1, 0], [], [2, 0, 0, 1], [2, 0, 1, 0], [], [], [], [], [], [], [], [], [], [], [], [0, 2, 0, 1], [], [], [], [], [], [0, 2, 1, 0], [], [], [1, 1, 1, 0], [2, 0, 1, 0], [], [], [], [], [], [], [], [0, 3, 0, 0], [1, 2, 0, 0], [], [], [], [], [1, 2, 0, 0], [2, 1, 0, 0], [], [2, 1, 0, 0], [3, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [0, 3, 0, 0], [], [], [], [], [], [1, 2, 0, 0], [], [], [2, 1, 0, 0], [3, 0, 0, 0]] := by
  decide

/-! Rows of open orbits `A * B` for `(n, r) = (3, 2)`: for three matrices `A`, the values for all `B` in
the order of the basis, `[]` when not composable. -/

set_option maxRecDepth 100000 in
example : (List.range 45).map (fun b =>
    let A := (SchurAlgebras.matrices 3 2).getD 28 []
    let B := (SchurAlgebras.matrices 3 2).getD b []
    if colSums 3 A = rowSums 3 B then star 3 A B else []) =
    [[], [], [], [], [], [], [0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0], [], [0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0], [], [], [1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] := by
  decide

set_option maxRecDepth 100000 in
example : (List.range 45).map (fun b =>
    let A := (SchurAlgebras.matrices 3 2).getD 35 []
    let B := (SchurAlgebras.matrices 3 2).getD b []
    if colSums 3 A = rowSums 3 B then star 3 A B else []) =
    [[], [], [], [], [], [], [], [], [], [0, 0, 2, 0, 0, 0, 0, 0, 0], [], [], [], [0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0], [], [], [], [1, 0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] := by
  decide

set_option maxRecDepth 100000 in
example : (List.range 45).map (fun b =>
    let A := (SchurAlgebras.matrices 3 2).getD 29 []
    let B := (SchurAlgebras.matrices 3 2).getD b []
    if colSums 3 A = rowSums 3 B then star 3 A B else []) =
    [[], [], [], [], [], [], [], [], [], [0, 0, 1, 0, 0, 0, 0, 0, 1], [], [], [], [0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0], [], [], [], [0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] := by
  decide

/-! Products of basis elements for `(n, r) = (2, 2)`. -/

-- [0, 0, 1, 1] * [0, 1, 0, 1] = [0, 0, 0, 2]
example (F : Type*) [Field F] :
    ZeroSchurAlgebras.basis 2 2 F ⟨1, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨3, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨0, by decide⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  obtain ⟨k, hk⟩ := k
  have hk10 : k < 10 := by rwa [show (SchurAlgebras.matrices 2 2).length = 10 by decide] at hk
  interval_cases k <;> simp (config := { decide := true }) [tensor]

-- [0, 0, 1, 1] * [1, 0, 0, 1] = [0, 0, 1, 1]
example (F : Type*) [Field F] :
    ZeroSchurAlgebras.basis 2 2 F ⟨1, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨6, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨1, by decide⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  obtain ⟨k, hk⟩ := k
  have hk10 : k < 10 := by rwa [show (SchurAlgebras.matrices 2 2).length = 10 by decide] at hk
  interval_cases k <;> simp (config := { decide := true }) [tensor]

-- [1, 0, 0, 1] * [1, 0, 1, 0] = [1, 0, 1, 0]
example (F : Type*) [Field F] :
    ZeroSchurAlgebras.basis 2 2 F ⟨6, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨7, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨7, by decide⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  obtain ⟨k, hk⟩ := k
  have hk10 : k < 10 := by rwa [show (SchurAlgebras.matrices 2 2).length = 10 by decide] at hk
  interval_cases k <;> simp (config := { decide := true }) [tensor]

-- [0, 1, 0, 1] * [0, 0, 0, 2] = [0, 1, 0, 1]
example (F : Type*) [Field F] :
    ZeroSchurAlgebras.basis 2 2 F ⟨3, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨0, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨3, by decide⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  obtain ⟨k, hk⟩ := k
  have hk10 : k < 10 := by rwa [show (SchurAlgebras.matrices 2 2).length = 10 by decide] at hk
  interval_cases k <;> simp (config := { decide := true }) [tensor]

-- [0, 2, 0, 0] * [2, 0, 0, 0] = 0
example (F : Type*) [Field F] :
    ZeroSchurAlgebras.basis 2 2 F ⟨5, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  simp (config := { decide := true }) [tensor]

-- [0, 1, 1, 0] * [2, 0, 0, 0] = 0
example (F : Type*) [Field F] :
    ZeroSchurAlgebras.basis 2 2 F ⟨4, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  simp (config := { decide := true }) [tensor]

/-- The sum of the `e_D` over the diagonal matrices `D` is a left identity on `e_A` for `A = [2, 0, 0, 0]`. -/
example (F : Type*) [Field F] :
    (ZeroSchurAlgebras.basis 2 2 F ⟨0, by decide⟩ + ZeroSchurAlgebras.basis 2 2 F ⟨6, by decide⟩ + ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩) * ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ := by
  have h0 : ZeroSchurAlgebras.basis 2 2 F ⟨0, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ = 0 := by
    refine StructAlg.ext fun k => ?_
    rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
    simp (config := { decide := true }) [tensor]
  have h1 : ZeroSchurAlgebras.basis 2 2 F ⟨6, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ = 0 := by
    refine StructAlg.ext fun k => ?_
    rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
    simp (config := { decide := true }) [tensor]
  have h2 : ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨9, by decide⟩ := by
    refine StructAlg.ext fun k => ?_
    rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
    obtain ⟨k, hk⟩ := k
    have hk10 : k < 10 := by rwa [show (SchurAlgebras.matrices 2 2).length = 10 by decide] at hk
    interval_cases k <;> simp (config := { decide := true }) [tensor]
  rw [add_mul, add_mul, h0, h1, h2]
  simp

/-- A commutator for `(n, r) = (2, 2)`. -/
example (F : Type*) [Field F] :
    zeroSchurCommutator 2 2 F (ZeroSchurAlgebras.basis 2 2 F ⟨1, by decide⟩) (ZeroSchurAlgebras.basis 2 2 F ⟨3, by decide⟩) =
      ZeroSchurAlgebras.basis 2 2 F ⟨0, by decide⟩ - ZeroSchurAlgebras.basis 2 2 F ⟨4, by decide⟩ := by
  have h₁ : ZeroSchurAlgebras.basis 2 2 F ⟨1, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨3, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨0, by decide⟩ := by
    refine StructAlg.ext fun k => ?_
    rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
    obtain ⟨k, hk⟩ := k
    have hk10 : k < 10 := by rwa [show (SchurAlgebras.matrices 2 2).length = 10 by decide] at hk
    interval_cases k <;> simp (config := { decide := true }) [tensor]
  have h₂ : ZeroSchurAlgebras.basis 2 2 F ⟨3, by decide⟩ * ZeroSchurAlgebras.basis 2 2 F ⟨1, by decide⟩ = ZeroSchurAlgebras.basis 2 2 F ⟨4, by decide⟩ := by
    refine StructAlg.ext fun k => ?_
    rw [ZeroSchurAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
    obtain ⟨k, hk⟩ := k
    have hk10 : k < 10 := by rwa [show (SchurAlgebras.matrices 2 2).length = 10 by decide] at hk
    interval_cases k <;> simp (config := { decide := true }) [tensor]
  rw [zeroSchurCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-- The coordinate 3 of the square for `(n, r) = (2, 1)`, with the basis `E_22, E_21, E_12, E_11`. -/
example (F : Type*) [Field F] :
    zeroSchurSquaring 2 1 F ⟨3, by decide⟩ =
      X (⟨2, by decide⟩ : Fin (SchurAlgebras.matrices 2 1).length) * X ⟨1, by decide⟩ + X (⟨3, by decide⟩ : Fin (SchurAlgebras.matrices 2 1).length) * X ⟨3, by decide⟩ := by
  simp only [zeroSchurSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    ZeroSchurAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (SchurAlgebras.matrices 2 1).length = 4 by decide), Fin.sum_univ_four]
  simp (config := { decide := true }) [tensor]

/-- The coordinate 2 of the square for `(n, r) = (2, 1)`, with the basis `E_22, E_21, E_12, E_11`. -/
example (F : Type*) [Field F] :
    zeroSchurSquaring 2 1 F ⟨2, by decide⟩ =
      X (⟨2, by decide⟩ : Fin (SchurAlgebras.matrices 2 1).length) * X ⟨0, by decide⟩ + X (⟨3, by decide⟩ : Fin (SchurAlgebras.matrices 2 1).length) * X ⟨2, by decide⟩ := by
  simp only [zeroSchurSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    ZeroSchurAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (SchurAlgebras.matrices 2 1).length = 4 by decide), Fin.sum_univ_four]
  simp (config := { decide := true }) [tensor]

/-- The coordinate 0 of the square for `(n, r) = (2, 2)`, a noncommutative case. -/
example (F : Type*) [Field F] :
    zeroSchurSquaring 2 2 F ⟨0, by decide⟩ =
      X (⟨0, by decide⟩ : Fin (SchurAlgebras.matrices 2 2).length) * X ⟨0, by decide⟩ +
        X (⟨1, by decide⟩ : Fin (SchurAlgebras.matrices 2 2).length) * X ⟨3, by decide⟩ +
        X (⟨2, by decide⟩ : Fin (SchurAlgebras.matrices 2 2).length) * X ⟨5, by decide⟩ := by
  simp only [zeroSchurSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    ZeroSchurAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (SchurAlgebras.matrices 2 2).length = 10 by decide), Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp (config := { decide := true }) [tensor]
  ring

end Catalogue.Tests.ZeroSchurAlgebras
