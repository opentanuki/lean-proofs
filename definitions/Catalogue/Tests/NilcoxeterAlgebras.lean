import Catalogue.NilcoxeterAlgebras
import Catalogue.Tests.CoxeterDihedral

/-! Checks of the nilCoxeter definitions against the records O000262, M000512, M000810, M000811,
and M000905, for every finite Coxeter system with an enumeration of its elements: the record's
product `u_x u_y = u_{xy}` when `ℓ(xy) = ℓ(x) + ℓ(y)` and `0` otherwise, in particular
`u_s^2 = 0` for a simple reflection `s`, and the anti-involution `u_w ↦ u_{w⁻¹}`; and products, a commutator, the anti-involution, and
squaring on the Coxeter system of type `A₂` on the dihedral group of order `6`. -/

namespace Catalogue.Tests.NilcoxeterAlgebras

open Catalogue OpenTanuki MvPolynomial Module NilcoxeterAlgebras

section General

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
  (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F]

/-- `u_x u_y = u_{xy}` when the lengths add. -/
example (x y : W) (h : cs.length (x * y) = cs.length x + cs.length y) :
    NilcoxeterAlgebras.basis cs e F (e.symm x) * NilcoxeterAlgebras.basis cs e F (e.symm y) =
      NilcoxeterAlgebras.basis cs e F (e.symm (x * y)) := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  by_cases hk : e.symm (x * y) = k
  · subst hk
    simp [tensor, h]
  · have : x * y ≠ e k := fun h' => hk (by rw [h', Equiv.symm_apply_apply])
    simp [tensor, this, hk]

/-- `u_x u_y = 0` when the lengths do not add. -/
example (x y : W) (h : cs.length (x * y) ≠ cs.length x + cs.length y) :
    NilcoxeterAlgebras.basis cs e F (e.symm x) * NilcoxeterAlgebras.basis cs e F (e.symm y) = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  simp only [tensor, Equiv.apply_symm_apply, ite_eq_right_iff, and_imp]
  intro hk
  rw [← hk]
  exact fun h' => absurd h' h

/-- `u_s^2 = 0` for a simple reflection `s`. -/
example (i : B) :
    NilcoxeterAlgebras.basis cs e F (e.symm (cs.simple i)) *
      NilcoxeterAlgebras.basis cs e F (e.symm (cs.simple i)) = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  simp only [tensor, Equiv.apply_symm_apply, ite_eq_right_iff, and_imp]
  intro hk
  rw [← hk, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
  omega

/-- The anti-involution sends `u_w` to `u_{w⁻¹}`. -/
example (w : W) :
    nilcoxeterAntiInvolution cs e F (NilcoxeterAlgebras.basis cs e F (e.symm w)) =
      NilcoxeterAlgebras.basis cs e F (e.symm w⁻¹) :=
  basisRelabel_basis _ _ (by simp) fun c hc => by
    rw [decide_eq_true_eq, Equiv.apply_symm_apply] at hc
    rw [← hc, Equiv.symm_apply_apply]

end General

/-! ### The dihedral group of order 6

The Coxeter system of type `A₂` on `DihedralGroup 3` of `Catalogue.Tests.CoxeterDihedral`, with the
basis `u_{r 0}, u_{r 1}, u_{r 2}, u_{sr 0}, u_{sr 1}, u_{sr 2}` and `s₀ = sr 0`, `s₁ = sr 1`. The
products were computed outside Lean from the record's rule, with the lengths found by a
breadth-first search from the generators. -/

section Dihedral

open CoxeterDihedral

/-- `u_{sr 0} u_{sr 1} = u_{r 1}`. -/
example (F : Type*) [Field F] : NilcoxeterAlgebras.basis cs eS F 3 * NilcoxeterAlgebras.basis cs eS F 4 = NilcoxeterAlgebras.basis cs eS F 1 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  fin_cases k <;> simp [tensor]

/-- `u_{sr 1} u_{sr 0} = u_{r 2}`. -/
example (F : Type*) [Field F] : NilcoxeterAlgebras.basis cs eS F 4 * NilcoxeterAlgebras.basis cs eS F 3 = NilcoxeterAlgebras.basis cs eS F 2 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  fin_cases k <;> simp [tensor]

/-- `u_{r 1} u_{sr 0} = u_{sr 2}`. -/
example (F : Type*) [Field F] : NilcoxeterAlgebras.basis cs eS F 1 * NilcoxeterAlgebras.basis cs eS F 3 = NilcoxeterAlgebras.basis cs eS F 5 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  fin_cases k <;> simp [tensor]

/-- `u_{sr 0} u_{r 1} = 0`, since `ℓ(sr 0 · r 1) = 1` is not `1 + 2`. -/
example (F : Type*) [Field F] : NilcoxeterAlgebras.basis cs eS F 3 * NilcoxeterAlgebras.basis cs eS F 1 = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  fin_cases k <;> simp [tensor]

/-- `u_{sr 0} u_{sr 0} = 0`, since `ℓ(sr 0 · sr 0) = 0` is not `1 + 1`. -/
example (F : Type*) [Field F] : NilcoxeterAlgebras.basis cs eS F 3 * NilcoxeterAlgebras.basis cs eS F 3 = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  fin_cases k <;> simp [tensor]

/-- `u_{r 1} u_{sr 1} = 0`, since `ℓ(r 1 · sr 1) = 1` is not `2 + 1`. -/
example (F : Type*) [Field F] : NilcoxeterAlgebras.basis cs eS F 1 * NilcoxeterAlgebras.basis cs eS F 4 = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  fin_cases k <;> simp [tensor]

/-- `u_{r 2} u_{r 2} = 0`, since `ℓ(r 2 · r 2) = 2` is not `2 + 2`. -/
example (F : Type*) [Field F] : NilcoxeterAlgebras.basis cs eS F 2 * NilcoxeterAlgebras.basis cs eS F 2 = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.zero_apply]
  fin_cases k <;> simp [tensor]

/-- The commutator `[u_{sr 0}, u_{sr 1}] = u_{r 1} - u_{r 2}`. -/
example (F : Type*) [Field F] :
    nilcoxeterCommutator cs eS F (NilcoxeterAlgebras.basis cs eS F 3) (NilcoxeterAlgebras.basis cs eS F 4) = NilcoxeterAlgebras.basis cs eS F 1 - NilcoxeterAlgebras.basis cs eS F 2 := by
  refine StructAlg.ext fun k => ?_
  simp only [nilcoxeterCommutator, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.mul_apply']
  rw [StructAlg.sub_apply, StructAlg.sub_apply, NilcoxeterAlgebras.basis, StructAlg.basis_mul_basis_apply,
    StructAlg.basis_mul_basis_apply, StructAlg.basis_apply, StructAlg.basis_apply]
  fin_cases k <;> simp [tensor]

/-- The anti-involution sends `u_{r 1}` to `u_{r 2}`. -/
example (F : Type*) [Field F] : nilcoxeterAntiInvolution cs eS F (NilcoxeterAlgebras.basis cs eS F 1) = NilcoxeterAlgebras.basis cs eS F 2 :=
  basisRelabel_basis _ _ (by simp) (by intro c' hc'; fin_cases c' <;> simp_all)

/-- The anti-involution sends `u_{sr 2}` to `u_{sr 2}`. -/
example (F : Type*) [Field F] : nilcoxeterAntiInvolution cs eS F (NilcoxeterAlgebras.basis cs eS F 5) = NilcoxeterAlgebras.basis cs eS F 5 :=
  basisRelabel_basis _ _ (by simp) (by intro c' hc'; fin_cases c' <;> simp_all)

/-- The coordinate of `u_{r 1}` in the square. -/
example (F : Type*) [Field F] :
    nilcoxeterSquaring cs eS F 1 = 2 * X 0 * X 1 + X 3 * X 4 := by
  simp only [nilcoxeterSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    NilcoxeterAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply, Fin.sum_univ_six]
  simp [tensor]
  ring

/-- The coordinate of `u_{sr 2}` in the square. -/
example (F : Type*) [Field F] :
    nilcoxeterSquaring cs eS F 5 = 2 * X 0 * X 5 + X 1 * X 3 + X 1 * X 4 + X 2 * X 3 + X 2 * X 4 := by
  simp only [nilcoxeterSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    NilcoxeterAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply, Fin.sum_univ_six]
  simp [tensor]
  ring

end Dihedral

end Catalogue.Tests.NilcoxeterAlgebras
