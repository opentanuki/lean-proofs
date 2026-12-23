import Catalogue.IwahoriHeckeAlgebras
import Catalogue.Tests.CoxeterDihedral

/-! Checks of the Iwahori-Hecke definitions against the records O000261, M000511, M000808,
M000809, M000904, and M001003.

For every finite Coxeter system with an enumeration of its elements, the record's rules hold:
`T_1 T_w = T_w`, `T_s T_w = T_{sw}` when `ℓ(sw) > ℓ(w)`, `T_s T_w = (q - 1) T_w + q T_{sw}` when
`ℓ(sw) < ℓ(w)`, and the anti-involution sends `T_w` to `T_{w⁻¹}`. On the Coxeter system of type `A₂`
on the dihedral group of order `6`, products (one through a two-letter reduced word and one with
a length drop), a commutator, and the anti-involution are evaluated.

For type A, the structure constants of `H_3(q)` were computed outside Lean from the record's rules
by multiplying on the right, `T_x T_y = T_x T_{t_1} ⋯ T_{t_m}` for a reduced word of `y` with the
rule `T_w T_t = (q - 1) T_w + q T_{wt}` when `ℓ(wt) < ℓ(w)`, a different route from the left
action of the definition; the polynomials in `q` are listed by their coefficients. -/

namespace Catalogue.Tests.IwahoriHeckeAlgebras

open Catalogue OpenTanuki MvPolynomial Module IwahoriHeckeAlgebras

section General

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
  (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] (q : F)

omit [Group W] [DecidableEq W] in
theorem symm_eq_iff (x : W) (k : Fin d) : (e.symm x = k) ↔ (e k = x) :=
  ⟨fun h => h ▸ e.apply_symm_apply x, fun h => h ▸ e.symm_apply_apply k⟩

omit [DecidableEq W] in
theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h => by
  have := cs.length_simple i
  rw [h, cs.length_one] at this
  omega

omit [DecidableEq W] in
theorem simple_mul_simple_mul (i : B) (w : W) : cs.simple i * (cs.simple i * w) = w := by
  rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]

/-- `T_1 T_w = T_w`. -/
example (w : W) :
    IwahoriHeckeAlgebras.basis cs e F q (e.symm 1) * IwahoriHeckeAlgebras.basis cs e F q (e.symm w) =
      IwahoriHeckeAlgebras.basis cs e F q (e.symm w) := by
  refine StructAlg.ext fun k => ?_
  rw [IwahoriHeckeAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  simp only [tensor, Equiv.apply_symm_apply, leftAction_one, Pi.single_apply, symm_eq_iff]

/-- `T_s T_w = T_{sw}` when `ℓ(sw) > ℓ(w)`. -/
example (i : B) (w : W) (h : cs.length w < cs.length (cs.simple i * w)) :
    IwahoriHeckeAlgebras.basis cs e F q (e.symm (cs.simple i)) *
        IwahoriHeckeAlgebras.basis cs e F q (e.symm w) =
      IwahoriHeckeAlgebras.basis cs e F q (e.symm (cs.simple i * w)) := by
  refine StructAlg.ext fun k => ?_
  rw [IwahoriHeckeAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  simp only [tensor, Equiv.apply_symm_apply, leftAction_simple, simpleAction, Pi.single_apply,
    symm_eq_iff]
  generalize e k = u
  by_cases hu : u = cs.simple i * w
  · subst hu
    rw [simple_mul_simple_mul]
    simp [h, simple_ne_one]
  · have h₂ : cs.simple i * u ≠ w := fun h' => hu (by rw [← h', simple_mul_simple_mul])
    by_cases hw : u = w
    · subst hw
      simp [h₂, hu, lt_asymm h]
    · simp [h₂, hw, hu]

/-- `T_s T_w = (q - 1) T_w + q T_{sw}` when `ℓ(sw) < ℓ(w)`. -/
example (i : B) (w : W) (h : cs.length (cs.simple i * w) < cs.length w) :
    IwahoriHeckeAlgebras.basis cs e F q (e.symm (cs.simple i)) *
        IwahoriHeckeAlgebras.basis cs e F q (e.symm w) =
      (q - 1) • IwahoriHeckeAlgebras.basis cs e F q (e.symm w) +
        q • IwahoriHeckeAlgebras.basis cs e F q (e.symm (cs.simple i * w)) := by
  refine StructAlg.ext fun k => ?_
  rw [IwahoriHeckeAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.add_apply,
    StructAlg.smul_apply, StructAlg.smul_apply, StructAlg.basis_apply, StructAlg.basis_apply]
  simp only [tensor, Equiv.apply_symm_apply, leftAction_simple, simpleAction, Pi.single_apply,
    symm_eq_iff]
  generalize e k = u
  by_cases hw : u = w
  · subst hw
    simp [h, simple_ne_one]
  · by_cases hu : u = cs.simple i * w
    · subst hu
      have hnot : ¬cs.length (cs.simple i * (cs.simple i * w)) < cs.length (cs.simple i * w) := by
        rw [simple_mul_simple_mul]
        omega
      rw [simple_mul_simple_mul] at hnot ⊢
      simp [hnot, simple_ne_one]
    · have h₂ : cs.simple i * u ≠ w := fun h' => hu (by rw [← h', simple_mul_simple_mul])
      simp [h₂, hw, hu]

/-- The anti-involution sends `T_w` to `T_{w⁻¹}`. -/
example (w : W) :
    iwahoriHeckeAntiInvolution cs e F q (IwahoriHeckeAlgebras.basis cs e F q (e.symm w)) =
      IwahoriHeckeAlgebras.basis cs e F q (e.symm w⁻¹) :=
  basisRelabel_basis _ _ (by simp) fun c hc => by
    rw [decide_eq_true_eq, Equiv.apply_symm_apply] at hc
    rw [← hc, Equiv.symm_apply_apply]

end General

/-! ### The dihedral group of order 6

The Coxeter system of type `A₂` on `DihedralGroup 3` of `Catalogue.Tests.CoxeterDihedral`, with the
basis `T_{r 0}, T_{r 1}, T_{r 2}, T_{sr 0}, T_{sr 1}, T_{sr 2}` and `s₀ = sr 0`, `s₁ = sr 1`. The
products were computed outside Lean from the record's rules by right multiplication by simple
reflections, with the lengths found by a breadth-first search from the generators. -/

section Dihedral

open CoxeterDihedral

/-- The only reduced word of `r 1 = s₀ s₁` is `[0, 1]`, so it is the chosen one. -/
theorem reducedWord_r1 : IwahoriHeckeAlgebras.reducedWord cs (eS 1) = [0, 1] := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (eS 1))
  have hl : (Classical.choose (cs.exists_isReduced (eS 1))).length = 2 := by
    rw [CoxeterSystem.IsReduced, ← hprod, length_eS_1] at hred
    exact hred.symm
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
  rw [hab] at hprod
  simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one] at hprod
  show Classical.choose (cs.exists_isReduced (eS 1)) = [0, 1]
  rw [hab]
  fin_cases a <;> fin_cases b <;> first | rfl | simp at hprod

/-- `T_{s₀} T_{s₁} = T_{s₀ s₁}`, where `ℓ(s₀ s₁) = 2`. -/
example (F : Type*) [Field F] (q : F) : IwahoriHeckeAlgebras.basis cs eS F q 3 * IwahoriHeckeAlgebras.basis cs eS F q 4 = IwahoriHeckeAlgebras.basis cs eS F q 1 := by
  refine StructAlg.ext fun k => ?_
  rw [IwahoriHeckeAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  have hx : eS 3 = cs.simple 0 := by simp
  simp only [tensor, hx, leftAction_simple]
  fin_cases k <;> simp [simpleAction]

/-- `T_{s₀}^2 = (q - 1) T_{s₀} + q T_1`. -/
example (F : Type*) [Field F] (q : F) : IwahoriHeckeAlgebras.basis cs eS F q 3 * IwahoriHeckeAlgebras.basis cs eS F q 3 = (q - 1) • IwahoriHeckeAlgebras.basis cs eS F q 3 + q • IwahoriHeckeAlgebras.basis cs eS F q 0 := by
  refine StructAlg.ext fun k => ?_
  rw [IwahoriHeckeAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.add_apply,
    StructAlg.smul_apply, StructAlg.smul_apply, StructAlg.basis_apply, StructAlg.basis_apply]
  have hx : eS 3 = cs.simple 0 := by simp
  simp only [tensor, hx, leftAction_simple]
  fin_cases k <;> simp [simpleAction]

/-- A product with a length drop: `ℓ(s₀ · s₀ s₁) = ℓ(s₁) = 1 < 2`, so
`T_{s₀} T_{s₀ s₁} = (q - 1) T_{s₀ s₁} + q T_{s₁}`. -/
example (F : Type*) [Field F] (q : F) : IwahoriHeckeAlgebras.basis cs eS F q 3 * IwahoriHeckeAlgebras.basis cs eS F q 1 = (q - 1) • IwahoriHeckeAlgebras.basis cs eS F q 1 + q • IwahoriHeckeAlgebras.basis cs eS F q 4 := by
  refine StructAlg.ext fun k => ?_
  rw [IwahoriHeckeAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.add_apply,
    StructAlg.smul_apply, StructAlg.smul_apply, StructAlg.basis_apply, StructAlg.basis_apply]
  have hx : eS 3 = cs.simple 0 := by simp
  simp only [tensor, hx, leftAction_simple]
  fin_cases k <;> simp [simpleAction]

/-- A product through the two-letter reduced word of `s₀ s₁`:
`T_{s₀ s₁} T_{s₁} = T_{s₀} (T_{s₁} T_{s₁}) = (q - 1) T_{s₀ s₁} + q T_{s₀}`. -/
example (F : Type*) [Field F] (q : F) : IwahoriHeckeAlgebras.basis cs eS F q 1 * IwahoriHeckeAlgebras.basis cs eS F q 4 = (q - 1) • IwahoriHeckeAlgebras.basis cs eS F q 1 + q • IwahoriHeckeAlgebras.basis cs eS F q 3 := by
  refine StructAlg.ext fun k => ?_
  rw [IwahoriHeckeAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.add_apply,
    StructAlg.smul_apply, StructAlg.smul_apply, StructAlg.basis_apply, StructAlg.basis_apply]
  simp only [tensor, leftAction, reducedWord_r1, List.foldr_cons, List.foldr_nil]
  fin_cases k <;> simp [simpleAction]

/-- The commutator `[T_{s₀}, T_{s₁}] = T_{s₀ s₁} - T_{s₁ s₀}`. -/
example (F : Type*) [Field F] (q : F) :
    iwahoriHeckeCommutator cs eS F q (IwahoriHeckeAlgebras.basis cs eS F q 3) (IwahoriHeckeAlgebras.basis cs eS F q 4) = IwahoriHeckeAlgebras.basis cs eS F q 1 - IwahoriHeckeAlgebras.basis cs eS F q 2 := by
  refine StructAlg.ext fun k => ?_
  simp only [iwahoriHeckeCommutator, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply']
  rw [StructAlg.sub_apply, StructAlg.sub_apply, IwahoriHeckeAlgebras.basis,
    StructAlg.basis_mul_basis_apply, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply,
    StructAlg.basis_apply]
  have hx : eS 3 = cs.simple 0 := by simp
  have hy : eS 4 = cs.simple 1 := by simp
  simp only [tensor, hx, hy, leftAction_simple]
  fin_cases k <;> simp [simpleAction]

/-- The anti-involution sends `T_{s₀ s₁}` to `T_{s₁ s₀}`. -/
example (F : Type*) [Field F] (q : F) : iwahoriHeckeAntiInvolution cs eS F q (IwahoriHeckeAlgebras.basis cs eS F q 1) = IwahoriHeckeAlgebras.basis cs eS F q 2 :=
  basisRelabel_basis _ _ (by simp) (by intro c' hc'; fin_cases c' <;> simp_all)

end Dihedral

/-! ### Type A -/

open IwahoriHeckeAlgebras.TypeA

example : (TypeA.perms 1).length = 1 := by decide

example : (TypeA.perms 2).length = 2 := by decide

example : (TypeA.perms 3).length = 6 := by decide

example : (TypeA.perms 4).length = 24 := by decide

example : TypeA.perms 3 = [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]] := by
  decide

/-! The structure constants of `H_3(q)`: for each `a` and `b`, the coefficients of `T_{w_c}` in
`T_{w_a} T_{w_b}` for `c = 0, …, 5`, as lists of coefficients of polynomials in `q`. -/

example : (List.range 6).map (fun b => (List.range 6).map (TypeA.structurePoly 3 0 b)) =
    [[[1], [], [], [], [], []], [[], [1], [], [], [], []], [[], [], [1], [], [], []], [[], [], [], [1], [], []], [[], [], [], [], [1], []], [[], [], [], [], [], [1]]] := by
  decide

example : (List.range 6).map (fun b => (List.range 6).map (TypeA.structurePoly 3 1 b)) =
    [[[], [1], [], [], [], []], [[0, 1], [-1, 1], [], [], [], []], [[], [], [], [], [1], []], [[], [], [], [], [], [1]], [[], [], [0, 1], [], [-1, 1], []], [[], [], [], [0, 1], [], [-1, 1]]] := by
  decide

example : (List.range 6).map (fun b => (List.range 6).map (TypeA.structurePoly 3 2 b)) =
    [[[], [], [1], [], [], []], [[], [], [], [1], [], []], [[0, 1], [], [-1, 1], [], [], []], [[], [0, 1], [], [-1, 1], [], []], [[], [], [], [], [], [1]], [[], [], [], [], [0, 1], [-1, 1]]] := by
  decide

example : (List.range 6).map (fun b => (List.range 6).map (TypeA.structurePoly 3 3 b)) =
    [[[], [], [], [1], [], []], [[], [], [0, 1], [-1, 1], [], []], [[], [], [], [], [], [1]], [[], [], [], [], [0, 1], [-1, 1]], [[0, 0, 1], [], [0, -1, 1], [], [], [-1, 1]], [[], [0, 0, 1], [], [0, -1, 1], [0, -1, 1], [1, -2, 1]]] := by
  decide

example : (List.range 6).map (fun b => (List.range 6).map (TypeA.structurePoly 3 4 b)) =
    [[[], [], [], [], [1], []], [[], [], [], [], [], [1]], [[], [0, 1], [], [], [-1, 1], []], [[0, 0, 1], [0, -1, 1], [], [], [], [-1, 1]], [[], [], [], [0, 1], [], [-1, 1]], [[], [], [0, 0, 1], [0, -1, 1], [0, -1, 1], [1, -2, 1]]] := by
  decide

example : (List.range 6).map (fun b => (List.range 6).map (TypeA.structurePoly 3 5 b)) =
    [[[], [], [], [], [], [1]], [[], [], [], [], [0, 1], [-1, 1]], [[], [], [], [0, 1], [], [-1, 1]], [[], [], [0, 0, 1], [0, -1, 1], [0, -1, 1], [1, -2, 1]], [[], [0, 0, 1], [], [0, -1, 1], [0, -1, 1], [1, -2, 1]], [[0, 0, 0, 1], [0, 0, -1, 1], [0, 0, -1, 1], [0, 1, -2, 1], [0, 1, -2, 1], [-1, 2, -2, 1]]] := by
  decide

/-- The quadratic relation `T_{s_1}^2 = (q - 1) T_{s_1} + q T_1` in `H_3(q)`, where `s_1` is the
basis element `2` and the identity the basis element `0`; the multiplication map is the product. -/
example (F : Type*) [Field F] (q : F) :
    iwahoriHeckeMultiplicationTypeA 3 F q (TypeA.basis 3 F q ⟨2, by decide⟩)
        (TypeA.basis 3 F q ⟨2, by decide⟩) =
      (q - 1) • TypeA.basis 3 F q ⟨2, by decide⟩ + q • TypeA.basis 3 F q ⟨0, by decide⟩ := by
  have h : ∀ c < 6, TypeA.structurePoly 3 2 2 c = [[0, 1], [], [-1, 1], [], [], []].getD c [] := by
    decide
  refine StructAlg.ext fun k => ?_
  obtain ⟨k, hk⟩ := k
  have hk6 : k < 6 := by rwa [show (TypeA.perms 3).length = 6 by decide] at hk
  rw [iwahoriHeckeMultiplicationTypeA, LinearMap.mul_apply', TypeA.basis,
    StructAlg.basis_mul_basis_apply, StructAlg.add_apply, StructAlg.smul_apply, StructAlg.smul_apply,
    StructAlg.basis_apply, StructAlg.basis_apply]
  simp only [TypeA.tensor, h k hk6]
  interval_cases k
  · simp
  · simp
  · simp
    ring
  · simp
  · simp
  · simp

end Catalogue.Tests.IwahoriHeckeAlgebras
