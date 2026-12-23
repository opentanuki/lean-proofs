import Catalogue.Support.Combinatorial
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! A concrete finite Coxeter system for the tests of the nilCoxeter and Iwahori-Hecke algebras:
the symmetric group `S₃` as Mathlib's dihedral group `DihedralGroup 3` of order `6`, with the
Coxeter matrix of type `A₂` and the simple reflections `s₀ = sr 0` and `s₁ = sr 1`, the
enumeration `eS` of its elements as `r 0, r 1, r 2, sr 0, sr 1, sr 2`, and their lengths
`0, 2, 2, 1, 1, 3`. The Coxeter system is the inverse of the map `φ` from the presented group of
type `A₂` to `DihedralGroup 3` that sends the generators to `sr 0` and `sr 1`. It is bijective: the
words `1, s₀s₁, s₁s₀, s₀, s₁, s₀s₁s₀` go to the six elements in order, and their set is closed
under right multiplication by the generators, so it is the whole presented group. -/

namespace Catalogue.Tests.CoxeterDihedral

open DihedralGroup

/-- The Coxeter matrix of type `A₂`, whose off-diagonal entry is `3`. -/
abbrev M : CoxeterMatrix (Fin 2) := CoxeterMatrix.A 2

/-- The generators `sr 0` and `sr 1` of `DihedralGroup 3`. -/
def gen (i : Fin 2) : DihedralGroup 3 :=
  sr ((i : ℕ) : ZMod 3)

/-- The elements of `DihedralGroup 3`, enumerated as `r 0, r 1, r 2, sr 0, sr 1, sr 2`. -/
def eS : Fin 6 ≃ DihedralGroup 3 where
  toFun k := if (k : ℕ) < 3 then r (k : ℕ) else sr ((k : ℕ) - 3 : ℕ)
  invFun
    | .r i => ⟨i.val, by have := ZMod.val_lt i; omega⟩
    | .sr i => ⟨i.val + 3, by have := ZMod.val_lt i; omega⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv g := by
    cases g with
    | r i => fin_cases i <;> rfl
    | sr i => fin_cases i <;> rfl

/-- The generators satisfy the Coxeter relations of type `A₂`. -/
theorem gen_rel : ∀ r ∈ M.relationsSet, FreeGroup.lift gen r = 1 := by
  rintro _ ⟨⟨i, i'⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.relation, map_pow, map_mul,
    FreeGroup.lift_apply_of]
  fin_cases i <;> fin_cases i' <;> decide

/-- The map from the presented group of type `A₂` to `DihedralGroup 3`. -/
def φ : M.Group →* DihedralGroup 3 :=
  PresentedGroup.toGroup gen_rel

/-- The simple reflection `s_i` of the presented group. -/
abbrev s (i : Fin 2) : M.Group :=
  M.simple i

theorem φ_s (i : Fin 2) : φ (s i) = gen i :=
  PresentedGroup.toGroup.of gen_rel

theorem s_mul_s (i : Fin 2) : s i * s i = 1 :=
  M.toCoxeterSystem.simple_mul_simple_self i

theorem s_mul_s_mul (i : Fin 2) (x : M.Group) : s i * (s i * x) = x := by
  rw [← mul_assoc, s_mul_s, one_mul]

theorem braid : s 1 * (s 0 * s 1) = s 0 * (s 1 * s 0) := by
  have h := M.toCoxeterSystem.simple_mul_simple_pow 0 1
  have h3 : M 0 1 = 3 := by decide
  change (s 0 * s 1) ^ M 0 1 = 1 at h
  rw [h3, pow_succ, pow_succ, pow_one] at h
  have h' : (s 0 * (s 1 * s 0)) * (s 1 * (s 0 * s 1)) = 1 := by simpa only [mul_assoc] using h
  have hsq : (s 1 * (s 0 * s 1)) * (s 1 * (s 0 * s 1)) = 1 := by
    simp only [mul_assoc, s_mul_s_mul, s_mul_s]
  rw [eq_inv_of_mul_eq_one_left h', inv_eq_of_mul_eq_one_right hsq]

theorem braid_mul (x : M.Group) : s 1 * (s 0 * (s 1 * x)) = s 0 * (s 1 * (s 0 * x)) := by
  calc s 1 * (s 0 * (s 1 * x)) = (s 1 * (s 0 * s 1)) * x := by simp only [mul_assoc]
    _ = (s 0 * (s 1 * s 0)) * x := by rw [braid]
    _ = s 0 * (s 1 * (s 0 * x)) := by simp only [mul_assoc]

/-- The six words `1, s₀s₁, s₁s₀, s₀, s₁, s₀s₁s₀`, in the order of `eS`. -/
def w : Fin 6 → M.Group
  | 0 => 1
  | 1 => s 0 * s 1
  | 2 => s 1 * s 0
  | 3 => s 0
  | 4 => s 1
  | 5 => s 0 * (s 1 * s 0)

/-- `φ` sends the words to the elements in the order of `eS`. -/
theorem φ_w (k : Fin 6) : φ (w k) = eS k := by
  fin_cases k <;> simp only [w, map_one, map_mul, φ_s] <;> decide

/-- The words are closed under right multiplication by `s₀`. -/
theorem w_mul_s0 : ∀ k : Fin 6, ∃ k', w k * s 0 = w k'
  | 0 => ⟨3, by simp [w]⟩
  | 1 => ⟨5, by simp only [w, mul_assoc]⟩
  | 2 => ⟨4, by simp only [w, mul_assoc, s_mul_s, mul_one]⟩
  | 3 => ⟨0, by simp only [w, s_mul_s]⟩
  | 4 => ⟨2, rfl⟩
  | 5 => ⟨1, by simp only [w, mul_assoc, s_mul_s, mul_one]⟩

/-- The words are closed under right multiplication by `s₁`. -/
theorem w_mul_s1 : ∀ k : Fin 6, ∃ k', w k * s 1 = w k'
  | 0 => ⟨4, by simp [w]⟩
  | 1 => ⟨3, by simp only [w, mul_assoc, s_mul_s, mul_one]⟩
  | 2 => ⟨5, by simp only [w, mul_assoc, braid]⟩
  | 3 => ⟨1, rfl⟩
  | 4 => ⟨0, by simp only [w, s_mul_s]⟩
  | 5 => ⟨2, by simp only [w, mul_assoc, braid, s_mul_s_mul]⟩

/-- The words are closed under right multiplication by the generators. -/
theorem w_mul_s (k : Fin 6) (i : Fin 2) : ∃ k', w k * s i = w k' := by
  fin_cases i
  · exact w_mul_s0 k
  · exact w_mul_s1 k

/-- Every element of the presented group is one of the six words. -/
theorem w_surjective : Function.Surjective w := by
  intro x
  have hx : x ∈ Submonoid.closure (Set.range M.toCoxeterSystem.simple) :=
    M.toCoxeterSystem.submonoid_closure_range_simple.symm ▸ Submonoid.mem_top x
  suffices h : ∀ k, ∃ k', w k * x = w k' by
    obtain ⟨k', hk'⟩ := h 0
    exact ⟨k', by rw [← hk']; simp [w]⟩
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact fun k => w_mul_s k i
  | one => exact fun k => ⟨k, by simp⟩
  | mul a b _ _ ha hb =>
    intro k
    obtain ⟨k₁, h₁⟩ := ha k
    obtain ⟨k₂, h₂⟩ := hb k₁
    exact ⟨k₂, by rw [← mul_assoc, h₁, h₂]⟩

/-- `φ` is bijective. -/
theorem φ_bijective : Function.Bijective φ := by
  refine ⟨fun x y hxy => ?_, fun d => ⟨w (eS.symm d), by rw [φ_w, Equiv.apply_symm_apply]⟩⟩
  obtain ⟨a, rfl⟩ := w_surjective x
  obtain ⟨b, rfl⟩ := w_surjective y
  rw [φ_w, φ_w] at hxy
  rw [eS.injective hxy]

/-- The Coxeter system of type `A₂` on `DihedralGroup 3`. -/
noncomputable def cs : CoxeterSystem M (DihedralGroup 3) :=
  ⟨(MulEquiv.ofBijective φ φ_bijective).symm⟩

/-- The simple reflections are `sr 0` and `sr 1`. -/
theorem cs_simple (i : Fin 2) : cs.simple i = gen i :=
  φ_s i

theorem cs_simple_zero : cs.simple 0 = sr 0 := cs_simple 0

theorem cs_simple_one : cs.simple 1 = sr 1 := cs_simple 1

private theorem length_ne_one {x : DihedralGroup 3} (hx : x ≠ sr 0 ∧ x ≠ sr 1) :
    cs.length x ≠ 1 := fun h => by
  obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp h
  fin_cases i
  · exact hx.1 (hi.trans cs_simple_zero)
  · exact hx.2 (hi.trans cs_simple_one)

/-- The lengths of the six elements. -/
theorem length_r0 : cs.length (r 0) = 0 :=
  cs.length_eq_zero_iff.mpr rfl

theorem length_sr0 : cs.length (sr 0) = 1 := by
  rw [← cs_simple_zero, cs.length_simple]

theorem length_sr1 : cs.length (sr 1) = 1 := by
  rw [← cs_simple_one, cs.length_simple]

theorem length_r1 : cs.length (r 1) = 2 := by
  have hle := cs.length_wordProd_le [0, 1]
  rw [show cs.wordProd [0, 1] = r 1 by
    simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, cs_simple, gen]; decide]
    at hle
  have h0 : cs.length (r 1) ≠ 0 := fun h => absurd (cs.length_eq_zero_iff.mp h) (by decide)
  have h1 := length_ne_one (x := r 1) (by decide)
  simp at hle
  omega

theorem length_r2 : cs.length (r 2) = 2 := by
  have hle := cs.length_wordProd_le [1, 0]
  rw [show cs.wordProd [1, 0] = r 2 by
    simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, cs_simple, gen]; decide]
    at hle
  have h0 : cs.length (r 2) ≠ 0 := fun h => absurd (cs.length_eq_zero_iff.mp h) (by decide)
  have h1 := length_ne_one (x := r 2) (by decide)
  simp at hle
  omega

theorem length_sr2 : cs.length (sr 2) = 3 := by
  have hle := cs.length_wordProd_le [0, 1, 0]
  rw [show cs.wordProd [0, 1, 0] = sr 2 by
    simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, cs_simple, gen]; decide]
    at hle
  have hpar := cs.length_mul_mod_two (sr 0) (r 2)
  rw [show (sr 0 * r 2 : DihedralGroup 3) = sr 2 by decide, length_sr0, length_r2] at hpar
  have h1 := length_ne_one (x := sr 2) (by decide)
  simp at hle
  omega

/-! Products and lengths in terms of the enumeration `eS`, for evaluating the tests. -/

@[simp] theorem eS_mul_0_0 : eS 0 * eS 0 = eS 0 := by decide

@[simp] theorem eS_mul_0_1 : eS 0 * eS 1 = eS 1 := by decide

@[simp] theorem eS_mul_0_2 : eS 0 * eS 2 = eS 2 := by decide

@[simp] theorem eS_mul_0_3 : eS 0 * eS 3 = eS 3 := by decide

@[simp] theorem eS_mul_0_4 : eS 0 * eS 4 = eS 4 := by decide

@[simp] theorem eS_mul_0_5 : eS 0 * eS 5 = eS 5 := by decide

@[simp] theorem eS_mul_1_0 : eS 1 * eS 0 = eS 1 := by decide

@[simp] theorem eS_mul_1_1 : eS 1 * eS 1 = eS 2 := by decide

@[simp] theorem eS_mul_1_2 : eS 1 * eS 2 = eS 0 := by decide

@[simp] theorem eS_mul_1_3 : eS 1 * eS 3 = eS 5 := by decide

@[simp] theorem eS_mul_1_4 : eS 1 * eS 4 = eS 3 := by decide

@[simp] theorem eS_mul_1_5 : eS 1 * eS 5 = eS 4 := by decide

@[simp] theorem eS_mul_2_0 : eS 2 * eS 0 = eS 2 := by decide

@[simp] theorem eS_mul_2_1 : eS 2 * eS 1 = eS 0 := by decide

@[simp] theorem eS_mul_2_2 : eS 2 * eS 2 = eS 1 := by decide

@[simp] theorem eS_mul_2_3 : eS 2 * eS 3 = eS 4 := by decide

@[simp] theorem eS_mul_2_4 : eS 2 * eS 4 = eS 5 := by decide

@[simp] theorem eS_mul_2_5 : eS 2 * eS 5 = eS 3 := by decide

@[simp] theorem eS_mul_3_0 : eS 3 * eS 0 = eS 3 := by decide

@[simp] theorem eS_mul_3_1 : eS 3 * eS 1 = eS 4 := by decide

@[simp] theorem eS_mul_3_2 : eS 3 * eS 2 = eS 5 := by decide

@[simp] theorem eS_mul_3_3 : eS 3 * eS 3 = eS 0 := by decide

@[simp] theorem eS_mul_3_4 : eS 3 * eS 4 = eS 1 := by decide

@[simp] theorem eS_mul_3_5 : eS 3 * eS 5 = eS 2 := by decide

@[simp] theorem eS_mul_4_0 : eS 4 * eS 0 = eS 4 := by decide

@[simp] theorem eS_mul_4_1 : eS 4 * eS 1 = eS 5 := by decide

@[simp] theorem eS_mul_4_2 : eS 4 * eS 2 = eS 3 := by decide

@[simp] theorem eS_mul_4_3 : eS 4 * eS 3 = eS 2 := by decide

@[simp] theorem eS_mul_4_4 : eS 4 * eS 4 = eS 0 := by decide

@[simp] theorem eS_mul_4_5 : eS 4 * eS 5 = eS 1 := by decide

@[simp] theorem eS_mul_5_0 : eS 5 * eS 0 = eS 5 := by decide

@[simp] theorem eS_mul_5_1 : eS 5 * eS 1 = eS 3 := by decide

@[simp] theorem eS_mul_5_2 : eS 5 * eS 2 = eS 4 := by decide

@[simp] theorem eS_mul_5_3 : eS 5 * eS 3 = eS 1 := by decide

@[simp] theorem eS_mul_5_4 : eS 5 * eS 4 = eS 2 := by decide

@[simp] theorem eS_mul_5_5 : eS 5 * eS 5 = eS 0 := by decide

@[simp] theorem length_eS_0 : cs.length (eS 0) = 0 := length_r0

@[simp] theorem length_eS_1 : cs.length (eS 1) = 2 := length_r1

@[simp] theorem length_eS_2 : cs.length (eS 2) = 2 := length_r2

@[simp] theorem length_eS_3 : cs.length (eS 3) = 1 := length_sr0

@[simp] theorem length_eS_4 : cs.length (eS 4) = 1 := length_sr1

@[simp] theorem length_eS_5 : cs.length (eS 5) = 3 := length_sr2

@[simp] theorem eS_inv_0 : (eS 0)⁻¹ = eS 0 := by decide

@[simp] theorem eS_inv_1 : (eS 1)⁻¹ = eS 2 := by decide

@[simp] theorem eS_inv_2 : (eS 2)⁻¹ = eS 1 := by decide

@[simp] theorem eS_inv_3 : (eS 3)⁻¹ = eS 3 := by decide

@[simp] theorem eS_inv_4 : (eS 4)⁻¹ = eS 4 := by decide

@[simp] theorem eS_inv_5 : (eS 5)⁻¹ = eS 5 := by decide

@[simp] theorem cs_simple_eS_zero : cs.simple 0 = eS 3 := cs_simple 0

@[simp] theorem cs_simple_eS_one : cs.simple 1 = eS 4 := cs_simple 1

@[simp] theorem eS_inj (a b : Fin 6) : eS a = eS b ↔ a = b := eS.injective.eq_iff

end Catalogue.Tests.CoxeterDihedral
