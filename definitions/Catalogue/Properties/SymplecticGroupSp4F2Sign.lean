import Catalogue.Properties.SymplecticGroupsOverFiniteFields
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Pi.Lemmas

/-! The group `Sp_4(2)` is not perfect.

On `V := 𝔽_2^4` with the symplectic form `B(x, y) := xᵀ J y`, the quadratic functions with polar form
`B` are `Q_c(x) := ∑ c_i x_i + x_1 y_1 + x_2 y_2` for `c ∈ 𝔽_2^4`, and six of them have exactly six
zeros (the forms of minus type). For `A ∈ Sp_4(2)` the function `Q_c ∘ A^{-1}` again has polar form
`B`, so it is `Q_{c'}` with `c'_i = Q_c(A^{-1} e_i)`: the difference is additive and vanishes on the
basis. This gives an action of `Sp_4(2)` on the six forms of minus type, and the sign of the
permutation is a homomorphism onto `{±1}`. The transvection `x ↦ x + x_{y_1} e_{x_1}` exchanges two
of the forms and fixes the other four, so its sign is `-1`, and `Sp_4(2)` is not perfect. Every
field with two elements is isomorphic to `𝔽_2`, which gives the claim for `Sp_4(K)`. -/

namespace Catalogue.Properties.SymplecticGroupSp4F2Sign

open Matrix Catalogue.Properties

/-- The vectors of `𝔽_2^4`, with coordinates `x_1, x_2, y_1, y_2`. -/
abbrev V : Type := Fin 2 ⊕ Fin 2 → ZMod 2

/-- The group `Sp_4(𝔽_2)`. -/
abbrev Sp4 : Type := symplecticGroup (Fin 2) (ZMod 2)

/-- The quadratic function `Q_c(x) := ∑ c_i x_i + x_1 y_1 + x_2 y_2`. -/
def qf (c x : V) : ZMod 2 :=
  (∑ i, c i * x i) + x (Sum.inl 0) * x (Sum.inr 0) + x (Sum.inl 1) * x (Sum.inr 1)

/-- The symplectic form `B(x, y) := x_1 y'_1 + y_1 x'_1 + x_2 y'_2 + y_2 x'_2`, which is `xᵀ J y` over
`𝔽_2`. -/
def bil (x y : V) : ZMod 2 :=
  x (Sum.inl 0) * y (Sum.inr 0) + x (Sum.inr 0) * y (Sum.inl 0) + x (Sum.inl 1) * y (Sum.inr 1) +
    x (Sum.inr 1) * y (Sum.inl 1)

/-- `Q_c(x + y) = Q_c(x) + Q_c(y) + B(x, y)`. -/
theorem qf_add (c x y : V) : qf c (x + y) = qf c x + qf c y + bil x y := by
  simp only [qf, bil, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Over `𝔽_2`, `B(x, y) = xᵀ J y`. -/
theorem bil_eq (x y : V) : bil x y = x ⬝ᵥ (J (Fin 2) (ZMod 2) *ᵥ y) := by
  simp [bil, J, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply,
    ZMod.neg_eq_self_mod_two]
  ring

/-- `Q_c(e_i) = c_i`. -/
theorem qf_single (c : V) (i : Fin 2 ⊕ Fin 2) : qf c (Pi.single i 1) = c i := by
  rcases i with i | i <;> fin_cases i <;> simp [qf, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- A symplectic matrix preserves `B`. -/
theorem bil_mulVec (A : Sp4) (x y : V) :
    bil ((A : Matrix _ _ (ZMod 2)) *ᵥ x) ((A : Matrix _ _ (ZMod 2)) *ᵥ y) = bil x y := by
  have h := SymplecticGroup.mem_iff'.1 A.2
  rw [bil_eq, bil_eq, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, h]

/-- Let `M` preserve `B`. Then `Q_c(Mx) = Q_{c'}(x)` for `c'_i := Q_c(M e_i)`: the difference is
additive and vanishes on the basis. -/
theorem qf_mulVec (A : Sp4) (c x : V) :
    qf c ((A : Matrix _ _ (ZMod 2)) *ᵥ x) =
      qf (fun i => qf c ((A : Matrix _ _ (ZMod 2)) *ᵥ Pi.single i 1)) x := by
  set c' : V := fun i => qf c ((A : Matrix _ _ (ZMod 2)) *ᵥ Pi.single i 1)
  let g : V →+ ZMod 2 := AddMonoidHom.mk' (fun x => qf c ((A : Matrix _ _ (ZMod 2)) *ᵥ x) - qf c' x)
    (fun x y => by
      simp only [Matrix.mulVec_add, qf_add, bil_mulVec]
      ring)
  have hg : g = 0 := by
    refine AddMonoidHom.functions_ext _ g 0 fun i t => ?_
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl
    · simp only [map_zero, Pi.single_zero]
    · simp only [AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, g, qf_single, c', sub_self]
  have := congrArg (fun f : V →+ ZMod 2 => f x) hg
  simpa [g, sub_eq_zero] using this

/-- The action of `A ∈ Sp_4(2)` on the coefficient vectors: `(A • c)_i := Q_c(A^{-1} e_i)`. -/
def act (A : Sp4) (c : V) : V := fun i => qf c (((A⁻¹ : Sp4) : Matrix _ _ (ZMod 2)) *ᵥ Pi.single i 1)

/-- `Q_{A • c} = Q_c ∘ A^{-1}`. -/
theorem qf_act (A : Sp4) (c x : V) : qf (act A c) x = qf c (((A⁻¹ : Sp4) : Matrix _ _ (ZMod 2)) *ᵥ x) :=
  (qf_mulVec A⁻¹ c x).symm

theorem act_one (c : V) : act 1 c = c := by
  funext i
  simp only [act, inv_one, OneMemClass.coe_one, Matrix.one_mulVec, qf_single]

theorem act_mul (A B : Sp4) (c : V) : act (A * B) c = act A (act B c) := by
  funext i
  show qf c (((A * B)⁻¹ : Sp4) *ᵥ Pi.single i 1) = qf (act B c) (((A⁻¹ : Sp4) : Matrix _ _ (ZMod 2)) *ᵥ Pi.single i 1)
  rw [qf_act, Matrix.mulVec_mulVec, _root_.mul_inv_rev, Submonoid.coe_mul]

/-- The forms of minus type: those with exactly six zeros. -/
def IsMinus (c : V) : Prop := (Finset.univ.filter fun x : V => qf c x = 0).card = 6

instance : DecidablePred IsMinus := fun c => by unfold IsMinus; infer_instance

/-- The action preserves the number of zeros. -/
theorem isMinus_act (A : Sp4) (c : V) (h : IsMinus c) : IsMinus (act A c) := by
  unfold IsMinus at h ⊢
  rw [← h]
  refine Finset.card_bij' (fun x _ => ((A⁻¹ : Sp4) : Matrix _ _ (ZMod 2)) *ᵥ x)
    (fun y _ => (A : Matrix _ _ (ZMod 2)) *ᵥ y) ?_ ?_ ?_ ?_
  · intro x hx; simpa [qf_act] using hx
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have e : ((A⁻¹ : Sp4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * (A : Matrix _ _ (ZMod 2)) = 1 :=
      show ((A⁻¹ * A : Sp4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) = 1 by
        rw [inv_mul_cancel]; rfl
    rw [qf_act, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
    exact hy
  · intro x _
    rw [Matrix.mulVec_mulVec]
    show ((A * A⁻¹ : Sp4) : Matrix _ _ (ZMod 2)) *ᵥ x = x
    rw [mul_inv_cancel]; simp
  · intro y _
    rw [Matrix.mulVec_mulVec]
    show ((A⁻¹ * A : Sp4) : Matrix _ _ (ZMod 2)) *ᵥ y = y
    rw [inv_mul_cancel]; simp

/-- The six forms of minus type. -/
abbrev Minus : Type := {c : V // IsMinus c}

instance : MulAction Sp4 Minus where
  smul A c := ⟨act A c.1, isMinus_act A c.1 c.2⟩
  one_smul c := Subtype.ext (act_one c.1)
  mul_smul A B c := Subtype.ext (act_mul A B c.1)

/-- The sign of the permutation of the six forms of minus type. -/
def sgn : Sp4 →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom Sp4 Minus)

/-- The transvection `x ↦ x + x_{y_1} e_{x_1}`. -/
def tv : Sp4 :=
  ⟨Matrix.of fun i j => if i = j then 1 else if i = Sum.inl 0 ∧ j = Sum.inr 0 then 1 else 0, by
    rw [SymplecticGroup.mem_iff]; decide⟩

/-- The form `Q_c` with `c = (0, 1, 0, 1)`. -/
def c1 : Minus := ⟨Sum.elim ![0, 1] ![0, 1], by decide⟩

/-- The form `Q_c` with `c = (0, 1, 1, 1)`. -/
def c2 : Minus := ⟨Sum.elim ![0, 1] ![1, 1], by decide⟩

/-- The transvection exchanges the two forms `c1` and `c2` and fixes the other four. -/
theorem tv_smul : ∀ c : Minus, tv • c = Equiv.swap c1 c2 c := by decide

/-- The sign of the transvection is `-1`. -/
theorem sgn_tv : sgn tv = -1 := by
  have h : MulAction.toPermHom Sp4 Minus tv = Equiv.swap c1 c2 := Equiv.ext tv_smul
  rw [sgn, MonoidHom.comp_apply, h, Equiv.Perm.sign_swap (by decide)]

/-- Let `K` be a field with two elements. Then `Sp_4(K)` is not perfect: the sign of the action of
`Sp_4(𝔽_2) ≅ Sp_4(K)` on the six quadratic forms of minus type is a homomorphism onto `{±1}`. -/
theorem not_isPerfectGroup_sp4_of_card_two (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = 2) : ¬ IsPerfectGroup (SymplecticGroupsOverFiniteFields 2 K) := by
  let e := ZMod.ringEquivOfPrime K Nat.prime_two hK
  let f := sgn.comp (SymplecticGroupsOverFiniteFields.mapSp e.symm.toRingHom)
  have hback : SymplecticGroupsOverFiniteFields.mapSp e.symm.toRingHom
      (SymplecticGroupsOverFiniteFields.mapSp e.toRingHom tv) = tv := by
    apply Subtype.ext
    ext i j
    simp [SymplecticGroupsOverFiniteFields.mapSp, RingHom.mapMatrix_apply]
  refine GroupFamilies.not_isPerfectGroup_of_hom f (fun a b => mul_comm a b)
    (g := SymplecticGroupsOverFiniteFields.mapSp e.toRingHom tv) ?_
  simp only [f, MonoidHom.comp_apply, hback, sgn_tv]
  decide

end Catalogue.Properties.SymplecticGroupSp4F2Sign
