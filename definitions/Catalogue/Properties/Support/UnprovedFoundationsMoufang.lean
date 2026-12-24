import Catalogue.Properties.Loops

/-! Moufang's theorem for two elements: every Moufang loop is diassociative.

The proof follows Drápal's proof of Moufang's theorem (A. Drápal, *A simplified proof of Moufang's
theorem*, Proc. Amer. Math. Soc. 139 (2011), 93–98) in the case of two generators `x, y`. Write
`a⁻¹` for the inverse of `a`, `X := {x, x⁻¹, y, y⁻¹}`, and for a list `u₁, …, u_k` of elements of
`X` let `ℓ(u) := u₁(u₂(⋯ u_k))` and `r(u) := ((u₁u₂)⋯)u_k` be its products associated to the
right and to the left.

* `Moufang.Assoc a b c`: the triple `a, b, c` associates, `(ab)c = a(bc)`. If `a, b, c` associate,
  so do `b, c, a⁻¹` (from the middle Moufang identity, `assoc_cycle_inv`) and `a, b, c⁻¹`
  (`assoc_inv_right`), since the inner mapping `w ↦ (ab)⁻¹(a(bw))` is a semi-automorphism
  (`innerMap_semi`), which fixes `c⁻¹` when it fixes `c`. Hence associating triples are permuted
  and inverted freely (`Assoc.cycle`, `Assoc.swap13`, `Assoc.inv_left`, …).
* `assoc_of_mem`: any three elements of `X` associate, by the alternative and flexible laws.
* `rprod_eq_lprod`: `ℓ(u) = r(u)` for every list over `X`, by induction on the length, with the
  associativity of `u₀, ℓ(u₁, …, u_k), u_{k+1}`.
* `lprod_append`: `ℓ(u) ℓ(v) = ℓ(u v)`, so the products `ℓ(u)` form an associative subloop that
  contains `x` and `y`.
* `isDiassociative_of_isMoufangLoop`: every Moufang loop is diassociative. -/

namespace Catalogue.Properties.Moufang

open OpenTanuki.Structures Loop Quasigroup

variable {L : Type*} [Loop L] [IsMoufangLoop L]

/-! ### Identities of Moufang loops -/

theorem inv_mul_cancel_left' (x y : L) : rightInv x * (x * y) = y := by
  rw [← leftInv_eq_rightInv]
  exact IsIPLoop.left_inverse x y

theorem mul_inv_cancel_left' (x y : L) : x * (rightInv x * y) = y := by
  have h := IsIPLoop.left_inverse (rightInv x) y
  rwa [leftInv_eq_rightInv, rightInv_rightInv] at h

theorem mul_inv_cancel_right' (x y : L) : (y * x) * rightInv x = y :=
  IsIPLoop.right_inverse x y

theorem inv_mul_cancel_right' (x y : L) : (y * rightInv x) * x = y := by
  have h := IsIPLoop.right_inverse (rightInv x) y
  rwa [rightInv_rightInv] at h

theorem inv_mul_self (x : L) : rightInv x * x = 1 := by
  rw [← leftInv_eq_rightInv]
  exact leftInv_mul x

theorem flex (x y : L) : (x * y) * x = x * (y * x) :=
  isFlexible_of_isMoufangLoop x y

theorem left_alt (x y : L) : (x * x) * y = x * (x * y) := by
  have h := IsLeftBolLoop.left_bol x 1 y
  simp only [one_mul] at h
  exact h.symm

theorem right_alt (x y : L) : (y * x) * x = y * (x * x) := by
  have h := IsRightBolLoop.right_bol x 1 y
  simp only [mul_one] at h
  exact h

omit [IsMoufangLoop L] in
theorem mul_left_cancel' {a b c : L} (h : a * b = a * c) : b = c :=
  (mulLeft_bijective a).injective h

omit [IsMoufangLoop L] in
theorem mul_right_cancel' {a b c : L} (h : a * c = b * c) : a = b :=
  (mulRight_bijective c).injective h

theorem eq_inv_of_mul_eq_one {a z : L} (h : a * z = 1) : a = rightInv z := by
  have := mul_inv_cancel_right' z a
  rwa [h, one_mul, eq_comm] at this

/-! ### Associating triples -/

/-- The elements `a, b, c` associate: `(ab)c = a(bc)`. -/
def Assoc (a b c : L) : Prop := (a * b) * c = a * (b * c)

/-- `(xy)w = x((y(wx⁻¹))x)`, the middle Moufang identity for `w x⁻¹` in place of `w`. -/
theorem mul_mul_eq (x y w : L) : (x * y) * w = x * ((y * (w * rightInv x)) * x) := by
  have h := moufang_middle x y (w * rightInv x)
  rwa [inv_mul_cancel_right', flex] at h

/-- If `x, y, z` associate, then so do `y, z, x⁻¹`. -/
theorem assoc_cycle_inv {x y z : L} (h : Assoc x y z) : Assoc y z (rightInv x) := by
  have h1 := (mul_mul_eq x y z).symm.trans h
  have h2 : y * z = (y * (z * rightInv x)) * x := (mul_left_cancel' h1).symm
  unfold Assoc
  rw [h2, mul_inv_cancel_right']

/-- The inner mapping `w ↦ (xy)⁻¹(x(yw))`. -/
def innerMap (x y w : L) : L := rightInv (x * y) * (x * (y * w))

/-- The inner mapping `α(w) := (xy)⁻¹(x(yw))` has the companion `c := (yx)(xy)⁻¹`:
`α(u)(α(v)c) = α(uv)c`. -/
theorem innerMap_companion (x y u v : L) :
    innerMap x y u * (innerMap x y v * ((y * x) * rightInv (x * y))) =
      innerMap x y (u * v) * ((y * x) * rightInv (x * y)) := by
  set d := rightInv (x * y)
  let β : L → L := fun v => ((v * y) * x) * d
  let γ : L → L := fun w => (d * ((x * ((y * w) * y)) * x)) * d
  have H : ∀ u v, innerMap x y u * β v = γ (u * v) := by
    intro u v
    have s1 := moufang_middle y u v
    have s2 := moufang_middle x (y * u) (v * y)
    have s3 := moufang_middle d (x * (y * u)) ((v * y) * x)
    rw [s1] at s2
    rw [s2] at s3
    exact s3
  have h1 : innerMap x y 1 = 1 := by
    simp only [innerMap, mul_one]
    exact inv_mul_self (x * y)
  have hβ : ∀ v, β v = γ v := fun v => by
    have := H 1 v
    rwa [h1, one_mul, one_mul] at this
  have hγ : ∀ u, γ u = innerMap x y u * β 1 := fun u => by
    have := H u 1
    rwa [mul_one, eq_comm] at this
  have hc : β 1 = (y * x) * d := by simp only [β, one_mul]
  have := H u v
  rw [hβ v, hγ v, hγ (u * v), hc] at this
  exact this

/-- The inner mapping `α(w) := (xy)⁻¹(x(yw))` is a semi-automorphism: `α(u(vu)) = α(u)(α(v)α(u))`. -/
theorem innerMap_semi (x y u v : L) :
    innerMap x y (u * (v * u)) = innerMap x y u * (innerMap x y v * innerMap x y u) := by
  set c := (y * x) * rightInv (x * y)
  apply mul_right_cancel' (c := c)
  rw [← innerMap_companion, ← innerMap_companion, IsLeftBolLoop.left_bol]

/-- The inner mapping `α(w) := (xy)⁻¹(x(yw))` fixes `z⁻¹` when it fixes `z`. -/
theorem innerMap_inv {x y z : L} (h : innerMap x y z = z) :
    innerMap x y (rightInv z) = rightInv z := by
  have h1 := innerMap_semi x y z (rightInv z)
  rw [inv_mul_self, mul_one, h] at h1
  have h2 : 1 = innerMap x y (rightInv z) * z := mul_left_cancel' ((mul_one z).trans h1)
  exact eq_inv_of_mul_eq_one h2.symm

/-- If `x, y, z` associate, then so do `x, y, z⁻¹`. -/
theorem assoc_inv_right {x y z : L} (h : Assoc x y z) : Assoc x y (rightInv z) := by
  have hz : innerMap x y z = z := by
    simp only [innerMap]
    rw [← h, inv_mul_cancel_left']
  have := innerMap_inv hz
  simp only [innerMap] at this
  unfold Assoc
  rw [show (x * y) * rightInv z = (x * y) * (rightInv (x * y) * (x * (y * rightInv z))) by
    rw [this], mul_inv_cancel_left']

namespace Assoc

variable {x y z : L}

theorem cycle (h : Assoc x y z) : Assoc y z x := by
  have := assoc_inv_right (assoc_cycle_inv h)
  rwa [rightInv_rightInv] at this

theorem inv_right (h : Assoc x y z) : Assoc x y (rightInv z) := assoc_inv_right h

theorem inv_left (h : Assoc x y z) : Assoc (rightInv x) y z :=
  h.cycle.inv_right.cycle.cycle

theorem inv_mid (h : Assoc x y z) : Assoc x (rightInv y) z :=
  h.cycle.cycle.inv_right.cycle

theorem inv_all (h : Assoc x y z) : Assoc (rightInv z) (rightInv y) (rightInv x) := by
  unfold Assoc at h ⊢
  have := congrArg rightInv h
  simp only [rightInv_mul_rev] at this
  exact this.symm

theorem swap13 (h : Assoc x y z) : Assoc z y x := by
  have := h.inv_all.inv_left.inv_mid.inv_right
  simpa only [rightInv_rightInv] using this

theorem swap23 (h : Assoc x y z) : Assoc x z y := h.cycle.swap13

end Assoc

/-! ### Two elements and their inverses -/

theorem assoc_aav (u v : L) : Assoc u u v := left_alt u v

theorem assoc_aiv (u v : L) : Assoc u (rightInv u) v := by
  unfold Assoc
  rw [mul_rightInv, one_mul, mul_inv_cancel_left']

theorem assoc_iav (u v : L) : Assoc (rightInv u) u v := by
  unfold Assoc
  rw [inv_mul_self, one_mul, inv_mul_cancel_left']

theorem assoc_avv (u v : L) : Assoc u v v := right_alt v u

theorem assoc_avi (u v : L) : Assoc u v (rightInv v) := by
  unfold Assoc
  rw [mul_inv_cancel_right', mul_rightInv, mul_one]

theorem assoc_aiv' (u v : L) : Assoc u (rightInv v) v := by
  unfold Assoc
  rw [inv_mul_cancel_right', inv_mul_self, mul_one]

theorem assoc_aba (u v : L) : Assoc u v u := flex u v

theorem assoc_abi (u v : L) : Assoc u v (rightInv u) := by
  unfold Assoc
  have h := flex u (v * rightInv u)
  rw [inv_mul_cancel_right'] at h
  calc (u * v) * rightInv u = ((u * (v * rightInv u)) * u) * rightInv u := by rw [h]
    _ = u * (v * rightInv u) := mul_inv_cancel_right' _ _

theorem assoc_iba (u v : L) : Assoc (rightInv u) v u := by
  have := assoc_abi (rightInv u) v
  rwa [rightInv_rightInv] at this

/-- The set `{x, x⁻¹, y, y⁻¹}`. -/
def Gen (x y a : L) : Prop := a = x ∨ a = rightInv x ∨ a = y ∨ a = rightInv y

theorem Gen.inv {x y a : L} (h : Gen x y a) : Gen x y (rightInv a) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (rightInv_rightInv _)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (rightInv_rightInv _)))

/-- Any three elements of `{x, x⁻¹, y, y⁻¹}` associate. -/
theorem assoc_of_gen {x y a b c : L} (ha : Gen x y a) (hb : Gen x y b) (hc : Gen x y c) :
    Assoc a b c := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    first
    | exact assoc_aav _ _ | exact assoc_aiv _ _ | exact assoc_iav _ _ | exact assoc_avv _ _
    | exact assoc_avi _ _ | exact assoc_aiv' _ _ | exact assoc_aba _ _ | exact assoc_abi _ _
    | exact assoc_iba _ _

/-- If `u₀, w ∈ {x, x⁻¹, y, y⁻¹}` and `w ∉ {u₀, u₀⁻¹}`, then every element of `{x, x⁻¹, y, y⁻¹}`
lies in `{u₀, u₀⁻¹, w, w⁻¹}`. -/
theorem gen_cover {x y u w a : L} (hu : Gen x y u) (hw : Gen x y w) (h1 : w ≠ u)
    (h2 : w ≠ rightInv u) (ha : Gen x y a) : Gen u w a := by
  unfold Gen at *
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    simp only [rightInv_rightInv, ne_eq, not_true_eq_false] at h1 h2 ⊢ <;> tauto

/-! ### Products of lists -/

/-- The product `ℓ(u) := u₁(u₂(⋯ u_k))` of a list, associated to the right, with `ℓ() := 1`. -/
def lprod : List L → L
  | [] => 1
  | a :: l => a * lprod l

/-- The product `r(u) := ((u₁u₂)⋯)u_k` of a list, associated to the left, with `r() := 1`. -/
def rprod (l : List L) : L := l.foldl (· * ·) 1

omit [IsMoufangLoop L] in
@[simp] theorem lprod_nil : lprod ([] : List L) = 1 := rfl

omit [IsMoufangLoop L] in
@[simp] theorem lprod_cons (a : L) (l : List L) : lprod (a :: l) = a * lprod l := rfl

omit [IsMoufangLoop L] in
theorem rprod_append_singleton (l : List L) (a : L) : rprod (l ++ [a]) = rprod l * a := by
  simp [rprod, List.foldl_append]

omit [IsMoufangLoop L] in
@[simp] theorem rprod_nil : rprod ([] : List L) = 1 := rfl

omit [IsMoufangLoop L] in
theorem rprod_singleton (a : L) : rprod [a] = a := by simp [rprod]

omit [IsMoufangLoop L] in
theorem rprod_cons (a : L) (l : List L) : rprod (a :: l) = l.foldl (· * ·) a := by
  simp [rprod]

variable {x y : L}

/-- For every list `u` over `{x, x⁻¹, y, y⁻¹}` of length `n`, `ℓ(u) = r(u)`, and when `u` has the
form `u₀, m, w`, the elements `u₀, ℓ(m), w` associate. -/
theorem lprod_spec (n : ℕ) : ∀ l : List L, l.length = n → (∀ a ∈ l, Gen x y a) →
    lprod l = rprod l ∧ ∀ u₀ w (m : List L), l = u₀ :: (m ++ [w]) → Assoc u₀ (lprod m) w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl hgen
  -- associativity of `u₀, ℓ(m), w`
  have hassoc : ∀ u₀ w (m : List L), l = u₀ :: (m ++ [w]) → Assoc u₀ (lprod m) w := by
    intro u₀ w m hlm
    subst hlm
    have hu : Gen x y u₀ := hgen u₀ (by simp)
    have hw : Gen x y w := hgen w (by simp)
    have hm : ∀ a ∈ m, Gen x y a := fun a ha => hgen a (by simp [ha])
    by_cases hw1 : w = u₀
    · subst hw1
      exact assoc_aba _ _
    by_cases hw2 : w = rightInv u₀
    · subst hw2
      exact assoc_abi _ _
    rcases m with _ | ⟨u₁, m'⟩
    · simp only [lprod_nil]
      unfold Assoc
      rw [mul_one, one_mul]
    have hu₁ : Gen x y u₁ := hm u₁ (by simp)
    have hm' : ∀ a ∈ m', Gen x y a := fun a ha => hm a (by simp [ha])
    -- the induction hypothesis for `a, m', w`
    have IH : ∀ a, Gen x y a → Assoc a (lprod m') w := fun a ha =>
      (ih (m'.length + 2) (by simp at hl; omega) (a :: (m' ++ [w])) (by simp)
        (fun b hb => by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | hb | rfl
          · exact ha
          · exact hm' b hb
          · exact hw)).2 a w m' rfl
    simp only [lprod_cons]
    rcases gen_cover hu hw hw1 hw2 hu₁ with h | h | h | h <;> rw [h]
    · -- `u₁ = u₀`
      have h0 := IH u₀ hu
      have h1 : Assoc (rightInv u₀) (u₀ * lprod m') w := by
        unfold Assoc at h0 ⊢
        rw [inv_mul_cancel_left', h0, inv_mul_cancel_left']
      have := h1.inv_left
      rwa [rightInv_rightInv] at this
    · -- `u₁ = u₀⁻¹`
      have h0 := IH (rightInv u₀) hu.inv
      unfold Assoc at h0 ⊢
      rw [mul_inv_cancel_left', h0, mul_inv_cancel_left']
    · -- `u₁ = w`
      have h0 := (IH u₀ hu).swap23
      unfold Assoc at h0 ⊢
      rw [← h0, IsRightBolLoop.right_bol]
    · -- `u₁ = w⁻¹`
      have h0 := (IH u₀ hu).inv_right.swap23
      have h1 : Assoc u₀ (rightInv w * lprod m') (rightInv w) := by
        unfold Assoc at h0 ⊢
        rw [← h0, IsRightBolLoop.right_bol]
      have := h1.inv_right
      rwa [rightInv_rightInv] at this
  refine ⟨?_, hassoc⟩
  -- `ℓ(u) = r(u)`
  rcases l with _ | ⟨u₀, l'⟩
  · rfl
  rcases List.eq_nil_or_concat l' with rfl | ⟨m, w, rfl⟩
  · simp [rprod]
  simp only [List.concat_eq_append] at hl hgen ⊢
  have hlen : (m ++ [w]).length < n := by simp at hl ⊢; omega
  have hlen' : (u₀ :: m).length < n := by simp at hl ⊢; omega
  have hg1 : ∀ a ∈ m ++ [w], Gen x y a := fun a ha => hgen a (by simp [ha])
  have hg2 : ∀ a ∈ u₀ :: m, Gen x y a := fun a ha => hgen a (by
    simp only [List.mem_cons] at ha ⊢
    rcases ha with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr (by simp [ha]))
  have hg3 : ∀ a ∈ m, Gen x y a := fun a ha => hgen a (by simp [ha])
  have e1 := (ih _ hlen (m ++ [w]) rfl hg1).1
  have e2 := (ih _ hlen' (u₀ :: m) rfl hg2).1
  have e3 := (ih m.length (by simp at hl ⊢; omega) m rfl hg3).1
  have ha := hassoc u₀ w m (by simp)
  calc lprod (u₀ :: (m ++ [w])) = u₀ * lprod (m ++ [w]) := rfl
    _ = u₀ * (rprod m * w) := by rw [e1, rprod_append_singleton]
    _ = u₀ * (lprod m * w) := by rw [e3]
    _ = (u₀ * lprod m) * w := ha.symm
    _ = rprod (u₀ :: m) * w := by rw [← e2]; rfl
    _ = rprod (u₀ :: (m ++ [w])) := by
        rw [← List.cons_append, rprod_append_singleton]

theorem lprod_eq_rprod {l : List L} (hl : ∀ a ∈ l, Gen x y a) : lprod l = rprod l :=
  (lprod_spec l.length l rfl hl).1

/-- `ℓ(u) ℓ(v) = ℓ(uv)` for lists over `{x, x⁻¹, y, y⁻¹}`. -/
theorem lprod_append : ∀ (u v : List L), (∀ a ∈ u, Gen x y a) → (∀ a ∈ v, Gen x y a) →
    lprod u * lprod v = lprod (u ++ v)
  | [], v, _, _ => one_mul _
  | a :: u', v, hu, hv => by
    have ha : Gen x y a := hu a (by simp)
    have hu' : ∀ b ∈ u', Gen x y b := fun b hb => hu b (by simp [hb])
    have hvi : ∀ b ∈ v ++ [rightInv a], Gen x y b := fun b hb => by
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hv b hb
      · exact ha.inv
    have huv : ∀ b ∈ u' ++ v, Gen x y b := fun b hb => by
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · exact hu' b hb
      · exact hv b hb
    have huvi : ∀ b ∈ u' ++ (v ++ [rightInv a]), Gen x y b := fun b hb => by
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · exact hu' b hb
      · exact hvi b (by simpa using hb)
    have ih := lprod_append u' (v ++ [rightInv a]) hu' hvi
    have e1 : lprod v * rightInv a = lprod (v ++ [rightInv a]) := by
      rw [lprod_eq_rprod hv, lprod_eq_rprod hvi, rprod_append_singleton]
    have e2 : lprod (u' ++ (v ++ [rightInv a])) = lprod (u' ++ v) * rightInv a := by
      rw [← List.append_assoc, lprod_eq_rprod (by simpa using huvi), rprod_append_singleton,
        lprod_eq_rprod huv]
    calc lprod (a :: u') * lprod v
        = (a * lprod u') * ((lprod v * rightInv a) * a) := by
          rw [lprod_cons, inv_mul_cancel_right']
      _ = (a * (lprod u' * (lprod v * rightInv a))) * a := moufang_middle _ _ _
      _ = (a * (lprod (u' ++ v) * rightInv a)) * a := by rw [e1, ih, e2]
      _ = a * lprod (u' ++ v) := by rw [flex, inv_mul_cancel_right']
      _ = lprod (a :: u' ++ v) := rfl

theorem rightInv_lprod : ∀ (u : List L), (∀ a ∈ u, Gen x y a) →
    rightInv (lprod u) = lprod (u.reverse.map rightInv)
  | [], _ => by
    simp only [lprod_nil, List.reverse_nil, List.map_nil]
    have := inv_mul_self (1 : L)
    rwa [mul_one] at this
  | a :: u', hu => by
    have ha : Gen x y a := hu a (by simp)
    have hu' : ∀ b ∈ u', Gen x y b := fun b hb => hu b (by simp [hb])
    have hr : ∀ b ∈ u'.reverse.map rightInv, Gen x y b := fun b hb => by
      simp only [List.mem_map, List.mem_reverse] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact (hu' c hc).inv
    have hr' : ∀ b ∈ u'.reverse.map rightInv ++ [rightInv a], Gen x y b := fun b hb => by
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hr b hb
      · exact ha.inv
    rw [lprod_cons, rightInv_mul_rev, rightInv_lprod u' hu', List.reverse_cons, List.map_append,
      List.map_singleton, lprod_eq_rprod hr, lprod_eq_rprod hr', rprod_append_singleton]

/-- The products `ℓ(u)` of lists over `{x, x⁻¹, y, y⁻¹}`, a subloop of `L`. -/
def lprodSubloop (x y : L) : Subloop L where
  carrier := {z | ∃ l : List L, (∀ a ∈ l, Gen x y a) ∧ lprod l = z}
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u ++ v, fun a ha => ?_, (lprod_append u v hu hv).symm⟩
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hu a ha
    · exact hv a ha
  ldiv_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have hr : ∀ a ∈ u.reverse.map rightInv, Gen x y a := fun a ha => by
      simp only [List.mem_map, List.mem_reverse] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      exact (hu c hc).inv
    refine ⟨u.reverse.map rightInv ++ v, fun a ha => ?_, ?_⟩
    · simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hr a ha
      · exact hv a ha
    · rw [← lprod_append _ _ hr hv, ← rightInv_lprod u hu]
      have := Quasigroup.ldiv_mul (lprod u) (rightInv (lprod u) * lprod v)
      rw [mul_inv_cancel_left'] at this
      exact this.symm
  rdiv_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩
    have hr : ∀ a ∈ u.reverse.map rightInv, Gen x y a := fun a ha => by
      simp only [List.mem_map, List.mem_reverse] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      exact (hu c hc).inv
    refine ⟨v ++ u.reverse.map rightInv, fun a ha => ?_, ?_⟩
    · simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hv a ha
      · exact hr a ha
    · rw [← lprod_append _ _ hv hr, ← rightInv_lprod u hu]
      have := Quasigroup.mul_rdiv (lprod v * rightInv (lprod u)) (lprod u)
      rw [inv_mul_cancel_right'] at this
      exact this.symm

/-- Moufang's theorem for two elements. Let `L` be a Moufang loop. Then `L` is diassociative: the
subloop generated by any two elements `x, y` is associative, since it consists of the products
`ℓ(u)` of lists `u` over `{x, x⁻¹, y, y⁻¹}`, and `ℓ(u)(ℓ(v)ℓ(w)) = ℓ(uvw) = (ℓ(u)ℓ(v))ℓ(w)`. -/
theorem isDiassociative_of_isMoufangLoop : IsDiassociative L := by
  refine ⟨fun x y => ⟨fun a b c => ?_⟩⟩
  have hsub : ((Subloop.closure ({x, y} : Set L)) : Set L) ⊆ (lprodSubloop x y : Set L) :=
    Subloop.closure_le (by
      rintro z (rfl | rfl)
      · exact ⟨[z], by simp [Gen], by simp⟩
      · exact ⟨[z], by simp [Gen], by simp⟩)
  obtain ⟨u, hu, hua⟩ := hsub a.2
  obtain ⟨v, hv, hvb⟩ := hsub b.2
  obtain ⟨w, hw, hwc⟩ := hsub c.2
  have huv : ∀ t ∈ u ++ v, Gen x y t := fun t ht => by
    simp only [List.mem_append] at ht
    rcases ht with ht | ht
    · exact hu t ht
    · exact hv t ht
  have hvw : ∀ t ∈ v ++ w, Gen x y t := fun t ht => by
    simp only [List.mem_append] at ht
    rcases ht with ht | ht
    · exact hv t ht
    · exact hw t ht
  apply Subtype.ext
  change (a.val * b.val) * c.val = a.val * (b.val * c.val)
  rw [← hua, ← hvb, ← hwc, lprod_append u v hu hv, lprod_append _ w huv hw,
    lprod_append v w hv hw, lprod_append u _ hu hvw, List.append_assoc]

/-- Moufang's diassociativity theorem holds in every loop: a Moufang loop is diassociative. -/
theorem moufangDiassociativity (M : Type*) [Loop M] : MoufangDiassociativity M := fun _ =>
  isDiassociative_of_isMoufangLoop

end Catalogue.Properties.Moufang
