import Catalogue.Properties.Support.PolynomialCrypto

/-! Monomial algebras: the quotients of a polynomial ring in `r` variables by an ideal generated
by monomials, given by structure constants in the basis of the monomials outside the ideal. The
truncated polynomial algebras in several variables, by the powers of the variables (O000112) or by
a power of the ideal of the variables (O000113), are of this kind.

The basis is indexed by `Fin d`, and `v : Fin d → (Fin r → ℕ)` gives the exponent vector of each
basis element. The structure constants are `T a b c = 1` when `v a + v b = v c` and `0` otherwise.
The hypotheses are that `v` is injective and that its image is closed under going down: every
exponent vector below one in the image is in the image.

* Such an algebra is commutative (`isCommutative_of_monomial`), associative
  (`isAssociative_of_monomial`), and unital, with the monomial `1` as identity
  (`isUnital_of_monomial`), so it is a ring (`monomialRing`).
* Over a field it is local when `d ≥ 1` (`isLocal_of_monomial`): an element whose coefficient of
  `1` is zero is nilpotent, since a product of `m` such elements has no monomial of total degree
  below `m`, so an element whose coefficient of `1` is not zero is a unit.
* Over a field it is Frobenius when the image of `v` is a box `{u | u ≤ N}`
  (`isFrobenius_of_monomial_box`): the coefficient of `x^N` pairs `x^u` with `x^(N - u)` only.
  It is not Frobenius when two distinct monomials have the largest total degree
  (`not_isFrobenius_of_monomial`), since both are annihilated by every monomial other than `1`. -/

namespace Catalogue.Properties

open OpenTanuki Finset StructAlg

section Monomial

variable {R : Type*} [CommRing R] {d r : ℕ} {T : Tensor d d d R} {v : Fin d → Fin r → ℕ}

/-- For an injective `v` with an image closed under going down, the sum
`∑ m, [u = v m] [v m + w = v l]` is `[u + w = v l]`. -/
theorem sum_monomial (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u)
    (u w : Fin r → ℕ) (l : Fin d) :
    ∑ m, (if u = v m then (1 : R) else 0) * (if v m + w = v l then 1 else 0) =
      if u + w = v l then 1 else 0 := by
  by_cases h : u + w = v l
  · obtain ⟨m₀, hm₀⟩ := hdown l u (h ▸ le_self_add)
    rw [ite_eq_left h, Finset.sum_eq_single m₀]
    · rw [ite_eq_left hm₀.symm, ite_eq_left (by rw [hm₀, h]), mul_one]
    · intro m _ hm
      rw [ite_eq_right (fun h' => hm (hv (h'.symm.trans hm₀.symm))), zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ m₀) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : u = v m
    · rw [ite_eq_left h1, one_mul, ite_eq_right (fun h2 => h (by rw [h1]; exact h2))]
    · rw [ite_eq_right h1, zero_mul]

/-- A monomial algebra is commutative. -/
theorem isCommutative_of_monomial (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0) :
    IsCommutative (StructAlg R T) :=
  isCommutative_iff_tensor.2 fun a b c => by rw [hT, hT, add_comm]

/-- The structure constants of a monomial algebra satisfy the associativity equations. -/
theorem tensor_assoc_of_monomial (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u) (i j k l : Fin d) :
    ∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l := by
  have h2 : ∑ m, (if v j + v k = v m then (1 : R) else 0) * (if v i + v m = v l then 1 else 0) =
      ∑ m, (if v j + v k = v m then (1 : R) else 0) * (if v m + v i = v l then 1 else 0) :=
    Finset.sum_congr rfl fun m _ => by rw [add_comm (v i) (v m)]
  simp only [hT]
  rw [h2, sum_monomial hv hdown, sum_monomial hv hdown,
    show v j + v k + v i = v i + v j + v k by abel]

/-- A monomial algebra is associative. -/
theorem isAssociative_of_monomial (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u) :
    IsAssociative (StructAlg R T) :=
  isAssociative_iff_tensor.2 (tensor_assoc_of_monomial hT hv hdown)

/-- The monomial `1` of a monomial algebra, the element with coefficient `1` at the basis element
whose exponent vector is `0` and `0` elsewhere. -/
def monomialOne (v : Fin d → Fin r → ℕ) : StructAlg R T :=
  fun k => if v k = 0 then 1 else 0

/-- The monomial `1` is the basis element `e_z` for the index `z` with `v z = 0`. -/
theorem monomialOne_eq_basis (hv : Function.Injective v) {z : Fin d} (hz : v z = 0) :
    (monomialOne v : StructAlg R T) = basis z :=
  StructAlg.ext fun k => by
    change (if v k = 0 then (1 : R) else 0) = _
    rw [basis_apply]
    by_cases hk : z = k
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left hz]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk (hv (hz.trans h.symm)))]

/-- The monomial `1` is a left identity of a monomial algebra. -/
theorem monomialOne_mul (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u) (x : StructAlg R T) :
    monomialOne v * x = x :=
  StructAlg.ext fun k => by
    obtain ⟨z, hz⟩ := hdown k 0 zero_le
    rw [monomialOne_eq_basis hv hz, basis_mul_of_tensor (fun j k => by
      simp only [hT, hz, zero_add, hv.eq_iff]) x]

/-- The monomial `1` is a right identity of a monomial algebra. -/
theorem mul_monomialOne (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u) (x : StructAlg R T) :
    x * monomialOne v = x :=
  StructAlg.ext fun k => by
    obtain ⟨z, hz⟩ := hdown k 0 zero_le
    rw [monomialOne_eq_basis hv hz, mul_basis_of_tensor (fun i k => by
      simp only [hT, hz, add_zero, hv.eq_iff]) x]

/-- A monomial algebra is unital, with the monomial `1` as identity. -/
theorem isUnital_of_monomial (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u) :
    IsUnital (StructAlg R T) :=
  ⟨⟨monomialOne v, fun x => ⟨monomialOne_mul hT hv hdown x, mul_monomialOne hT hv hdown x⟩⟩⟩

/-- The ring structure of a monomial algebra, with the monomial `1` as identity. -/
abbrev monomialRing (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u) :
    Ring (StructAlg R T) :=
  StructAlg.ring (monomialOne v) (monomialOne_mul hT hv hdown) (mul_monomialOne hT hv hdown)
    (mul_assoc_of_tensor (tensor_assoc_of_monomial hT hv hdown))

/-- A monomial algebra over a field `K` with `d ≥ 1` is local: the elements whose coefficient of
the monomial `1` is zero are nilpotent, and the other elements are units. -/
theorem isLocal_of_monomial {K : Type*} [Field K] {T : Tensor d d d K}
    (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (hdown : ∀ a u, u ≤ v a → ∃ b, v b = u) (hd : 0 < d) :
    letI := monomialRing hT hv hdown
    IsLocal (StructAlg K T) := by
  let := monomialRing hT hv hdown
  obtain ⟨z, hz⟩ := hdown ⟨0, hd⟩ 0 zero_le
  have hone : (1 : StructAlg K T) = basis z := monomialOne_eq_basis hv hz
  have hone_z : (1 : StructAlg K T) z = 1 := by rw [hone, basis_apply, ite_eq_left rfl]
  -- the total degree `w a := ∑ t, v a t`, which is additive and vanishes only at `z`
  let w : Fin d → ℕ := fun a => ∑ t, v a t
  have hw0 : ∀ a, w a = 0 → a = z := fun a ha => hv (by
    rw [hz]
    funext t
    exact (Finset.sum_eq_zero_iff.1 ha) t (Finset.mem_univ t))
  have hwT : ∀ i j k, T i j k ≠ 0 → w k = w i + w j := fun i j k h => by
    rw [hT] at h
    split_ifs at h with h'
    · simp only [w, ← h', Pi.add_apply, Finset.sum_add_distrib]
    · exact absurd rfl h
  -- a power `x^m` of an element with `x_z = 0` has no monomial of total degree below `m`
  have key : ∀ x : StructAlg K T, x z = 0 → ∀ m k, w k < m → (x ^ m) k = 0 := by
    intro x hx m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      have e : (x ^ m * x) k = ∑ i, ∑ j, T i j k * (x ^ m) i * x j := StructAlg.mul_apply _ _ _
      rw [pow_succ, e]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hT0 : T i j k = 0
      · rw [hT0, zero_mul, zero_mul]
      · have hk' := hwT i j k hT0
        by_cases hj : w j = 0
        · rw [hw0 j hj, hx, mul_zero]
        · rw [ih i (by omega), mul_zero, zero_mul]
  have hnil : ∀ x : StructAlg K T, x z = 0 → IsNilpotent x := fun x hx =>
    ⟨Finset.univ.sup w + 1, StructAlg.ext fun k =>
      key x hx _ k (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k)))⟩
  have hunit : ∀ a : StructAlg K T, a z ≠ 0 → IsUnit a := by
    intro a ha
    have hx : (1 - (a z)⁻¹ • a) z = 0 := by
      change (1 : StructAlg K T) z - (a z)⁻¹ * a z = 0
      rw [hone_z, inv_mul_cancel₀ ha, sub_self]
    have h1 : IsUnit ((a z)⁻¹ • a) := by
      have := (hnil _ hx).isUnit_one_sub
      rwa [sub_sub_cancel] at this
    have hc : IsUnit ((a z) • (1 : StructAlg K T)) :=
      ⟨⟨(a z) • 1, (a z)⁻¹ • 1, by rw [smul_mul_smul, mul_one, mul_inv_cancel₀ ha, one_smul],
        by rw [smul_mul_smul, mul_one, inv_mul_cancel₀ ha, one_smul]⟩, rfl⟩
    have ha' : a = (a z) • (1 : StructAlg K T) * ((a z)⁻¹ • a) := by
      rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [ha']
    exact hc.mul h1
  have : Nontrivial (StructAlg K T) := ⟨⟨0, 1, fun h => by
    have h' := congrArg (fun x : StructAlg K T => x z) h
    simp only [hone_z] at h'
    exact zero_ne_one h'⟩⟩
  refine ⟨fun {a b} hab => ?_⟩
  have hsum : a z + b z = 1 := by
    rw [← hone_z, ← hab]
    rfl
  by_cases ha : a z = 0
  · exact Or.inr (hunit b (by rw [ha, zero_add] at hsum; rw [hsum]; exact one_ne_zero))
  · exact Or.inl (hunit a ha)

/-- An algebra `StructAlg K T` over a field `K` is Frobenius when, for an index `τ` and a map
`c`, `T δ (c γ) τ` is `1` for `δ = γ` and `0` otherwise: the coefficient of `e_τ` then pairs the
coordinate `γ` of `a` with `e_{c γ}`. -/
theorem isFrobenius_of_complement {K : Type*} [Field K] {T : Tensor d d d K} (τ : Fin d)
    (c : Fin d → Fin d) (hc : ∀ γ δ, T δ (c γ) τ = if δ = γ then 1 else 0) :
    IsFrobenius K (StructAlg K T) := by
  refine isFrobenius_of_left (StructAlg.basis.coord τ) fun a ha => StructAlg.ext fun γ => ?_
  have h := ha (basis (c γ))
  rw [Module.Basis.coord_apply, basis_repr, mul_apply] at h
  change a γ = 0
  rw [← h]
  symm
  calc ∑ i, ∑ j, T i j τ * a i * basis (c γ) j = ∑ i, (if i = γ then a i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (c γ) (fun j _ hj => by
          rw [basis_apply, ite_eq_right (Ne.symm hj), mul_zero]) (fun h' =>
            absurd (Finset.mem_univ _) h'), basis_apply, ite_eq_left rfl, mul_one, hc]
        split_ifs <;> ring
    _ = a γ := by
        have key : ∀ x : Fin d → K, (∑ i, if i = γ then x i else 0) = x γ := fun x => by simp
        exact key a

/-- A monomial algebra over a field `K` whose exponent vectors are those of the box `{u | u ≤ N}`
is Frobenius: the coefficient of `x^N` pairs `x^u` with `x^(N - u)` and with no other monomial. -/
theorem isFrobenius_of_monomial_box {K : Type*} [Field K] {T : Tensor d d d K}
    (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) (N : Fin r → ℕ) (himg : ∀ u, (∃ a, v a = u) ↔ u ≤ N) :
    IsFrobenius K (StructAlg K T) := by
  choose τ hτ using (himg N).2 le_rfl
  choose c hc using fun γ => (himg (N - v γ)).2 fun t => Nat.sub_le (N t) (v γ t)
  refine isFrobenius_of_complement τ c fun γ δ => ?_
  rw [hT, hτ, hc]
  have hγ := (himg (v γ)).1 ⟨γ, rfl⟩
  have hδ := (himg (v δ)).1 ⟨δ, rfl⟩
  congr 1
  refine propext ⟨fun h => hv (funext fun t => ?_), fun h => funext fun t => ?_⟩
  · have ht : v δ t + (N t - v γ t) = N t := congrFun h t
    have hγt : v γ t ≤ N t := hγ t
    have hδt : v δ t ≤ N t := hδ t
    omega
  · have hγt : v γ t ≤ N t := hγ t
    change v δ t + (N t - v γ t) = N t
    rw [h]
    omega

/-- In a monomial algebra, a basis element `e_a` whose monomial has the largest total degree `D`
is annihilated by every basis element other than the monomial `1`: `e_a e_b = [b = z] e_a`. -/
theorem basis_mul_of_monomial_top (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) {D : ℕ} (hD : ∀ k, ∑ t, v k t ≤ D) {z : Fin d} (hz : v z = 0)
    {a : Fin d} (ha : ∑ t, v a t = D) (x : StructAlg R T) : basis a * x = x z • basis a :=
  StructAlg.ext fun k => by
    rw [mul_apply, Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun j _ => by
      rw [basis_apply, ite_eq_right (Ne.symm hi), mul_zero, zero_mul]) (fun h =>
        absurd (Finset.mem_univ a) h), StructAlg.smul_apply, basis_apply, ite_eq_left rfl]
    simp only [mul_one, hT]
    by_cases hk : a = k
    · subst hk
      rw [basis_apply, ite_eq_left rfl, mul_one, Finset.sum_eq_single z (fun j _ hj => by
        rw [ite_eq_right (fun h => hj (hv (by
          have h1 := congrArg (fun u => ∑ t, u t) h
          simp only [Pi.add_apply, Finset.sum_add_distrib, ha] at h1
          rw [hz]
          funext t
          exact Finset.sum_eq_zero_iff.1 (by omega) t (Finset.mem_univ t)))), zero_mul])
        (fun h => absurd (Finset.mem_univ z) h), hz, add_zero, ite_eq_left rfl, one_mul]
    · rw [basis_apply, ite_eq_right hk, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right, zero_mul]
      intro h
      apply hk
      refine hv ?_
      have h1 := congrArg (fun u => ∑ t, u t) h
      simp only [Pi.add_apply, Finset.sum_add_distrib, ha] at h1
      have h2 := hD k
      have hj0 : ∑ t, v j t = 0 := by omega
      have hj : v j = 0 := funext fun t => Finset.sum_eq_zero_iff.1 hj0 t (Finset.mem_univ t)
      rw [← h, hj, add_zero]

/-- A monomial algebra over a field `K` with two distinct basis monomials `x^{v a₁}` and `x^{v a₂}`
of the largest total degree `D` is not Frobenius: for every linear form `φ`, some nonzero
combination `a` of `e_{a₁}` and `e_{a₂}` has `φ(a) = 0`, and then `φ(ab) = b_z φ(a) = 0` for every
`b`. -/
theorem not_isFrobenius_of_monomial {K : Type*} [Field K] {T : Tensor d d d K}
    (hT : ∀ a b c, T a b c = if v a + v b = v c then 1 else 0)
    (hv : Function.Injective v) {D : ℕ} (hD : ∀ k, ∑ t, v k t ≤ D) {z : Fin d} (hz : v z = 0)
    {a₁ a₂ : Fin d} (h12 : a₁ ≠ a₂) (h₁ : ∑ t, v a₁ t = D) (h₂ : ∑ t, v a₂ t = D) :
    ¬IsFrobenius K (StructAlg K T) := by
  rintro ⟨-, φ, hφ, -⟩
  have hm₁ := basis_mul_of_monomial_top hT hv hD hz h₁
  have hm₂ := basis_mul_of_monomial_top hT hv hD hz h₂
  by_cases hp : φ (basis a₁) = 0
  · have h0 := hφ (basis a₁) fun b => by rw [hm₁, map_smul, hp, smul_zero]
    have := congrArg (fun x : StructAlg K T => x a₁) h0
    simp only [basis_apply, StructAlg.zero_apply, ↓reduceIte] at this
    exact one_ne_zero this
  · have h0 := hφ (φ (basis a₂) • basis a₁ - φ (basis a₁) • basis a₂) fun b => by
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hm₁, hm₂, map_sub, map_smul, map_smul,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have := congrArg (fun x : StructAlg K T => x a₂) h0
    simp only [StructAlg.sub_apply, StructAlg.smul_apply, basis_apply, ite_eq_right h12,
      ↓reduceIte, mul_zero, mul_one, zero_sub, StructAlg.zero_apply, neg_eq_zero] at this
    exact hp this

end Monomial

end Catalogue.Properties
