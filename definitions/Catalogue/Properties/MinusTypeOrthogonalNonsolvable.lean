import Catalogue.MinusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.Properties.GeneralLinearGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesClassical
import Catalogue.Properties.Support.UnprovedSimpleGroups
import Mathlib.Algebra.CharP.CharAndCard

/-! The group `O^-_{2n}(q)` is not solvable for `n ≥ 3`.

The block matrices `diag(A, (A^{-1})ᵀ, I_2)` for `A ∈ GL_{n-1}(K)` preserve
`x_1 y_1 + ⋯ + x_{n-1} y_{n-1} + z_1^2 + z_1 z_2 + a z_2^2`, so `GL_{n-1}(K)` embeds into
`O^-_{2n}(K)`. For `n ≥ 4` the group `GL_{n-1}(K)` is not solvable, and for `n = 3` the group
`GL_2(K) ⊇ SL_2(K)` is not solvable when `|K| ≥ 4`.

For `n = 3` and `|K| ∈ {2, 3}` the field is `𝔽_p` and `a` is `1` or `-1`. Two explicit matrices `A`,
`B` over `𝔽_p` satisfy `A^2 = B^3 = (AB)^k = 1` with `k = 5` or `7` and `A ≠ 1`; since `gcd(k, 6) = 1`
the group they generate is perfect and nontrivial. They are isometries by the Gram criterion: for
the upper triangular matrix `C` of the form, `Q(x) = xᵀ C x`, and `gᵀ C g = C + U - Uᵀ` for some `U`
gives `Q(gx) = Q(x)` (`quadratic_mulVec_eq`). -/

namespace Catalogue.Properties.MinusTypeOrthogonalNonsolvable

open Catalogue.Properties Matrix GroupFamilies Catalogue.Properties.UnprovedSimpleGroups GenWord

/-! ### The Gram criterion -/

section Gram

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
/-- Let `gᵀ C g = C + U - Uᵀ`. Then `(gv)ᵀ C (gv) = vᵀ C v` for every vector `v`. -/
theorem quadratic_mulVec_eq (C g U : Matrix ι ι R) (h : gᵀ * C * g = C + U - Uᵀ) (v : ι → R) :
    (g *ᵥ v) ⬝ᵥ (C *ᵥ (g *ᵥ v)) = v ⬝ᵥ (C *ᵥ v) := by
  have h1 : (g *ᵥ v) ⬝ᵥ (C *ᵥ (g *ᵥ v)) = v ⬝ᵥ ((gᵀ * C * g) *ᵥ v) := by
    rw [show (gᵀ * C * g) *ᵥ v = gᵀ *ᵥ (C *ᵥ (g *ᵥ v)) by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc],
      Matrix.dotProduct_mulVec v gᵀ, Matrix.vecMul_transpose]
  have h2 : v ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ (U *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [h1, h, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, h2]
  ring

end Gram

/-! ### The embedding of `GL_{n-1}(K)` -/

section Embedding

variable {m : ℕ} {K : Type} [Field K]

open GroupFamiliesClassical

/-- The block matrix `diag(A, (A^{-1})ᵀ, I_2)`. -/
def minusBlock (g : GL (Fin m) K) : Matrix ((Fin m ⊕ Fin m) ⊕ Fin 2) ((Fin m ⊕ Fin m) ⊕ Fin 2) K :=
  fromBlocks (blockMatrix g) 0 0 1

theorem minusBlock_mul (g h : GL (Fin m) K) : minusBlock (g * h) = minusBlock g * minusBlock h := by
  simp [minusBlock, fromBlocks_multiply, blockMatrix_mul]

theorem minusBlock_one : minusBlock (1 : GL (Fin m) K) = 1 := by
  simp [minusBlock, blockMatrix_one, fromBlocks_one]

/-- The matrices `diag(A, (A^{-1})ᵀ, I_2)` as a homomorphism into `GL`. -/
def minusHom : GL (Fin m) K →* GL ((Fin m ⊕ Fin m) ⊕ Fin 2) K where
  toFun g := ⟨minusBlock g, minusBlock g⁻¹, by rw [← minusBlock_mul, mul_inv_cancel, minusBlock_one],
    by rw [← minusBlock_mul, inv_mul_cancel, minusBlock_one]⟩
  map_one' := Units.ext minusBlock_one
  map_mul' g h := Units.ext (minusBlock_mul g h)

theorem minusHom_injective : Function.Injective (minusHom : GL (Fin m) K →* _) := by
  intro g h e
  apply blockHom_injective
  apply Units.ext
  have := congrArg (fun x : GL ((Fin m ⊕ Fin m) ⊕ Fin 2) K => x.val.toBlocks₁₁) e
  simpa [minusHom, minusBlock, blockHom_val] using this

variable (n : ℕ) (a : K)

/-- The matrices `diag(A, (A^{-1})ᵀ, I_2)` are isometries of the form of `O^-_{2n}(K)`. -/
theorem minusHom_mem (g : GL (Fin (n - 1)) K) :
    minusHom g ∈ FiniteClassicalGroups.isometryGroup (MinusTypeOrthogonalGroups.form n K a) := by
  intro v
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
  have hd := dotProduct_blockMatrix g (v ∘ Sum.inl)
  change MinusTypeOrthogonalGroups.form n K a (minusBlock g *ᵥ v) = _
  rw [hv, minusBlock, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  simp only [MinusTypeOrthogonalGroups.form, Sum.elim_inl, Sum.elim_inr]
  simp only [dotProduct, Function.comp_apply] at hd
  rw [hd]
  simp only [Function.comp_apply]

/-- The embedding of `GL_{n-1}(K)` into `O^-_{2n}(K)`. -/
def emb : GL (Fin (n - 1)) K →* MinusTypeOrthogonalGroupsOverFiniteFields n K a :=
  (minusHom (m := n - 1)).codRestrict _ (minusHom_mem n a)

theorem emb_injective : Function.Injective (emb n a) := fun _ _ e =>
  minusHom_injective (congrArg Subtype.val e)

end Embedding

/-! ### `n = 3` over `𝔽_2` and `𝔽_3` -/

section Small

/-- The coordinates `(Fin 2 ⊕ Fin 2) ⊕ Fin 2` of `O^-_6`. -/
abbrev ι3 : Type := (Fin 2 ⊕ Fin 2) ⊕ Fin 2

/-- The position of a coordinate in the order `x_1, x_2, y_1, y_2, z_1, z_2`. -/
def idx : ι3 → Fin 6
  | Sum.inl (Sum.inl i) => ⟨i, by omega⟩
  | Sum.inl (Sum.inr i) => ⟨2 + i, by omega⟩
  | Sum.inr i => ⟨4 + i, by omega⟩

/-- The matrix over `ι3` with the entries of a `6 × 6` table. -/
def mk {R : Type*} (T : Fin 6 → Fin 6 → R) : Matrix ι3 ι3 R := Matrix.of fun i j => T (idx i) (idx j)

/-- The upper triangular matrix `C` of `x_1 y_1 + x_2 y_2 + z_1^2 + z_1 z_2 + a z_2^2`. -/
def gramC {R : Type*} [Zero R] [One R] (a : R) : Matrix ι3 ι3 R :=
  mk ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, a]]

variable {K : Type} [Field K]

/-- The form of `O^-_6(K)` is `xᵀ C x`. -/
theorem form_eq (a : K) (v : ι3 → K) :
    MinusTypeOrthogonalGroups.form 3 K a v = v ⬝ᵥ (gramC a *ᵥ v) := by
  simp [MinusTypeOrthogonalGroups.form, gramC, mk, idx, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

/-- The relations `A^2`, `B^3`, `(AB)^k`. -/
def rels (k : ℕ) : List (GenWord 2) := [pow (gen 0) 2, pow (gen 1) 3, pow (mul (gen 0) (gen 1)) k]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The embedding `𝔽_p → K`. -/
abbrev φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K

omit [Fact p.Prime] [CharP K p] in
/-- The matrix `C` is mapped entrywise by a ring homomorphism. -/
theorem gramC_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    f.mapMatrix (gramC a) = gramC (f a) := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> fin_cases i <;> fin_cases j <;>
    simp [gramC, mk, idx, RingHom.mapMatrix_apply, Matrix.map_apply]

omit [Fact p.Prime] [CharP K p] in
/-- Let `gᵀ C g = C + U - Uᵀ`. Then `g` preserves the form of `O^-_6(K)`. -/
theorem isometry_of_gram (a : K) (g U : Matrix ι3 ι3 K)
    (hU : gᵀ * gramC a * g = gramC a + U - Uᵀ) (v : ι3 → K) :
    MinusTypeOrthogonalGroups.form 3 K a (g *ᵥ v) = MinusTypeOrthogonalGroups.form 3 K a v := by
  rw [form_eq, form_eq]
  exact quadratic_mulVec_eq _ _ U hU v

/-- An isometry of the form of `O^-_6(K)` from a matrix `g` over `𝔽_p` with an inverse `h` and
`gᵀ C g = C + U - Uᵀ`. -/
noncomputable def elem (a₀ : ZMod p) (a : K) (ha : a = φ p a₀) (g h U : Matrix ι3 ι3 (ZMod p))
    (hgh : g * h = 1) (hhg : h * g = 1) (hU : gᵀ * gramC a₀ * g = gramC a₀ + U - Uᵀ) :
    MinusTypeOrthogonalGroupsOverFiniteFields 3 K a :=
  ⟨⟨(φ p).mapMatrix g, (φ p).mapMatrix h, by rw [← map_mul, hgh, map_one],
      by rw [← map_mul, hhg, map_one]⟩,
    isometry_of_gram a ((φ p).mapMatrix g) ((φ p).mapMatrix U) (by
      rw [ha, ← gramC_map]
      have := congrArg (φ (K := K) p).mapMatrix hU
      simpa only [map_mul, map_add, map_sub, RingHom.mapMatrix_apply, Matrix.transpose_map]
        using this)⟩

theorem elem_val (a₀ : ZMod p) (a : K) (ha : a = φ p a₀) (g h U : Matrix ι3 ι3 (ZMod p)) (hgh hhg hU) :
    (elem p a₀ a ha g h U hgh hhg hU).val.val = (φ p).mapMatrix g := rfl

/-- Let `A, B` be matrices over `𝔽_p` with `A^2 = B^3 = (AB)^k = 1`, `A ≠ 1`, isometries of the form
with `a = a₀`, where the exponent sums of `A^2`, `B^3`, `(AB)^k` span `ℤ^2`. Then `O^-_6(K)` is not
solvable. -/
theorem not_isSolvableGroup_of_witness (a₀ : ZMod p) (a : K) (ha : a = φ p a₀)
    (A B UA UB : Matrix ι3 ι3 (ZMod p)) (k : ℕ) (c : Fin 2 → List ℤ)
    (hA2 : A * A = 1) (hB3 : B * (B * B) = 1) (hB3' : B * B * B = 1) (hAB : (A * B) ^ k = 1)
    (hA1 : A ≠ 1) (hUA : Aᵀ * gramC a₀ * A = gramC a₀ + UA - UAᵀ)
    (hUB : Bᵀ * gramC a₀ * B = gramC a₀ + UB - UBᵀ) (hc : SpansUnitVectors (rels k) c) :
    ¬ IsSolvableGroup (MinusTypeOrthogonalGroupsOverFiniteFields 3 K a) := by
  let x : Fin 2 → MinusTypeOrthogonalGroupsOverFiniteFields 3 K a :=
    ![elem p a₀ a ha A A UA hA2 hA2 hUA, elem p a₀ a ha B (B * B) UB hB3 hB3' hUB]
  have hval : ∀ g h : MinusTypeOrthogonalGroupsOverFiniteFields 3 K a, g.val.val = h.val.val →
      g = h := fun g h e => Subtype.ext (Units.ext e)
  have hrel : ∀ r ∈ rels k, r.eval x = 1 := by
    intro r hr
    simp only [rels, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> apply hval <;>
      simp only [GenWord.eval, Subgroup.coe_pow, Subgroup.coe_mul, Units.val_pow_eq_pow_val,
        Units.val_mul, OneMemClass.coe_one, Units.val_one, x, Matrix.cons_val_zero,
        Matrix.cons_val_one, elem_val, ← map_pow, ← map_mul]
    · rw [pow_two, hA2, map_one]
    · rw [pow_succ, pow_two, hB3', map_one]
    · rw [hAB, map_one]
  have hperf := isPerfect_closure_of_relations x (rels k) hrel c hc
  have hinj : Function.Injective ((φ p).mapMatrix : Matrix ι3 ι3 (ZMod p) → Matrix ι3 ι3 K) :=
    fun M N h => by
      ext i j
      exact (ZMod.castHom_injective K) (congrFun (congrFun h i) j)
  have hne : (⟨x 0, Subgroup.subset_closure ⟨0, rfl⟩⟩ : ↥(Subgroup.closure (Set.range x))) ≠ 1 := by
    intro e
    apply hA1
    apply hinj
    have := congrArg (fun g : ↥(Subgroup.closure (Set.range x)) => g.val.val.val) e
    simp only [x, Matrix.cons_val_zero, elem_val, OneMemClass.coe_one, Units.val_one] at this
    rw [this, map_one]
  have : Nontrivial ↥(Subgroup.closure (Set.range x)) := ⟨⟨_, 1, hne⟩⟩
  intro hs
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup hperf
    (IsSolvableGroup.of_injective (Subgroup.subtype _) Subtype.val_injective hs)

end Small

/-! ### The witnesses over `𝔽_2` and `𝔽_3` -/

section Witnesses

/-- The witness `A` over `𝔽_2`, of order two. -/
def A2 : Matrix ι3 ι3 (ZMod 2) := mk ![![0, 1, 1, 1, 0, 1], ![1, 0, 1, 1, 0, 1], ![1, 1, 0, 1, 0, 1],
  ![1, 1, 1, 0, 0, 1], ![1, 1, 1, 1, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-- The witness `B` over `𝔽_2`, of order three. -/
def B2 : Matrix ι3 ι3 (ZMod 2) := mk ![![1, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0],
  ![1, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 1, 1]]

/-- The matrix `U` of the Gram criterion for `A` over `𝔽_2`. -/
def UA2 : Matrix ι3 ι3 (ZMod 2) := mk ![![0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]

/-- The matrix `U` of the Gram criterion for `B` over `𝔽_2`. -/
def UB2 : Matrix ι3 ι3 (ZMod 2) := mk ![![0, 0, 1, 0, 1, 1], ![0, 0, 1, 0, 1, 1], ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0]]

theorem A2_sq : A2 * A2 = 1 := by decide
theorem B2_cube : B2 * (B2 * B2) = 1 := by decide
theorem B2_cube' : B2 * B2 * B2 = 1 := by decide
theorem A2B2_pow : (A2 * B2) ^ 5 = 1 := by decide
theorem A2_ne_one : A2 ≠ 1 := by decide
theorem A2_gram : A2ᵀ * gramC (1 : ZMod 2) * A2 = gramC 1 + UA2 - UA2ᵀ := by decide
theorem B2_gram : B2ᵀ * gramC (1 : ZMod 2) * B2 = gramC 1 + UB2 - UB2ᵀ := by decide

/-- The exponent sums of `A^2`, `B^3`, `(AB)^5` span `ℤ^2`. -/
theorem rels5_span : SpansUnitVectors (rels 5) ![[-7, -5, 3], [-5, -3, 2]] := by decide

/-- The witness `A` over `𝔽_3`, of order two. -/
def A3 : Matrix ι3 ι3 (ZMod 3) := mk ![![2, 1, 1, 0, 2, 1], ![1, 2, 0, 1, 1, 2], ![1, 0, 2, 1, 1, 2],
  ![0, 1, 1, 2, 2, 1], ![2, 1, 1, 2, 0, 2], ![0, 0, 0, 0, 0, 2]]

/-- The witness `B` over `𝔽_3`, of order three. -/
def B3 : Matrix ι3 ι3 (ZMod 3) := mk ![![0, 1, 2, 1, 2, 0], ![2, 2, 2, 2, 1, 2], ![1, 0, 1, 2, 2, 2],
  ![1, 2, 1, 0, 1, 0], ![1, 0, 0, 1, 1, 1], ![1, 1, 2, 0, 2, 2]]

/-- The matrix `U` of the Gram criterion for `A` over `𝔽_3`. -/
def UA3 : Matrix ι3 ι3 (ZMod 3) := mk ![![0, 0, 0, 2, 1, 1], ![0, 0, 2, 0, 2, 2], ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0]]

/-- The matrix `U` of the Gram criterion for `B` over `𝔽_3`. -/
def UB3 : Matrix ι3 ι3 (ZMod 3) := mk ![![0, 1, 1, 1, 0, 1], ![0, 0, 1, 1, 2, 0], ![0, 0, 0, 1, 2, 0],
  ![0, 0, 0, 0, 1, 2], ![0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0]]

theorem A3_sq : A3 * A3 = 1 := by decide
theorem B3_cube : B3 * (B3 * B3) = 1 := by decide
theorem B3_cube' : B3 * B3 * B3 = 1 := by decide
theorem A3B3_pow : (A3 * B3) ^ 7 = 1 := by decide
theorem A3_ne_one : A3 ≠ 1 := by decide
theorem A3_gram : A3ᵀ * gramC (2 : ZMod 3) * A3 = gramC 2 + UA3 - UA3ᵀ := by decide
theorem B3_gram : B3ᵀ * gramC (2 : ZMod 3) * B3 = gramC 2 + UB3 - UB3ᵀ := by decide

/-- The exponent sums of `A^2`, `B^3`, `(AB)^7` span `ℤ^2`. -/
theorem rels7_span : SpansUnitVectors (rels 7) ![[-10, -7, 3], [7, 5, -2]] := by decide

end Witnesses

/-! ### The theorem -/

/-- Let `K` have `p` elements and let `X^2 + X + a` have no root in `K`. Then `a` is the image of an
element `b` of `𝔽_p` such that `X^2 + X + b` has no root in `𝔽_p`. -/
theorem exists_noRoot_preimage {K : Type} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hK : Fintype.card K = p) (a : K) (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) :
    ∃ b : ZMod p, a = φ p b ∧ ∀ x : ZMod p, x ^ 2 + x + b ≠ 0 := by
  obtain ⟨b, hb⟩ := (ZMod.castHom_bijective K hK).2 a
  refine ⟨b, hb.symm, fun x hx => ha (φ p x) ?_⟩
  rw [← hb, ← map_pow, ← map_add, ← map_add, hx, map_zero]

/-- Let `n ≥ 3`, let `K` be a finite field, and let `X^2 + X + a` have no root in `K`. Then
`O^-_{2n}(K)` is not solvable. -/
theorem not_isSolvableGroup (n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : K)
    (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) (hn : 3 ≤ n) :
    ¬ IsSolvableGroup (MinusTypeOrthogonalGroupsOverFiniteFields n K a) := by
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl : n = 3 := by omega
    by_cases hK : 4 ≤ Fintype.card K
    · intro hs
      have hgl : ¬ IsSolvableGroup (GL (Fin (3 - 1)) K) := fun h =>
        GroupFamiliesLinear.not_isSolvableGroup_SL2 hK
          (IsSolvableGroup.of_injective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective h)
      exact hgl (IsSolvableGroup.of_injective (emb 3 a) (emb_injective 3 a) hs)
    · have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      interval_cases hc : Fintype.card K
      · have : CharP K 2 := charP_of_card_eq_prime hc
        obtain ⟨b, hb, hb'⟩ := exists_noRoot_preimage 2 hc a ha
        have hb1 : b = 1 :=
          (by decide : ∀ b : ZMod 2, (∀ x : ZMod 2, x ^ 2 + x + b ≠ 0) → b = 1) b hb'
        subst hb1
        exact not_isSolvableGroup_of_witness 2 1 a hb A2 B2 UA2 UB2 5 _ A2_sq B2_cube B2_cube'
          A2B2_pow A2_ne_one A2_gram B2_gram rels5_span
      · have : CharP K 3 := charP_of_card_eq_prime hc
        obtain ⟨b, hb, hb'⟩ := exists_noRoot_preimage 3 hc a ha
        have hb2 : b = 2 :=
          (by decide : ∀ b : ZMod 3, (∀ x : ZMod 3, x ^ 2 + x + b ≠ 0) → b = 2) b hb'
        subst hb2
        exact not_isSolvableGroup_of_witness 3 2 a hb A3 B3 UA3 UB3 7 _ A3_sq B3_cube B3_cube'
          A3B3_pow A3_ne_one A3_gram B3_gram rels7_span
  · intro hs
    exact GeneralLinearGroupsOverFiniteFields.not_isSolvableGroup (n - 1) K (by omega)
      (IsSolvableGroup.of_injective (emb n a) (emb_injective n a) hs)

end Catalogue.Properties.MinusTypeOrthogonalNonsolvable
