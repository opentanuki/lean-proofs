import Catalogue.Properties.Families.ExceptionalLieGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The compact form of `G₂` over a field of characteristic other than `2` is reductive (record
O000876).

* The sign changes `e_i ↦ χ_a(i) e_i` by the characters `χ_a(i) = (-1)^{|a ∧ i|}` of `(ℤ/2)³` are
  automorphisms of the octonions (`signUnit_mem`), since `e_i e_j = ± e_{i ⊕ j}`; averaged against
  `χ_a(i)` they project onto the coordinate `i` (`sum_signMatrix_mulVec`).
* Every invertible automorphism fixes `e_0` (`mulVec_e0`) and, when `2 ≠ 0`, maps the pure
  octonions `x_0 = 0` to pure octonions (`mulVec_zero_eq_zero`), since `x² = 2x_0 x - N(x) e_0`.
* `isReductiveAlgGroup`: by Kolchin's theorem a unipotent normal subgroup fixes a nonzero pure
  octonion; its fixed vectors form a subspace invariant under the sign changes and under the
  permutation automorphisms `π₁`, `π₂`, which permute `e_1, …, e_7` transitively, so it is
  everything. -/

namespace Catalogue.Properties.CompactG2Reductive

open OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup
open Catalogue.ExceptionalLieGroups Matrix

universe u

/-! ### Sign changes -/

/-- The characters `χ_a(i) = (-1)^{|a ∧ i|}` of `(ℤ/2)³`, on the indices `0, …, 7` of the
octonion basis read in binary. -/
def chi : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, 1, -1, 1, -1], ![1, 1, -1, -1, 1, 1, -1, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1], ![1, 1, 1, 1, -1, -1, -1, -1], ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 1, -1, -1, -1, -1, 1, 1], ![1, -1, -1, 1, -1, 1, 1, -1]]

/-- The characters `χ_a` are multiplicative on the exclusive or, square to `1`, and are
orthogonal. -/
theorem chi_xor : ∀ a i j k : Fin 8, (i : ℕ) ^^^ (j : ℕ) = (k : ℕ) → chi a k = chi a i * chi a j := by
  decide

theorem chi_mul_self : ∀ a i : Fin 8, chi a i * chi a i = 1 := by decide

theorem chi_orth : ∀ i k : Fin 8, ∑ a, chi a i * chi a k = if i = k then 8 else 0 := by decide

variable {S : Type*} [CommRing S]

/-- The sign change `e_i ↦ χ_a(i) e_i`. -/
def signMatrix (S : Type*) [CommRing S] (a : Fin 8) : Matrix (Fin 8) (Fin 8) S :=
  Matrix.diagonal fun i => (chi a i : S)

/-- Each sign change is an involution. -/
theorem signMatrix_mul_self (a : Fin 8) : signMatrix S a * signMatrix S a = 1 := by
  rw [signMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [← Int.cast_mul, chi_mul_self, Int.cast_one]

/-- The sign change `e_i ↦ χ_a(i) e_i` as an invertible matrix. -/
def signUnit (S : Type*) [CommRing S] (a : Fin 8) : GL (Fin 8) S :=
  ⟨signMatrix S a, signMatrix S a, signMatrix_mul_self a, signMatrix_mul_self a⟩

/-- Let `d` be multiplicative on the exclusive or of the indices. Then the diagonal matrix of `d`
is an automorphism of the octonions. -/
theorem isTensorHom_diagonal (d : Fin 8 → S)
    (hd : ∀ i j k : Fin 8, (i : ℕ) ^^^ (j : ℕ) = (k : ℕ) → d k = d i * d j) :
    IsTensorHom (Tensor.cayleyDickson S 3) (Matrix.diagonal d) := by
  rw [isTensorHom_iff]
  intro i j k
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ite_mul, zero_mul, Finset.sum_ite_eq']
  simp only [Tensor.cayleyDickson]
  by_cases h : (i : ℕ) ^^^ (j : ℕ) = (k : ℕ)
  · simp only [h, ite_true, hd i j k h]
    ring
  · simp only [h, ite_false, zero_mul]

/-! ### Points over an algebra -/

section Points

variable (F : Type u) [Field F] {K : Type u} [CommRing K] [Algebra F K]

/-- The points of the compact form of `G₂` over an `F`-algebra `K` are the invertible
automorphisms of the octonions over `K`. -/
theorem mem_points_iff (g : GL (Fin 8) K) :
    g ∈ (CompactG2.{u, u} F).points K ↔
      IsTensorHom (Tensor.cayleyDickson K 3) (g : Matrix (Fin 8) (Fin 8) K) := by
  rw [CompactG2, G2, mem_tensorAut_points]
  simp only [algebraMap_cayleyDickson]

/-- The sign changes are points of the compact form of `G₂`. -/
theorem signUnit_mem (a : Fin 8) : signUnit K a ∈ (CompactG2.{u, u} F).points K :=
  (mem_points_iff F _).mpr (isTensorHom_diagonal _ fun i j k h => by
    rw [chi_xor a i j k h, Int.cast_mul])

/-- The permutation automorphisms `π₁` and `π₂` are points of the compact form of `G₂`. -/
theorem permUnit₁_mem :
    permUnit K perm₁ perm₁inv (by decide) (by decide) ∈ (CompactG2.{u, u} F).points K :=
  (mem_points_iff F _).mpr
    (isTensorHom_permMatrix perm₁ perm₁inv (by decide) (by decide) (by decide) (by decide))

theorem permUnit₂_mem :
    permUnit K perm₂ perm₂inv (by decide) (by decide) ∈ (CompactG2.{u, u} F).points K :=
  (mem_points_iff F _).mpr
    (isTensorHom_permMatrix perm₂ perm₂inv (by decide) (by decide) (by decide) (by decide))

end Points

/-! ### Automorphisms fix `e_0` and preserve the pure octonions -/

section Fix

variable {K : Type*} [Field K]

/-- The identity `e_0` of the octonions. -/
def e0 (K : Type*) [Field K] : Fin 8 → K := fun k => if (0 : Fin 8) = k then 1 else 0

/-- The basis vector `e_0` is a two-sided identity. -/
theorem eval_e0_left (y : Fin 8 → K) : (Tensor.cayleyDickson K 3).eval (e0 K) y = y := by
  have h := CayleyDicksonAlgebras.basis_zero_mul 3 (R := K) y
  have he : (CayleyDicksonAlgebras.basis 3 K ⟨0, Nat.two_pow_pos 3⟩ :
      CayleyDicksonAlgebras 3 K) = e0 K := funext fun _ => StructAlg.basis_apply _ _
  rw [he] at h
  exact h

theorem eval_e0_right (y : Fin 8 → K) : (Tensor.cayleyDickson K 3).eval y (e0 K) = y := by
  have h := CayleyDicksonAlgebras.mul_basis_zero 3 (R := K) y
  have he : (CayleyDicksonAlgebras.basis 3 K ⟨0, Nat.two_pow_pos 3⟩ :
      CayleyDicksonAlgebras 3 K) = e0 K := funext fun _ => StructAlg.basis_apply _ _
  rw [he] at h
  exact h

/-- The square of an octonion: `x x = 2x_0 x - N(x) e_0`, `N(x) = ∑ x_i²`. -/
theorem eval_self (x : Fin 8 → K) :
    (Tensor.cayleyDickson K 3).eval x x = (2 * x 0) • x - (∑ i, x i ^ 2) • e0 K := by
  have h := CayleyDicksonAlgebras.mul_self_eq (n := 3) (R := K) x
  have he : (CayleyDicksonAlgebras.basis 3 K ⟨0, Nat.two_pow_pos 3⟩ :
      CayleyDicksonAlgebras 3 K) = e0 K := funext fun _ => StructAlg.basis_apply _ _
  rw [he] at h
  exact h

variable {g : GL (Fin 8) K}

/-- An invertible automorphism of the octonions fixes `e_0`. -/
theorem mulVec_e0 (hg : IsTensorHom (Tensor.cayleyDickson K 3) (g : Matrix (Fin 8) (Fin 8) K)) :
    (g : Matrix (Fin 8) (Fin 8) K) *ᵥ e0 K = e0 K := by
  have h := hg (e0 K) (((g⁻¹ : GL (Fin 8) K) : Matrix (Fin 8) (Fin 8) K) *ᵥ e0 K)
  rw [eval_e0_left, Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec, eval_e0_right] at h
  exact h.symm

/-- Let `2 ≠ 0`. Then an invertible automorphism of the octonions maps the pure octonions,
`x_0 = 0`, to pure octonions. -/
theorem mulVec_zero_eq_zero (h2 : (2 : K) ≠ 0)
    (hg : IsTensorHom (Tensor.cayleyDickson K 3) (g : Matrix (Fin 8) (Fin 8) K))
    {x : Fin 8 → K} (hx : x 0 = 0) : ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ x) 0 = 0 := by
  set y := (g : Matrix (Fin 8) (Fin 8) K) *ᵥ x
  have he := mulVec_e0 hg
  have h := hg x x
  rw [eval_self, eval_self, hx, mul_zero, zero_smul, zero_sub, Matrix.mulVec_neg,
    Matrix.mulVec_smul, he] at h
  by_contra hc
  have hk : ∀ k : Fin 8, k ≠ 0 → y k = 0 := fun k hk => by
    have := congrFun h k
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e0,
      Ne.symm hk, ite_false, mul_zero, neg_zero, sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (mul_ne_zero h2 hc)
  have hy : y = y 0 • e0 K := funext fun k => by
    by_cases hk0 : k = 0
    · subst hk0
      simp [e0]
    · simp [e0, Ne.symm hk0, hk k hk0]
  have hx' : x = y 0 • e0 K := by
    have := congrArg (((g⁻¹ : GL (Fin 8) K) : Matrix (Fin 8) (Fin 8) K) *ᵥ ·) hy
    simp only [y, Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at this
    rw [this]
    congr 1
    have hge : ((g⁻¹ : GL (Fin 8) K) : Matrix (Fin 8) (Fin 8) K) *ᵥ e0 K = e0 K := by
      conv_lhs => rw [← he]
      rw [Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec]
    exact hge
  have := congrFun hx' 0
  simp [e0, hx] at this
  exact hc this.symm

end Fix

/-! ### The claim -/

/-- A set of nonzero indices closed under `π₁ = (2 4 7)(3 5 6)` and `π₂ = (1 2 3)(5 6 7)` and
containing a nonzero index contains every nonzero index. -/
theorem perm_closure : ∀ I : Fin 8 → Bool, (∀ i, I i = true → I (perm₁ i) = true) →
    (∀ i, I i = true → I (perm₂ i) = true) → (∃ i, i ≠ 0 ∧ I i = true) →
      ∀ j : Fin 8, j ≠ 0 → I j = true := by
  decide +kernel

/-- The permutation matrix of `f` sends `e_j` to `e_{f(j)}`. -/
theorem permMatrix_mulVec_single {K : Type*} [Field K] (f : Fin 8 → Fin 8) (j : Fin 8) :
    permMatrix K f *ᵥ Pi.single j 1 = Pi.single (f j) 1 := by
  rw [Matrix.mulVec_single_one]
  funext k
  simp [permMatrix, Pi.single_apply]

/-- The sign changes average a vector to one of its coordinates:
`∑_a χ_a(i) D_a w = 8 w_i e_i`. -/
theorem sum_signMatrix_mulVec {K : Type*} [Field K] (w : Fin 8 → K) (i : Fin 8) :
    ∑ a, (chi a i : K) • (signMatrix K a *ᵥ w) = (8 * w i) • Pi.single i 1 := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signMatrix, Matrix.mulVec_diagonal]
  have h := congrArg (fun z : ℤ => (z : K)) (chi_orth i k)
  simp only [Int.cast_sum, Int.cast_mul] at h
  calc ∑ a, (chi a i : K) * ((chi a k : K) * w k) = (∑ a, (chi a i : K) * (chi a k : K)) * w k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = 8 * w i * (Pi.single i (1 : K) : Fin 8 → K) k := by
        rw [h]
        by_cases hik : i = k
        · subst hik
          simp
        · simp [hik, Ne.symm hik]

/-- Let `F` be a field of characteristic other than `2`. Then the compact form of `G₂` over `F`, the
automorphism group of the octonions, is reductive. Over an algebraically closed field `K ⊇ F`, the
points of a unipotent normal subgroup `H` fix `e_0` and preserve the pure octonions, so by Kolchin's
theorem they fix a nonzero pure octonion `v`. Their common fixed vectors form a subspace invariant
under all automorphisms; the sign changes `e_i ↦ χ_a(i) e_i` make it a span of basis vectors, and
the permutation automorphisms `π₁`, `π₂`, transitive on `e_1, …, e_7`, make it contain all of
them. So `H` acts trivially. -/
theorem isReductiveAlgGroup (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsReductiveAlgGroup (CompactG2.{u, u} F) := by
  intro K _ _ _ H hN _ _ hU
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_algebra h2
  have hG : ∀ g ∈ (CompactG2.{u, u} F).points K,
      g ∈ ((CompactG2.{u, u} F).baseChange K).points K := fun g hg =>
    (MatrixAlgGroup.mem_points_baseChange _ K g).mpr hg
  have hT : ∀ h ∈ H.points K,
      IsTensorHom (Tensor.cayleyDickson K 3) (h : Matrix (Fin 8) (Fin 8) K) := fun h hh =>
    (mem_points_iff F h).mp ((MatrixAlgGroup.mem_points_baseChange _ K h).mp ((hN K).1 hh))
  -- the vectors fixed by `H`
  let W : Submodule K (Fin 8 → K) :=
    { carrier := {v | ∀ h ∈ H.points K, (h : Matrix (Fin 8) (Fin 8) K) *ᵥ v = v}
      add_mem' := fun {a b} ha hb h hh => by rw [Matrix.mulVec_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => Matrix.mulVec_zero _
      smul_mem' := fun c v hv h hh => by rw [Matrix.mulVec_smul, hv h hh] }
  have hWinv : ∀ g ∈ (CompactG2.{u, u} F).points K, ∀ w ∈ W,
      (g : Matrix (Fin 8) (Fin 8) K) *ᵥ w ∈ W := by
    intro g hg w hw h hh
    have hc : g⁻¹ * h * g⁻¹⁻¹ ∈ H.points K :=
      (hN K).2 g⁻¹ (hG _ ((CompactG2.{u, u} F).points K |>.inv_mem hg)) h hh
    rw [inv_inv] at hc
    have := hw _ hc
    have e : (h : Matrix (Fin 8) (Fin 8) K) * g = g * ((g⁻¹ * h * g : GL (Fin 8) K) :
        Matrix (Fin 8) (Fin 8) K) := by
      rw [← Units.val_mul, ← Units.val_mul, show g * (g⁻¹ * h * g) = h * g by group]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, this]
  -- Kolchin's theorem on the pure octonions
  let O0 : Submodule K (Fin 8 → K) := LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ => K) 0)
  have hO0 : ∀ h ∈ H.points K, ∀ x ∈ O0, Matrix.toLin' (h : Matrix (Fin 8) (Fin 8) K) x ∈ O0 :=
    fun h hh x hx => mulVec_zero_eq_zero h2K (hT h hh) hx
  have : Nontrivial O0 := ⟨⟨⟨Pi.single 1 1, by simp [O0]⟩, 0, fun h => by
    have := congrArg (fun z : O0 => (z : Fin 8 → K) 1) h
    simp at this⟩⟩
  let Sset : Set (Module.End K O0) :=
    {f | ∃ (h : GL (Fin 8) K) (hh : h ∈ H.points K),
      f = (Matrix.toLin' (h : Matrix (Fin 8) (Fin 8) K)).restrict (hO0 h hh)}
  have hpow : ∀ (h : GL (Fin 8) K) (hh : h ∈ H.points K) (m : ℕ) (x : O0),
      ((((Matrix.toLin' (h : Matrix (Fin 8) (Fin 8) K)).restrict (hO0 h hh) - 1) ^ m) x :
        Fin 8 → K) = (((h : Matrix (Fin 8) (Fin 8) K) - 1) ^ m) *ᵥ (x : Fin 8 → K) := by
    intro h hh m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      simp [Matrix.sub_mulVec, LinearMap.restrict_apply, Matrix.toLin'_apply]
  obtain ⟨v, hv0, hvfix⟩ := exists_fixed_of_isNilpotent_sub_one Sset
    (by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨m, hm⟩ := hU K h hh
      exact ⟨m, LinearMap.ext fun x => Subtype.ext (by rw [hpow h hh m x, hm]; simp)⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨a * b, (H.points K).mul_mem ha hb, LinearMap.ext fun x => Subtype.ext ?_⟩
      simp [LinearMap.restrict_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec])
  have hvW : (v : Fin 8 → K) ∈ W := fun h hh => by
    have := congrArg Subtype.val (hvfix _ ⟨h, hh, rfl⟩)
    simpa [LinearMap.restrict_apply, Matrix.toLin'_apply] using this
  -- the basis vectors in `W`
  have hcoord : ∀ w ∈ W, ∀ i, w i ≠ 0 → Pi.single i 1 ∈ W := by
    intro w hw i hi
    have hsum : (8 * w i) • (Pi.single i 1 : Fin 8 → K) ∈ W := by
      rw [← sum_signMatrix_mulVec]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
        (hWinv (signUnit K a) (signUnit_mem F a) w hw)
    have h8 : (8 : K) ≠ 0 := by
      have : (8 : K) = 2 * 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero h2K h2K) h2K
    have := Submodule.smul_mem W (8 * w i)⁻¹ hsum
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero h8 hi), one_smul] at this
  have hv00 : (v : Fin 8 → K) 0 = 0 := v.property
  obtain ⟨i, hi⟩ : ∃ i, (v : Fin 8 → K) i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hv0 (Subtype.ext (funext hc))
  have hi0 : i ≠ 0 := fun h => hi (h ▸ hv00)
  classical
  let I : Fin 8 → Bool := fun j => decide (Pi.single j 1 ∈ W)
  have hall := perm_closure I
    (fun j hj => by
      simp only [I, decide_eq_true_eq] at hj ⊢
      rw [← permMatrix_mulVec_single]
      exact hWinv _ (permUnit₁_mem F) _ hj)
    (fun j hj => by
      simp only [I, decide_eq_true_eq] at hj ⊢
      rw [← permMatrix_mulVec_single]
      exact hWinv _ (permUnit₂_mem F) _ hj)
    ⟨i, hi0, by simp [I, hcoord _ hvW i hi]⟩
  have hsingle : ∀ j : Fin 8, Pi.single j 1 ∈ W := fun j => by
    by_cases hj : j = 0
    · subst hj
      have : (Pi.single 0 1 : Fin 8 → K) = e0 K := funext fun k => by
        simp [e0, Pi.single_apply, eq_comm]
      rw [this]
      exact fun h hh => mulVec_e0 (hT h hh)
    · simpa [I] using hall j hj
  have htop : ∀ x : Fin 8 → K, x ∈ W := fun x => by
    rw [pi_eq_sum_univ x]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (by
      have := hsingle j
      convert this using 1
      funext k
      simp [Pi.single_apply, eq_comm])
  refine eq_bot_iff.mpr fun h hh => Subgroup.mem_bot.mpr (Units.ext ?_)
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, htop x h hh, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]

end Catalogue.Properties.CompactG2Reductive
