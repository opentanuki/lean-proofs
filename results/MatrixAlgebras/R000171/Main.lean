import Catalogue.Maps.ToeplitzMatrixVectorProduct
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Algebra.QuadraticAlderStrassen
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Complex.Basic

namespace MatrixAlgebras.R000171
open OpenTanuki Catalogue

/-- Every straight-line program for homogeneous quadratic polynomials yields a quadratic
algorithm with no more products than its operations. -/
theorem quad_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) :
    StraightLine.quadraticComplexity f ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hm : P.cost StraightLine.Costs.multiplicative ≤ P.cost StraightLine.Costs.total :=
    StraightLine.Program.cost_mono (w := StraightLine.Costs.multiplicative)
      (w' := StraightLine.Costs.total) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl P
  exact (StraightLine.quadraticComplexity_le hq).trans (hm.trans hcost)

theorem instr_cost_split {F : Type} [Field F] {m : ℕ} (ins : StraightLine.Instr F m) :
    ins.cost StraightLine.Costs.multiplicative + ins.cost StraightLine.Costs.additive ≤
      ins.cost StraightLine.Costs.total := by
  cases ins <;> simp [StraightLine.Instr.cost, StraightLine.Costs.multiplicative,
    StraightLine.Costs.additive, StraightLine.Costs.total]

/-- Additions and subtractions together with products bound the total cost. -/
theorem cost_split {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.multiplicative + P.cost StraightLine.Costs.additive ≤
      P.cost StraightLine.Costs.total
  | _, .input => by simp [StraightLine.Program.cost]
  | _, .step prev ins => by
    have ih := cost_split prev
    have hi := instr_cost_split ins
    simp only [StraightLine.Program.cost]
    omega

/-- A program without additions computes only scalar multiples of monomials. -/
theorem mono_of_noadd {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.additive = 0 →
      ∀ i, ∃ (e : Fin n →₀ ℕ) (c : F), P.run (MvPolynomial.X) i = MvPolynomial.monomial e c
  | _, .input => fun _ i => ⟨Finsupp.single i 1, 1, rfl⟩
  | _, .step prev ins => by
    intro h i
    simp only [StraightLine.Program.cost] at h
    have hp : prev.cost StraightLine.Costs.additive = 0 := by omega
    have hi : ins.cost StraightLine.Costs.additive = 0 := by omega
    have ih := mono_of_noadd prev hp
    induction i using Fin.lastCases with
    | last =>
      simp only [StraightLine.Program.run, Fin.snoc_last]
      cases ins with
      | const c =>
        refine ⟨0, c, ?_⟩
        simp only [StraightLine.Instr.eval, MvPolynomial.algebraMap_eq]
        exact MvPolynomial.C_apply
      | add a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | sub a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | smul a j =>
        obtain ⟨e, c, hc⟩ := ih j
        exact ⟨e, a * c, by simp [StraightLine.Instr.eval, hc, MvPolynomial.smul_monomial]⟩
      | mul a b =>
        obtain ⟨e, c, hc⟩ := ih a
        obtain ⟨e', c', hc'⟩ := ih b
        exact ⟨e + e', c * c', by simp [StraightLine.Instr.eval, hc, hc']⟩
    | cast j =>
      simp only [StraightLine.Program.run, Fin.snoc_castSucc]
      exact ih j

/-- When some output is not a monomial, a program also needs an addition besides its products. -/
theorem quad_succ_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) (o : Fin d)
    (hno : ∀ (e : Fin n →₀ ℕ) (c : F), f o ≠ MvPolynomial.monomial e c) :
    StraightLine.quadraticComplexity f + 1 ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hadd : 1 ≤ P.cost StraightLine.Costs.additive := by
    by_contra h0
    obtain ⟨e, c, hc⟩ := mono_of_noadd P (by omega) (outs o)
    exact hno e c (by rw [← hP o, hc])
  have := cost_split P
  have := StraightLine.quadraticComplexity_le hq
  change P.cost StraightLine.Costs.total ≤ StraightLine.totalComplexity f at hcost
  omega

/-- A polynomial with two distinct monomials is not a monomial. -/
theorem ne_monomial_of_coeff {F : Type} [Field F] {N : ℕ} (p : MvPolynomial (Fin N) F)
    (m₁ m₂ : Fin N →₀ ℕ) (hm : m₁ ≠ m₂) (h₁ : p.coeff m₁ ≠ 0) (h₂ : p.coeff m₂ ≠ 0) :
    ∀ (e : Fin N →₀ ℕ) (c : F), p ≠ MvPolynomial.monomial e c := by
  classical
  intro e c h
  subst h
  rw [MvPolynomial.coeff_monomial] at h₁ h₂
  have ha : e = m₁ := by
    by_contra ha
    exact h₁ (by simp [ha])
  have hb : e = m₂ := by
    by_contra hb
    exact h₂ (by simp [hb])
  exact hm (ha.symm.trans hb)

/-- Total operations of a tensor's coordinate polynomials: one more than the products of a
quadratic algorithm, when one output has two nonzero coefficients with different first
indices. -/
theorem tensor_tc_succ {F : Type} [Field F] {a b c : ℕ} (T : Tensor a b c F) (o : Fin c)
    (i i' : Fin a) (j j' : Fin b) (hi : i ≠ i') (h₁ : T i j o ≠ 0) (h₂ : T i' j' o ≠ 0) :
    StraightLine.quadraticComplexity T.bilinearPolynomial + 1 ≤
      StraightLine.totalComplexity T.bilinearPolynomial := by
  classical
  refine quad_succ_le_tc _ (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _) o
    (ne_monomial_of_coeff _
      (Finsupp.single (Fin.castAdd b i) 1 + Finsupp.single (Fin.natAdd a j) 1)
      (Finsupp.single (Fin.castAdd b i') 1 + Finsupp.single (Fin.natAdd a j') 1) ?_
      (by rwa [Tensor.coeff_bilinearPolynomial]) (by rwa [Tensor.coeff_bilinearPolynomial]))
  intro h
  have h' := DFunLike.congr_fun h (Fin.castAdd b i)
  have hj : (Fin.natAdd a j : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    have := congrArg Fin.val hh
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hj' : (Fin.natAdd a j' : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    have := congrArg Fin.val hh
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hii : (Fin.castAdd b i' : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    exact hi (Fin.castAdd_inj.mp hh).symm
  simp [hj, hj', hii] at h'

/-- Total operations of a tensor's coordinate polynomials bound the products of a quadratic
algorithm. -/
theorem tensor_quad_le_tc {F : Type} [Field F] {a b c : ℕ} (T : Tensor a b c F) :
    StraightLine.quadraticComplexity T.bilinearPolynomial ≤
      StraightLine.totalComplexity T.bilinearPolynomial :=
  quad_le_tc _ (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _)

open Module in
/-- A substitution lower bound for quadratic algorithms of a bilinear map `f : M × N → F^m`.
Let `φ` be a nonzero linear form on `N` such that `f(·, w) = 0` forces `w = 0` for `w ∈ ker φ`,
and such that for every `w` with `φ w = 1` the map `f(·, w)` has `m` linearly independent values.
Killing the products whose factors do not vanish on `0 × ker φ` removes `dim ker φ` products, and
the remaining products span the values `f(x, w)`, so at least `m + dim ker φ` products are
needed. -/
theorem quad_alg_lower {F : Type} [Field F] {M N : Type} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] [AddCommGroup N] [Module F N] [FiniteDimensional F N] {m : ℕ}
    (f : M →ₗ[F] N →ₗ[F] (Fin m → F)) (φ : N →ₗ[F] F) (n0 : N) (hn0 : φ n0 = 1)
    (hnd : ∀ w, φ w = 0 → (∀ x, f x w = 0) → w = 0)
    (hind : ∀ w, φ w = 1 → ∃ g : Fin m → M, LinearIndependent F (fun k => f (g k) w))
    {r : ℕ} (h : QuadraticAlgorithmWithin f r) : m + finrank F (LinearMap.ker φ) ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  let J : Submodule F (M × N) := (LinearMap.ker φ).map (LinearMap.inr F M N)
  have hJ : ∀ z : M × N, z ∈ J ↔ z.1 = 0 ∧ φ z.2 = 0 := by
    intro z
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rfl, hw⟩
    · rintro ⟨h1, h2⟩
      exact ⟨z.2, h2, Prod.ext (by simp [h1]) rfl⟩
  obtain ⟨L, K, -, -, hK, hLJ, hdim, hrest⟩ := exists_kill u v Finset.univ J ⊤
  rw [top_inf_eq] at hLJ
  have hkill : ∀ z ∈ L, ∀ z' ∈ L, ∀ t ∈ K, u t z * v t z' + u t z' * v t z = 0 := by
    intro z hz z' hz' t ht
    rcases hK t ht with h0 | h0
    · rw [h0 z hz, h0 z' hz']
      ring
    · rw [h0 z hz, h0 z' hz']
      ring
  have hdec : ∀ (x : M) (y : N), ∃ w : N, φ w = 0 ∧ (x, y - w) ∈ L := by
    intro x y
    have hy : (x, y) ∈ L ⊔ J := by
      rw [hLJ]
      exact Submodule.mem_top
    obtain ⟨l, hl, j, hj, hlj⟩ := Submodule.mem_sup.mp hy
    obtain ⟨hj1, hj2⟩ := (hJ j).mp hj
    refine ⟨j.2, hj2, ?_⟩
    have h1 := congrArg Prod.fst hlj
    have h2 := congrArg Prod.snd hlj
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    have e : (x, y - j.2) = l := by
      ext
      · change x = l.1
        rw [← h1, hj1, add_zero]
      · change y - j.2 = l.2
        rw [← h2, add_sub_cancel_right]
    rw [e]
    exact hl
  have hLJ0 : L ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨hzL, hzJ⟩ := Submodule.mem_inf.mp hz
    obtain ⟨hz1, hz2⟩ := (hJ z).mp hzJ
    have hf : ∀ x, f x z.2 = 0 := by
      intro x
      obtain ⟨w, -, hw⟩ := hdec x 0
      have hp := polar_of_quadraticAlgorithm hc z (x, 0 - w)
      have hs : ∑ t, (u t z * v t (x, 0 - w) + u t (x, 0 - w) * v t z) • c t = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t ∈ K
        · rw [hkill z hzL _ hw t ht, zero_smul]
        · obtain ⟨h1, h2⟩ := hrest t (Finset.mem_univ t) ht z hz
          rw [h1, h2]
          simp
      rw [hs, hz1, map_zero, LinearMap.zero_apply, zero_add] at hp
      exact hp
    rw [Submodule.mem_bot]
    exact Prod.ext hz1 (hnd z.2 hz2 hf)
  have hfin : finrank F L + finrank F J = finrank F (M × N) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq L J
    rw [hLJ, hLJ0, finrank_top, finrank_bot] at this
    omega
  have hJdim : finrank F J = finrank F (LinearMap.ker φ) :=
    (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (LinearMap.inr_injective) (LinearMap.ker φ))).symm
  rw [finrank_top] at hdim
  obtain ⟨w0, hw0, hl0⟩ := hdec 0 n0
  have hφ : φ (n0 - w0) = 1 := by rw [map_sub, hn0, hw0, sub_zero]
  obtain ⟨g, hg⟩ := hind (n0 - w0) hφ
  have hmem : ∀ k, f (g k) (n0 - w0) ∈
      Submodule.span F (Set.range fun t : {t // t ∉ K} => c t) := by
    intro k
    obtain ⟨w, -, hw⟩ := hdec (g k) 0
    have hp := polar_of_quadraticAlgorithm hc (g k, 0 - w) (0, n0 - w0)
    have e1 : f (g k, 0 - w).1 (0, n0 - w0).2 + f (0, n0 - w0).1 (g k, 0 - w).2 =
        f (g k) (n0 - w0) := by simp
    rw [e1, ← Finset.sum_compl_add_sum K] at hp
    rw [Finset.sum_eq_zero (s := K) (fun t ht => by rw [hkill _ hw _ hl0 t ht, zero_smul]),
      add_zero] at hp
    rw [hp]
    exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨t, Finset.mem_compl.mp ht⟩, rfl⟩)
  have hcard := linearIndependent_le_span_aux' _ hg (Set.range fun t : {t // t ∉ K} => c t)
    (by
      rintro _ ⟨k, rfl⟩
      exact hmem k)
  have h2 : Fintype.card (Set.range fun t : {t // t ∉ K} => c t) ≤ Fintype.card {t // t ∉ K} :=
    Fintype.card_range_le _
  have h3 : Fintype.card {t // t ∉ K} = r - K.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hKr : K.card ≤ r := by
    simpa using Finset.card_le_univ K
  rw [Fintype.card_fin] at hcard
  omega

/-- Vectors `G k` with `G k k = 1` and `G k i = 0` for `k < i` are linearly independent. -/
theorem linInd_of_lower {F : Type} [Field F] {m : ℕ} (G : Fin m → Fin m → F)
    (hd : ∀ k, G k k = 1) (h0 : ∀ k i, k < i → G k i = 0) : LinearIndependent F G := by
  have hdet : (Matrix.of G).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [hd]
    · intro i j hij
      exact h0 i j (OrderDual.toDual_lt_toDual.mp hij)
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of G)
    (by rw [hdet]; exact one_ne_zero)

/-- Vectors `G k` with `G k k = 1` and `G k i = 0` for `i < k` are linearly independent. -/
theorem linInd_of_upper {F : Type} [Field F] {m : ℕ} (G : Fin m → Fin m → F)
    (hd : ∀ k, G k k = 1) (h0 : ∀ k i, i < k → G k i = 0) : LinearIndependent F G := by
  have hdet : (Matrix.of G).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hd]
    · intro i j hij
      exact h0 i j hij
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of G)
    (by rw [hdet]; exact one_ne_zero)

open Module in
/-- The kernel of a coordinate projection of `F^n` has dimension `n - 1`. -/
theorem finrank_ker_proj (F : Type) [Field F] (n : ℕ) (i : Fin n) :
    finrank F (LinearMap.ker (LinearMap.proj i : (Fin n → F) →ₗ[F] F)) = n - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj i : (Fin n → F) →ₗ[F] F)
  have hr : LinearMap.range (LinearMap.proj i : (Fin n → F) →ₗ[F] F) = ⊤ :=
    LinearMap.range_eq_top.mpr fun c => ⟨Pi.single i c, by simp⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

theorem main (m n : ℕ) (h_m : 1 ≤ m) (h_n : 1 ≤ n) :
    (m + n - 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.toeplitzMatrixVectorProduct ℂ m n)) := by
  let z : Fin n := ⟨0, by omega⟩
  have hnd : ∀ w : Fin n → ℂ, (LinearMap.proj z : (Fin n → ℂ) →ₗ[ℂ] ℂ) w = 0 →
      (∀ x, Catalogue.toeplitzMatrixVectorProduct ℂ m n x w = 0) → w = 0 := by
    intro w _ hw
    funext j0
    have h := congrFun (hw (Pi.single ⟨n - 1 - j0, by omega⟩ 1)) ⟨0, by omega⟩
    simp only [Catalogue.toeplitzMatrixVectorProduct, LinearMap.mk₂_apply, Pi.zero_apply] at h
    rw [Finset.sum_eq_single j0] at h
    · simpa [Pi.single_apply] using h
    · intro j _ hj
      have : ¬(n - 1 - (j : ℕ) = n - 1 - (j0 : ℕ)) := by
        have := Fin.val_ne_of_ne hj
        have := j.isLt
        have := j0.isLt
        omega
      simp [Fin.ext_iff, this]
    · simp
  have hind : ∀ w : Fin n → ℂ, (LinearMap.proj z : (Fin n → ℂ) →ₗ[ℂ] ℂ) w = 1 →
      ∃ g : Fin m → (Fin (m + n - 1) → ℂ),
        LinearIndependent ℂ (fun k => Catalogue.toeplitzMatrixVectorProduct ℂ m n (g k) w) := by
    intro w hw
    have hw' : w z = 1 := hw
    refine ⟨fun k => Pi.single ⟨k + (n - 1), by omega⟩ 1,
      linInd_of_upper _ (fun k => ?_) (fun k i hik => ?_)⟩
    · simp only [Catalogue.toeplitzMatrixVectorProduct, LinearMap.mk₂_apply]
      rw [Finset.sum_eq_single z]
      · simp [z, hw']
      · intro j _ hj
        have : ¬((k : ℕ) + (n - 1) - j = k + (n - 1)) := by
          have h0 : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
          have := j.isLt
          omega
        simp [Fin.ext_iff, this]
      · simp
    · simp only [Catalogue.toeplitzMatrixVectorProduct, LinearMap.mk₂_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬((i : ℕ) + (n - 1) - j = k + (n - 1)) := by
        have := Fin.lt_def.mp hik
        omega
      simp [Fin.ext_iff, this]
  have hq : m + (n - 1) ≤ StraightLine.quadraticComplexity
      (bilinearPolynomials (Catalogue.toeplitzMatrixVectorProduct ℂ m n)) := by
    refine le_quadraticComplexity_of_forall _ fun r hr => ?_
    have h := quad_alg_lower (Catalogue.toeplitzMatrixVectorProduct ℂ m n)
      (LinearMap.proj z : (Fin n → ℂ) →ₗ[ℂ] ℂ) (Pi.single z 1) (by simp) hnd hind hr
    rw [finrank_ker_proj] at h
    exact h
  have he : StraightLine.quadraticComplexity
      (bilinearPolynomials (Catalogue.toeplitzMatrixVectorProduct ℂ m n)) =
      StraightLine.quadraticComplexity
        (OpenTanuki.coordinatePolynomials (Catalogue.toeplitzMatrixVectorProduct ℂ m n)) :=
    quadraticComplexity_bilinearPolynomials (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) _
  have htc : StraightLine.quadraticComplexity
      (OpenTanuki.coordinatePolynomials (Catalogue.toeplitzMatrixVectorProduct ℂ m n)) ≤
      OpenTanuki.StraightLine.totalComplexity
        (OpenTanuki.coordinatePolynomials (Catalogue.toeplitzMatrixVectorProduct ℂ m n)) :=
    tensor_quad_le_tc _
  omega

end MatrixAlgebras.R000171