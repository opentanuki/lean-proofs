import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Tensor.Substitution

/-! The Hessian bound on the number of products. If a program with `c` products computes
polynomials `f`, then for every combination `q = ∑ μ_o f_o` the matrix of second derivatives of
the quadratic part of `q` is a combination of `c` matrices `a bᵀ + b aᵀ` with linear forms `a`
and `b`, so its rows lie in a span of `2c` vectors. Selected entries of this matrix that form
a pattern with nonzero diagonal and zero elsewhere bound `2c` from below. For a bilinear map the
second derivatives are its coefficients, read in either order of the two inputs. -/

namespace OpenTanuki

open Finset MvPolynomial StraightLine

namespace Hessian

/-- The exponent of the monomial `X_i X_j`. -/
noncomputable def pairMon {σ : Type*} (i j : σ) : σ →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1

theorem pairMon_eq_iff {σ : Type*} {i j u v : σ} :
    pairMon u v = pairMon i j ↔ (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  unfold pairMon
  rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (by decide)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem coeff_pairMon_linearProducts {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (a b : σ → R) (i j : σ) :
    ((∑ u, a u • X u) * ∑ v, b v • X v : MvPolynomial σ R).coeff (pairMon i j) =
      if i = j then a i * b i else a i * b j + a j * b i := by
  simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum, Algebra.smul_def, algebraMap_eq,
    C_mul_X_eq_monomial, monomial_mul_monomial, coeff_monomial]
  have h (u v : σ) : (Finsupp.single u 1 + Finsupp.single v 1 = pairMon i j) ↔
      (u = i ∧ v = j) ∨ (u = j ∧ v = i) := pairMon_eq_iff
  simp only [h]
  by_cases hij : i = j
  · subst hij
    simp only [or_self, ite_and, ite_true]
    simp
  · have hsplit (u v : σ) : (if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then a u * b v else 0) =
        (if u = i ∧ v = j then a u * b v else 0) + (if u = j ∧ v = i then a u * b v else 0) := by
      by_cases h1 : u = i ∧ v = j
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hij, Ne.symm hij]
      · simp [h1]
    simp only [hsplit, Finset.sum_add_distrib, ite_and]
    simp [hij]

/-- If a program with `c` products computes `f`, selected second derivatives of a combination
of the outputs that vanish off the diagonal of the selection and not on it number at most
`2c`. -/
theorem le_twice_multiplicativeComplexity {F : Type*} [Field F] {N d r : ℕ}
    (f : Fin d → MvPolynomial (Fin N) F) (hne : ∃ c, ComputableWithin Costs.multiplicative f c)
    (μ : Fin d → F) (ρ κ : Fin r → Fin N) (hd : ∀ a, ρ a ≠ κ a)
    (hz : ∀ a b, a ≠ b → ∑ o, μ o * (f o).coeff (pairMon (ρ a) (κ b)) = 0)
    (hnz : ∀ a, ∑ o, μ o * (f o).coeff (pairMon (ρ a) (κ a)) ≠ 0) :
    r ≤ 2 * multiplicativeComplexity f := by
  classical
  obtain ⟨l, P, outs, hP, hcost⟩ :=
    (Nat.sInf_mem hne : ComputableWithin Costs.multiplicative f (multiplicativeComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hlinear (p : MvPolynomial (Fin N) F) (hp : p.IsHomogeneous 1) :
      ∃ g : Fin N → F, ∑ i, g i • X i = p := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  choose α hα using fun t => hlinear (a t) (ha t)
  choose β hβ using fun t => hlinear (b t) (hb t)
  have hq : ∑ o, μ o • homogeneousComponent 2 (f o) ∈
      Submodule.span F (Set.range fun t => a t * b t) :=
    Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (by rw [← hP o]; exact hspan (outs o))
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hq
  have hdeg (u v : Fin N) : (pairMon u v).degree = 2 := by
    simp [pairMon]
  have hcoef (u v : Fin N) : (if u = v then 2 else 1) * ∑ o, μ o * (f o).coeff (pairMon u v) =
      ∑ t, lam t * (α t u * β t v + α t v * β t u) := by
    have h1 : ∑ o, μ o * (f o).coeff (pairMon u v) =
        (∑ o, μ o • homogeneousComponent 2 (f o)).coeff (pairMon u v) := by
      simp only [coeff_sum, coeff_smul, coeff_homogeneousComponent, hdeg, ite_true, smul_eq_mul]
    rw [h1, ← hlam]
    simp only [coeff_sum, coeff_smul, smul_eq_mul, ← hα, ← hβ, coeff_pairMon_linearProducts]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · simp only [huv, ite_false, one_mul]
  let w : Fin (P.cost Costs.multiplicative + P.cost Costs.multiplicative) → (Fin r → F) :=
    Fin.append (fun t b' => β t (κ b')) (fun t b' => α t (κ b'))
  let v : Fin r → (Fin r → F) := fun a' b' =>
    (if ρ a' = κ b' then 2 else 1) * ∑ o, μ o * (f o).coeff (pairMon (ρ a') (κ b'))
  have hv : Set.range v ≤ Submodule.span F (Set.range w) := by
    rintro _ ⟨a', rfl⟩
    have he : v a' = ∑ t, (lam t * α t (ρ a')) • w (Fin.castAdd _ t) +
        ∑ t, (lam t * β t (ρ a')) • w (Fin.natAdd _ t) := by
      funext b'
      simp only [v, hcoef, w, Fin.append_left, Fin.append_right, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [he]
    exact add_mem (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a'
    have he := congrFun hg a'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at he
    rw [Finset.sum_eq_single a' (fun b' _ hb' => by rw [hz b' a' hb', mul_zero, mul_zero])
      (by simp)] at he
    simp only [hd a', ite_false, one_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (hnz a')
  have h := linearIndependent_le_span_aux' v hli (Set.range w) hv
  rw [Fintype.card_fin] at h
  have h2 := (Fintype.card_range_le w).trans (Fintype.card_fin _).le
  have hc' : P.cost Costs.multiplicative ≤ multiplicativeComplexity f := hcost
  omega

end Hessian

namespace Tensor

variable {m n k : ℕ}

/-- The integer coefficient of `X_u X_v` in output `o` of the bilinear map of `T`, where the
first `m` variables are the first input and the last `n` the second. -/
def pairCoeff (T : Tensor m n k ℤ) (o : Fin k) (u v : Fin (m + n)) : ℤ :=
  Fin.addCases (fun i => Fin.addCases (fun _ => 0) (fun j => T i j o) v)
    (fun j => Fin.addCases (fun i => T i j o) (fun _ => 0) v) u

theorem coeff_pairMon_bilinearPolynomial {F : Type*} [Field F] (Tz : Tensor m n k ℤ)
    (T : Tensor m n k F) (hT : ∀ i j o, T i j o = (Tz i j o : F)) (o : Fin k)
    (u v : Fin (m + n)) :
    (T.bilinearPolynomial o).coeff (Hessian.pairMon u v) = (pairCoeff Tz o u v : F) := by
  classical
  rw [bilinearPolynomial_eq_sum]
  have hterm (i : Fin m) (j : Fin n) :
      ((T i j o • X (Fin.castAdd n i)) * X (Fin.natAdd m j) : MvPolynomial (Fin (m + n)) F).coeff
        (Hessian.pairMon u v) =
        if (Fin.castAdd n i = u ∧ Fin.natAdd m j = v) ∨ (Fin.castAdd n i = v ∧ Fin.natAdd m j = u)
        then T i j o else 0 := by
    rw [Algebra.smul_def, algebraMap_eq, C_mul_X_eq_monomial, X, monomial_mul_monomial, coeff_monomial,
      mul_one]
    change (if Hessian.pairMon (Fin.castAdd n i) (Fin.natAdd m j) = Hessian.pairMon u v
      then T i j o else 0) = _
    by_cases hp : Hessian.pairMon (Fin.castAdd n i) (Fin.natAdd m j) = Hessian.pairMon u v
    · have hq := Hessian.pairMon_eq_iff.mp hp
      simp only [hp, hq, ite_true]
    · have hq : ¬((Fin.castAdd n i = u ∧ Fin.natAdd m j = v) ∨
          (Fin.castAdd n i = v ∧ Fin.natAdd m j = u)) := fun h => hp (Hessian.pairMon_eq_iff.mpr h)
      simp only [hp, hq, ite_false]
  simp only [coeff_sum, hterm]
  have hne (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  induction u using Fin.addCases with
  | left i0 =>
    induction v using Fin.addCases with
    | left i1 =>
      simp only [pairCoeff, Fin.addCases_left, Int.cast_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp [(hne _ _).symm]
    | right j1 =>
      simp only [pairCoeff, Fin.addCases_left, Fin.addCases_right]
      rw [Finset.sum_eq_single i0 (fun i _ hi => Finset.sum_eq_zero fun j _ => by
        simp [hi, (hne _ _).symm]) (by simp)]
      rw [Finset.sum_eq_single j1 (fun j _ hj => by simp [hj, (hne _ _).symm]) (by simp)]
      simp [hT, (hne _ _).symm]
  | right j0 =>
    induction v using Fin.addCases with
    | left i1 =>
      simp only [pairCoeff, Fin.addCases_left, Fin.addCases_right]
      rw [Finset.sum_eq_single i1 (fun i _ hi => Finset.sum_eq_zero fun j _ => by
        simp [hi, (hne _ _).symm]) (by simp)]
      rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj, (hne _ _).symm]) (by simp)]
      simp [hT, (hne _ _).symm]
    | right j1 =>
      simp only [pairCoeff, Fin.addCases_right, Int.cast_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp [(hne _ _)]

/-- Over every field, a bilinear map with integer coefficients needs at least `r / 2` products
when a combination of its outputs with integer weights `μ` has second derivatives at `r`
selected pairs of variables forming a pattern with `±1` on the diagonal and zero elsewhere. -/
theorem le_twice_multiplicativeComplexity_of_pairWitnesses (F : Type*) [Field F]
    (Tz : Tensor m n k ℤ) (T : Tensor m n k F) (hT : ∀ i j o, T i j o = (Tz i j o : F))
    (μ : Fin k → ℤ) {r : ℕ} (ρ κ : Fin r → Fin (m + n)) (hd : ∀ a, ρ a ≠ κ a)
    (hz : ∀ a b, a ≠ b → ∑ o, μ o * pairCoeff Tz o (ρ a) (κ b) = 0)
    (hu : ∀ a, ∑ o, μ o * pairCoeff Tz o (ρ a) (κ a) = 1 ∨
      ∑ o, μ o * pairCoeff Tz o (ρ a) (κ a) = -1) :
    r ≤ 2 * StraightLine.multiplicativeComplexity T.bilinearPolynomial := by
  have he (a b : Fin r) : ∑ o, (μ o : F) * (T.bilinearPolynomial o).coeff
      (Hessian.pairMon (ρ a) (κ b)) = ((∑ o, μ o * pairCoeff Tz o (ρ a) (κ b) : ℤ) : F) := by
    simp only [coeff_pairMon_bilinearPolynomial Tz T hT, Int.cast_sum, Int.cast_mul]
  refine Hessian.le_twice_multiplicativeComplexity _
    (T.exists_computableWithin_bilinearPolynomial _) (fun o => (μ o : F)) ρ κ hd
    (fun a b hab => ?_) fun a => ?_
  · rw [he, hz a b hab, Int.cast_zero]
  · rw [he]
    rcases hu a with h | h <;> rw [h] <;> simp

/-- The rank of a tensor is at most the number of nonzero coefficients of an integer tensor
whose zero coefficients are zero in it. -/
theorem tensorRank_le_card_support {R : Type*} [CommRing R] (Tz : Tensor m n k ℤ)
    (T : Tensor m n k R) (hT : ∀ i j o, Tz i j o = 0 → T i j o = 0) :
    tensorRank T ≤ (univ.filter fun x : Fin m × Fin n × Fin k => Tz x.1 x.2.1 x.2.2 ≠ 0).card := by
  classical
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum _ (fun x => Pi.single x.1 1) (fun x => Pi.single x.2.1 1)
    (fun x => Pi.single x.2.2 (T x.1 x.2.1 x.2.2)) ?_
  funext i j o
  simp only [Tensor.pure, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (i, j, o)]
  · by_cases h : Tz i j o = 0
    · simp [hT i j o h]
    · simp
  · intro x _ hx
    obtain ⟨i', j', o'⟩ := x
    by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : o = o' <;>
      simp_all
  · intro h
    have : Tz i j o = 0 := by simpa using h
    simp [hT i j o this]

/-- The bracket of the Heisenberg Lie algebra `h_{2m+1}` in the basis
`x_1, …, x_m, y_1, …, y_m, z`, with `[x_i, y_i] = z` and `[y_i, x_i] = -z`. -/
def heisenberg (R : Type*) [CommRing R] (m : ℕ) : Tensor (2 * m + 1) (2 * m + 1) (2 * m + 1) R :=
  fun u v o =>
    if (o : ℕ) = 2 * m then
      (if (u : ℕ) < m ∧ (v : ℕ) = u + m then 1 else if (v : ℕ) < m ∧ (u : ℕ) = v + m then -1
        else 0)
    else 0

theorem heisenberg_eq_cast (R : Type*) [CommRing R] (m : ℕ) (u v o) :
    heisenberg R m u v o = (heisenberg ℤ m u v o : R) := by
  simp only [heisenberg, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero, Int.cast_neg]

end Tensor

end OpenTanuki
