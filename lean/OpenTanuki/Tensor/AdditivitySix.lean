import OpenTanuki.Tensor.AdditivityFive
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Additivity of the tensor rank for a summand of rank six. Write `T ⊕ T'` for the direct sum of
two tensors, `R` for the tensor rank, and `ρ₁`, `ρ₂`, `ρ₃` for the ranks of the three flattenings of
`T'`. This module proves that `R(T ⊕ T') = R(T) + R(T')` whenever `R(T') ≤ ρᵢ + 2` for a single
mode `i`, and whenever one of the two summands has rank at most six, over every field.

The proof of the one-mode condition fixes a decomposition of `T ⊕ T'` of length
`r < R(T) + R(T')`. The projection inequality, Lemma 3.5 of Buczyński, Postinghel and Rupniewski,
bounds two spaces by dimension one: the span of the second-block parts of the second factors over
the terms whose third factor meets the first block, and the same span with the second and third
modes exchanged. Let `x` and `y` span lines that contain them. The terms whose second and third
factors lie in the second blocks are then discarded. If `q` of them are discarded and `T₁` is the
sum of the second-block parts of the others, then `R(T') ≤ R(T₁) + q`. Moreover, the other terms
add up to `T` in the corner of the first blocks plus a hook `x ⊗ M + N ⊗ y`, whose first mode meets
both blocks and whose block in the three second blocks is `T₁`.

The rank of such a tensor is at least `R(T) + R(T₁)`, by induction on its rank. When a functional on
the third mode vanishes on `y` but not on `T₁`, a substitution along it in the third mode removes a
term, keeps `T`, and changes `T₁` by a pure tensor. Otherwise every first-mode slice of `T₁` is a
multiple of `y` in the third mode, and a substitution in the first mode does the same. This
argument proves Corollary 4.16(i) and Theorem 4.17 of Buczyński, Postinghel and Rupniewski
directly; their proof passes through the digestion step of their Lemma 4.15, whose first part a
December 2026 preprint disputes.

For a summand `T'` of rank six, a flattening of rank at least four gives the one-mode condition. If
all flattenings have rank at most three and one has rank at most two, then `T'` compresses to format
`3 × 3 × 2`, and every tensor of that format has rank at most five. In the remaining case `T'` is
equivalent to a tensor of format `3 × 3 × 3` whose flattenings all have rank three. Such a tensor
has rank at most five as soon as some combination of its slices is a nonzero matrix `p ⊗ q` of rank
one. Indeed, it is a pure tensor plus a pencil of two slices, each of which may be changed by a
multiple of `p ⊗ q`. A pencil of `3 × 3` matrices that contains a nonzero singular matrix gives
rank at most four. If every such pencil consists of invertible matrices, then `M⁻¹ p` is orthogonal
to `q` for every invertible `M` among the slices, and three such conditions produce a nonzero
singular matrix in the pencil of the other two slices, a contradiction.

So the slices of `T'` span a space without matrices of rank one. This sharpens the projection
inequality by one. Let `E` be the space that the projection inequality bounds: the span of the
second-block parts of the first factors, over the terms whose second factor meets the first block.
When `T'` has rank six and the decomposition is shorter than `R(T) + 6`, the inequality gives
`dim E ≤ 2`. In its proof, the products of first and second factors of the terms whose second
factor misses the first block also vanish under the restriction. Such a product is a matrix of rank
one, so it lies outside the span of the slices of `T'` unless it is zero. If one of them is
nonzero, it adds one dimension to the count. If all of them are zero, the other terms give a
decomposition of `T'` whose first factors lie in `E`, so `ρ₁ ≤ dim E ≤ 2 < 3 = ρ₁`, a
contradiction. So the sharpened inequality holds. Both spaces of the one-mode argument then have
dimension at most one, and the hook argument applies. Over the field with two elements, tensors of
format `3 × 3 × 3` and rank six exist (Bremner and Hu), so this last case is not empty there. -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' n' k' : ℕ}

section Field

variable {F : Type*} [Field F]

/-! Substitutions and vectors. -/

/-- One substitution in a third-mode slice. Let `X` be a tensor, let `γ` be a vector of
coefficients, and let `X(γ)` be the combination `∑ o, γ o • X(·, ·, o)` of the third-mode slices,
assumed nonzero. Then some vector `w` with `γ · w = 1` satisfies `R(X - X(γ) ⊗ w) + 1 ≤ R(X)`,
where `X(γ) ⊗ w` has entries `X(γ) i j * w o`. -/
theorem exists_sliceSubstitution_third (X : Tensor m n k F) (γ : Vec k F)
    (hγ : (fun i j => ∑ o, γ o * X i j o : Matrix (Fin m) (Fin n) F) ≠ 0) :
    ∃ w : Vec k F, dot γ w = 1 ∧
      tensorRank (fun i j o => X i j o - w o * ∑ o', γ o' * X i j o' : Tensor m n k F) + 1 ≤
        tensorRank X := by
  obtain ⟨w, hw, h⟩ := exists_sliceSubstitution X.cycle.cycle γ hγ
  refine ⟨w, hw, ?_⟩
  have e : (fun o i j => X.cycle.cycle o i j - w o * ∑ o', γ o' * X.cycle.cycle o' i j :
      Tensor k m n F) =
      Tensor.cycle (Tensor.cycle
        (fun i j o => X i j o - w o * ∑ o', γ o' * X i j o' : Tensor m n k F)) := rfl
  rw [e, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at h
  exact h

/-- Let `y` and `v` be vectors such that every vector orthogonal to `y` is orthogonal to `v`.
Then `v` is a multiple of `y`. -/
theorem exists_eq_mul_of_dot_eq_zero {y v : Vec k F}
    (h : ∀ γ : Vec k F, dot γ y = 0 → dot γ v = 0) : ∃ c : F, ∀ o, v o = c * y o := by
  classical
  by_cases hy : y = 0
  · refine ⟨0, fun o => ?_⟩
    have := h (Pi.single o 1) (by rw [single_dot, hy]; rfl)
    rw [single_dot] at this
    rw [this, zero_mul]
  · obtain ⟨o₁, ho₁⟩ : ∃ o, y o ≠ 0 := by
      by_contra! H
      exact hy (funext H)
    refine ⟨v o₁ / y o₁, fun o => ?_⟩
    have := h (Pi.single o 1 + (-(y o / y o₁)) • Pi.single o₁ 1) (by
      rw [dot_add_left, dot_smul_left, single_dot, single_dot]
      field_simp
      ring)
    rw [dot_add_left, dot_smul_left, single_dot, single_dot] at this
    field_simp at this ⊢
    linear_combination this

@[simp] private theorem inrVec_castAdd (v : Vec m' F) (i : Fin m) :
    (inrVec v : Vec (m + m') F) (Fin.castAdd m' i) = 0 := by
  simp [inrVec]

@[simp] private theorem inrVec_natAdd (v : Vec m' F) (i : Fin m') :
    (inrVec v : Vec (m + m') F) (Fin.natAdd m i) = v i := by
  simp [inrVec]

@[simp] private theorem inlVec_castAdd (v : Vec m F) (i : Fin m) :
    (inlVec v : Vec (m + m') F) (Fin.castAdd m' i) = v i := by
  simp [inlVec]

@[simp] private theorem inlVec_natAdd (v : Vec m F) (i : Fin m') :
    (inlVec v : Vec (m + m') F) (Fin.natAdd m i) = 0 := by
  simp [inlVec]

private theorem directSum_zero_apply_natAdd_left (T : Tensor m n k F) (i : Fin m')
    (j : Fin (n + n')) (o : Fin (k + k')) :
    T.directSum (0 : Tensor m' n' k' F) (Fin.natAdd m i) j o = 0 := by
  induction j using Fin.addCases <;> induction o using Fin.addCases <;> simp [Tensor.directSum]

private theorem directSum_zero_apply_natAdd_third (T : Tensor m n k F) (i : Fin (m + m'))
    (j : Fin (n + n')) (o : Fin k') :
    T.directSum (0 : Tensor m' n' k' F) i j (Fin.natAdd k o) = 0 := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [Tensor.directSum]

private theorem directSum_zero_apply_natAdd_second (T : Tensor m n k F) (i : Fin (m + m'))
    (j : Fin n') (o : Fin (k + k')) :
    T.directSum (0 : Tensor m' n' k' F) i (Fin.natAdd n j) o = 0 := by
  induction i using Fin.addCases <;> induction o using Fin.addCases <;> simp [Tensor.directSum]

/-! A corner plus a hook. -/

/-- The tensor `T` in the corner of the first blocks plus the hook `x ⊗ M + N ⊗ y`. -/
private def cornerHook (T : Tensor m n k F) (x : Vec n' F) (y : Vec k' F)
    (M : Matrix (Fin (m + m')) (Fin (k + k')) F) (N : Matrix (Fin (m + m')) (Fin (n + n')) F) :
    Tensor (m + m') (n + n') (k + k') F :=
  T.directSum (0 : Tensor m' n' k' F) + fun i j o => inrVec x j * M i o + N i j * inrVec y o

/-- The block of the second blocks of the hook. -/
private def hookCorner (x : Vec n' F) (y : Vec k' F)
    (M : Matrix (Fin (m + m')) (Fin (k + k')) F) (N : Matrix (Fin (m + m')) (Fin (n + n')) F) :
    Tensor m' n' k' F :=
  fun i j o => x j * M (Fin.natAdd m i) (Fin.natAdd k o) + N (Fin.natAdd m i) (Fin.natAdd n j) * y o

private theorem cornerHook_apply (T : Tensor m n k F) (x : Vec n' F) (y : Vec k' F)
    (M : Matrix (Fin (m + m')) (Fin (k + k')) F) (N : Matrix (Fin (m + m')) (Fin (n + n')) F)
    (i j o) : cornerHook T x y M N i j o =
      T.directSum (0 : Tensor m' n' k' F) i j o + inrVec x j * M i o + N i j * inrVec y o := by
  simp only [cornerHook, Pi.add_apply]
  ring

private theorem tensorRank_le_cornerHook (T : Tensor m n k F) (x : Vec n' F) (y : Vec k' F)
    (M : Matrix (Fin (m + m')) (Fin (k + k')) F) (N : Matrix (Fin (m + m')) (Fin (n + n')) F) :
    tensorRank T ≤ tensorRank (cornerHook T x y M N) := by
  have e : (cornerHook T x y M N).reindex (Fin.castAdd m') (Fin.castAdd n') (Fin.castAdd k') =
      T := by
    funext i j o
    simp [Tensor.reindex, cornerHook_apply]
  have h := tensorRank_reindex_le (cornerHook T x y M N) (Fin.castAdd m') (Fin.castAdd n')
    (Fin.castAdd k')
  rwa [e] at h

/-- A substitution in the third mode along a functional that vanishes on `y`. -/
private theorem hook_step_third (T : Tensor m n k F) (x : Vec n' F) (y : Vec k' F)
    (M : Matrix (Fin (m + m')) (Fin (k + k')) F) (N : Matrix (Fin (m + m')) (Fin (n + n')) F)
    (γ : Vec k' F) (hγy : dot γ y = 0)
    (hγ : (fun i j => ∑ o, γ o * hookCorner x y M N i j o : Matrix (Fin m') (Fin n') F) ≠ 0) :
    ∃ M' : Matrix (Fin (m + m')) (Fin (k + k')) F,
      tensorRank (cornerHook T x y M' N) + 1 ≤ tensorRank (cornerHook T x y M N) ∧
      tensorRank (hookCorner x y M N) ≤ tensorRank (hookCorner x y M' N) + 1 := by
  classical
  set g : Vec (k + k') F := inrVec γ with hg
  set μ : Vec (m + m') F := fun i => ∑ o, g o * M i o with hμ
  have hcon : ∀ i j, ∑ o, g o * cornerHook T x y M N i j o = inrVec x j * μ i := by
    intro i j
    have h₁ : ∑ o, g o * T.directSum (0 : Tensor m' n' k' F) i j o = 0 := by
      rw [Fin.sum_univ_add]
      simp [hg, directSum_zero_apply_natAdd_third]
    have h₂ : ∑ o, g o * inrVec y o = 0 := by
      rw [Fin.sum_univ_add]
      simpa [hg, dot] using hγy
    simp only [cornerHook_apply, mul_add, Finset.sum_add_distrib, h₁, zero_add, hμ]
    rw [Finset.mul_sum]
    have h₃ : ∑ o, g o * (N i j * inrVec y o) = N i j * ∑ o, g o * inrVec y o := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
    rw [h₃, h₂, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun o _ => by ring
  have hne : (fun i j => ∑ o, g o * cornerHook T x y M N i j o :
      Matrix (Fin (m + m')) (Fin (n + n')) F) ≠ 0 := by
    intro h0
    apply hγ
    funext i j
    have e := congrFun (congrFun h0 (Fin.natAdd m i)) (Fin.natAdd n j)
    simp only [hcon, Pi.zero_apply] at e
    have e' : ∑ o, γ o * hookCorner x y M N i j o =
        inrVec x (Fin.natAdd n j) * μ (Fin.natAdd m i) := by
      simp only [hookCorner, hμ, hg, Fin.sum_univ_add, inrVec_castAdd, inrVec_natAdd, zero_mul,
        Finset.sum_const_zero, zero_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h₄ : ∑ o, γ o * (N (Fin.natAdd m i) (Fin.natAdd n j) * y o) = 0 := by
        have : ∑ o, γ o * (N (Fin.natAdd m i) (Fin.natAdd n j) * y o) =
            N (Fin.natAdd m i) (Fin.natAdd n j) * dot γ y := by
          simp only [dot, Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by ring
        rw [this, hγy, mul_zero]
      rw [h₄, add_zero]
      exact Finset.sum_congr rfl fun o _ => by ring
    rw [e', e]
    rfl
  obtain ⟨w, -, hw⟩ := exists_sliceSubstitution_third (cornerHook T x y M N) g hne
  refine ⟨fun i o => M i o - μ i * w o, ?_, ?_⟩
  · have e : (fun i j o => cornerHook T x y M N i j o -
        w o * ∑ o', g o' * cornerHook T x y M N i j o' : Tensor (m + m') (n + n') (k + k') F) =
        cornerHook T x y (fun i o => M i o - μ i * w o) N := by
      funext i j o
      rw [hcon, cornerHook_apply]
      simp only [cornerHook, Pi.add_apply]
      ring
    rwa [e] at hw
  · have e : hookCorner x y M N = hookCorner x y (fun i o => M i o - μ i * w o) N +
        Tensor.pure (fun i => μ (Fin.natAdd m i)) x (fun o => w (Fin.natAdd k o)) := by
      funext i j o
      simp only [hookCorner, Pi.add_apply, Tensor.pure]
      ring
    rw [e]
    exact (tensorRank_add_le _ _).trans (Nat.add_le_add_left (tensorRank_pure_le_one _ _ _) _)

/-- A substitution in the first mode, once the block of the second blocks lies in the span of
`y` in the third mode. -/
private theorem hook_step_first (T : Tensor m n k F) (x : Vec n' F) (y : Vec k' F)
    (M : Matrix (Fin (m + m')) (Fin (k + k')) F) (N : Matrix (Fin (m + m')) (Fin (n + n')) F)
    (hy : ∀ γ : Vec k' F, dot γ y = 0 →
      (fun i j => ∑ o, γ o * hookCorner x y M N i j o : Matrix (Fin m') (Fin n') F) = 0)
    (h0 : hookCorner x y M N ≠ 0) :
    ∃ (M' : Matrix (Fin (m + m')) (Fin (k + k')) F) (N' : Matrix (Fin (m + m')) (Fin (n + n')) F),
      tensorRank (cornerHook T x y M' N') + 1 ≤ tensorRank (cornerHook T x y M N) ∧
      tensorRank (hookCorner x y M N) ≤ tensorRank (hookCorner x y M' N') + 1 := by
  classical
  obtain ⟨i₀, j₀, o₀, hne₀⟩ : ∃ i j o, hookCorner x y M N i j o ≠ 0 := by
    by_contra! H
    exact h0 (funext fun i => funext fun j => funext fun o => H i j o)
  -- the slice of `i₀` lies in the span of `y` in the third mode
  have hs : ∀ j, ∃ s : F, ∀ o, hookCorner x y M N i₀ j o = s * y o := by
    intro j
    apply exists_eq_mul_of_dot_eq_zero
    intro γ hγ
    have := congrFun (congrFun (hy γ hγ) i₀) j
    simpa [dot] using this
  choose s hs using hs
  set β : Vec (m + m') F := Pi.single (Fin.natAdd m i₀) 1 with hβ
  have hcon : ∀ j o, ∑ i, β i * cornerHook T x y M N i j o =
      inrVec x j * M (Fin.natAdd m i₀) o + N (Fin.natAdd m i₀) j * inrVec y o := by
    intro j o
    simp [hβ, Pi.single_apply, cornerHook_apply, directSum_zero_apply_natAdd_left]
  have hne : (fun j o => ∑ i, β i * cornerHook T x y M N i j o :
      Matrix (Fin (n + n')) (Fin (k + k')) F) ≠ 0 := by
    intro h
    apply hne₀
    have e := congrFun (congrFun h (Fin.natAdd n j₀)) (Fin.natAdd k o₀)
    simp only [hcon, Pi.zero_apply, inrVec_natAdd] at e
    simpa [hookCorner] using e
  obtain ⟨w, -, hw⟩ := exists_sliceSubstitution (cornerHook T x y M N) β hne
  refine ⟨fun i o => M i o - w i * M (Fin.natAdd m i₀) o,
    fun i j => N i j - w i * N (Fin.natAdd m i₀) j, ?_, ?_⟩
  · have e : (fun i j o => cornerHook T x y M N i j o -
        w i * ∑ i', β i' * cornerHook T x y M N i' j o : Tensor (m + m') (n + n') (k + k') F) =
        cornerHook T x y (fun i o => M i o - w i * M (Fin.natAdd m i₀) o)
          (fun i j => N i j - w i * N (Fin.natAdd m i₀) j) := by
      funext i j o
      rw [hcon, cornerHook_apply]
      simp only [cornerHook, Pi.add_apply]
      ring
    rwa [e] at hw
  · have e : hookCorner x y M N = hookCorner x y (fun i o => M i o - w i * M (Fin.natAdd m i₀) o)
        (fun i j => N i j - w i * N (Fin.natAdd m i₀) j) +
        Tensor.pure (fun i => w (Fin.natAdd m i)) s y := by
      funext i j o
      have e₁ := hs j o
      simp only [hookCorner] at e₁
      simp only [hookCorner, Pi.add_apply, Tensor.pure]
      linear_combination (w (Fin.natAdd m i)) * e₁
    rw [e]
    exact (tensorRank_add_le _ _).trans (Nat.add_le_add_left (tensorRank_pure_le_one _ _ _) _)

private theorem hook_aux (T : Tensor m n k F) (x : Vec n' F) (y : Vec k' F) :
    ∀ s (M : Matrix (Fin (m + m')) (Fin (k + k')) F) (N : Matrix (Fin (m + m')) (Fin (n + n')) F),
      tensorRank (cornerHook T x y M N) = s →
        tensorRank T + tensorRank (hookCorner x y M N) ≤ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro M N hs
    by_cases h0 : hookCorner x y M N = 0
    · rw [h0, tensorRank_zero, add_zero, ← hs]
      exact tensorRank_le_cornerHook T x y M N
    · by_cases hγ : ∃ γ : Vec k' F, dot γ y = 0 ∧
          (fun i j => ∑ o, γ o * hookCorner x y M N i j o : Matrix (Fin m') (Fin n') F) ≠ 0
      · obtain ⟨γ, hγy, hγ⟩ := hγ
        obtain ⟨M', h₁, h₂⟩ := hook_step_third T x y M N γ hγy hγ
        have := ih _ (by omega) M' N rfl
        omega
      · push Not at hγ
        obtain ⟨M', N', h₁, h₂⟩ := hook_step_first T x y M N hγ h0
        have := ih _ (by omega) M' N' rfl
        omega

/-- Additivity for a corner plus a hook. Split each mode of format `(m + m') × (n + n') × (k + k')`
into a first and a second block, and let `T` be a tensor of format `m × n × k`. Let `x` and `y` be
vectors of sizes `n'` and `k'`, placed in the second blocks of the second and third modes, and let
`M` and `N` be matrices. Let `Y` be the sum of `T ⊕ 0` and the hook with entries
`x j * M i o + N i j * y o`, and let `T₁` be the block of `Y` in the three second blocks. Then
`R(T) + R(T₁) ≤ R(Y)`. The hook may have nonzero entries in every block except the one formed by
the first blocks of the second and third modes. -/
theorem tensorRank_add_tensorRank_le_directSum_zero_add_hook (T : Tensor m n k F) (x : Vec n' F)
    (y : Vec k' F) (M : Matrix (Fin (m + m')) (Fin (k + k')) F)
    (N : Matrix (Fin (m + m')) (Fin (n + n')) F) :
    tensorRank T + tensorRank (fun i j o => x j * M (Fin.natAdd m i) (Fin.natAdd k o) +
        N (Fin.natAdd m i) (Fin.natAdd n j) * y o : Tensor m' n' k' F) ≤
      tensorRank (T.directSum (0 : Tensor m' n' k' F) +
        fun i j o => inrVec x j * M i o + N i j * inrVec y o) :=
  hook_aux T x y _ M N rfl

/-- Additivity from two projections of dimension at most one, Corollary 4.16(i) of Buczyński,
Postinghel and Rupniewski in tensor form. Let `D` be a decomposition of length `r` of `T ⊕ T'`
with terms `a t ⊗ b t ⊗ c t`, and let `x` and `y` be vectors. Suppose that every term whose vector
`c t` has a nonzero first-block part has the second-block part of `b t` in the span of `x`, and that
every term whose vector `b t` has a nonzero first-block part has the second-block part of `c t` in
the span of `y`. Then `R(T) + R(T') ≤ r`. -/
theorem tensorRank_add_tensorRank_le_of_hook (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    {r : ℕ} (D : Decomposition (T.directSum T') r) (x : Vec n' F) (y : Vec k' F)
    (hb : ∀ t, (fun o => D.c t (Fin.castAdd k' o)) ≠ 0 →
      ∃ β : F, (fun j => D.b t (Fin.natAdd n j)) = β • x)
    (hc : ∀ t, (fun j => D.b t (Fin.castAdd n' j)) ≠ 0 →
      ∃ γ : F, (fun o => D.c t (Fin.natAdd k o)) = γ • y) :
    tensorRank T + tensorRank T' ≤ r := by
  classical
  set Q := univ.filter fun t => (fun j => D.b t (Fin.castAdd n' j)) = 0 ∧
    (fun o => D.c t (Fin.castAdd k' o)) = 0 with hQ
  -- every term outside `Q` is a term of the first corner plus a hook
  have hterm : ∀ t, ∃ (μ : Vec (k + k') F) (ν : Vec (n + n') F), t ∉ Q → ∀ j o,
      D.b t j * D.c t o = inlVec (fun j => D.b t (Fin.castAdd n' j)) j *
        inlVec (fun o => D.c t (Fin.castAdd k' o)) o + inrVec x j * μ o + ν j * inrVec y o := by
    intro t
    by_cases ht : t ∈ Q
    · exact ⟨0, 0, fun h => absurd ht h⟩
    have ht' : ¬ ((fun j => D.b t (Fin.castAdd n' j)) = 0 ∧
        (fun o => D.c t (Fin.castAdd k' o)) = 0) := by
      simpa [hQ] using ht
    by_cases hc' : (fun o => D.c t (Fin.castAdd k' o)) = 0
    · have hb' : (fun j => D.b t (Fin.castAdd n' j)) ≠ 0 := fun h => ht' ⟨h, hc'⟩
      obtain ⟨γ, hγ⟩ := hc t hb'
      refine ⟨0, γ • D.b t, fun _ j o => ?_⟩
      induction o using Fin.addCases with
      | left o =>
        have e := congrFun hc' o
        simp only [Pi.zero_apply] at e
        simp [e]
      | right o =>
        have e := congrFun hγ o
        simp only [Pi.smul_apply, smul_eq_mul] at e
        simp [e]
        ring
    · obtain ⟨β, hβ⟩ := hb t hc'
      by_cases hb' : (fun j => D.b t (Fin.castAdd n' j)) = 0
      · refine ⟨β • D.c t, 0, fun _ j o => ?_⟩
        induction j using Fin.addCases with
        | left j =>
          have e := congrFun hb' j
          simp only [Pi.zero_apply] at e
          simp [e]
        | right j =>
          have e := congrFun hβ j
          simp only [Pi.smul_apply, smul_eq_mul] at e
          simp [e]
          ring
      · obtain ⟨γ, hγ⟩ := hc t hb'
        refine ⟨β • D.c t, γ • inlVec (fun j => D.b t (Fin.castAdd n' j)), fun _ j o => ?_⟩
        induction j using Fin.addCases with
        | left j =>
          induction o using Fin.addCases with
          | left o => simp
          | right o =>
            have e := congrFun hγ o
            simp only [Pi.smul_apply, smul_eq_mul] at e
            simp [e]
            ring
        | right j =>
          have e := congrFun hβ j
          simp only [Pi.smul_apply, smul_eq_mul] at e
          induction o using Fin.addCases with
          | left o => simp [e]; ring
          | right o => simp [e]; ring
  choose μ ν hμν using hterm
  set M : Matrix (Fin (m + m')) (Fin (k + k')) F := fun i o => ∑ t ∈ Qᶜ, D.a t i * μ t o with hM
  set N : Matrix (Fin (m + m')) (Fin (n + n')) F := fun i j => ∑ t ∈ Qᶜ, D.a t i * ν t j with hN
  have hQzero : ∀ t ∈ Q, ∀ j o, D.b t (Fin.castAdd n' j) * D.c t (Fin.castAdd k' o) = 0 := by
    intro t ht j o
    have ht' := (Finset.mem_filter.mp ht).2.1
    have := congrFun ht' j
    simp only [Pi.zero_apply] at this
    rw [this, zero_mul]
  -- the terms outside `Q` add up to `T` in the corner plus a hook
  have hY : (T.directSum (0 : Tensor m' n' k' F) +
      fun i j o => inrVec x j * M i o + N i j * inrVec y o) =
      ∑ t ∈ Qᶜ, Tensor.pure (D.a t) (D.b t) (D.c t) := by
    funext i j o
    simp only [Pi.add_apply, Finset.sum_apply, Tensor.pure]
    have e₁ : ∑ t ∈ Qᶜ, D.a t i * D.b t j * D.c t o = ∑ t ∈ Qᶜ, (D.a t i *
        (inlVec (fun j => D.b t (Fin.castAdd n' j)) j *
          inlVec (fun o => D.c t (Fin.castAdd k' o)) o) +
        inrVec x j * (D.a t i * μ t o) + D.a t i * ν t j * inrVec y o) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [mul_assoc, hμν t (Finset.mem_compl.mp ht) j o]
      ring
    rw [e₁, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have e₂ : ∑ t ∈ Qᶜ, D.a t i * (inlVec (fun j => D.b t (Fin.castAdd n' j)) j *
        inlVec (fun o => D.c t (Fin.castAdd k' o)) o) =
          T.directSum (0 : Tensor m' n' k' F) i j o := by
      induction j using Fin.addCases with
      | right j => simp [directSum_zero_apply_natAdd_second]
      | left j =>
        induction o using Fin.addCases with
        | right o => simp [directSum_zero_apply_natAdd_third]
        | left o =>
          simp only [inlVec_castAdd]
          have e₃ : ∑ t ∈ Qᶜ, D.a t i * (D.b t (Fin.castAdd n' j) * D.c t (Fin.castAdd k' o)) =
              ∑ t, D.a t i * D.b t (Fin.castAdd n' j) * D.c t (Fin.castAdd k' o) := by
            rw [← Finset.sum_compl_add_sum Q]
            have : ∑ t ∈ Q, D.a t i * D.b t (Fin.castAdd n' j) * D.c t (Fin.castAdd k' o) = 0 :=
              Finset.sum_eq_zero fun t ht => by rw [mul_assoc, hQzero t ht j o, mul_zero]
            rw [this, add_zero]
            exact Finset.sum_congr rfl fun t _ => by ring
          rw [e₃, ← D.coefficients]
          induction i using Fin.addCases <;> simp [Tensor.directSum]
    rw [e₂, hM, hN]
    ring
  -- their second blocks add up to the block of the second blocks of the hook
  have hV : (fun i j o => x j * M (Fin.natAdd m i) (Fin.natAdd k o) +
      N (Fin.natAdd m i) (Fin.natAdd n j) * y o : Tensor m' n' k' F) =
      ∑ t ∈ Qᶜ, Tensor.pure (fun i => D.a t (Fin.natAdd m i)) (fun j => D.b t (Fin.natAdd n j))
        (fun o => D.c t (Fin.natAdd k o)) := by
    funext i j o
    simp only [Finset.sum_apply, Tensor.pure, hM, hN, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have e := hμν t (Finset.mem_compl.mp ht) (Fin.natAdd n j) (Fin.natAdd k o)
    simp only [inlVec_natAdd, inrVec_natAdd, zero_mul, zero_add] at e
    have e' : D.a t (Fin.natAdd m i) * D.b t (Fin.natAdd n j) * D.c t (Fin.natAdd k o) =
        D.a t (Fin.natAdd m i) * (x j * μ t (Fin.natAdd k o) + ν t (Fin.natAdd n j) * y o) := by
      rw [mul_assoc, e]
    rw [e']
    ring
  have hT' : T' = (fun i j o => x j * M (Fin.natAdd m i) (Fin.natAdd k o) +
      N (Fin.natAdd m i) (Fin.natAdd n j) * y o : Tensor m' n' k' F) +
      ∑ t ∈ Q, Tensor.pure (fun i => D.a t (Fin.natAdd m i)) (fun j => D.b t (Fin.natAdd n j))
        (fun o => D.c t (Fin.natAdd k o)) := by
    rw [hV, Finset.sum_compl_add_sum Q]
    funext i j o
    have e := D.coefficients (Fin.natAdd m i) (Fin.natAdd n j) (Fin.natAdd k o)
    rw [Tensor.directSum_right] at e
    simp [e, Finset.sum_apply, Tensor.pure]
  have h₁ := tensorRank_add_tensorRank_le_directSum_zero_add_hook T x y M N
  have h₂ : tensorRank (T.directSum (0 : Tensor m' n' k' F) +
      fun i j o => inrVec x j * M i o + N i j * inrVec y o) ≤ Qᶜ.card := by
    rw [hY]
    exact tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum _ _ _ _ rfl)
  have h₃ : tensorRank T' ≤ tensorRank (fun i j o => x j * M (Fin.natAdd m i) (Fin.natAdd k o) +
      N (Fin.natAdd m i) (Fin.natAdd n j) * y o : Tensor m' n' k' F) + Q.card := by
    conv_lhs => rw [hT']
    exact (tensorRank_add_le _ _).trans (Nat.add_le_add_left
      (tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum _ _ _ _ rfl)) _)
  have h₄ := Finset.card_add_card_compl Q
  simp only [Fintype.card_fin] at h₄
  omega

/-! The flattening bound plus two in one mode. -/

/-- A subspace of dimension at most one consists of the multiples of one vector. -/
private theorem exists_forall_eq_smul_of_finrank_le_one' {S : Submodule F (Vec m F)}
    (h : Module.finrank F S ≤ 1) : ∃ x : Vec m F, ∀ w ∈ S, ∃ c : F, w = c • x := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
  refine ⟨v, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

/-- Let `T'` be a tensor whose rank is at most the rank of its first flattening plus two. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field.
This is Theorem 4.17 of Buczyński, Postinghel and Rupniewski, with the rank of the flattening in
place of the dimension of a concise first mode. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_two (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatFirst.rank + 2) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  classical
  apply le_antisymm (tensorRank_directSum_le T T')
  by_contra hlt
  push Not at hlt
  obtain ⟨D⟩ := hasDecomposition_tensorRank (T.directSum T')
  set r := tensorRank (T.directSum T') with hr
  set LBC := Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
    {t | (fun o => D.c t (Fin.castAdd k' o)) ≠ 0}) with hLBC
  set LCB := Submodule.span F ((fun t o => D.c t (Fin.natAdd k o)) ''
    {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0}) with hLCB
  have kBC : tensorRank T + Module.finrank F LBC + T'.flatFirst.rank ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_le T.cycle T'.cycle
      (Tensor.directSum_cycle T T') D.cycle
    rw [tensorRank_cycle] at this
    exact this
  have kCB : tensorRank T + Module.finrank F LCB + T'.flatFirst.rank ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_le T.cycle.swap T'.cycle.swap
      (by rw [Tensor.directSum_cycle, Tensor.directSum_swap]) D.cycle.swap
    rw [tensorRank_swap, tensorRank_cycle, rank_flatThird_swap] at this
    exact this
  have eBC : Module.finrank F LBC ≤ 1 := by omega
  have eCB : Module.finrank F LCB ≤ 1 := by omega
  obtain ⟨x, hx⟩ := exists_forall_eq_smul_of_finrank_le_one' eBC
  obtain ⟨y, hy⟩ := exists_forall_eq_smul_of_finrank_le_one' eCB
  have := tensorRank_add_tensorRank_le_of_hook T T' D x y
    (fun t ht => hx _ (Submodule.subset_span ⟨t, ht, rfl⟩))
    (fun t ht => hy _ (Submodule.subset_span ⟨t, ht, rfl⟩))
  omega

/-- Let `T'` be a tensor whose rank is at most the rank of its second flattening plus two. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatSecond_add_two (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatSecond.rank + 2) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  have hc := tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_two T.cycle
    (T' := T'.cycle) (by rw [tensorRank_cycle]; exact h)
  rwa [← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank is at most the rank of its third flattening plus two. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_two (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatThird.rank + 2) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  have hc := tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_two T.cycle.cycle
    (T' := T'.cycle.cycle) (by rw [tensorRank_cycle, tensorRank_cycle]; exact h)
  rwa [← Tensor.directSum_cycle, ← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle,
    tensorRank_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank is at most the rank of one of its three flattenings plus two.
Then the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every
field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flat_add_two_one_mode (T : Tensor m n k F)
    {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ T'.flatFirst.rank + 2 ∨ tensorRank T' ≤ T'.flatSecond.rank + 2 ∨
      tensorRank T' ≤ T'.flatThird.rank + 2) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases h with h | h | h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_two T h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatSecond_add_two T h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_two T h

/-! Tensors of format `3 × 3 × 2`. -/

/-- A matrix that annihilates a nonzero vector has rank less than its number of columns. -/
theorem rank_add_one_le_of_mulVec_eq_zero {p q : ℕ} (A : Matrix (Fin p) (Fin q) F) {z : Vec q F}
    (hz : z ≠ 0) (hAz : A *ᵥ z = 0) : A.rank + 1 ≤ q := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h₂ : 0 < Module.finrank F (LinearMap.ker A.mulVecLin) := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, ?_⟩, ?_⟩
    · simpa [LinearMap.mem_ker] using hAz
    · simpa using hz
  rw [Module.finrank_fin_fun] at h₁
  unfold Matrix.rank
  omega

/-- Let `A` be a matrix and `u` a vector. The tensor `A ⊗ u`, with entries `A i j * u o`, has rank
at most the rank of `A`. -/
theorem tensorRank_matrix_mul_vec_le (A : Matrix (Fin m) (Fin n) F) (u : Vec k F) :
    tensorRank (fun i j o => A i j * u o : Tensor m n k F) ≤ A.rank := by
  have h := tensorRank_vec_mul_matrix_le u A
  have e : Tensor.cycle (Tensor.cycle (fun i j o => A i j * u o : Tensor m n k F)) =
      (fun o i j => u o * A i j : Tensor k m n F) := by
    funext o i j
    simp [Tensor.cycle, mul_comm]
  rw [← e, tensorRank_cycle, tensorRank_cycle] at h
  exact h

/-- Let `A` and `B` be matrices and `u` and `v` vectors. The tensor with entries
`A i j * u o + B i j * v o` has rank at most the rank of `A` plus the rank of `B`. -/
theorem tensorRank_pencil_le (A B : Matrix (Fin m) (Fin n) F) (u v : Vec k F) :
    tensorRank (fun i j o => A i j * u o + B i j * v o : Tensor m n k F) ≤ A.rank + B.rank :=
  (tensorRank_add_le (fun i j o => A i j * u o : Tensor m n k F)
    (fun i j o => B i j * v o : Tensor m n k F)).trans
    (Nat.add_le_add (tensorRank_matrix_mul_vec_le A u) (tensorRank_matrix_mul_vec_le B v))

/-- For two nonzero vectors, some vector has a nonzero dot product with both of them. -/
theorem exists_dot_ne_zero_and_dot_ne_zero {p : ℕ} {z₁ z₂ : Vec p F} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    ∃ w : Vec p F, dot w z₁ ≠ 0 ∧ dot w z₂ ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ 0 := by
    by_contra! H
    exact h₁ (funext H)
  by_cases h2i : z₂ i = 0
  · obtain ⟨j, hj⟩ : ∃ j, z₂ j ≠ 0 := by
      by_contra! H
      exact h₂ (funext H)
    by_cases h1j : z₁ j = 0
    · refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
      · rw [dot_add_left, single_dot, single_dot, h1j, add_zero]
        exact hi
      · rw [dot_add_left, single_dot, single_dot, h2i, zero_add]
        exact hj
    · exact ⟨Pi.single j 1, by rwa [single_dot], by rwa [single_dot]⟩
  · exact ⟨Pi.single i 1, by rwa [single_dot], by rwa [single_dot]⟩

/-- Every tensor of format `3 × 3 × 2` has rank at most five, over every field. -/
theorem tensorRank_le_five_of_three_three_two (X : Tensor 3 3 2 F) : tensorRank X ≤ 5 := by
  classical
  set A : Matrix (Fin 3) (Fin 3) F := fun i j => X i j 0 with hAdef
  set B : Matrix (Fin 3) (Fin 3) F := fun i j => X i j 1 with hBdef
  set e₀ : Vec 2 F := Pi.single 0 1 with he₀
  set e₁ : Vec 2 F := Pi.single 1 1 with he₁
  have hX : X = fun i j o => A i j * e₀ o + B i j * e₁ o := by
    funext i j o
    fin_cases o <;> simp [hAdef, hBdef, he₀, he₁]
  have hAw := Matrix.rank_le_width A
  have hBw := Matrix.rank_le_width B
  by_cases hA : A.det = 0
  · obtain ⟨z, hz, hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
    have := rank_add_one_le_of_mulVec_eq_zero A hz hAz
    rw [hX]
    exact (tensorRank_pencil_le A B e₀ e₁).trans (by omega)
  by_cases hB : B.det = 0
  · obtain ⟨z, hz, hBz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
    have := rank_add_one_le_of_mulVec_eq_zero B hz hBz
    rw [hX]
    exact (tensorRank_pencil_le A B e₀ e₁).trans (by omega)
  -- both slices are invertible: a common pure tensor lowers the rank of each by one
  set u : Vec 3 F := Pi.single 0 1 with hu
  have hu0 : u ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hu] at this
  set z₁ := A⁻¹ *ᵥ u with hz₁def
  set z₂ := B⁻¹ *ᵥ u with hz₂def
  have hz₁ : A *ᵥ z₁ = u := by
    rw [hz₁def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  have hz₂ : B *ᵥ z₂ = u := by
    rw [hz₂def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec]
  have hz₁0 : z₁ ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at hz₁
    exact hu0 hz₁.symm
  have hz₂0 : z₂ ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at hz₂
    exact hu0 hz₂.symm
  obtain ⟨w, hw₁, hw₂⟩ := exists_dot_ne_zero_and_dot_ne_zero hz₁0 hz₂0
  set α := (dot w z₁)⁻¹ with hα
  set β := (dot w z₂)⁻¹ with hβ
  set A' : Matrix (Fin 3) (Fin 3) F := fun i j => A i j - α * (u i * w j) with hA'
  set B' : Matrix (Fin 3) (Fin 3) F := fun i j => B i j - β * (u i * w j) with hB'
  have hker : ∀ (C : Matrix (Fin 3) (Fin 3) F) (z : Vec 3 F) (c : F), C *ᵥ z = u →
      c * dot w z = 1 →
        (fun i j => C i j - c * (u i * w j) : Matrix (Fin 3) (Fin 3) F) *ᵥ z = 0 := by
    intro C z c hCz hc
    funext i
    have e := congrFun hCz i
    simp only [Matrix.mulVec, dotProduct] at e ⊢
    simp only [sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [e]
    have : ∑ j, c * (u i * w j) * z j = u i * (c * dot w z) := by
      simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hc, mul_one, sub_self]
  have hA'r := rank_add_one_le_of_mulVec_eq_zero A' hz₁0
    (hker A z₁ α hz₁ (inv_mul_cancel₀ hw₁))
  have hB'r := rank_add_one_le_of_mulVec_eq_zero B' hz₂0
    (hker B z₂ β hz₂ (inv_mul_cancel₀ hw₂))
  have hX' : X = (fun i j o => A' i j * e₀ o + B' i j * e₁ o : Tensor 3 3 2 F) +
      Tensor.pure u w (α • e₀ + β • e₁) := by
    rw [hX]
    funext i j o
    simp only [hA', hB', Pi.add_apply, Tensor.pure, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hX']
  refine (tensorRank_add_le _ _).trans ?_
  have h₁ := tensorRank_pencil_le A' B' e₀ e₁
  have h₂ := tensorRank_pure_le_one u w (α • e₀ + β • e₁)
  omega

/-- A tensor whose flattenings have ranks `a`, `b`, `c` is equivalent to a tensor of format
`a × b × c`. -/
theorem exists_equivalent_of_rank_flat (T' : Tensor m' n' k' F) {a b c : ℕ}
    (ha : T'.flatFirst.rank = a) (hb : T'.flatSecond.rank = b) (hc : T'.flatThird.rank = c) :
    ∃ Y : Tensor a b c F, Equivalent T' Y := by
  obtain ⟨T₁, U₁, V₁, hU₁, hV₁⟩ := exists_compress_first T' ha
  obtain ⟨T₂, U₂, V₂, hU₂, hV₂⟩ := exists_compress_first T'.cycle hb
  obtain ⟨T₃, U₃, V₃, hU₃, hV₃⟩ := exists_compress_first T'.cycle.cycle hc
  have e₁ : Tensor.mapFirst (U₁ * V₁) T' = T' := by
    rw [← Tensor.mapFirst_mapFirst, hV₁, hU₁]
  have e₂ : Tensor.mapSecond (U₂ * V₂) T' = T' := by
    have e : Tensor.mapFirst (U₂ * V₂) T'.cycle = T'.cycle := by
      rw [← Tensor.mapFirst_mapFirst, hV₂, hU₂]
    calc Tensor.mapSecond (U₂ * V₂) T' = (Tensor.mapFirst (U₂ * V₂) T'.cycle).cycle.cycle := rfl
      _ = T' := by rw [e]; rfl
  have e₃ : Tensor.mapThird (U₃ * V₃) T' = T' := by
    have e : Tensor.mapFirst (U₃ * V₃) T'.cycle.cycle = T'.cycle.cycle := by
      rw [← Tensor.mapFirst_mapFirst, hV₃, hU₃]
    calc Tensor.mapThird (U₃ * V₃) T' = (Tensor.mapFirst (U₃ * V₃) T'.cycle.cycle).cycle := rfl
      _ = T' := by rw [e]; rfl
  have hT : T' = (T'.transform V₁ V₂ V₃).transform U₁ U₂ U₃ := by
    rw [Tensor.transform_transform]
    simp only [Tensor.transform, e₃, e₂, e₁]
  exact ⟨T'.transform V₁ V₂ V₃, ⟨U₁, U₂, U₃, hT⟩, ⟨V₁, V₂, V₃, rfl⟩⟩

private theorem tensorRank_le_five_of_le_three_three_two {a b c : ℕ} (ha : a ≤ 3) (hb : b ≤ 3)
    (hc : c ≤ 2) (Y : Tensor a b c F) : tensorRank Y ≤ 5 := by
  rcases Nat.lt_or_ge c 2 with hc' | hc'
  · have h := tensorRank_le_mul_outer Y
    have := Nat.mul_le_mul (show c ≤ 1 by omega) ha
    omega
  rcases Nat.lt_or_ge a 3 with ha' | ha'
  · have h := tensorRank_le_mul_outer Y
    have := Nat.mul_le_mul hc (show a ≤ 2 by omega)
    omega
  rcases Nat.lt_or_ge b 3 with hb' | hb'
  · have h := tensorRank_le_mul_right Y
    have := Nat.mul_le_mul (show b ≤ 2 by omega) hc
    omega
  obtain rfl : a = 3 := by omega
  obtain rfl : b = 3 := by omega
  obtain rfl : c = 2 := by omega
  exact tensorRank_le_five_of_three_three_two Y

/-- Let `T'` be a tensor whose first and second flattenings have rank at most three and whose
third flattening has rank at most two. Then the rank of `T'` is at most five, over every field. -/
theorem tensorRank_le_five_of_rank_flat_le {T' : Tensor m' n' k' F} (h₁ : T'.flatFirst.rank ≤ 3)
    (h₂ : T'.flatSecond.rank ≤ 3) (h₃ : T'.flatThird.rank ≤ 2) : tensorRank T' ≤ 5 := by
  obtain ⟨Y, hY⟩ := exists_equivalent_of_rank_flat T' rfl rfl rfl
  exact hY.tensorRank_eq.le.trans (tensorRank_le_five_of_le_three_three_two h₁ h₂ h₃ Y)

/-! Pencils of `3 × 3` matrices and tensors of format `3 × 3 × 3`. -/

private theorem dot_eq_dotProduct (a x : Vec m F) : dot a x = a ⬝ᵥ x := rfl

/-- A matrix that annihilates two linearly independent vectors has rank at most its number of
columns minus two. -/
theorem rank_add_two_le_of_mulVec_eq_zero {p q : ℕ} (A : Matrix (Fin p) (Fin q) F)
    {z₁ z₂ : Vec q F} (hli : LinearIndependent F ![z₁, z₂]) (h₁ : A *ᵥ z₁ = 0)
    (h₂ : A *ᵥ z₂ = 0) : A.rank + 2 ≤ q := by
  have h₁' := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h₂' : 2 ≤ Module.finrank F (LinearMap.ker A.mulVecLin) := by
    have hsub : Submodule.span F (Set.range ![z₁, z₂]) ≤ LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa [LinearMap.mem_ker] using h₁
      · simpa [LinearMap.mem_ker] using h₂
    have := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
  rw [Module.finrank_fin_fun] at h₁'
  unfold Matrix.rank
  omega

/-- Let `A` and `B` be matrices and `g₁` and `g₂` vectors. The tensor with entries
`g₁ i * A j o + g₂ i * B j o` has rank at most the rank of `A` plus the rank of `B`. -/
theorem tensorRank_pencil_first_le (A B : Matrix (Fin n) (Fin k) F) (g₁ g₂ : Vec m F) :
    tensorRank (fun i j o => g₁ i * A j o + g₂ i * B j o : Tensor m n k F) ≤ A.rank + B.rank :=
  (tensorRank_add_le (fun i j o => g₁ i * A j o : Tensor m n k F)
    (fun i j o => g₂ i * B j o : Tensor m n k F)).trans
    (Nat.add_le_add (tensorRank_vec_mul_matrix_le g₁ A) (tensorRank_vec_mul_matrix_le g₂ B))

/-- Let `M` and `N` be `3 × 3` matrices with `M` singular, and let `h₁` and `h₂` be vectors. The
tensor with entries `h₁ i * M j o + h₂ i * N j o` has rank at most four, over every field. -/
theorem tensorRank_pencil_le_four_of_det_eq_zero (M N : Matrix (Fin 3) (Fin 3) F) (hM : M.det = 0)
    (h₁ h₂ : Vec m F) :
    tensorRank (fun i j o => h₁ i * M j o + h₂ i * N j o : Tensor m 3 3 F) ≤ 4 := by
  classical
  obtain ⟨k₀, hk₀, hMk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  have hMr := rank_add_one_le_of_mulVec_eq_zero M hk₀ hMk
  have hNw := Matrix.rank_le_width N
  have hpen := tensorRank_pencil_first_le M N h₁ h₂
  by_cases hN : N.det = 0
  · obtain ⟨k₁, hk₁, hNk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hN
    have := rank_add_one_le_of_mulVec_eq_zero N hk₁ hNk
    omega
  by_cases hM1 : M.rank ≤ 1
  · omega
  have hNu : IsUnit N.det := isUnit_iff_ne_zero.mpr hN
  set C := N⁻¹ * M with hC
  have hMC : M = N * C := by
    rw [hC, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hNu, Matrix.one_mul]
  -- a vector orthogonal to `k₀` whose image under the transpose of `C` is nonzero
  obtain ⟨w, hwk, hCw⟩ : ∃ w : Vec 3 F, dot w k₀ = 0 ∧ Cᵀ *ᵥ w ≠ 0 := by
    by_contra! H
    set φ : Matrix (Fin 1) (Fin 3) F := fun _ j => k₀ j with hφ
    have hker : LinearMap.ker φ.mulVecLin ≤ LinearMap.ker Cᵀ.mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      apply H
      have := congrFun hv 0
      simp only [hφ, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [dot, ← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e₁ := LinearMap.finrank_range_add_finrank_ker φ.mulVecLin
    have e₂ := LinearMap.finrank_range_add_finrank_ker Cᵀ.mulVecLin
    have e₃ := Submodule.finrank_mono hker
    have e₄ : φ.rank ≤ 1 := by simpa using Matrix.rank_le_card_height φ
    rw [Module.finrank_fin_fun] at e₁ e₂
    have hCt : Cᵀ.rank ≤ 1 := by
      unfold Matrix.rank at e₄ ⊢
      omega
    rw [Matrix.rank_transpose] at hCt
    have h5 : M.rank ≤ C.rank := by
      rw [hMC]
      exact Matrix.rank_mul_le_right N C
    omega
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hCw (Matrix.mulVec_zero _)
  obtain ⟨z, hz₁, hz₂⟩ := exists_dot_ne_zero_and_dot_ne_zero hw0 hCw
  set c := dot w z with hc
  have hc0 : c ≠ 0 := by
    rw [hc, dot_comm]
    exact hz₁
  set z' := c⁻¹ • z with hz'
  have hwz' : dot w z' = 1 := by
    rw [hz', dot_smul_right, ← hc, inv_mul_cancel₀ hc0]
  set u := M *ᵥ z' with hu
  set E : Matrix (Fin 3) (Fin 3) F := fun j o => u j * w o with hE
  have hEv : ∀ v : Vec 3 F, E *ᵥ v = dot w v • u := by
    intro v
    funext j
    simp only [hE, Matrix.mulVec, dotProduct, dot, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun o _ => by ring
  have hk1 : (M - E) *ᵥ k₀ = 0 := by
    rw [Matrix.sub_mulVec, hMk, hEv, hwk, zero_smul, sub_zero]
  have hk2 : (M - E) *ᵥ z' = 0 := by
    rw [Matrix.sub_mulVec, hEv, hwz', one_smul, ← hu, sub_self]
  have hli : LinearIndependent F ![k₀, z'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := congrArg (dot w) hst
    rw [dot_add_right, dot_smul_right, dot_smul_right, hwk, hwz'] at h
    have ht : t = 0 := by simpa [dot] using h
    rw [ht, zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right hk₀, ht⟩
  have hr1 := rank_add_two_le_of_mulVec_eq_zero (M - E) hli hk1 hk2
  set v := C *ᵥ z' with hv
  have hNv : N *ᵥ v = u := by
    rw [hv, Matrix.mulVec_mulVec, ← hMC]
  have hwv : dot w v ≠ 0 := by
    have e : dot w v = c⁻¹ * dot z (Cᵀ *ᵥ w) := by
      rw [hv, dot_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hz',
        ← dot_eq_dotProduct, dot_smul_right, dot_comm]
    rw [e]
    exact mul_ne_zero (inv_ne_zero hc0) hz₂
  set β := (dot w v)⁻¹ with hβ
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hwv
    exact hwv (by simp [dot])
  have hNE : (N - β • E) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hEv, hNv, smul_smul, hβ,
      inv_mul_cancel₀ hwv, one_smul, sub_self]
  have hr2 := rank_add_one_le_of_mulVec_eq_zero (N - β • E) hv0 hNE
  have hT : (fun i j o => h₁ i * M j o + h₂ i * N j o : Tensor m 3 3 F) =
      (fun i j o => h₁ i * (M - E) j o + h₂ i * (N - β • E) j o : Tensor m 3 3 F) +
        Tensor.pure (h₁ + β • h₂) u w := by
    funext i j o
    simp only [Tensor.pure, Matrix.sub_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [hE]
    ring
  rw [hT]
  have h₃ := tensorRank_pencil_first_le (M - E) (N - β • E) h₁ h₂
  have h₄ := tensorRank_pure_le_one (h₁ + β • h₂) u w
  have h₅ := tensorRank_add_le
    (fun i j o => h₁ i * (M - E) j o + h₂ i * (N - β • E) j o : Tensor m 3 3 F)
    (Tensor.pure (h₁ + β • h₂) u w)
  omega

/-- A pencil of `3 × 3` matrices with a singular member. Let `A` and `B` be `3 × 3` matrices such
that `s • A + t • B` is singular for some coefficients `s` and `t`, not both zero; this member may be
the zero matrix. Let `g₁` and `g₂` be vectors. Then the tensor with entries
`g₁ i * A j o + g₂ i * B j o` has rank at most four, over every field. -/
theorem tensorRank_pencil_le_four (A B : Matrix (Fin 3) (Fin 3) F) (s t : F) (hst : s ≠ 0 ∨ t ≠ 0)
    (hdet : (s • A + t • B).det = 0) (g₁ g₂ : Vec m F) :
    tensorRank (fun i j o => g₁ i * A j o + g₂ i * B j o : Tensor m 3 3 F) ≤ 4 := by
  obtain ⟨s', t', h1⟩ : ∃ s' t' : F, s * t' - t * s' = 1 := by
    rcases hst with hs | ht
    · exact ⟨0, s⁻¹, by rw [mul_inv_cancel₀ hs]; ring⟩
    · exact ⟨-t⁻¹, 0, by rw [mul_neg, mul_inv_cancel₀ ht]; ring⟩
  have hT : (fun i j o => g₁ i * A j o + g₂ i * B j o : Tensor m 3 3 F) =
      fun i j o => (t' * g₁ i - s' * g₂ i) * (s • A + t • B) j o +
        (s * g₂ i - t * g₁ i) * (s' • A + t' • B) j o := by
    funext i j o
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(g₁ i * A j o) - g₂ i * B j o) * h1
  rw [hT]
  exact tensorRank_pencil_le_four_of_det_eq_zero _ _ hdet (fun i => t' * g₁ i - s' * g₂ i)
    (fun i => s * g₂ i - t * g₁ i)

private theorem exists_eq_add_of_dot_eq_zero {q u₁ u₂ y : Vec 3 F} (hq : q ≠ 0)
    (hli : LinearIndependent F ![u₁, u₂]) (h₁ : dot q u₁ = 0) (h₂ : dot q u₂ = 0)
    (hy : dot q y = 0) : ∃ a b : F, y = a • u₁ + b • u₂ := by
  classical
  set φ : Matrix (Fin 1) (Fin 3) F := fun _ j => q j with hφ
  have hmem : ∀ v, v ∈ LinearMap.ker φ.mulVecLin ↔ dot q v = 0 := by
    intro v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      have := congrFun h 0
      simpa [hφ, Matrix.mulVec, dotProduct, dot] using this
    · intro h
      funext i
      simpa [hφ, Matrix.mulVec, dotProduct, dot] using h
  have hle : Submodule.span F (Set.range ![u₁, u₂]) ≤ LinearMap.ker φ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (hmem _).mpr h₁
    · exact (hmem _).mpr h₂
  have hfin : Module.finrank F (LinearMap.ker φ.mulVecLin) ≤ 2 := by
    have e₁ := LinearMap.finrank_range_add_finrank_ker φ.mulVecLin
    rw [Module.finrank_fin_fun] at e₁
    obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
      by_contra! H
      exact hq (funext H)
    have hpos : 0 < Module.finrank F (LinearMap.range φ.mulVecLin) := by
      refine Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨φ.mulVecLin (Pi.single i 1), LinearMap.mem_range_self _ _⟩, ?_⟩
      intro h
      have h' : φ.mulVecLin (Pi.single i 1) = 0 := congrArg Subtype.val h
      have h'' := congrFun h' 0
      rw [Matrix.mulVecLin_apply] at h''
      simp [hφ, Matrix.mulVec, dotProduct, Pi.single_apply] at h''
      exact hi h''
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact hfin)
  have hyspan : y ∈ Submodule.span F (Set.range ![u₁, u₂]) := by
    rw [heq]
    exact (hmem y).mpr hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hyspan
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Fin.sum_univ_two]
  simp

private theorem dot_mulVec_transpose (γ q : Vec 3 F) (C : Matrix (Fin 3) (Fin 3) F) :
    dot γ (Cᵀ *ᵥ q) = dot q (C *ᵥ γ) := by
  rw [dot_eq_dotProduct, dot_eq_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm]

private theorem tensorRank_le_five_of_slice_rank_one_aux (Y : Tensor 3 3 3 F) (β p q : Vec 3 F)
    (hβ : β 0 ≠ 0) (hE : ∀ j o, ∑ i, β i * Y i j o = p j * q o) (hp : p ≠ 0) (hq : q ≠ 0) :
    tensorRank Y ≤ 5 := by
  classical
  set E : Matrix (Fin 3) (Fin 3) F := fun j o => p j * q o with hEdef
  set Y₁ : Matrix (Fin 3) (Fin 3) F := fun j o => Y 1 j o with hY₁def
  set Y₂ : Matrix (Fin 3) (Fin 3) F := fun j o => Y 2 j o with hY₂def
  set f₀ : Vec 3 F := (β 0)⁻¹ • Pi.single 0 1 with hf₀
  set f₁ : Vec 3 F := Pi.single 1 1 - (β 1 / β 0) • Pi.single 0 1 with hf₁
  set f₂ : Vec 3 F := Pi.single 2 1 - (β 2 / β 0) • Pi.single 0 1 with hf₂
  have hEv : ∀ x : Vec 3 F, E *ᵥ x = dot q x • p := by
    intro x
    funext j
    simp only [hEdef, Matrix.mulVec, dotProduct, dot, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun o _ => by ring
  have hY0 : ∀ j o, Y 0 j o = (β 0)⁻¹ * (p j * q o - β 1 * Y 1 j o - β 2 * Y 2 j o) := by
    intro j o
    have h := hE j o
    simp only [Fin.sum_univ_three] at h
    field_simp
    linear_combination h
  have hdec : ∀ a b : F, Y = Tensor.pure (f₀ - a • f₁ - b • f₂) p q +
      (fun i j o => f₁ i * (Y₁ + a • E) j o + f₂ i * (Y₂ + b • E) j o : Tensor 3 3 3 F) := by
    intro a b
    funext i j o
    simp only [Pi.add_apply, Tensor.pure, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.smul_apply, hf₀, hf₁, hf₂]
    simp only [hY₁def, hY₂def, hEdef]
    fin_cases i
    · simp only [Fin.zero_eta, Pi.single_apply, ite_true, Fin.reduceEq, ite_false]
      rw [hY0]
      field_simp
      ring
    · simp
      ring
    · simp
      ring
  by_cases hsing : ∃ a b s t : F, (s ≠ 0 ∨ t ≠ 0) ∧
      (s • (Y₁ + a • E) + t • (Y₂ + b • E)).det = 0
  · obtain ⟨a, b, s, t, hst, hdet⟩ := hsing
    rw [hdec a b]
    have h1 := tensorRank_pure_le_one (f₀ - a • f₁ - b • f₂) p q
    have h2 := tensorRank_pencil_le_four (Y₁ + a • E) (Y₂ + b • E) s t hst hdet f₁ f₂
    have h3 := tensorRank_add_le (Tensor.pure (f₀ - a • f₁ - b • f₂) p q)
      (fun i j o => f₁ i * (Y₁ + a • E) j o + f₂ i * (Y₂ + b • E) j o : Tensor 3 3 3 F)
    omega
  exfalso
  push Not at hsing
  have h0 : ∀ s t : F, (s ≠ 0 ∨ t ≠ 0) → (s • Y₁ + t • Y₂).det ≠ 0 := by
    intro s t hst
    have := hsing 0 0 s t hst
    simpa using this
  have hν₁ : ∀ ν : F, (Y₁ + ν • E).det ≠ 0 := by
    intro ν
    have := hsing ν 0 1 0 (Or.inl one_ne_zero)
    simpa using this
  have hν₂ : ∀ ν : F, (Y₂ + ν • E).det ≠ 0 := by
    intro ν
    have := hsing 0 ν 0 1 (Or.inr one_ne_zero)
    simpa using this
  have hν₁₂ : ∀ ν : F, (Y₁ + Y₂ + ν • E).det ≠ 0 := by
    intro ν
    have := hsing ν 0 1 1 (Or.inl one_ne_zero)
    have e : (1 : F) • (Y₁ + ν • E) + (1 : F) • (Y₂ + (0 : F) • E) = Y₁ + Y₂ + ν • E := by
      simp only [one_smul, zero_smul, add_zero]
      abel
    rwa [e] at this
  -- a rank-one perturbation of `M` that stays invertible: the vector `M⁻¹ p` is orthogonal to `q`
  have key : ∀ M : Matrix (Fin 3) (Fin 3) F, (∀ ν : F, (M + ν • E).det ≠ 0) →
      ∀ x : Vec 3 F, M *ᵥ x = p → dot q x = 0 := by
    intro M hM x hx
    by_contra hqx
    apply hM (-(dot q x)⁻¹)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      rw [Matrix.mulVec_zero] at hx
      exact hp hx.symm
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, hx, hEv x, smul_smul, neg_mul,
        inv_mul_cancel₀ hqx, neg_one_smul, add_neg_cancel]
  have hY₁ : IsUnit Y₁.det := isUnit_iff_ne_zero.mpr (by simpa using hν₁ 0)
  have hY₂ : IsUnit Y₂.det := isUnit_iff_ne_zero.mpr (by simpa using hν₂ 0)
  have hY₁₂ : IsUnit (Y₁ + Y₂).det := isUnit_iff_ne_zero.mpr (by simpa using hν₁₂ 0)
  set p₂ := Y₁⁻¹ *ᵥ p with hp₂
  set x := Y₂⁻¹ *ᵥ p with hxdef
  set y := (Y₁ + Y₂)⁻¹ *ᵥ p with hydef
  have hY₁p₂ : Y₁ *ᵥ p₂ = p := by
    rw [hp₂, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hY₁, Matrix.one_mulVec]
  have hY₂x : Y₂ *ᵥ x = p := by
    rw [hxdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hY₂, Matrix.one_mulVec]
  have hY₁₂y : (Y₁ + Y₂) *ᵥ y = p := by
    rw [hydef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hY₁₂, Matrix.one_mulVec]
  have hqp₂ := key Y₁ hν₁ p₂ hY₁p₂
  have hqx := key Y₂ hν₂ x hY₂x
  have hqy := key (Y₁ + Y₂) hν₁₂ y hY₁₂y
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at hY₂x
    exact hp hY₂x.symm
  have hinj : ∀ v : Vec 3 F, Y₁ *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hv0
    exact (isUnit_iff_ne_zero.mp hY₁) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hv⟩)
  by_cases hli : LinearIndependent F ![x, p₂]
  · obtain ⟨c₁, c₂, hyc⟩ := exists_eq_add_of_dot_eq_zero hq hli hqx hqp₂ hqy
    have hrel : c₁ • (Y₁ *ᵥ x) + c₂ • (Y₂ *ᵥ p₂) = (1 - c₁ - c₂) • p := by
      have h := hY₁₂y
      rw [hyc, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hY₂x, hY₁p₂] at h
      linear_combination (norm := module) h
    by_cases hc₂ : c₂ = 0
    · rw [hc₂, zero_smul, add_zero, sub_zero] at hrel
      have h := hinj (c₁ • x + (-(1 - c₁)) • p₂) (by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hY₁p₂, hrel]
        module)
      obtain ⟨h1, h2⟩ := (LinearIndependent.pair_iff.mp hli) _ _ h
      rw [h1] at h2
      simp at h2
    · set C := Y₁⁻¹ * Y₂ with hC
      have hCx : C *ᵥ x = p₂ := by
        rw [hC, ← Matrix.mulVec_mulVec, hY₂x]
      have hCp₂ : C *ᵥ p₂ = c₂⁻¹ • ((1 - c₁ - c₂) • p₂ - c₁ • x) := by
        have e1 : Y₁ *ᵥ (C *ᵥ p₂) = Y₂ *ᵥ p₂ := by
          rw [Matrix.mulVec_mulVec, hC, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hY₁,
            Matrix.one_mul]
        have e2 : Y₁ *ᵥ (c₂⁻¹ • ((1 - c₁ - c₂) • p₂ - c₁ • x)) = Y₂ *ᵥ p₂ := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hY₁p₂]
          have e3 : c₂ • (Y₂ *ᵥ p₂) = (1 - c₁ - c₂) • p - c₁ • (Y₁ *ᵥ x) := by
            linear_combination (norm := module) hrel
          rw [← e3, smul_smul, inv_mul_cancel₀ hc₂, one_smul]
        have h := hinj (C *ᵥ p₂ - c₂⁻¹ • ((1 - c₁ - c₂) • p₂ - c₁ • x)) (by
          rw [Matrix.mulVec_sub, e1, e2, sub_self])
        exact sub_eq_zero.mp h
      have horth : ∀ γ : Vec 3 F, dot γ q = 0 → dot γ (Cᵀ *ᵥ q) = 0 := by
        intro γ hγ
        obtain ⟨d₁, d₂, hd⟩ := exists_eq_add_of_dot_eq_zero hq hli hqx hqp₂ (by rwa [dot_comm])
        have e : C *ᵥ γ = (d₁ + d₂ * c₂⁻¹ * (1 - c₁ - c₂)) • p₂ + (-(d₂ * c₂⁻¹ * c₁)) • x := by
          rw [hd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hCx, hCp₂]
          module
        rw [dot_mulVec_transpose, e, dot_add_right, dot_smul_right, dot_smul_right, hqp₂, hqx,
          mul_zero, mul_zero, add_zero]
      obtain ⟨l, hl⟩ := exists_eq_mul_of_dot_eq_zero horth
      apply h0 (-l) 1 (Or.inr one_ne_zero)
      apply Matrix.exists_vecMul_eq_zero_iff.mp
      refine ⟨q ᵥ* Y₁⁻¹, ?_, ?_⟩
      · intro h
        apply hq
        have := congrArg (· ᵥ* Y₁) h
        simpa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hY₁] using this
      · rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_vecMul,
          Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hY₁, Matrix.vecMul_one, ← hC,
          ← Matrix.mulVec_transpose]
        funext o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl o, Pi.zero_apply]
        ring
  · rw [LinearIndependent.pair_iff' hx0] at hli
    push Not at hli
    obtain ⟨a, ha⟩ := hli
    apply h0 (-a) 1 (Or.inr one_ne_zero)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, hx0, ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_smul, hY₂x]
    have e : a • (Y₁ *ᵥ x) = p := by
      rw [← Matrix.mulVec_smul, ha, hY₁p₂]
    rw [neg_smul, e, neg_add_cancel]

/-- Let `Y` be a tensor of format `3 × 3 × 3` such that some combination `∑ i, β i • Y i` of its
first-mode slices is a nonzero matrix `p ⊗ q` of rank one. Then the rank of `Y` is at most five,
over every field. -/
theorem tensorRank_le_five_of_slice_rank_one (Y : Tensor 3 3 3 F) (β p q : Vec 3 F)
    (hE : ∀ j o, ∑ i, β i * Y i j o = p j * q o) (hne : ∃ j o, p j * q o ≠ 0) :
    tensorRank Y ≤ 5 := by
  classical
  obtain ⟨j₀, o₀, h₀⟩ := hne
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h₀
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h₀
  obtain ⟨i₀, hi₀⟩ : ∃ i, β i ≠ 0 := by
    by_contra! H
    apply h₀
    rw [← hE]
    simp [H]
  set σ := Equiv.swap (0 : Fin 3) i₀ with hσ
  have h := tensorRank_le_five_of_slice_rank_one_aux
    (Y.reindex σ (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3))) (β ∘ σ) p q
    (by simpa [hσ] using hi₀) (fun j o => by
      rw [← hE j o]
      exact Equiv.sum_comp σ (fun i => β i * Y i j o)) hp hq
  rwa [tensorRank_reindex_eq] at h

/-! Projection inequalities with more vanishing products. -/

/-- The projection inequality with a general kernel. Let `D` be a decomposition of length `r` of
`T ⊕ T'` with terms `a t ⊗ b t ⊗ c t`, let `V` be the span of the matrices `a t ⊗ b t`, and let `E`
be the span of the second-block parts of the vectors `a t` over the terms whose vector `b t` has a
nonzero first-block part. Let `W` be a subspace of `V` whose matrices vanish on the first block of
the second mode. Then `R(T) + dim E + dim W ≤ r`. -/
theorem tensorRank_add_finrank_add_finrank_le_of_le_ker (T : Tensor m n k F)
    (T' : Tensor m' n' k' F) {r : ℕ} (D : Decomposition (T.directSum T') r)
    (W : Submodule F (Fin (m + m') × Fin (n + n') → F))
    (hWV : W ≤ Submodule.span F (Set.range fun t (p : Fin (m + m') × Fin (n + n')) =>
      D.a t p.1 * D.b t p.2))
    (hWker : ∀ x ∈ W, ∀ i j, x (i, Fin.castAdd n' j) = 0) :
    tensorRank T + Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) + Module.finrank F W ≤ r := by
  classical
  let v : Fin r → (Fin (m + m') × Fin (n + n') → F) := fun t p => D.a t p.1 * D.b t p.2
  let w : Fin r → (Fin (m + m') × Fin n → F) := fun t p => D.a t p.1 * D.b t (Fin.castAdd n' p.2)
  let pr : (Fin (m + m') × Fin (n + n') → F) →ₗ[F] (Fin (m + m') × Fin n → F) :=
    LinearMap.funLeft F F (fun p : Fin (m + m') × Fin n => (p.1, Fin.castAdd n' p.2))
  set V := Submodule.span F (Set.range v) with hV
  set U := Submodule.span F (Set.range w) with hU
  have hUV : V.map pr = U := by
    rw [hV, Submodule.map_span, ← Set.range_comp]
    rfl
  have hWker' : W ≤ LinearMap.ker pr := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext p
    exact hWker x hx p.1 p.2
  have hdim : Module.finrank F U + Module.finrank F W ≤ r := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (pr.domRestrict V)
    rw [LinearMap.range_domRestrict, hUV] at h₁
    have h₂ : Module.finrank F W ≤ Module.finrank F (LinearMap.ker (pr.domRestrict V)) := by
      rw [← (Submodule.comapSubtypeEquivOfLe hWV).finrank_eq]
      apply Submodule.finrank_mono
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      exact hWker' hx
    have h₃ : Module.finrank F V ≤ r := by
      simpa [Set.finrank] using finrank_range_le_card (R := F) v
    omega
  -- a basis of `U` among the vectors `w t`
  obtain ⟨κ, τ, hτ, hsp, hli⟩ := exists_linearIndependent' F w
  have : Finite κ := Finite.of_injective τ hτ
  let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = Module.finrank F U := by
    rw [← finrank_span_eq_card hli, hsp]
  have hmem : ∀ t, w t ∈ Submodule.span F (Set.range (w ∘ τ)) := by
    intro t
    rw [hsp]
    exact Submodule.subset_span ⟨t, rfl⟩
  choose coef hcoef using fun t => (Submodule.mem_span_range_iff_exists_fun F).mp (hmem t)
  have hcoef' : ∀ t p, w t p = ∑ s, coef t s * w (τ s) p := by
    intro t p
    have := congrFun (hcoef t) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
    exact this.symm
  -- the restriction of the direct sum to the first block of the second mode
  set Xb : Tensor (m + m') n (k + k') F := (T.directSum T').reindex id (Fin.castAdd n') id
    with hXb
  have hXbsum : Xb = ∑ s, Tensor.pure (D.a (τ s)) (fun j => D.b (τ s) (Fin.castAdd n' j))
      (fun o => ∑ t, coef t s * D.c t o) := by
    funext p j o
    have h₁ : Xb p j o = ∑ t, w t (p, j) * D.c t o := by
      simp only [hXb, Tensor.reindex, id, D.coefficients, w]
    rw [h₁, Finset.sum_congr rfl fun t _ => by rw [hcoef' t (p, j)]]
    simp only [Finset.sum_mul, Finset.sum_apply, Tensor.pure, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [w]
    ring
  obtain ⟨P, hP, hPr⟩ := exists_blockSubstitution_of_sum Xb _ _ _ hXbsum
  have hspan : Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
      {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0}) ≤
        Submodule.span F (Set.range fun s i => D.a (τ s) (Fin.natAdd m i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j, D.b t (Fin.castAdd n' j) ≠ 0 := by
      by_contra! H
      exact ht (funext H)
    have key : (fun i => D.a t (Fin.natAdd m i)) = ∑ s, (coef t s * D.b (τ s) (Fin.castAdd n' j₀) /
        D.b t (Fin.castAdd n' j₀)) • fun i => D.a (τ s) (Fin.natAdd m i) := by
      funext i
      have h := hcoef' t (Fin.natAdd m i, j₀)
      simp only [w] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ s, coef t s * D.b (τ s) (Fin.castAdd n' j₀) / D.b t (Fin.castAdd n' j₀) *
          D.a (τ s) (Fin.natAdd m i)) = (∑ s, coef t s * (D.a (τ s) (Fin.natAdd m i) *
            D.b (τ s) (Fin.castAdd n' j₀))) / D.b t (Fin.castAdd n' j₀) by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring]
      rw [← h, mul_div_assoc, div_self hj₀, mul_one]
    show (fun i => D.a t (Fin.natAdd m i)) ∈ Submodule.span F _
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hfin := Submodule.finrank_mono hspan
  have hT : (Tensor.mapFirst P Xb).reindex id id (Fin.castAdd k') = T := by
    funext i j o
    simp [Tensor.reindex, Tensor.mapFirst, Fin.sum_univ_add, hP, hXb, Tensor.directSum]
  have hTle := tensorRank_reindex_le (Tensor.mapFirst P Xb) id id (Fin.castAdd k')
  rw [hT] at hTle
  rw [hκ] at hPr
  omega

/-- The projection inequality plus one. Let `D` be a decomposition of length `r` of `T ⊕ T'` with
terms `a t ⊗ b t ⊗ c t`, and let `E` be the span of the second-block parts of the vectors `a t`
over the terms whose vector `b t` has a nonzero first-block part. Suppose that no combination of the
third-mode slices of `T'` is a nonzero matrix of rank one, and that the first flattening of `T'` has
rank greater than `dim E`. Then `R(T) + dim E + ρ₃ + 1 ≤ r`, where `ρ₃` is the rank of the third
flattening of `T'`. -/
theorem tensorRank_add_finrank_add_rank_flatThird_add_one_le (T : Tensor m n k F)
    (T' : Tensor m' n' k' F) {X : Tensor (m + m') (n + n') (k + k') F}
    (hX : X = T.directSum T') {r : ℕ} (D : Decomposition X r)
    (hR1 : ∀ (γ : Vec k' F) (u : Vec m' F) (v : Vec n' F),
      (∀ i j, ∑ o, γ o * T' i j o = u i * v j) → ∀ i j, u i * v j = 0)
    (hlt : Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) < T'.flatFirst.rank) :
    tensorRank T + Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) + (T'.flatThird.rank + 1) ≤ r := by
  classical
  subst hX
  set L := Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
    {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0}) with hL
  let v : Fin r → (Fin (m + m') × Fin (n + n') → F) := fun t p => D.a t p.1 * D.b t p.2
  set V := Submodule.span F (Set.range v) with hV
  let sl : Fin k' → (Fin (m + m') × Fin (n + n') → F) :=
    fun o p => T.directSum T' p.1 p.2 (Fin.natAdd k o)
  set S := Submodule.span F (Set.range sl) with hS
  have hslV : ∀ o, sl o ∈ V := by
    intro o
    have e : sl o = ∑ t, D.c t (Fin.natAdd k o) • v t := by
      funext p
      simp only [sl, v, D.coefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hSV : S ≤ V := Submodule.span_le.mpr (by rintro _ ⟨o, rfl⟩; exact hslV o)
  -- the evaluations at entries outside the corner of the second blocks vanish on `S`
  have hSker : ∀ x ∈ S, ∀ i j, x (i, Fin.castAdd n' j) = 0 := by
    intro x hx i j
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    rw [← hγ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sl]
    refine Finset.sum_eq_zero fun o _ => ?_
    induction i using Fin.addCases <;> simp [Tensor.directSum]
  have hSrank : T'.flatThird.rank ≤ Module.finrank F S := by
    let ρ : (Fin (m + m') × Fin (n + n') → F) →ₗ[F] (Fin m' × Fin n' → F) :=
      LinearMap.funLeft F F (fun q : Fin m' × Fin n' => (Fin.natAdd m q.1, Fin.natAdd n q.2))
    have hrow : Set.range T'.flatThird.row = ρ '' Set.range sl := by
      rw [← Set.range_comp]
      congr 1
      funext o q
      simp [ρ, sl, LinearMap.funLeft_apply, Matrix.row, Tensor.flatThird, Tensor.flatFirst,
        Tensor.cycle]
    rw [Matrix.rank_eq_finrank_span_row, hrow, ← Submodule.map_span]
    exact Submodule.finrank_map_le ρ S
  by_cases hcase : ∃ t, (fun j => D.b t (Fin.castAdd n' j)) = 0 ∧ v t ∉ S
  · obtain ⟨t₀, hb₀, hv₀⟩ := hcase
    set W := S ⊔ Submodule.span F {v t₀} with hW
    have hWV : W ≤ V :=
      sup_le hSV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨t₀, rfl⟩)))
    have hWker : ∀ x ∈ W, ∀ i j, x (i, Fin.castAdd n' j) = 0 := by
      intro x hx i j
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have e := congrFun hb₀ j
      simp only [Pi.zero_apply] at e
      simp [hSker y hy i j, v, e]
    have hv0 : v t₀ ≠ 0 := fun h => hv₀ (h ▸ S.zero_mem)
    have hWdim : Module.finrank F W = Module.finrank F S + 1 := by
      have hdisj : S ⊓ Submodule.span F {v t₀} = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨hxS, hxv⟩ := Submodule.mem_inf.mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((S.smul_mem_iff hc).mp hxS) hv₀
      have h := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F {v t₀})
      rw [hdisj, finrank_bot, finrank_span_singleton hv0] at h
      omega
    have h : tensorRank T + Module.finrank F L + Module.finrank F W ≤ r :=
      tensorRank_add_finrank_add_finrank_le_of_le_ker T T' D W hWV hWker
    omega
  · push Not at hcase
    exfalso
    -- every term whose second factor misses the first block vanishes on the second blocks
    have hzero : ∀ t, (fun j => D.b t (Fin.castAdd n' j)) = 0 →
        ∀ i j, D.a t (Fin.natAdd m i) * D.b t (Fin.natAdd n j) = 0 := by
      intro t hb
      obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hcase t hb)
      apply hR1 γ
      intro i j
      have := congrFun hγ (Fin.natAdd m i, Fin.natAdd n j)
      simpa [sl, v, Finset.sum_apply] using this
    -- a decomposition of `T'` whose first factors lie in `L`
    let D' : Decomposition T' r :=
      { a := fun t i =>
          if (fun j => D.b t (Fin.castAdd n' j)) = 0 then 0 else D.a t (Fin.natAdd m i)
        b := fun t j => D.b t (Fin.natAdd n j)
        c := fun t o => D.c t (Fin.natAdd k o)
        coefficients := fun i j o => by
          have e := D.coefficients (Fin.natAdd m i) (Fin.natAdd n j) (Fin.natAdd k o)
          rw [Tensor.directSum_right] at e
          rw [e]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with hb
          · rw [hzero t hb i j, zero_mul, zero_mul, zero_mul]
          · rfl }
    have hrange : Submodule.span F (Set.range D'.a) ≤ L := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      by_cases hb : (fun j => D.b t (Fin.castAdd n' j)) = 0
      · have e : D'.a t = 0 := by
          funext i
          simp [D', hb]
        rw [e]
        exact L.zero_mem
      · have e : D'.a t = fun i => D.a t (Fin.natAdd m i) := by
          funext i
          simp [D', hb]
        rw [e]
        exact Submodule.subset_span ⟨t, hb, rfl⟩
    have hrank : T'.flatFirst.rank ≤ Module.finrank F L := by
      unfold Matrix.rank
      exact Submodule.finrank_mono ((range_flatFirst_le_span D').trans hrange)
    omega

/-! Summands of rank six. -/

/-- Let `T'` be a tensor of rank at most six whose three flattenings do not all have rank three.
Then the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every
field. -/
theorem tensorRank_directSum_of_tensorRank_le_six_of_not_rank_flat_eq_three (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ 6)
    (h₃ : ¬ (T'.flatFirst.rank = 3 ∧ T'.flatSecond.rank = 3 ∧ T'.flatThird.rank = 3)) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases Nat.lt_or_ge (tensorRank T') 6 with hlt | hge
  · exact tensorRank_directSum_of_tensorRank_le_five T (by omega)
  by_cases hbig : 4 ≤ T'.flatFirst.rank ∨ 4 ≤ T'.flatSecond.rank ∨ 4 ≤ T'.flatThird.rank
  · apply tensorRank_directSum_of_tensorRank_le_rank_flat_add_two_one_mode T
    omega
  push Not at hbig
  obtain ⟨b₁, b₂, b₃⟩ := hbig
  exfalso
  have hsmall : T'.flatFirst.rank ≤ 2 ∨ T'.flatSecond.rank ≤ 2 ∨ T'.flatThird.rank ≤ 2 := by
    omega
  rcases hsmall with s | s | s
  · have := tensorRank_le_five_of_rank_flat_le (T' := T'.cycle) (by exact Nat.lt_succ_iff.mp b₂)
      (by exact Nat.lt_succ_iff.mp b₃) (by exact s)
    rw [tensorRank_cycle] at this
    omega
  · have := tensorRank_le_five_of_rank_flat_le (T' := T'.cycle.cycle)
      (by exact Nat.lt_succ_iff.mp b₃) (by exact Nat.lt_succ_iff.mp b₁) (by exact s)
    rw [tensorRank_cycle, tensorRank_cycle] at this
    omega
  · have := tensorRank_le_five_of_rank_flat_le (T' := T') (Nat.lt_succ_iff.mp b₁)
      (Nat.lt_succ_iff.mp b₂) s
    omega

/-- After cycling the modes and exchanging the first two, the first flattening has the rank of
the third flattening of the original tensor. -/
theorem rank_flatFirst_cycle_swap (T : Tensor m n k F) :
    T.cycle.swap.flatFirst.rank = T.flatThird.rank := by
  rw [show T.cycle.swap.flatFirst =
      T.flatThird.submatrix (Equiv.refl _) (Equiv.prodComm _ _) from by ext o p; rfl,
    Matrix.rank_submatrix]

/-- Let `Y` be a tensor of format `3 × 3 × 3` and rank at most six. Then the rank of `T ⊕ Y` is the
rank of `T` plus the rank of `Y`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_six_of_three_three_three (T : Tensor m n k F)
    {Y : Tensor 3 3 3 F} (h : tensorRank Y ≤ 6) :
    tensorRank (T.directSum Y) = tensorRank T + tensorRank Y := by
  classical
  by_cases h₃ : Y.flatFirst.rank = 3 ∧ Y.flatSecond.rank = 3 ∧ Y.flatThird.rank = 3
  swap
  · exact tensorRank_directSum_of_tensorRank_le_six_of_not_rank_flat_eq_three T h h₃
  rcases Nat.lt_or_ge (tensorRank Y) 6 with hlt6 | hge
  · exact tensorRank_directSum_of_tensorRank_le_five T (by omega)
  obtain ⟨ρ₁, ρ₂, ρ₃⟩ := h₃
  apply le_antisymm (tensorRank_directSum_le T Y)
  by_contra hlt
  push Not at hlt
  obtain ⟨D⟩ := hasDecomposition_tensorRank (T.directSum Y)
  set r := tensorRank (T.directSum Y) with hr
  -- no combination of the first-mode slices of `Y` is a nonzero matrix of rank one
  have hR1 : ∀ (γ u v : Vec 3 F), (∀ j o, ∑ i, γ i * Y i j o = u j * v o) →
      ∀ j o, u j * v o = 0 := by
    intro γ u v hγ
    by_contra! hne
    have := tensorRank_le_five_of_slice_rank_one Y γ u v hγ hne
    omega
  set LBC := Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
    {t | (fun o => D.c t (Fin.castAdd 3 o)) ≠ 0}) with hLBC
  set LCB := Submodule.span F ((fun t o => D.c t (Fin.natAdd k o)) ''
    {t | (fun j => D.b t (Fin.castAdd 3 j)) ≠ 0}) with hLCB
  have kBC : tensorRank T + Module.finrank F LBC + Y.flatFirst.rank ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_le T.cycle Y.cycle
      (Tensor.directSum_cycle T Y) D.cycle
    rw [tensorRank_cycle] at this
    exact this
  have kCB : tensorRank T + Module.finrank F LCB + Y.flatFirst.rank ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_le T.cycle.swap Y.cycle.swap
      (by rw [Tensor.directSum_cycle, Tensor.directSum_swap]) D.cycle.swap
    rw [tensorRank_swap, tensorRank_cycle, rank_flatThird_swap] at this
    exact this
  have sBC : tensorRank T + Module.finrank F LBC + (Y.flatFirst.rank + 1) ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_add_one_le T.cycle Y.cycle
      (Tensor.directSum_cycle T Y) D.cycle (fun γ u v hγ => hR1 γ u v hγ)
      (show Module.finrank F LBC < Y.flatSecond.rank by omega)
    rw [tensorRank_cycle] at this
    exact this
  have sCB : tensorRank T + Module.finrank F LCB + (Y.flatFirst.rank + 1) ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_add_one_le T.cycle.swap Y.cycle.swap
      (by rw [Tensor.directSum_cycle, Tensor.directSum_swap]) D.cycle.swap
      (fun γ u v hγ i j => by
        have := hR1 γ v u (fun j o => by rw [mul_comm]; exact hγ o j) j i
        rwa [mul_comm] at this)
      (show Module.finrank F LCB < Y.cycle.swap.flatFirst.rank by
        rw [rank_flatFirst_cycle_swap]
        omega)
    rw [tensorRank_swap, tensorRank_cycle, rank_flatThird_swap] at this
    exact this
  have eBC : Module.finrank F LBC ≤ 1 := by omega
  have eCB : Module.finrank F LCB ≤ 1 := by omega
  obtain ⟨x, hx⟩ := exists_forall_eq_smul_of_finrank_le_one' eBC
  obtain ⟨y, hy⟩ := exists_forall_eq_smul_of_finrank_le_one' eCB
  have := tensorRank_add_tensorRank_le_of_hook T Y D x y
    (fun t ht => hx _ (Submodule.subset_span ⟨t, ht, rfl⟩))
    (fun t ht => hy _ (Submodule.subset_span ⟨t, ht, rfl⟩))
  omega

/-- Let `T'` be a tensor of rank at most six. Then the rank of `T ⊕ T'` is the rank of `T` plus the
rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_six (T : Tensor m n k F) {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ 6) : tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  by_cases h₃ : T'.flatFirst.rank = 3 ∧ T'.flatSecond.rank = 3 ∧ T'.flatThird.rank = 3
  · obtain ⟨Y, hY⟩ := exists_equivalent_of_rank_flat T' h₃.1 h₃.2.1 h₃.2.2
    have e₁ := hY.tensorRank_eq
    have e₂ := Equivalent.tensorRank_directSum
      (⟨IsRestriction.refl T, IsRestriction.refl T⟩ : Equivalent T T) hY
    rw [e₂, e₁]
    exact tensorRank_directSum_of_tensorRank_le_six_of_three_three_three T (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_six_of_not_rank_flat_eq_three T h h₃

/-- Let `T` be a tensor of rank at most six. Then the rank of `T ⊕ T'` is the rank of `T` plus the
rank of `T'`, for every tensor `T'` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_six_left {T : Tensor m n k F}
    (T' : Tensor m' n' k' F) (h : tensorRank T ≤ 6) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rw [← tensorRank_directSum_comm, tensorRank_directSum_of_tensorRank_le_six T' h, add_comm]

/-- Additivity holds over every field whenever one of the two summands has rank at most six. If the
smaller of the ranks of `T` and `T'` is at most six, then the rank of `T ⊕ T'` is the rank of `T`
plus the rank of `T'`. -/
theorem tensorRank_directSum_of_min_le_six (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (h : min (tensorRank T) (tensorRank T') ≤ 6) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases le_total (tensorRank T) (tensorRank T') with hle | hle
  · exact tensorRank_directSum_of_tensorRank_le_six_left T' (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_six T (by omega)

end Field

end OpenTanuki
