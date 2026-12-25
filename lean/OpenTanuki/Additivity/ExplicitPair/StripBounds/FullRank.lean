import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairSpan
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Strip bounds: generic raw pairs and the full-rank branch of the pair test

Let `x_h ∈ L^N` and `y_h ∈ L^M`, `h < q`, have coordinates that are algebraically independent
over a subfield `K`. Then their products `x_h y_hᵀ` span a space of dimension `min(q, NM)`
(`pairRank_eq_min`). Indeed, for `q ≤ NM` choose distinct positions `π(h)` in the `N × M` grid.
The `q × q` matrix of the entries of the products at these positions has a determinant that is
the value of a polynomial over `K`. That polynomial is `1` at the point where `x_h` and `y_h` are
the coordinate vectors of the two parts of `π(h)`, so it is not zero, and neither is its value
at independent coordinates.

Let `P` and `Q` be matrices of sizes `a × N` and `b × M` of full row rank. The map `M ↦ P M Qᵀ`
is onto, with a kernel of dimension `NM - ab`, so projecting loses at most `NM - ab` of the pair
rank (`pairRank_le_add`). Two consequences concern the pair test of
`ProfileChecks/PairTests.lean` with raw widths `N` and `M` and output widths `a` and `b`.

* If `NM ≤ q`, the projected pair rank is `ab`. The ordinary pair test returns `ab` in this case,
  so it is a lower bound (`ordinary_le_pairRank_of_le`).
* If `q ≤ NM`, the projected pair rank is at least `ab + q - NM`, the second starting value of
  the trials of the pair test (`mul_add_sub_le_pairRank`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L] {a b : ℕ}

/-- Generic raw products are independent. Let the coordinates of `x_h ∈ L^N` and `y_h ∈ L^M`
be algebraically independent over `K`, and let `q ≤ N M`. Then the `q` products `x_h y_hᵀ` are
linearly independent. -/
theorem linearIndependent_vecMulVec {K : Type*} [Field K] [Algebra K L] {q N M : ℕ}
    (x : Fin q → Fin N → L) (y : Fin q → Fin M → L)
    (hind : AlgebraicIndependent K
      fun c : Fin q × (Fin N ⊕ Fin M) => Sum.elim (x c.1) (y c.1) c.2)
    (hq : q ≤ N * M) : LinearIndependent L fun h => vecMulVec (x h) (y h) := by
  classical
  obtain ⟨π, hπ⟩ : ∃ π : Fin q ↪ Fin N × Fin M, True := by
    have : Fintype.card (Fin q) ≤ Fintype.card (Fin N × Fin M) := by simpa using hq
    exact ⟨(Function.Embedding.nonempty_of_card_le this).some, trivial⟩
  clear hπ
  let σ := Fin q × (Fin N ⊕ Fin M)
  let Cp : Matrix (Fin q) (Fin q) (MvPolynomial σ K) := Matrix.of fun h h' =>
    MvPolynomial.X (h, Sum.inl (π h').1) * MvPolynomial.X (h, Sum.inr (π h').2)
  let u : σ → L := fun c => Sum.elim (x c.1) (y c.1) c.2
  have hC : Cp.map (MvPolynomial.aeval u) = Matrix.of fun h h' => x h (π h').1 * y h (π h').2 := by
    ext h h'
    simp [Cp, u]
  have hdetp : Cp.det ≠ 0 := by
    intro h0
    let z : σ → K := fun c => Sum.elim (fun i => if i = (π c.1).1 then 1 else 0)
      (fun j => if j = (π c.1).2 then 1 else 0) c.2
    have hz : Cp.map (MvPolynomial.eval z) = 1 := by
      ext h h'
      simp only [Cp, Matrix.map_apply, Matrix.of_apply, map_mul, MvPolynomial.eval_X, z,
        Sum.elim_inl, Sum.elim_inr, Matrix.one_apply]
      by_cases hh : h = h'
      · subst hh
        simp
      · have : π h' ≠ π h := fun e => hh (π.injective e).symm
        have : (π h').1 ≠ (π h).1 ∨ (π h').2 ≠ (π h).2 := by
          by_contra hc
          push Not at hc
          exact this (Prod.ext hc.1 hc.2)
        rcases this with h1 | h1 <;> simp [h1, hh]
    have := congrArg (MvPolynomial.eval z) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hz, Matrix.det_one, map_zero] at this
    exact one_ne_zero this
  have hdet : (Matrix.of fun h h' => x h (π h').1 * y h (π h').2).det ≠ 0 := by
    intro h0
    apply hdetp
    apply hind
    rw [map_zero, ← h0, AlgHom.map_det, AlgHom.mapMatrix_apply, hC]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hv : c ᵥ* (Matrix.of fun h h' => x h (π h').1 * y h (π h').2) = 0 := by
    funext h'
    have := congrFun (congrFun hc (π h').1) (π h').2
    simpa [Matrix.vecMul, dotProduct, Matrix.sum_apply, vecMulVec_apply, mul_assoc] using this
  exact fun h => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hv) h


/-- The pair rank of generic raw pairs. If the coordinates of `x_h ∈ L^N` and `y_h ∈ L^M`,
`h < q`, are algebraically independent over a subfield, their pair rank is `min(q, NM)`. -/
theorem pairRank_eq_min {K : Type*} [Field K] [Algebra K L] {q N M : ℕ}
    (x : Fin q → Fin N → L) (y : Fin q → Fin M → L)
    (hind : AlgebraicIndependent K
      fun c : Fin q × (Fin N ⊕ Fin M) => Sum.elim (x c.1) (y c.1) c.2) :
    pairRank x y = min q (N * M) := by
  classical
  rcases le_total q (N * M) with hq | hq
  · rw [min_eq_left hq, pairRank, pairSpan, finrank_span_eq_card
      (linearIndependent_vecMulVec x y hind hq), Fintype.card_fin]
  · rw [min_eq_right hq]
    refine le_antisymm (pairRank_le_mul x y) ?_
    obtain ⟨ι⟩ : Nonempty (Fin (N * M) ↪ Fin q) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hq)
    have hf : Function.Injective fun c : Fin (N * M) × (Fin N ⊕ Fin M) =>
        ((ι c.1, c.2) : Fin q × (Fin N ⊕ Fin M)) := fun c c' e =>
      Prod.ext (ι.injective (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
    have hind' := hind.comp _ hf
    have hli := linearIndependent_vecMulVec (fun h => x (ι h)) (fun h => y (ι h)) hind' le_rfl
    have := finrank_span_eq_card hli
    rw [Fintype.card_fin] at this
    rw [← this, pairRank, pairSpan]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨h, rfl⟩
    exact ⟨ι h, rfl⟩

/-- A matrix of size `a × N` and rank at least `a` has a right inverse. -/
theorem exists_mul_eq_one {N : ℕ} (P : Matrix (Fin a) (Fin N) L) (hP : a ≤ P.rank) :
    ∃ R : Matrix (Fin N) (Fin a) L, P * R = 1 := by
  have hsurj : Function.Surjective P.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm (P.rank_le_height.trans (by simp)) hP
  choose u hu using fun i : Fin a => hsurj (Pi.single i 1)
  refine ⟨Matrix.of fun j i => u i j, ?_⟩
  ext i' i
  have := congrFun (hu i) i'
  simp only [Matrix.mulVec, dotProduct] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, this, Matrix.one_apply, Pi.single_apply]

/-- Projecting by matrices of full row rank loses at most `NM - ab` of the pair rank. Let `P`
and `Q` be matrices of sizes `a × N` and `b × M` and full row rank. Then the pair rank of the
`x_h` and `y_h` is at most the pair rank of the `P x_h` and `Q y_h` plus `NM - ab`. -/
theorem pairRank_le_add {q N M : ℕ} (P : Matrix (Fin a) (Fin N) L) (Q : Matrix (Fin b) (Fin M) L)
    (hP : a ≤ P.rank) (hQ : b ≤ Q.rank) (x : Fin q → Fin N → L) (y : Fin q → Fin M → L) :
    pairRank x y ≤ pairRank (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h) + (N * M - a * b) := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one P hP
  obtain ⟨R', hR'⟩ := exists_mul_eq_one Q hQ
  have hsurj : Function.Surjective (sandwich P Q) := fun M' =>
    ⟨R * M' * R'ᵀ, by
      change P * (R * M' * R'ᵀ) * Qᵀ = M'
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hR', Matrix.transpose_one, Matrix.mul_one]⟩
  have hker : finrank L (LinearMap.ker (sandwich P Q)) = N * M - a * b := by
    have := LinearMap.finrank_range_add_finrank_ker (sandwich P Q)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_matrix,
      Module.finrank_matrix] at this
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at this
    omega
  have h1 := finrank_map_add_finrank_inf_ker (sandwich P Q) (pairSpan x y)
  have h2 := Submodule.finrank_mono (inf_le_right : pairSpan x y ⊓ LinearMap.ker (sandwich P Q) ≤ _)
  rw [pairRank, pairRank, pairSpan_mulVec]
  omega

/-- The last entry of `determinantal n m` is `nm`, the dimension of all `n × m` matrices. -/
theorem determinantal_getLastD (n m : ℕ) : (determinantal n m).getLastD 0 = n * m := by
  rw [determinantal, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
  rcases le_total n m with h | h
  · rw [min_eq_left h, show n + m - n = m by omega]
  · rw [min_eq_right h, show n + m - m = n by omega, mul_comm]

/-- The ordinary pair test returns the full output area when `n m ≤ q`. -/
theorem ordinary_eq_of_le {q n m a b Δ : ℕ} (h : n * m ≤ q) : ordinary q n m a b Δ = a * b := by
  simp only [ordinary, pairTest, determinantal_getLastD, h, ↓reduceIte]

/-- The ordinary pair test is a lower bound when `NM ≤ q`. Let the coordinates of `x_h ∈ L^N`
and `y_h ∈ L^M`, `h < q`, be algebraically independent over a subfield, let `NM ≤ q`, and let
`P` and `Q` be matrices of sizes `a × N` and `b × M` of full row rank. Then the ordinary pair
test with `q` pairs, raw widths `N` and `M`, output widths `a` and `b` and any budget is at most
the pair rank of the `P x_h` and `Q y_h`. -/
theorem ordinary_le_pairRank_of_le {K : Type*} [Field K] [Algebra K L] {q N M : ℕ}
    (x : Fin q → Fin N → L) (y : Fin q → Fin M → L)
    (hind : AlgebraicIndependent K
      fun c : Fin q × (Fin N ⊕ Fin M) => Sum.elim (x c.1) (y c.1) c.2)
    (P : Matrix (Fin a) (Fin N) L) (Q : Matrix (Fin b) (Fin M) L) (hP : a ≤ P.rank)
    (hQ : b ≤ Q.rank) (Δ : ℕ) (hNM : N * M ≤ q) :
    ordinary q N M a b Δ ≤ pairRank (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h) := by
  rw [ordinary_eq_of_le hNM]
  have h1 := pairRank_le_add P Q hP hQ x y
  rw [pairRank_eq_min x y hind, min_eq_right hNM] at h1
  have haN : a ≤ N := hP.trans ((Matrix.rank_le_width P).trans (by simp))
  have hbM : b ≤ M := hQ.trans ((Matrix.rank_le_width Q).trans (by simp))
  have : a * b ≤ N * M := Nat.mul_le_mul haN hbM
  omega

/-- The second starting value of the pair test. Under the hypotheses of
`ordinary_le_pairRank_of_le`, but with `q ≤ NM`, the pair rank of the `P x_h` and `Q y_h` is
at least `ab + q - NM`. -/
theorem mul_add_sub_le_pairRank {K : Type*} [Field K] [Algebra K L] {q N M : ℕ}
    (x : Fin q → Fin N → L) (y : Fin q → Fin M → L)
    (hind : AlgebraicIndependent K
      fun c : Fin q × (Fin N ⊕ Fin M) => Sum.elim (x c.1) (y c.1) c.2)
    (P : Matrix (Fin a) (Fin N) L) (Q : Matrix (Fin b) (Fin M) L) (hP : a ≤ P.rank)
    (hQ : b ≤ Q.rank) (hq : q ≤ N * M) :
    a * b + q - N * M ≤ pairRank (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h) := by
  have h1 := pairRank_le_add P Q hP hQ x y
  rw [pairRank_eq_min x y hind, min_eq_left hq] at h1
  have haN : a ≤ N := hP.trans ((Matrix.rank_le_width P).trans (by simp))
  have hbM : b ≤ M := hQ.trans ((Matrix.rank_le_width Q).trans (by simp))
  have : a * b ≤ N * M := Nat.mul_le_mul haN hbM
  omega

end OpenTanuki.Additivity.ExplicitPair.StripBound
