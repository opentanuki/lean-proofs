import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import OpenTanuki.Bilinear.UniformSubstitution

/-! Multiplication of strictly upper triangular `5 × 5` matrices has tensor rank `10`, the number
of its terms `x_ij y_jk` with `i < j < k`. Substitution for the three entries `y_12, y_13, y_14`
of the second factor (the terms with middle index `1` keep them) and then for the three entries
`x_03, x_13, x_23` of the first factor (middle index `3`) removes six terms whatever the
corrections, and the remaining map still takes the four values `E_03`, `E_04`, `E_13`, `E_14`
from the terms with middle index `2`. -/

namespace StrictlyUpperTriangularMatrixAlgebras.R003740
open OpenTanuki Catalogue Module Finset

section Generic

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- Substitution in the first argument: if `f` is concise on the image of `ι`, then some linear
correction `p` into the domain of `ι` removes `dim V` terms. -/
theorem subst_first (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] M) (hι : ∀ v, f (ι v) = 0 → v = 0) :
    ∃ p : M →ₗ[F] V,
      bilinearRank (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) + finrank F V ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hker : ∀ v, (∀ i ∈ (univ : Finset (Fin (bilinearRank f))), (a i ∘ₗ ι) v = 0) →
      v = 0 := by
    intro v hv
    apply hι
    ext y
    rw [h, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show (a i) (ι v) = 0 from hv i (mem_univ i), zero_mul, zero_smul]
  obtain ⟨s, -, hcard, e, he⟩ := exists_eval_basis_in univ (fun i => a i ∘ₗ ι) hker
  let p : M →ₗ[F] V := e.symm.toLinearMap ∘ₗ LinearMap.pi (fun i : s => a i)
  have hp : ∀ x, ∀ i ∈ s, a i (x - ι (p x)) = 0 := by
    intro x i hi
    have h1 := he (p x) ⟨i, hi⟩
    simp only [p, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.pi_apply] at h1
    rw [map_sub, sub_eq_zero]
    exact h1
  have hsum : ∀ x y, (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) x y =
      ∑ i ∈ univ \ s, ((a i ∘ₗ (LinearMap.id - ι ∘ₗ p)) x * b i y) • c i := by
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [h, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [hp x i hi, zero_mul, zero_smul]),
      add_zero]
  have hle := bilinearRank_le_of_sum (univ \ s) _ b c hsum
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact ⟨p, by omega⟩

/-- Substitution in the second argument. -/
theorem subst_second (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] N) (hι : ∀ v, f.flip (ι v) = 0 → v = 0) :
    ∃ q : N →ₗ[F] V,
      bilinearRank (f.compl₂ (LinearMap.id - ι ∘ₗ q)) + finrank F V ≤ bilinearRank f := by
  obtain ⟨q, hq⟩ := subst_first f.flip ι hι
  refine ⟨q, ?_⟩
  have e : (f.flip ∘ₗ (LinearMap.id - ι ∘ₗ q)).flip = f.compl₂ (LinearMap.id - ι ∘ₗ q) := by
    ext x y
    rfl
  rw [← e, bilinearRank_flip, ← bilinearRank_flip f]
  exact hq

/-- Substitution in the output: if the values of `f` cover `W` under `Φ`, then some linear map
`π`, the identity on the kernel of `Φ`, removes `dim W` terms. -/
theorem subst_output (f : M →ₗ[F] N →ₗ[F] P) {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Φ : P →ₗ[F] W)
    (hΦ : ∀ w, w ∈ Submodule.span F (Set.range fun xy : M × N => Φ (f xy.1 xy.2))) :
    ∃ π : P →ₗ[F] P, (∀ z, Φ z = 0 → π z = z) ∧
      bilinearRank (f.compr₂ π) + finrank F W ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hspan : Submodule.span F ((fun i => Φ (c i)) '' (univ : Finset (Fin (bilinearRank f))))
      = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine (Submodule.span_le.mpr ?_) (hΦ w)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only
    rw [h, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩)
  obtain ⟨s, -, B, hB⟩ := exists_basis_in univ (fun i => Φ (c i)) hspan
  let π : P →ₗ[F] P := LinearMap.id - ∑ i : s, ((B.coord i) ∘ₗ Φ).smulRight (c i)
  have hπc : ∀ i ∈ s, π (c i) = 0 := by
    intro i hi
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply]
    rw [show Φ (c i) = B ⟨i, hi⟩ from (hB ⟨i, hi⟩).symm, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr
        (fun e => absurd e.symm hj), zero_smul]
    · intro h'
      exact absurd (mem_univ _) h'
  have hπz : ∀ z, Φ z = 0 → π z = z := by
    intro z hz
    simp [π, hz]
  refine ⟨π, hπz, ?_⟩
  have hsum : ∀ x y, (f.compr₂ π) x y = ∑ i ∈ univ \ s, (a i x * b i y) • π (c i) := by
    intro x y
    rw [LinearMap.compr₂_apply, h, map_sum, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [map_smul, hπc i hi, smul_zero]),
      add_zero]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hle := bilinearRank_le_of_sum (univ \ s) a b (fun i => π (c i)) hsum
  have hW : finrank F W = s.card := by
    rw [finrank_eq_card_basis B]
    simp
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact by omega

end Generic

abbrev N5 := StrictlyUpperTriangularMatrixAlgebras 5 ℂ

/-- The matrix unit `E_ij`, `i < j`, of `N_5`. -/
noncomputable def E (i j : Fin 5) (h : i < j := by decide) : N5 :=
  StrictlyUpperTriangularMatrixAlgebras.basis 5 ℂ (strictCoord 5 i j h)

@[simp] theorem E_val (i j : Fin 5) (h : i < j) : ((E i j h : N5) : Matrix (Fin 5) (Fin 5) ℂ) =
    Matrix.single i j 1 :=
  StrictlyUpperTriangularMatrixAlgebras.basis_apply 5 ℂ i j h

/-- The entry `(i, j)`, as a linear form on `N_5`. -/
noncomputable def ent (i j : Fin 5) : N5 →ₗ[ℂ] ℂ where
  toFun x := x.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ent_apply (i j : Fin 5) (x : N5) : ent i j x = x.1 i j := rfl

theorem upper : OpenTanuki.bilinearRank (Catalogue.strictlyUpperTriangularMatrixMultiplication 5 ℂ) ≤ 10 := by
  have h := bilinearRank_le_of_sum (Finset.univ : Finset (Fin 10))
    (f := Catalogue.strictlyUpperTriangularMatrixMultiplication 5 ℂ)
    (![ent 0 1, ent 0 1, ent 0 1, ent 0 2, ent 0 2, ent 0 3, ent 1 2, ent 1 2, ent 1 3, ent 2 3] : Fin 10 → N5 →ₗ[ℂ] ℂ) (![ent 1 2, ent 1 3, ent 1 4, ent 2 3, ent 2 4, ent 3 4, ent 2 3, ent 2 4, ent 3 4, ent 3 4] : Fin 10 → N5 →ₗ[ℂ] ℂ) (![E 0 2, E 0 3, E 0 4, E 0 3, E 0 4, E 0 4, E 1 3, E 1 4, E 1 4, E 2 4] : Fin 10 → N5) (by
      intro x y
      have hx : ∀ i j : Fin 5, j ≤ i → x.1 i j = 0 := x.2
      have hy : ∀ i j : Fin 5, j ≤ i → y.1 i j = 0 := y.2
      apply Subtype.ext
      ext r s
      simp only [Catalogue.strictlyUpperTriangularMatrixMultiplication, LinearMap.mul_apply',
        NonUnitalSubalgebra.coe_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, hx, hy])
  simpa using h

/-- The entries `y_12, y_13, y_14`. -/
noncomputable def ιY : (Fin 3 → ℂ) →ₗ[ℂ] N5 :=
  ∑ k : Fin 3, (LinearMap.proj k).smulRight (![E 1 2, E 1 3, E 1 4] k)

/-- The entries `x_03, x_13, x_23`. -/
noncomputable def ιX : (Fin 3 → ℂ) →ₗ[ℂ] N5 :=
  ∑ k : Fin 3, (LinearMap.proj k).smulRight (![E 0 3, E 1 3, E 2 3] k)

theorem ιY_val (v : Fin 3 → ℂ) : ((ιY v : N5) : Matrix (Fin 5) (Fin 5) ℂ) =
    v 0 • Matrix.single 1 2 1 + v 1 • Matrix.single 1 3 1 + v 2 • Matrix.single 1 4 1 := by
  simp [ιY, Fin.sum_univ_three, add_assoc]

theorem ιX_val (v : Fin 3 → ℂ) : ((ιX v : N5) : Matrix (Fin 5) (Fin 5) ℂ) =
    v 0 • Matrix.single 0 3 1 + v 1 • Matrix.single 1 3 1 + v 2 • Matrix.single 2 3 1 := by
  simp [ιX, Fin.sum_univ_three, add_assoc]

theorem lower : 10 ≤ OpenTanuki.bilinearRank (Catalogue.strictlyUpperTriangularMatrixMultiplication 5 ℂ) := by
  set f := Catalogue.strictlyUpperTriangularMatrixMultiplication 5 ℂ with hf
  obtain ⟨q, hq⟩ := subst_second f ιY (by
    intro v hv
    have h := congrArg (fun z : N5 => (z : Matrix (Fin 5) (Fin 5) ℂ))
      (LinearMap.congr_fun hv (E 0 1))
    simp only [hf, LinearMap.flip_apply, Catalogue.strictlyUpperTriangularMatrixMultiplication,
      LinearMap.mul_apply', LinearMap.zero_apply, NonUnitalSubalgebra.coe_mul, E_val, ιY_val,
      ZeroMemClass.coe_zero] at h
    funext k
    have h2 := congrFun (congrFun h 0) (k.succ.succ)
    fin_cases k <;> simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply] using h2)
  set f1 := f.compl₂ (LinearMap.id - ιY ∘ₗ q) with hf1
  obtain ⟨p, hp⟩ := subst_first f1 ιX (by
    intro v hv
    have h := congrArg (fun z : N5 => (z : Matrix (Fin 5) (Fin 5) ℂ))
      (LinearMap.congr_fun hv (E 3 4))
    simp only [hf1, hf, LinearMap.compl₂_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Catalogue.strictlyUpperTriangularMatrixMultiplication,
      LinearMap.mul_apply', LinearMap.zero_apply, NonUnitalSubalgebra.coe_mul,
      NonUnitalSubalgebra.coe_sub, E_val, ιY_val, ιX_val, ZeroMemClass.coe_zero] at h
    funext k
    have h2 := congrFun (congrFun h k.castSucc.castSucc) 4
    fin_cases k <;> simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply] using h2)
  set f2 := f1 ∘ₗ (LinearMap.id - ιX ∘ₗ p) with hf2
  have f2_val : ∀ x y, ((f2 x y : N5) : Matrix (Fin 5) (Fin 5) ℂ) =
      ((x : Matrix (Fin 5) (Fin 5) ℂ) - (ιX (p x) : Matrix (Fin 5) (Fin 5) ℂ)) *
        ((y : Matrix (Fin 5) (Fin 5) ℂ) - (ιY (q y) : Matrix (Fin 5) (Fin 5) ℂ)) := by
    intro x y
    simp only [hf2, hf1, hf, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.sub_apply,
      LinearMap.id_apply, Catalogue.strictlyUpperTriangularMatrixMultiplication,
      LinearMap.mul_apply', NonUnitalSubalgebra.coe_mul, NonUnitalSubalgebra.coe_sub]
  -- four values of the remaining map
  have hval : ∀ (i : Fin 5) (k : Fin 5) (hi : i < 2) (hk : 2 < k),
      f2 (E i 2 hi) (E 2 k hk) = E i k (hi.trans hk) := by
    intro i k hi hk
    apply Subtype.ext
    rw [f2_val, E_val, E_val, E_val, ιX_val, ιY_val]
    have h21 : ∀ a d : Fin 5, Matrix.single a 2 (1 : ℂ) * Matrix.single 1 d 1 = 0 :=
      fun a d => Matrix.single_mul_single_of_ne 1 a 2 1 (by decide) 1
    have h32 : ∀ a d : Fin 5, Matrix.single a 3 (1 : ℂ) * Matrix.single 2 d 1 = 0 :=
      fun a d => Matrix.single_mul_single_of_ne 1 a 3 2 (by decide) 1
    have h31 : ∀ a d : Fin 5, Matrix.single a 3 (1 : ℂ) * Matrix.single 1 d 1 = 0 :=
      fun a d => Matrix.single_mul_single_of_ne 1 a 3 1 (by decide) 1
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Matrix.single_mul_single_same, mul_one, h21, h32, h31, smul_zero, add_zero, sub_zero]
  let w : Fin 4 → N5 := ![E 0 3, E 0 4, E 1 3, E 1 4]
  have hw : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have h := congrArg (fun z : N5 => (z : Matrix (Fin 5) (Fin 5) ℂ)) hg
    simp only [w, Fin.sum_univ_four, NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, E_val, ZeroMemClass.coe_zero] at h
    fin_cases t
    · simpa [Matrix.single_apply] using congrFun (congrFun h 0) 3
    · simpa [Matrix.single_apply] using congrFun (congrFun h 0) 4
    · simpa [Matrix.single_apply] using congrFun (congrFun h 1) 3
    · simpa [Matrix.single_apply] using congrFun (congrFun h 1) 4
  have hspan : Submodule.span ℂ (Set.range w) ≤
      Submodule.span ℂ (Set.range fun xy : N5 × N5 => f2 xy.1 xy.2) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    apply Submodule.subset_span
    fin_cases t
    · exact ⟨(E 0 2, E 2 3), hval 0 3 (by decide) (by decide)⟩
    · exact ⟨(E 0 2, E 2 4), hval 0 4 (by decide) (by decide)⟩
    · exact ⟨(E 1 2, E 2 3), hval 1 3 (by decide) (by decide)⟩
    · exact ⟨(E 1 2, E 2 4), hval 1 4 (by decide) (by decide)⟩
  have h4 : 4 ≤ bilinearRank f2 := by
    have := (Submodule.finrank_mono hspan).trans (finrank_span_values_le_bilinearRank f2)
    rwa [finrank_span_eq_card hw, Fintype.card_fin] at this
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hp hq
  omega

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.strictlyUpperTriangularMatrixMultiplication 5 ℂ) = 10 := by
  exact le_antisymm upper lower

end StrictlyUpperTriangularMatrixAlgebras.R003740