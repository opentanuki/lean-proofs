import Catalogue.ExteriorAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with a unit. Restrict the first factor to `1`, `e_1`, `e_2`. The
commutator of left multiplication by `e_1` and by `e_2` is left multiplication by `-2 e_1 e_2`,
which sends `e_S` with `1, 2 ∉ S` to `-2 e_{S ∪ {1, 2}}`; its rank is at least `2^(n-2)`, so the
border rank is at least `(2 · 2^n + 2^(n-2))/2 = 2^n + 2^n/8`. -/

namespace ExteriorAlgebras.R003606
open OpenTanuki Matrix

section Koszul

variable {F : Type} [Field F] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The rows of the Koszul flattening used by the certificate: `r` selected rows of the first
block and all rows of the other two. -/
def rowsS (ρ : ι → Fin d) : ι ⊕ (Fin d ⊕ Fin d) → Fin 3 × Fin d :=
  Sum.elim (fun a => (0, ρ a)) (Sum.elim (fun y => (1, y)) (fun y => (2, y)))

/-- The columns: all columns of the pairs `(0, 1)` and `(0, 2)`, and `r` selected columns of the
pair `(1, 2)`. -/
def colsS (σ : ι → Fin d) : Fin d ⊕ (Fin d ⊕ ι) → (Fin 3 × Fin 3) × Fin d :=
  Sum.elim (fun z => ((0, 1), z)) (Sum.elim (fun z => ((0, 2), z)) (fun a => ((1, 2), σ a)))

/-- The scaled inverse of the selected Koszul block. -/
def BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (ρ σ : ι → Fin d) (W : Matrix ι ι F) :
    Matrix (Fin d ⊕ (Fin d ⊕ ι)) (ι ⊕ (Fin d ⊕ Fin d)) F :=
  let N1R := (N 1).submatrix ρ id
  let N2R := (N 2).submatrix ρ id
  let N1S := (N 1).submatrix id σ
  let N2S := (N 2).submatrix id σ
  fun i j => match i, j with
  | .inl u, .inl f => (N2S * W) u f
  | .inl u, .inr (.inl g) => (N2S * W * N1R - 1 : Matrix (Fin d) (Fin d) F) u g
  | .inl u, .inr (.inr h) => (N2S * W * N2R) u h
  | .inr (.inl v), .inl f => (-(N1S * W)) v f
  | .inr (.inl v), .inr (.inl g) => (-(N1S * W * N1R)) v g
  | .inr (.inl v), .inr (.inr h) => (-(N1S * W * N2R) - 1 : Matrix (Fin d) (Fin d) F) v h
  | .inr (.inr w), .inl f => W w f
  | .inr (.inr w), .inr (.inl g) => (W * N1R) w g
  | .inr (.inr w), .inr (.inr h) => (W * N2R) w h

theorem KS_mul_BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (h0 : N 0 = 1) (ρ σ : ι → Fin d)
    (W : Matrix ι ι F) (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
    (Tensor.koszulFirst (fun u y z => N u y z : Tensor 3 d d F)).submatrix (rowsS ρ) (colsS σ) *
      BS N ρ σ W = 1 := by
  set N1R := (N 1).submatrix ρ id
  set N2R := (N 2).submatrix ρ id
  set N1S := (N 1).submatrix id σ
  set N2S := (N 2).submatrix id σ
  have hC : N1R * N2S - N2R * N1S = (N 1 * N 2 - N 2 * N 1).submatrix ρ σ := by
    ext a b
    simp [N1R, N2R, N1S, N2S, Matrix.mul_apply]
  have h00 : N1R * (N2S * W) + N2R * (-(N1S * W)) = 1 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul,
      hC, hW]
  have h01 : N1R * (N2S * W * N1R - 1) + N2R * (-(N1S * W * N1R)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have : N1R * N2S * W * N1R - N2R * N1S * W * N1R = N1R := by
      rw [← Matrix.sub_mul, ← Matrix.sub_mul, hC, hW, Matrix.one_mul]
    rw [sub_add_eq_add_sub, ← sub_eq_add_neg, this, sub_self]
  have h02 : N1R * (N2S * W * N2R) + N2R * (-(N1S * W * N2R) - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have : N1R * N2S * W * N2R - N2R * N1S * W * N2R = N2R := by
      rw [← Matrix.sub_mul, ← Matrix.sub_mul, hC, hW, Matrix.one_mul]
    rw [show ∀ a b c : Matrix ι (Fin d) F, a + (-b - c) = (a - b) - c from
      fun a b c => by abel, this, sub_self]
  have h10 : -(N2S * W) + N2S * W = 0 := by abel
  have h11 : -(N2S * W * N1R - 1) + N2S * (W * N1R) = 1 := by rw [Matrix.mul_assoc]; abel
  have h12 : -(N2S * W * N2R) + N2S * (W * N2R) = 0 := by rw [Matrix.mul_assoc]; abel
  have h20 : -(-(N1S * W)) + (-N1S) * W = 0 := by rw [Matrix.neg_mul]; abel
  have h21 : -(-(N1S * W * N1R)) + (-N1S) * (W * N1R) = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h22 : -(-(N1S * W * N2R) - 1) + (-N1S) * (W * N2R) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc]; abel
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases i with a | y | y <;> rcases j with f | g | h <;>
    simp only [Matrix.submatrix_apply, rowsS, colsS, Sum.elim_inl, Sum.elim_inr, BS,
      Tensor.koszulFirst, h0]
  · have := congrFun (congrFun h00 a) f
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h01 a) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h02 a) h
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h10 y) f
    simp [Matrix.mul_apply, Matrix.one_apply, N2S] at this ⊢
  · have := congrFun (congrFun h11 y) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h12 y) h
    simp [Matrix.mul_apply, Matrix.one_apply, N2R, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h20 y) f
    simp [Matrix.mul_apply, Matrix.one_apply, N1S] at this ⊢
  · have := congrFun (congrFun h21 y) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N1S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h22 y) h
    simp [Matrix.mul_apply, Matrix.one_apply, N2R, N1S] at this ⊢
    linear_combination this

/-- The degree-one Koszul bound with a unit: if `N 0 = 1` and the commutator `N 1 N 2 - N 2 N 1`
has an invertible `r × r` submatrix, then the tensor `(u, y, z) ↦ N u y z` has border rank at
least `(2 d + r) / 2`. -/
theorem koszul_unit_bound (N : Fin 3 → Matrix (Fin d) (Fin d) F) (h0 : N 0 = 1)
    (ρ σ : ι → Fin d) (W : Matrix ι ι F)
    (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
    2 * d + Fintype.card ι ≤ 2 * borderRank (fun u y z => N u y z : Tensor 3 d d F) := by
  let eR : Fin (Fintype.card ι + (d + d)) ≃ ι ⊕ (Fin d ⊕ Fin d) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin ι).symm finSumFinEquiv.symm)
  let eC : Fin (Fintype.card ι + (d + d)) ≃ Fin d ⊕ (Fin d ⊕ ι) :=
    (finCongr (by omega : Fintype.card ι + (d + d) = d + (d + Fintype.card ι))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm))))
  have h := NaturalFlattening.koszulFirst.le_borderRank_of_mul_eq_one
    (fun u y z => N u y z : Tensor 3 d d F) (rowsS ρ ∘ eR) (colsS σ ∘ eC)
    ((BS N ρ σ W).submatrix eC eR) (by
      have hk := KS_mul_BS N h0 ρ σ W hW
      change (Tensor.koszulFirst (fun u y z => N u y z : Tensor 3 d d F)).submatrix
        (rowsS ρ ∘ eR) (colsS σ ∘ eC) * (BS N ρ σ W).submatrix eC eR = 1
      rw [← Matrix.submatrix_submatrix, Matrix.submatrix_mul_equiv, hk, Matrix.submatrix_one_equiv])
  have : (3 - 1 : ℕ) = 2 := rfl
  rw [this] at h
  omega

open Module in
/-- The Koszul bound for a bilinear map `f` on a space with basis `b`: if `f (X 0) y = y` for all
`y`, and the commutator of the matrices of `y ↦ f (X 1) y` and `y ↦ f (X 2) y` has an invertible
`r × r` submatrix, then `f` has border rank at least `(2 d + r) / 2`. -/
theorem koszul_unit_bilinear {A : Type*} [AddCommGroup A] [Module F A] [Module.Finite F A]
    (b : Basis (Fin d) F A) (f : A →ₗ[F] A →ₗ[F] A) (X : Fin 3 → A)
    (h0 : ∀ y, f (X 0) y = y) (ρ σ : ι → Fin d) (W : Matrix ι ι F)
    (hW : (Matrix.of (fun y z => b.repr (f (X 1) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) -
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 1) (b y)) z)).submatrix ρ σ * W = 1) :
    2 * d + Fintype.card ι ≤ 2 * bilinearBorderRank f := by
  let N : Fin 3 → Matrix (Fin d) (Fin d) F := fun u => Matrix.of fun y z => b.repr (f (X u) (b y)) z
  have hN0 : N 0 = 1 := by
    ext y z
    simp only [N, Matrix.of_apply, h0, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hb := koszul_unit_bound N hN0 ρ σ W hW
  have hT : (fun u y z => N u y z : Tensor 3 d d F) =
      Tensor.mapFirst (fun u x => b.repr (X u) x) (bilinearTensor b b b f) := by
    funext u y z
    simp only [N, Matrix.of_apply, Tensor.mapFirst, bilinearTensor]
    conv_lhs => rw [← b.sum_repr (X u)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hT] at hb
  rw [bilinearBorderRank_eq b b b f]
  exact hb.trans (Nat.mul_le_mul_left 2
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)))


open Module in
/-- A sum over a basis expansion: `∑_w u_w (X b_w)_z = (X u)_z`. -/
theorem sum_repr_mul {A : Type*} [Ring A] [Module F A] [SMulCommClass F A A]
    (b : Basis (Fin d) F A) (u X : A) (z : Fin d) :
    ∑ w, b.repr u w * b.repr (X * b w) z = b.repr (X * u) z := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

open Module in
/-- The Koszul bound with a unit for the product of a ring: if `X₂ (X₁ b_{ρ a}) - X₁ (X₂ b_{ρ a})`
has coordinate `s a ≠ 0` at `σ a` and `0` at every `σ a'` with `a' ≠ a`, then the product has
border rank at least `(2 d + |ι|)/2`. -/
theorem koszul_unit_mul {A : Type*} [Ring A] [Module F A] [Module.Finite F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    (b : Basis (Fin d) F A) (X1 X2 : A) (ρ σ : ι → Fin d) (s : ι → F) (hs : ∀ a, s a ≠ 0)
    (hc : ∀ a a', b.repr (X2 * (X1 * b (ρ a)) - X1 * (X2 * b (ρ a))) (σ a') =
      if a = a' then s a else 0) :
    2 * d + Fintype.card ι ≤ 2 * bilinearBorderRank (LinearMap.mul F A) := by
  have e0 : (![1, X1, X2] : Fin 3 → A) 0 = 1 := rfl
  have e1 : (![1, X1, X2] : Fin 3 → A) 1 = X1 := rfl
  have e2 : (![1, X1, X2] : Fin 3 → A) 2 = X2 := rfl
  refine koszul_unit_bilinear b (LinearMap.mul F A) ![1, X1, X2]
    (fun y => by rw [e0, LinearMap.mul_apply', one_mul]) ρ σ
    (Matrix.diagonal fun a => (s a)⁻¹) ?_
  ext a a'
  rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  simp only [Matrix.of_apply, LinearMap.mul_apply', e1, e2]
  rw [sum_repr_mul, sum_repr_mul, ← Finsupp.sub_apply, ← map_sub, hc, Matrix.one_apply]
  split_ifs with h
  · subst h; exact mul_inv_cancel₀ (hs a)
  · exact zero_mul _

/-- A product of two basis vectors of `StructAlg R T` whose structure constants vanish except at
`k₀`. -/
theorem structAlg_basis_mul {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (i j k0 : Fin d) (s : R) (h : ∀ k, T i j k = if k = k0 then s else 0) :
    (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) * Catalogue.StructAlg.basis j =
      s • Catalogue.StructAlg.basis k0 := by
  have hb : ∀ i k : Fin d, (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) k =
      if k = i then 1 else 0 := fun i k => by
    have := Catalogue.StructAlg.basis_repr (T := T) (Catalogue.StructAlg.basis i) k
    rw [Module.Basis.repr_self, Finsupp.single_apply] at this
    exact this.symm.trans (if_congr eq_comm rfl rfl)
  refine Catalogue.StructAlg.ext fun k => ?_
  rw [Catalogue.StructAlg.mul_apply, Catalogue.StructAlg.smul_apply]
  simp [hb, h]

end Koszul

open Catalogue

/-- Bits of a number below `4` vanish from position `2` on. -/
theorem tb_small {x j : ℕ} (hx : x < 4) (hj : 2 ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
    (le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hj)))

theorem and_small (a x c : ℕ) (hx : x < 4) (hc : c < 4) :
    x &&& (4 * a + c) = x &&& c := by
  have hc' : c < 2 ^ 2 := hc
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_and, show 4 * a + c = 2 ^ 2 * a + c from rfl,
    Nat.testBit_two_pow_mul_add a hc']
  split_ifs with hj
  · rfl
  · rw [tb_small hx (by omega), Bool.false_and, Bool.false_and]

theorem or_small (a x c : ℕ) (hx : x < 4) (hc : c < 4) :
    x ||| (4 * a + c) = 4 * a + (x ||| c) := by
  have hc' : c < 2 ^ 2 := hc
  have hxc : x ||| c < 2 ^ 2 := Nat.or_lt_two_pow hx hc
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, show 4 * a + c = 2 ^ 2 * a + c from rfl,
    show 4 * a + (x ||| c) = 2 ^ 2 * a + (x ||| c) from rfl,
    Nat.testBit_two_pow_mul_add a hc', Nat.testBit_two_pow_mul_add a hxc]
  split_ifs with hj
  · rw [Nat.testBit_or]
  · rw [tb_small hx (by omega), Bool.false_or]

/-- The structure constant of `e_X e_Y` for `X ⊆ {1, 2}` and `Y` with index `4 a + c`. -/
theorem tensor_small {n : ℕ} (a x c : ℕ) (hx : x < 4) (hc : c < 4) (hxc : x &&& c = 0)
    (i j k : Fin (2 ^ n)) (hi : (i : ℕ) = x) (hj : (j : ℕ) = 4 * a + c) (s : ℂ)
    (hs : (-1 : ℂ) ^ (Finset.univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ x.testBit st.1 ∧ (4 * a + c).testBit st.2).card = s) :
    ExteriorAlgebras.tensor n ℂ i j k = if (k : ℕ) = 4 * a + (x ||| c) then s else 0 := by
  unfold ExteriorAlgebras.tensor
  simp only [hi, hj, and_small a x c hx hc, hxc, or_small a x c hx hc, hs]
  by_cases h : (k : ℕ) = 4 * a + (x ||| c)
  · simp [h]
  · have h' : ¬ 4 * a + (x ||| c) = (k : ℕ) := fun e => h e.symm
    simp [h, h']

theorem ext_mul {n : ℕ} (a x c : ℕ) (hx : x < 4) (hc : c < 4) (hxc : x &&& c = 0)
    (i j k0 : Fin (2 ^ n)) (hi : (i : ℕ) = x) (hj : (j : ℕ) = 4 * a + c)
    (hk : (k0 : ℕ) = 4 * a + (x ||| c)) (s : ℂ)
    (hs : (-1 : ℂ) ^ (Finset.univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ x.testBit st.1 ∧ (4 * a + c).testBit st.2).card = s) :
    ExteriorAlgebras.basis n ℂ i * ExteriorAlgebras.basis n ℂ j =
      s • ExteriorAlgebras.basis n ℂ k0 :=
  structAlg_basis_mul i j k0 s fun k => by
    rw [tensor_small a x c hx hc hxc i j k hi hj s hs]
    simp only [Fin.ext_iff, hk]

/-- No sign for a left factor `e_1`. -/
theorem sgn_one {n : ℕ} (y : ℕ) :
    (-1 : ℂ) ^ (Finset.univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ (1 : ℕ).testBit st.1 ∧ y.testBit st.2).card = 1 := by
  rw [Finset.card_eq_zero.mpr, pow_zero]
  refine Finset.filter_eq_empty_iff.mpr fun st _ h => ?_
  obtain ⟨h1, h2, -⟩ := h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
  rw [Fin.lt_def] at h1
  omega

/-- No sign for `e_2 e_Y` when `1 ∉ Y`. -/
theorem sgn_two_even {n : ℕ} (a : ℕ) :
    (-1 : ℂ) ^ (Finset.univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ (2 : ℕ).testBit st.1 ∧ (4 * a + 0).testBit st.2).card = 1 := by
  rw [Finset.card_eq_zero.mpr, pow_zero]
  refine Finset.filter_eq_empty_iff.mpr fun st _ h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  rw [show (2 : ℕ) = 2 ^ 1 from rfl, Nat.testBit_two_pow] at h2
  have h2' : 1 = (st.1 : ℕ) := of_decide_eq_true h2
  rw [Fin.lt_def] at h1
  have h0 : (st.2 : ℕ) = 0 := by omega
  rw [h0, Nat.testBit_zero] at h3
  have := of_decide_eq_true h3
  omega

/-- The sign `-1` of `e_2 e_Y` when `1 ∈ Y`, `2 ∉ Y`. -/
theorem sgn_two_odd {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    (-1 : ℂ) ^ (Finset.univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ (2 : ℕ).testBit st.1 ∧ (4 * a + 1).testBit st.2).card = -1 := by
  have hc : (Finset.univ.filter fun st : Fin n × Fin n =>
      st.2 < st.1 ∧ (2 : ℕ).testBit st.1 ∧ (4 * a + 1).testBit st.2).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      rw [show (2 : ℕ) = 2 ^ 1 from rfl, Nat.testBit_two_pow] at h2
      have h2' : 1 = (i : ℕ) := of_decide_eq_true h2
      rw [Fin.lt_def] at h1
      exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨by rw [Fin.lt_def]; simp, by rw [Fin.val_mk]; decide, ?_⟩
      rw [Nat.testBit_zero]
      exact decide_eq_true (by omega)
  rw [hc, pow_one]

theorem idx_lt {n : ℕ} (hn : 2 ≤ n) (a : Fin (2 ^ (n - 2))) {c : ℕ} (hc : c < 4) :
    4 * (a : ℕ) + c < 2 ^ n := by
  have hp : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
  have := a.isLt
  rw [hp]; omega

theorem ext_bound (n : ℕ) (hn : 2 ≤ n) :
    2 * 2 ^ n + 2 ^ (n - 2) ≤ 2 * bilinearBorderRank (exteriorProduct n ℂ) := by
  classical
  have h4 : 4 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
  let b := ExteriorAlgebras.basis n ℂ
  let e1 : Fin (2 ^ n) := ⟨1, by omega⟩
  let e2 : Fin (2 ^ n) := ⟨2, by omega⟩
  let idx : (c : ℕ) → c < 4 → Fin (2 ^ (n - 2)) → Fin (2 ^ n) :=
    fun c hc a => ⟨4 * a + c, idx_lt hn a hc⟩
  have P1 : ∀ a, b e1 * b (idx 0 (by norm_num) a) = (1 : ℂ) • b (idx 1 (by norm_num) a) :=
    fun a => ext_mul a 1 0 (by norm_num) (by norm_num) (by decide) _ _ _ rfl rfl rfl 1
      (sgn_one _)
  have P2 : ∀ a, b e2 * b (idx 1 (by norm_num) a) = (-1 : ℂ) • b (idx 3 (by norm_num) a) :=
    fun a => ext_mul a 2 1 (by norm_num) (by norm_num) (by decide) _ _ _ rfl rfl rfl (-1)
      (sgn_two_odd hn a)
  have P3 : ∀ a, b e2 * b (idx 0 (by norm_num) a) = (1 : ℂ) • b (idx 2 (by norm_num) a) :=
    fun a => ext_mul a 2 0 (by norm_num) (by norm_num) (by decide) _ _ _ rfl rfl rfl 1
      (sgn_two_even a)
  have P4 : ∀ a, b e1 * b (idx 2 (by norm_num) a) = (1 : ℂ) • b (idx 3 (by norm_num) a) :=
    fun a => ext_mul a 1 2 (by norm_num) (by norm_num) (by decide) _ _ _ rfl rfl rfl 1
      (sgn_one _)
  have hσ : ∀ a a', idx 3 (by norm_num) a = idx 3 (by norm_num) a' → a = a' := by
    intro a a' h
    have := congrArg Fin.val h
    simp only [idx] at this
    exact Fin.ext (by omega)
  have h := koszul_unit_mul b (b e1) (b e2) (idx 0 (by norm_num)) (idx 3 (by norm_num))
    (fun _ => (-2 : ℂ)) (fun _ => by norm_num) (fun a a' => by
      rw [P1, mul_smul_comm, P2, P3, mul_smul_comm, P4]
      simp only [map_sub, map_smul, Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      by_cases haa : a = a'
      · subst haa; simp; norm_num
      · have hne : idx 3 (by norm_num) a ≠ idx 3 (by norm_num) a' := fun e => haa (hσ a a' e)
        simp [hne, haa])
  rw [Fintype.card_fin] at h
  exact h

theorem main (n : ℕ) (h_n : 3 ≤ n) :
    (((2 : ℚ) ^ n) + ((⌈(((2 : ℚ) ^ n) / (8 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.exteriorProduct n ℂ) : ℕ) : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hb := ext_bound (k + 3) (by omega)
  generalize OpenTanuki.bilinearBorderRank (Catalogue.exteriorProduct (k + 3) ℂ) = B at hb ⊢
  have e1 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have e2 : 2 ^ (k + 3 - 2) = 2 * 2 ^ k := by
    rw [show k + 3 - 2 = k + 1 from by omega]; ring
  rw [e1, e2] at hb
  have hceil : ⌈((2 : ℚ) ^ (k + 3)) / (8 : ℚ)⌉ = 2 ^ k := by
    rw [show ((2 : ℚ) ^ (k + 3)) / (8 : ℚ) = ((2 ^ k : ℤ) : ℚ) by push_cast; ring,
      Int.ceil_intCast]
  rw [hceil]
  have hnat : 2 ^ (k + 3) + 2 ^ k ≤ B := by
    rw [e1]; omega
  exact_mod_cast hnat

end ExteriorAlgebras.R003606