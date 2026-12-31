import Catalogue.SymmetricNakayamaAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with a unit. Restrict the first factor to `1`, the weighted sum
`D := ∑ i e_i` of the trivial paths, and the sum `A` of the arrows. The commutator of left
multiplication by `D` and by `A` sends each path `(j, l)` with `l < mr` to a nonzero multiple of
the path `(j - 1, l + 1)`, so it has rank at least `m r^2` with a diagonal minor, and the border rank
is at least `(2 r(mr + 1) + m r^2)/2`. -/

namespace SymmetricNakayamaAlgebras.R004582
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

/-- The numbering of the paths `(i, l)` of `N(r, m)`. -/
def eN (r m : ℕ) : Fin (r * (m * r + 1)) ≃ Fin r × Fin (m * r + 1) := finProdFinEquiv.symm

theorem nak_basis_apply {r m : ℕ} (y k : Fin (r * (m * r + 1))) :
    (SymmetricNakayamaAlgebras.basis r m ℂ y) k = if k = y then 1 else 0 := by
  have := Catalogue.StructAlg.basis_repr (T := SymmetricNakayamaAlgebras.tensor r m ℂ)
    (Catalogue.StructAlg.basis y) k
  rw [Module.Basis.repr_self, Finsupp.single_apply] at this
  exact this.symm.trans (if_congr eq_comm rfl rfl)

/-- Coordinates of a product with a basis path. -/
theorem nak_mul_basis {r m : ℕ} (x : SymmetricNakayamaAlgebras r m ℂ)
    (y k : Fin (r * (m * r + 1))) :
    (x * SymmetricNakayamaAlgebras.basis r m ℂ y) k =
      ∑ p : Fin r × Fin (m * r + 1), if ((p.1 : ℕ) + p.2) % r = (eN r m y).1 ∧
        (eN r m k).1 = p.1 ∧ (p.2 : ℕ) + (eN r m y).2 = (eN r m k).2
        then x ((eN r m).symm p) else 0 := by
  rw [Catalogue.StructAlg.mul_apply]
  simp only [nak_basis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [← Equiv.sum_comp (eN r m).symm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [SymmetricNakayamaAlgebras.tensor, Catalogue.HopfQuiverLocal.numbered,
    Catalogue.HopfQuiverLocal.relTensor]
  change (if _ then (1 : ℂ) else 0) * _ = _
  rw [show (finProdFinEquiv.symm ((eN r m).symm p)) = p from (eN r m).apply_symm_apply p]
  rw [ite_mul, one_mul, zero_mul]
  rfl

/-- `(a + 1) mod r` for `a < r`. -/
theorem succ_mod {a r : ℕ} (h : a < r) : (a + 1) % r = if a + 1 = r then 0 else a + 1 := by
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The vertex before `j` on the cycle. -/
def prevV {r : ℕ} (j : Fin r) : Fin r :=
  ⟨if (j : ℕ) = 0 then r - 1 else j - 1, by have := j.isLt; split_ifs <;> omega⟩

theorem prevV_spec {r : ℕ} (j : Fin r) : ((prevV j : ℕ) + 1) % r = j := by
  have hj := j.isLt
  rw [succ_mod (prevV j).isLt]
  simp only [prevV]
  split_ifs <;> omega

theorem eq_prevV {r : ℕ} (a j : Fin r) (h : ((a : ℕ) + 1) % r = j) : a = prevV j := by
  have hj := j.isLt
  have ha := a.isLt
  rw [succ_mod ha] at h
  apply Fin.ext
  simp only [prevV]
  split_ifs at h ⊢ <;> omega

/-- The weighted sum `∑ i e_i` of the trivial paths. -/
def nakD (r m : ℕ) : SymmetricNakayamaAlgebras r m ℂ :=
  fun k => if ((eN r m k).2 : ℕ) = 0 then (((eN r m k).1 : ℕ) : ℂ) else 0

/-- The sum of the arrows. -/
def nakA (r m : ℕ) : SymmetricNakayamaAlgebras r m ℂ :=
  fun k => if ((eN r m k).2 : ℕ) = 1 then 1 else 0

theorem nakD_mul {r m : ℕ} (y : Fin (r * (m * r + 1))) :
    nakD r m * SymmetricNakayamaAlgebras.basis r m ℂ y =
      (((eN r m y).1 : ℕ) : ℂ) • SymmetricNakayamaAlgebras.basis r m ℂ y := by
  refine Catalogue.StructAlg.ext fun k => ?_
  rw [nak_mul_basis, Catalogue.StructAlg.smul_apply, nak_basis_apply]
  have hy := (eN r m y).1.isLt
  rw [Finset.sum_eq_single ((eN r m y).1, ⟨0, by omega⟩)]
  · simp only [nakD, Equiv.apply_symm_apply, Nat.add_zero, Nat.mod_eq_of_lt hy, true_and,
      zero_add, ite_true]
    by_cases hk : k = y
    · subst hk; simp
    · have : ¬ ((eN r m k).1 = (eN r m y).1 ∧ ((eN r m y).2 : ℕ) = (eN r m k).2) := by
        rintro ⟨h1, h2⟩
        exact hk ((eN r m).injective (Prod.ext h1 (Fin.ext h2.symm)))
      simp [this, hk]
  · intro p _ hp
    simp only [nakD, Equiv.apply_symm_apply]
    split_ifs with h1 h2 <;> try rfl
    exfalso
    apply hp
    rw [h2, Nat.add_zero, Nat.mod_eq_of_lt p.1.isLt] at h1
    exact Prod.ext (Fin.ext h1.1) (Fin.ext h2)
  · simp

theorem nakA_mul {r m : ℕ} (j : Fin r) (l : ℕ) (hl : l < m * r) :
    nakA r m * SymmetricNakayamaAlgebras.basis r m ℂ ((eN r m).symm (j, ⟨l, by omega⟩)) =
      SymmetricNakayamaAlgebras.basis r m ℂ ((eN r m).symm (prevV j, ⟨l + 1, by omega⟩)) := by
  refine Catalogue.StructAlg.ext fun k => ?_
  rw [nak_mul_basis, nak_basis_apply]
  rw [Finset.sum_eq_single (prevV j, ⟨1, by omega⟩)]
  · simp only [nakA, Equiv.apply_symm_apply, prevV_spec, true_and, ite_true]
    by_cases hk : k = (eN r m).symm (prevV j, ⟨l + 1, by omega⟩)
    · subst hk; simp [add_comm]
    · have : ¬ ((eN r m k).1 = prevV j ∧ 1 + l = ((eN r m k).2 : ℕ)) := by
        rintro ⟨h1, h2⟩
        apply hk
        rw [Equiv.eq_symm_apply]
        exact Prod.ext h1 (Fin.ext (by simp; omega))
      simp [this, hk]
  · intro p _ hp
    simp only [nakA, Equiv.apply_symm_apply]
    split_ifs with h1 h2 <;> try rfl
    exfalso
    apply hp
    rw [h2] at h1
    exact Prod.ext (eq_prevV _ _ h1.1) (Fin.ext h2)
  · simp

theorem nak_bound (r m : ℕ) (hr : 2 ≤ r) :
    2 * (r * (m * r + 1)) + r * (m * r) ≤
      2 * bilinearBorderRank (symmetricNakayamaMultiplication r m ℂ) := by
  classical
  let b := SymmetricNakayamaAlgebras.basis r m ℂ
  let ρ : Fin r × Fin (m * r) → Fin (r * (m * r + 1)) :=
    fun a => (eN r m).symm (a.1, ⟨a.2, by have := a.2.isLt; omega⟩)
  let σ : Fin r × Fin (m * r) → Fin (r * (m * r + 1)) :=
    fun a => (eN r m).symm (prevV a.1, ⟨a.2 + 1, by have := a.2.isLt; omega⟩)
  have hσ : ∀ a a', σ a = σ a' → a = a' := by
    intro a a' h
    have h' := congrArg (eN r m) h
    simp only [σ, Equiv.apply_symm_apply, Prod.mk.injEq, Fin.ext_iff] at h'
    have e : prevV a.1 = prevV a'.1 := Fin.ext h'.1
    have h1 : a.1 = a'.1 := Fin.ext (by rw [← prevV_spec a.1, ← prevV_spec a'.1, e])
    exact Prod.ext h1 (Fin.ext (by omega))
  have hs : ∀ a : Fin r × Fin (m * r), ((a.1 : ℕ) : ℂ) - ((prevV a.1 : ℕ) : ℂ) ≠ 0 := by
    intro a
    rw [sub_ne_zero, Ne, Nat.cast_inj]
    have := a.1.isLt
    simp only [prevV]
    split_ifs <;> omega
  have h := koszul_unit_mul b (nakD r m) (nakA r m) ρ σ
    (fun a => ((a.1 : ℕ) : ℂ) - ((prevV a.1 : ℕ) : ℂ)) hs (fun a a' => by
      have h1 := nakD_mul (r := r) (m := m) (ρ a)
      have h2 := nakA_mul a.1 a.2 a.2.isLt
      have h3 := nakD_mul (r := r) (m := m) (σ a)
      simp only [ρ, σ, Equiv.apply_symm_apply] at h1 h2 h3
      simp only [b, ρ, σ]
      rw [h1, mul_smul_comm, h2, h3]
      simp only [← sub_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      by_cases haa : a = a'
      · subst haa; simp
      · have hne : ¬ σ a = σ a' := fun e => haa (hσ a a' e)
        simp only [σ] at hne
        simp [hne, haa])
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

theorem main (r m : ℕ) (h_r : 2 ≤ r) :
    (((r : ℚ) * (((m : ℚ) * (r : ℚ)) + (1 : ℚ))) + ((⌈(((m : ℚ) * ((r : ℚ) ^ 2)) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.symmetricNakayamaMultiplication r m ℂ) : ℕ) : ℚ) := by
  have hb := nak_bound r m h_r
  generalize OpenTanuki.bilinearBorderRank (Catalogue.symmetricNakayamaMultiplication r m ℂ) = B at hb ⊢
  have hq : ((2 * (r * (m * r + 1)) + r * (m * r) : ℕ) : ℚ) ≤ ((2 * B : ℕ) : ℚ) := by
    exact_mod_cast hb
  push_cast at hq
  have key : ⌈((m : ℚ) * ((r : ℚ) ^ 2)) / (2 : ℚ)⌉ ≤ (B : ℤ) - ((r * (m * r + 1) : ℕ) : ℤ) := by
    rw [Int.ceil_le]
    push_cast
    nlinarith
  have key' : ((⌈((m : ℚ) * ((r : ℚ) ^ 2)) / (2 : ℚ)⌉ : ℤ) : ℚ) ≤
      ((((B : ℤ) - ((r * (m * r + 1) : ℕ) : ℤ)) : ℤ) : ℚ) := by exact_mod_cast key
  push_cast at key'
  linarith

end SymmetricNakayamaAlgebras.R004582