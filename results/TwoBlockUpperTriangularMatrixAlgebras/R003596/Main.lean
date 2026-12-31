import Catalogue.TwoBlockUpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with the unit: restricting the first factor to the identity, diag(0, D) and diag(0, P) with D = diag(0, …, b-1) and P the cyclic shift, the commutator acts on the b × b block by left multiplication with [P, D], which is invertible over the complex numbers, so the border rank is at least (2(b² + b + 1) + b²)/2. -/

namespace TwoBlockUpperTriangularMatrixAlgebras.R003596
open OpenTanuki Matrix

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


/-- The cyclic shift `e_{b+1} ↦ e_b`, with `e_0 ↦ e_{q-1}`. -/
def shiftM (q : ℕ) : Matrix (Fin q) (Fin q) ℤ := fun b a =>
  if (a : ℕ) = b + 1 ∨ ((b : ℕ) + 1 = q ∧ (a : ℕ) = 0) then 1 else 0

/-- The diagonal matrix `diag(0, 1, …, q - 1)`. -/
def diagM (q : ℕ) : Matrix (Fin q) (Fin q) ℤ := Matrix.diagonal fun b => (b : ℤ)

/-- `q - 1` times the inverse of the commutator of the shift and the diagonal matrix. -/
def invM (q : ℕ) : Matrix (Fin q) (Fin q) ℤ := fun a c =>
  if (a : ℕ) = c + 1 then (q : ℤ) - 1 else if ((c : ℕ) + 1 = q ∧ (a : ℕ) = 0) then -1 else 0

theorem comm_mul_invM (q : ℕ) (hq : 2 ≤ q) :
    (shiftM q * diagM q - diagM q * shiftM q) * invM q = ((q : ℤ) - 1) • 1 := by
  ext b c
  rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [diagM, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_sub_distrib]
  have hb := b.isLt
  have hc := c.isLt
  by_cases hbq : (b : ℕ) + 1 < q
  · rw [Finset.sum_eq_single ⟨(b : ℕ) + 1, hbq⟩]
    · simp only [shiftM, invM, true_or, ite_true]
      have h1 : ¬ ((c : ℕ) + 1 = q ∧ (b : ℕ) + 1 = 0) := by omega
      by_cases hbc : b = c
      · subst hbc; simp; ring
      · have hv : ¬ ((b : ℕ) = c) := fun h => hbc (Fin.ext h)
        simp [hv, hbc]
    · intro a _ ha
      have : ¬ ((a : ℕ) = b + 1 ∨ ((b : ℕ) + 1 = q ∧ (a : ℕ) = 0)) := by
        rintro (h | ⟨h, _⟩)
        · exact ha (Fin.ext h)
        · omega
      simp [shiftM, this]
    · simp
  · have hbq' : (b : ℕ) + 1 = q := by omega
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [shiftM, invM, hbq', true_and, or_true, ite_true]
      have h0 : ¬ ((0 : ℕ) = (b : ℕ) + 1) := by omega
      have h0' : ¬ ((0 : ℕ) = (c : ℕ) + 1) := by omega
      simp only [h0', ite_false]
      by_cases hbc : b = c
      · subst hbc; simp [hbq']; push_cast [← hbq']; ring
      · have : ¬ ((c : ℕ) + 1 = q) := fun h => hbc (Fin.ext (by omega))
        simp [this, hbc]
    · intro a _ ha
      have : ¬ ((a : ℕ) = b + 1 ∨ ((b : ℕ) + 1 = q ∧ (a : ℕ) = 0)) := by
        rintro (h | ⟨_, h⟩)
        · omega
        · exact ha (Fin.ext h)
      simp [shiftM, this]
    · simp


open Catalogue TwoBlockUpperTriangularMatrixAlgebras

theorem mul_single_apply' {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k l i j : Fin m) :
    (M * (Matrix.single k l (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ)) i j = if l = j then M i k else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
  by_cases h : l = j
  · subst h; simp
  · simp [h]

theorem exists_tbc {b : ℕ} (w : Fin (1 ^ 2 + 1 * b + b ^ 2)) :
    ∃ i j h, twoBlockCoord 1 b i j h = w := by
  set x := positionEquiv (twoBlockPattern 1 b) (Fin.cast (length_twoBlockPositions 1 b).symm w) with hx
  have hp : (x.1.1 : ℕ) < 1 ∨ 1 ≤ (x.1.2 : ℕ) := by simpa [twoBlockPattern] using x.2
  refine ⟨x.1.1, x.1.2, hp, ?_⟩
  unfold twoBlockCoord
  rw [show (⟨(x.1.1, x.1.2), _⟩ : {y : Fin (1 + b) × Fin (1 + b) // twoBlockPattern 1 b y = true}) = x
    from rfl, hx, Equiv.symm_apply_apply]
  exact Fin.ext rfl

theorem tbc_inj {b : ℕ} {i j i' j' : Fin (1 + b)} {h h'}
    (e : twoBlockCoord 1 b i j h = twoBlockCoord 1 b i' j' h') : i = i' ∧ j = j' := by
  unfold twoBlockCoord at e
  have e2 := (positionEquiv _).symm.injective (Fin.cast_injective _ e)
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at e2
  exact e2

theorem coeff_mul {b : ℕ} (X : TwoBlockUpperTriangularMatrixAlgebras 1 b ℂ) (k l p q : Fin (1 + b))
    (hkl) (hpq) :
    (basis 1 b ℂ).repr (X * basis 1 b ℂ (twoBlockCoord 1 b k l hkl)) (twoBlockCoord 1 b p q hpq) =
      if l = q then (X : Matrix (Fin (1 + b)) (Fin (1 + b)) ℂ) p k else 0 := by
  rw [basis_repr, Subalgebra.coe_mul, basis_apply, mul_single_apply']

/-- The block diagonal matrix `diag(0, D)` with `D = diag(0, 1, …, b - 1)`. -/
def M1 (b : ℕ) : TwoBlockUpperTriangularMatrixAlgebras 1 b ℂ :=
  ⟨Matrix.of fun i j => if i = j ∧ 1 ≤ (i : ℕ) then (((i : ℕ) - 1 : ℕ) : ℂ) else 0,
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      have : ¬ (1 ≤ (j : ℕ)) := by
        intro hj
        cases hx : decide (1 ≤ (i : ℕ))
        · simp [hj, hx] at h; exact absurd h (by decide)
        · simp [hj, hx] at h
      simp only [Matrix.of_apply]
      rw [ite_eq_right_iff]
      rintro ⟨rfl, h2⟩; exact absurd h2 this⟩

/-- The block diagonal matrix `diag(0, P)` with the cyclic shift `P` on the second block. -/
def M2 (b : ℕ) : TwoBlockUpperTriangularMatrixAlgebras 1 b ℂ :=
  ⟨Matrix.of fun i j => if 1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ (((j : ℕ) - 1 = (i : ℕ) - 1 + 1) ∨
      ((i : ℕ) - 1 + 1 = b ∧ (j : ℕ) - 1 = 0)) then 1 else 0,
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      have : ¬ (1 ≤ (j : ℕ)) := by
        intro hj
        cases hx : decide (1 ≤ (i : ℕ))
        · simp [hj, hx] at h; exact absurd h (by decide)
        · simp [hj, hx] at h
      simp only [Matrix.of_apply]
      rw [ite_eq_right_iff]
      rintro ⟨_, h2, _⟩; exact absurd h2 this⟩

theorem G_apply (b : ℕ) (p k : Fin b) :
    (shiftM b * diagM b - diagM b * shiftM b) p k = shiftM b p k * (k : ℤ) - (p : ℤ) * shiftM b p k := by
  simp [diagM, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem left_inv (b : ℕ) (hb : 2 ≤ b) :
    (((b : ℂ) - 1)⁻¹ • (invM b).map (Int.castRingHom ℂ)) *
      (shiftM b * diagM b - diagM b * shiftM b).map (Int.castRingHom ℂ) = 1 := by
  have h : (shiftM b * diagM b - diagM b * shiftM b).map (Int.castRingHom ℂ) *
      (invM b).map (Int.castRingHom ℂ) = ((b : ℂ) - 1) • (1 : Matrix (Fin b) (Fin b) ℂ) := by
    rw [← Matrix.map_mul, comm_mul_invM b hb]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hb1 : ((b : ℂ) - 1) ≠ 0 := by
    have : (b : ℂ) ≠ 1 := by exact_mod_cast (show b ≠ 1 by omega)
    exact sub_ne_zero.mpr this
  apply mul_eq_one_comm.mp
  rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hb1, one_smul]

theorem N1_apply {b : ℕ} (k l p q : Fin (1 + b)) (hkl) (hpq) :
    (basis 1 b ℂ).repr (M1 b * basis 1 b ℂ (twoBlockCoord 1 b k l hkl)) (twoBlockCoord 1 b p q hpq) =
      if l = q ∧ p = k ∧ 1 ≤ (p : ℕ) then (((p : ℕ) - 1 : ℕ) : ℂ) else 0 := by
  rw [coeff_mul]
  simp only [M1, Matrix.of_apply]
  by_cases h1 : l = q <;> by_cases h2 : p = k <;> by_cases h3 : 1 ≤ (p : ℕ) <;> simp [h1, h2, h3]

theorem N1_ne {b : ℕ} (k l : Fin (1 + b)) (hkl) (w : Fin (1 ^ 2 + 1 * b + b ^ 2))
    (hw : w ≠ twoBlockCoord 1 b k l hkl) :
    (basis 1 b ℂ).repr (M1 b * basis 1 b ℂ (twoBlockCoord 1 b k l hkl)) w = 0 := by
  obtain ⟨p, q, hpq, rfl⟩ := exists_tbc w
  rw [N1_apply]
  split_ifs with h
  · obtain ⟨h1, h2, _⟩ := h
    subst h1 h2
    exact absurd rfl hw
  · rfl

theorem N1_ne' {b : ℕ} (p q : Fin (1 + b)) (hpq) (w : Fin (1 ^ 2 + 1 * b + b ^ 2))
    (hw : w ≠ twoBlockCoord 1 b p q hpq) :
    (basis 1 b ℂ).repr (M1 b * basis 1 b ℂ w) (twoBlockCoord 1 b p q hpq) = 0 := by
  obtain ⟨k, l, hkl, rfl⟩ := exists_tbc w
  rw [N1_apply]
  split_ifs with h
  · obtain ⟨h1, h2, _⟩ := h
    subst h1 h2
    exact absurd rfl hw
  · rfl

theorem N2_apply {b : ℕ} (k' l' p' q' : Fin b) :
    (basis 1 b ℂ).repr (M2 b * basis 1 b ℂ (twoBlockCoord 1 b (Fin.natAdd 1 k') (Fin.natAdd 1 l')
      (Or.inr (by simp)))) (twoBlockCoord 1 b (Fin.natAdd 1 p') (Fin.natAdd 1 q') (Or.inr (by simp))) =
      if l' = q' then ((shiftM b p' k' : ℤ) : ℂ) else 0 := by
  rw [coeff_mul]
  by_cases h1 : l' = q'
  · subst h1
    simp only [ite_true]
    show (if 1 ≤ 1 + (p' : ℕ) ∧ 1 ≤ 1 + (k' : ℕ) ∧ (1 + (k' : ℕ) - 1 = 1 + (p' : ℕ) - 1 + 1 ∨
        1 + (p' : ℕ) - 1 + 1 = b ∧ 1 + (k' : ℕ) - 1 = 0) then (1 : ℂ) else 0) = _
    have e1 : 1 + (k' : ℕ) - 1 = k' := by omega
    have e2 : 1 + (p' : ℕ) - 1 = p' := by omega
    simp only [e1, e2, shiftM]
    by_cases h3 : ((k' : ℕ) = p' + 1 ∨ (p' : ℕ) + 1 = b ∧ (k' : ℕ) = 0) <;> simp [h3]
  · have h1' : Fin.natAdd 1 l' ≠ Fin.natAdd 1 q' := fun h => h1 (Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega))
    simp [h1', h1]

theorem border_bound (b : ℕ) (hb : 2 ≤ b) :
    2 * (1 ^ 2 + 1 * b + b ^ 2) + b * b ≤
      2 * OpenTanuki.bilinearBorderRank (twoBlockUpperTriangularMatrixMultiplication 1 b ℂ) := by
  classical
  let B := basis 1 b ℂ
  let f := twoBlockUpperTriangularMatrixMultiplication 1 b ℂ
  let X : Fin 3 → TwoBlockUpperTriangularMatrixAlgebras 1 b ℂ := ![1, M1 b, M2 b]
  have h0 : ∀ y, f (X 0) y = y := fun y => one_mul y
  let ρ : Fin b × Fin b → Fin (1 ^ 2 + 1 * b + b ^ 2) := fun a =>
    twoBlockCoord 1 b (Fin.natAdd 1 a.1) (Fin.natAdd 1 a.2) (Or.inr (by simp))
  let H : Matrix (Fin b) (Fin b) ℂ := ((b : ℂ) - 1)⁻¹ • (invM b).map (Int.castRingHom ℂ)
  let G : Matrix (Fin b) (Fin b) ℂ := (shiftM b * diagM b - diagM b * shiftM b).map (Int.castRingHom ℂ)
  let W : Matrix (Fin b × Fin b) (Fin b × Fin b) ℂ := fun a' a'' => if a'.2 = a''.2 then H a''.1 a'.1 else 0
  have hHG : H * G = 1 := left_inv b hb
  have hρne : ∀ a a' : Fin b × Fin b, a ≠ a' → ρ a ≠ ρ a' := by
    intro a a' hne he
    obtain ⟨h1, h2⟩ := tbc_inj he
    apply hne
    exact Prod.ext (Fin.ext (by have := congrArg Fin.val h1; simp at this; omega))
      (Fin.ext (by have := congrArg Fin.val h2; simp at this; omega))
  have hW : (Matrix.of (fun y z => B.repr (f (M1 b) (B y)) z) *
      Matrix.of (fun y z => B.repr (f (M2 b) (B y)) z) -
      Matrix.of (fun y z => B.repr (f (M2 b) (B y)) z) *
      Matrix.of (fun y z => B.repr (f (M1 b) (B y)) z)).submatrix ρ ρ * W = 1 := by
    ext a a''
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    have key : ∀ a' : Fin b × Fin b,
        (∑ w, B.repr (f (M1 b) (B (ρ a))) w * B.repr (f (M2 b) (B w)) (ρ a')) -
          (∑ w, B.repr (f (M2 b) (B (ρ a))) w * B.repr (f (M1 b) (B w)) (ρ a')) =
        if a.2 = a'.2 then G a'.1 a.1 else 0 := by
      intro a'
      rw [Finset.sum_eq_single (ρ a) (fun w _ hw => by
          show B.repr (M1 b * B (ρ a)) w * _ = 0
          rw [N1_ne _ _ _ w hw, zero_mul]) (by simp),
        Finset.sum_eq_single (ρ a') (fun w _ hw => by
          show _ * B.repr (M1 b * B w) (ρ a') = 0
          rw [N1_ne' _ _ _ w hw, mul_zero]) (by simp)]
      show B.repr (M1 b * B (ρ a)) (ρ a) * B.repr (M2 b * B (ρ a)) (ρ a') -
        B.repr (M2 b * B (ρ a)) (ρ a') * B.repr (M1 b * B (ρ a')) (ρ a') = _
      simp only [ρ, B, N1_apply, N2_apply]
      simp only [Fin.natAdd, and_self, le_add_iff_nonneg_right, zero_le, ite_true]
      have e1 : 1 + (a.1 : ℕ) - 1 = a.1 := by omega
      have e2 : 1 + (a'.1 : ℕ) - 1 = a'.1 := by omega
      simp only [e1, e2, G, Matrix.map_apply, G_apply, eq_intCast, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun a' _ => by rw [key a'], Fintype.sum_prod_type]
    have inner : ∀ p' : Fin b, (∑ q' : Fin b, (if a.2 = q' then G p' a.1 else 0) *
        W (p', q') a'') = if a.2 = a''.2 then H a''.1 p' * G p' a.1 else 0 := by
      intro p'
      simp only [W, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      by_cases h : a.2 = a''.2 <;> simp [h, mul_comm]
    rw [Finset.sum_congr rfl fun p' _ => inner p', Finset.sum_ite_irrel, Finset.sum_const_zero]
    have hmul : (∑ p' : Fin b, H a''.1 p' * G p' a.1) = (H * G) a''.1 a.1 := rfl
    rw [hmul, hHG, Matrix.one_apply, Matrix.one_apply]
    by_cases h2 : a.2 = a''.2
    · by_cases h1 : a''.1 = a.1
      · have : a = a'' := Prod.ext h1.symm h2
        simp [this]
      · have : a ≠ a'' := fun e => h1 (by rw [e])
        simp [h1, h2, this]
    · have : a ≠ a'' := fun e => h2 (by rw [e])
      simp [h2, this]
  have hb' := koszul_unit_bilinear B f X h0 ρ ρ W hW
  simpa using hb'

theorem main (b : ℕ) (h_b : 2 ≤ b) :
    (((((b : ℚ) ^ 2) + (b : ℚ)) + (1 : ℚ)) + ((⌈(((b : ℚ) ^ 2) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.twoBlockUpperTriangularMatrixMultiplication 1 b ℂ) : ℕ) : ℚ) := by
  have hb := border_bound b h_b
  have hb' : ((2 * (1 ^ 2 + 1 * b + b ^ 2) + b * b : ℕ) : ℚ) ≤
      ((2 * OpenTanuki.bilinearBorderRank (twoBlockUpperTriangularMatrixMultiplication 1 b ℂ) : ℕ) : ℚ) := by
    exact_mod_cast hb
  push_cast at hb'
  have hceil : ⌈((b : ℚ) ^ 2) / 2⌉ ≤
      ((OpenTanuki.bilinearBorderRank (twoBlockUpperTriangularMatrixMultiplication 1 b ℂ) : ℕ) : ℤ) -
        ((b ^ 2 + b + 1 : ℕ) : ℤ) := by
    rw [Int.ceil_le, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    push_cast
    linarith
  have hc := (Int.cast_le (R := ℚ)).mpr hceil
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hc
  push_cast at hc
  linarith

end TwoBlockUpperTriangularMatrixAlgebras.R003596