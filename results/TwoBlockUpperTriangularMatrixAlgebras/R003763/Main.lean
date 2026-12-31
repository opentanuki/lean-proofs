import Catalogue.TwoBlockUpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with the unit: block diagonal integer matrices `X`, `Y`, with
blocks of sizes `a` and `b` whose commutators are invertible over the integers, have an invertible
commutator in the block upper triangular algebra over every field, so left multiplication by it is
invertible and the border rank is at least `3 (a² + ab + b²) / 2`. -/

namespace TwoBlockUpperTriangularMatrixAlgebras.R003763
open OpenTanuki Catalogue Matrix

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

/-- The matrix of left multiplication by `x` in the basis `b`: the entry `(y, z)` is the
coordinate `z` of `x b_y`. -/
noncomputable def lmat {A : Type*} [Ring A] [Algebra F A] (b : Module.Basis (Fin d) F A) (x : A) :
    Matrix (Fin d) (Fin d) F :=
  Matrix.of fun y z => b.repr (x * b y) z

theorem lmat_mul {A : Type*} [Ring A] [Algebra F A] (b : Module.Basis (Fin d) F A) (x x' : A) :
    lmat b x * lmat b x' = lmat b (x' * x) := by
  ext y z
  simp only [lmat, Matrix.mul_apply, Matrix.of_apply]
  conv_rhs => rw [mul_assoc, ← b.sum_repr (x * b y)]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem lmat_sub {A : Type*} [Ring A] [Algebra F A] (b : Module.Basis (Fin d) F A) (x x' : A) :
    lmat b (x - x') = lmat b x - lmat b x' := by
  ext y z
  simp only [lmat, Matrix.of_apply, Matrix.sub_apply, sub_mul, map_sub, Finsupp.sub_apply]

theorem lmat_one {A : Type*} [Ring A] [Algebra F A] (b : Module.Basis (Fin d) F A) :
    lmat b 1 = 1 := by
  ext y z
  simp only [lmat, Matrix.of_apply, one_mul, Module.Basis.repr_self, Matrix.one_apply,
    Finsupp.single_apply]

/-- The degree-one Koszul bound for an associative algebra with a unit: if the commutator
`X₁ X₂ - X₂ X₁` of two elements is a unit, then the multiplication has border rank at least
`3 dim / 2`. -/
theorem koszul_comm_unit {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    (b : Module.Basis (Fin d) F A) (X₁ X₂ C : A) (hC : C * (X₁ * X₂ - X₂ * X₁) = 1) :
    3 * d ≤ 2 * bilinearBorderRank (LinearMap.mul F A) := by
  have h := koszul_unit_bilinear b (LinearMap.mul F A) ![1, X₁, X₂] (fun y => one_mul y)
    (id : Fin d → Fin d) id (lmat b (-C)) (by
      change (lmat b X₁ * lmat b X₂ - lmat b X₂ * lmat b X₁).submatrix id id * lmat b (-C) = 1
      rw [Matrix.submatrix_id_id, lmat_mul, lmat_mul, ← lmat_sub, lmat_mul,
        show -C * (X₂ * X₁ - X₁ * X₂) = 1 by rw [neg_mul, ← mul_neg, neg_sub]; exact hC, lmat_one])
  rw [Fintype.card_fin] at h
  omega

/-- A block diagonal integer matrix with the blocks `P` and `Q`. -/
noncomputable def blockDiag {a b : ℕ} (P : Matrix (Fin a) (Fin a) ℤ) (Q : Matrix (Fin b) (Fin b) ℤ) :
    Matrix (Fin (a + b)) (Fin (a + b)) ℤ :=
  Matrix.reindexAlgEquiv ℤ ℤ finSumFinEquiv (Matrix.fromBlocks P 0 0 Q)

theorem blockDiag_unit {a b : ℕ} {X Y C : Matrix (Fin a) (Fin a) ℤ}
    {X' Y' C' : Matrix (Fin b) (Fin b) ℤ} (h : C * (X * Y - Y * X) = 1)
    (h' : C' * (X' * Y' - Y' * X') = 1) :
    blockDiag C C' * (blockDiag X X' * blockDiag Y Y' - blockDiag Y Y' * blockDiag X X') = 1 := by
  simp only [blockDiag]
  rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, ← sub_eq_add_neg,
    h, h', Matrix.fromBlocks_one, map_one]

/-- `[[0, 1], [0, 0]]`. -/
def X2m : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
/-- `[[0, 0], [1, 0]]`. -/
def Y2m : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
/-- The inverse `diag(1, -1)` of their commutator. -/
def C2m : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

theorem unit2 : C2m * (X2m * Y2m - Y2m * X2m) = 1 := by
  decide +kernel

/-- The nilpotent `3 × 3` Jordan block. -/
def X3m : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
/-- A matrix whose commutator with the Jordan block is a signed permutation matrix. -/
def Y3m : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 0, 0, 0; 1, 0, 0]
/-- The inverse of their commutator. -/
def C3m : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, -1; 1, 0, 0]

theorem unit3 : C3m * (X3m * Y3m - Y3m * X3m) = 1 := by
  decide +kernel

/-- For every `n ≥ 2` there are integer matrices `X`, `Y` whose commutator is invertible over the
integers: blocks of sizes `2` and `3`. -/
theorem exists_comm_unit (n : ℕ) (hn : 2 ≤ n) :
    ∃ X Y C : Matrix (Fin n) (Fin n) ℤ, C * (X * Y - Y * X) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | h4
    · exact ⟨X2m, Y2m, C2m, unit2⟩
    · exact ⟨X3m, Y3m, C3m, unit3⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      obtain ⟨X, Y, C, h⟩ := ih k (by omega) (by omega)
      exact ⟨blockDiag X X2m, blockDiag Y Y2m, blockDiag C C2m, blockDiag_unit h unit2⟩

theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast this

/-- A block diagonal matrix lies in the algebra of block upper triangular matrices. -/
theorem blockDiag_mem {a b : ℕ} (P : Matrix (Fin a) (Fin a) ℤ) (Q : Matrix (Fin b) (Fin b) ℤ)
    (R : Type*) [CommRing R] :
    (Int.castRingHom R).mapMatrix (blockDiag P Q) ∈
      Matrix.blockTriangularSubalgebra R R (fun i : Fin (a + b) => decide (a ≤ (i : ℕ))) := by
  rw [Matrix.mem_blockTriangularSubalgebra]
  intro i j hij
  have h' : (j : ℕ) < a ∧ a ≤ (i : ℕ) := by
    have key : ∀ x y : Bool, x < y → x = false ∧ y = true := by decide
    obtain ⟨h1, h2⟩ := key _ _ hij
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_le] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨i', rfl⟩ : ∃ i' : Fin b, i = Fin.natAdd a i' :=
    ⟨⟨i - a, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
  obtain ⟨j', rfl⟩ : ∃ j' : Fin a, j = Fin.castAdd b j' := ⟨⟨j, h'.1⟩, rfl⟩
  simp [blockDiag, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]

theorem main (a b : ℕ) (R : Type) [Field R] (h_a : 2 ≤ a) (h_b : 2 ≤ b) :
    ((⌈(((3 : ℚ) * ((((a : ℚ) ^ 2) + ((b : ℚ) ^ 2)) + ((a : ℚ) * (b : ℚ)))) / (2 : ℚ))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.twoBlockUpperTriangularMatrixMultiplication a b R) : ℕ) : ℚ) := by
  obtain ⟨Xa, Ya, Ca, ha⟩ := exists_comm_unit a h_a
  obtain ⟨Xb, Yb, Cb, hb⟩ := exists_comm_unit b h_b
  let mk : Matrix (Fin a) (Fin a) ℤ → Matrix (Fin b) (Fin b) ℤ →
      TwoBlockUpperTriangularMatrixAlgebras a b R := fun P Q =>
    ⟨(Int.castRingHom R).mapMatrix (blockDiag P Q), blockDiag_mem P Q R⟩
  have hC : mk Ca Cb * (mk Xa Xb * mk Ya Yb - mk Ya Yb * mk Xa Xb) = 1 := by
    apply Subtype.ext
    change (Int.castRingHom R).mapMatrix (blockDiag Ca Cb) *
        ((Int.castRingHom R).mapMatrix (blockDiag Xa Xb) *
          (Int.castRingHom R).mapMatrix (blockDiag Ya Yb) -
        (Int.castRingHom R).mapMatrix (blockDiag Ya Yb) *
          (Int.castRingHom R).mapMatrix (blockDiag Xa Xb)) = 1
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, blockDiag_unit ha hb, map_one]
  have : Module.Finite R (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
    Module.Finite.of_basis (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)
  have h : 3 * (a ^ 2 + a * b + b ^ 2) ≤ 2 * bilinearBorderRank
      (twoBlockUpperTriangularMatrixMultiplication a b R) :=
    koszul_comm_unit (TwoBlockUpperTriangularMatrixAlgebras.basis a b R) _ _ _ hC
  refine ceil_le_natCast ?_
  have h' : ((3 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℚ) ≤ ((2 * bilinearBorderRank
      (twoBlockUpperTriangularMatrixMultiplication a b R) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h'
  linarith

end TwoBlockUpperTriangularMatrixAlgebras.R003763