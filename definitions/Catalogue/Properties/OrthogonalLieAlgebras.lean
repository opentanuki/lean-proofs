import Catalogue.OrthogonalLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the orthogonal Lie algebras `so_n(F)` that the record O000201 asserts.

The map `φ : x ↦ ∑ k, x_k A_k` to the matrices, where `A_k = E_ij - E_ji` is the `k`-th basis
matrix, is injective and carries the bracket to the commutator `XY - YX` (`toMatrix_injective`,
`toMatrix_mul`); its image consists of the alternating matrices, those with `Xᵀ = -X` and zero
diagonal (`toMatrix_transpose`, `toMatrix_diag`, `exists_toMatrix_eq`).

* Over every field `F`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* Let `I` be an ideal whose elements have zero brackets with each other, and `X := φ(x)` for some
  `x ∈ I`. For every alternating `Y`, `[X, [Y, X]] = 0` (`comm_comm_eq_zero`). For
  `Y = E_kl - E_lk` with `k ≠ l` the entry `(k, l)` of `[X, [Y, X]]` is
  `-2 X_kl^2 + r_k + r_l`, where `r_k := ∑ a, X_ka^2` (`entry_comm_comm`), so
  `2 X_kl^2 = r_k + r_l`.
  Summing over `l` gives `(4 - n) r_k = S` with `S := ∑ k, r_k`, and summing over `k` gives
  `(4 - 2n) S = 0`. So for `n ≥ 3` and `n ≠ 4`, over every field in which `2`, `n - 2`, and `n - 4`
  are not zero, `S = 0`, every `r_k = 0`, and `X = 0`: `so_n(F)` is semisimple
  (`isSemisimpleLie_of_ne_four`).
* For `n = 4`, over every field in which `2 ≠ 0`, `X + [A, [A, X]]` for `A = E_12 - E_21` (indices
  from `1`) is the part `α A + β (E_34 - E_43)` of `X`, and its bracket with its bracket with
  `E_13 - E_31` has the entries `α^2 + β^2` and `2αβ`, which therefore vanish, so that `α = β = 0`;
  the same holds for the other two pairs, and `so_4(F)` is semisimple (`isSemisimpleLie_four`).
* Hence for `n ≥ 3`, over every field of characteristic zero, `so_n(F)` is semisimple
  (`isSemisimpleLie`).
* Over every field, the alternating matrices with `X_12 = X_34`, `X_13 = -X_24`, and
  `X_14 = X_23` form an ideal of `so_4(F)` (`selfDualIdeal`) other than `0` and `so_4(F)`, so
  `so_4(F)` is not simple (`not_isSimpleLie_four`). -/

namespace Catalogue

open OpenTanuki Properties

namespace OrthogonalLieAlgebras

variable {n : ℕ} {F : Type*} [Field F]

/-- The bracket of `so_n(F)` is alternating. -/
private theorem mul_self' (x : OrthogonalLieAlgebras n F) : x * x = 0 :=
  StructAlg.mul_self_of_commutator (basisMatrix n F) tensor_commutator
    basisMatrix_linearIndependent x

/-- The bracket of `so_n(F)` satisfies the Jacobi identity in Leibniz form. -/
private theorem leibniz' (x y z : OrthogonalLieAlgebras n F) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_commutator (basisMatrix n F) tensor_commutator
    basisMatrix_linearIndependent x y z

/-- The bracket of `so_n(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (n : ℕ) (F : Type*) [Field F] : IsLie (OrthogonalLieAlgebras n F) :=
  isLie_of_leibniz mul_self' leibniz'

/-- The bracket of `so_n(F)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (n : ℕ) (F : Type*) [Field F] :
    IsAnticommutative (OrthogonalLieAlgebras n F) :=
  mul_self'

/-- The map `φ : x ↦ ∑ k, x_k A_k` from `so_n(F)` to the `n × n` matrices. -/
noncomputable def toMatrix : OrthogonalLieAlgebras n F →ₗ[F] Matrix (Fin n) (Fin n) F :=
  StructAlg.sumSMul (basisMatrix n F)

/-- The map to matrices carries the bracket to the commutator. -/
theorem toMatrix_mul (x y : OrthogonalLieAlgebras n F) :
    toMatrix (x * y) = toMatrix x * toMatrix y - toMatrix y * toMatrix x :=
  StructAlg.sumSMul_mul _ tensor_commutator x y

/-- The map to matrices is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n) (F := F)) :=
  StructAlg.sumSMul_injective basisMatrix_linearIndependent

/-- Every alternating matrix is in the image of `φ`. -/
theorem exists_toMatrix_eq (M : Matrix (Fin n) (Fin n) F) (hM : M.transpose = -M)
    (hd : ∀ i, M i i = 0) : ∃ y : OrthogonalLieAlgebras n F, toMatrix y = M :=
  ⟨StructAlg.equivFun.symm (coord n F M), by
    rw [toMatrix, StructAlg.sumSMul_apply]
    exact sum_coord_smul_basisMatrix M hM hd⟩

/-- The matrices in the image of `φ` are skew-symmetric. -/
theorem toMatrix_transpose (x : OrthogonalLieAlgebras n F) :
    (toMatrix x).transpose = -toMatrix x := by
  rw [toMatrix, StructAlg.sumSMul_apply, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Matrix.transpose_smul, basisMatrix_transpose, smul_neg]

/-- The matrices in the image of `φ` have zero diagonal. -/
theorem toMatrix_diag (x : OrthogonalLieAlgebras n F) (i : Fin n) : toMatrix x i i = 0 := by
  rw [toMatrix, StructAlg.sumSMul_apply, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [Matrix.smul_apply, basisMatrix_diag, smul_zero]

/-- The entries of a matrix in the image of `φ` are skew-symmetric. -/
private theorem toMatrix_skew (x : OrthogonalLieAlgebras n F) (a b : Fin n) :
    toMatrix x a b = -toMatrix x b a := by
  have := congrFun (congrFun (toMatrix_transpose x) b) a
  rw [Matrix.transpose_apply, Matrix.neg_apply] at this
  exact this

/-- In an ideal whose elements have zero brackets with each other, `[X, [Y, X]] = 0` for the image
`X` of each element and every alternating matrix `Y`. -/
theorem comm_comm_eq_zero (I : LieIdeal F (OrthogonalLieAlgebras n F))
    (habel : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) {x : OrthogonalLieAlgebras n F} (hx : x ∈ I)
    (Y : Matrix (Fin n) (Fin n) F) (hY : Y.transpose = -Y) (hYd : ∀ i, Y i i = 0) :
    toMatrix x * (Y * toMatrix x - toMatrix x * Y) - (Y * toMatrix x - toMatrix x * Y) * toMatrix x
      = 0 := by
  obtain ⟨y, rfl⟩ := exists_toMatrix_eq Y hY hYd
  have h := congrArg toMatrix (habel x hx ⁅y, x⁆ (I.lie_mem hx))
  change toMatrix (x * (y * x)) = toMatrix 0 at h
  rwa [toMatrix_mul, toMatrix_mul, map_zero] at h

/-- The alternating matrix `E_kl - E_lk`. -/
private def rot (F : Type*) [Field F] (k l : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.single k l 1 - Matrix.single l k 1

/-- The matrix `E_kl - E_lk` is skew-symmetric. -/
private theorem rot_transpose (k l : Fin n) : (rot F k l).transpose = -rot F k l := by
  rw [rot, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]

/-- The matrix `E_kl - E_lk` has zero diagonal. -/
private theorem rot_diag (k l : Fin n) (i : Fin n) : rot F k l i i = 0 := by
  simp only [rot, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp_all

/-- For a skew-symmetric matrix `X` with zero diagonal, `Y := E_kl - E_lk`, and `k ≠ l`, the entry
`(k, l)` of `[X, [Y, X]]` is `-2 X_kl^2 + r_k + r_l` with `r_k := ∑ a, X_ka^2`. -/
theorem entry_comm_comm (X : Matrix (Fin n) (Fin n) F) (hX : ∀ a b, X a b = -X b a)
    (hd : ∀ a, X a a = 0) {k l : Fin n} (hkl : k ≠ l) :
    (X * (rot F k l * X - X * rot F k l) - (rot F k l * X - X * rot F k l) * X) k l =
      -2 * X k l ^ 2 + ∑ a, X k a ^ 2 + ∑ a, X l a ^ 2 := by
  have h1 : ∑ x, X k x * X x k = -∑ a, X k a ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hX a k]; ring
  have h2 : ∑ x, X l x * X x l = -∑ a, X l a ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hX a l]; ring
  simp only [rot, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, sub_mul, mul_sub]
  simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Ne.symm hkl, hkl, hd, Finset.sum_ite_irrel, Finset.sum_const_zero,
    h1, h2]
  ring

/-- For `n ≥ 3` and `n ≠ 4`, over every field in which `2`, `n - 2`, and `n - 4` are not zero,
`so_n(F)` is semisimple: an ideal whose elements have zero brackets with each other is zero. -/
theorem isSemisimpleLie_of_ne_four (n : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (hn2 : (n : F) ≠ 2) (hn4 : (n : F) ≠ 4) : IsSemisimpleLie F (OrthogonalLieAlgebras n F) := by
  refine isSemisimpleLie_of_abelian fun I habel x hx => toMatrix_injective ?_
  rw [map_zero]
  set X := toMatrix x with hXdef
  have hX := toMatrix_skew x
  have hd := toMatrix_diag x
  rw [← hXdef] at hX hd
  set r : Fin n → F := fun k => ∑ a, X k a ^ 2 with hr
  -- `2 X_kl^2 = r_k + r_l` for `k ≠ l`
  have hrel : ∀ k l, k ≠ l → 2 * X k l ^ 2 = r k + r l := by
    intro k l hkl
    have h0 := entry_comm_comm X hX hd hkl
    rw [hXdef, comm_comm_eq_zero I habel hx _ (rot_transpose k l) (rot_diag k l),
      Matrix.zero_apply, ← hXdef] at h0
    simp only [hr]
    linear_combination h0
  -- `(4 - n) r_k = S`
  set S := ∑ k, r k with hS
  have hk : ∀ k, (4 - n) * r k = S := by
    intro k
    have hsum : ∑ l, (2 * X k l ^ 2 - r k - r l) = 2 * X k k ^ 2 - r k - r k :=
      Finset.sum_eq_single k (fun l _ hl => by rw [hrel k l (Ne.symm hl)]; ring) (by simp)
    rw [hd, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    simp only [hr] at hsum ⊢
    rw [hS]
    simp only [hr]
    linear_combination hsum
  -- `(4 - 2n) S = 0`
  have hS0 : S = 0 := by
    have hsum : ∑ k, (4 - n) * r k = ∑ _k : Fin n, S := Finset.sum_congr rfl fun k _ => hk k
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hS] at hsum
    have h42 : (4 - 2 * n : F) ≠ 0 := by
      intro h
      apply hn2
      have : (2 : F) * (2 - n) = 0 := by linear_combination h
      linear_combination -((mul_eq_zero.mp this).resolve_left h2)
    exact (mul_eq_zero.mp (by linear_combination hsum : (4 - 2 * n : F) * S = 0)).resolve_left h42
  have hr0 : ∀ k, r k = 0 := fun k =>
    (mul_eq_zero.mp ((hk k).trans hS0)).resolve_left (sub_ne_zero.mpr (Ne.symm hn4))
  ext a b
  by_cases hab : a = b
  · subst hab
    exact hd a
  · have h := hrel a b hab
    rw [hr0, hr0, add_zero] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h).resolve_left h2)

/-! ### The case `n = 4` -/

/-- The alternating `4 × 4` matrix with the entries `a, b, c, d, e, f` at `(1, 2)`, `(1, 3)`,
`(1, 4)`, `(2, 3)`, `(2, 4)`, `(3, 4)`. -/
private def alt4 (a b c d e f : F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

/-- The matrix `alt4 a b c d e f` is skew-symmetric. -/
private theorem alt4_transpose (a b c d e f : F) :
    (alt4 a b c d e f).transpose = -alt4 a b c d e f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alt4]

/-- The matrix `alt4 a b c d e f` has zero diagonal. -/
private theorem alt4_diag (a b c d e f : F) (i : Fin 4) : alt4 a b c d e f i i = 0 := by
  fin_cases i <;> simp [alt4]

/-- A skew-symmetric `4 × 4` matrix with zero diagonal is `alt4` of its entries above the
diagonal. -/
private theorem eq_alt4 (X : Matrix (Fin 4) (Fin 4) F) (hX : ∀ a b, X a b = -X b a)
    (hd : ∀ a, X a a = 0) : X = alt4 (X 0 1) (X 0 2) (X 0 3) (X 1 2) (X 1 3) (X 2 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alt4] <;> first | exact hd _ | exact hX _ _

/-- The commutator `PQ - QP` of matrices. -/
private def comm (P Q : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 4) (Fin 4) F := P * Q - Q * P

/-- The tactic for identities between `4 × 4` matrices. -/
local macro "mat4" : tactic =>
  `(tactic| (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alt4, comm, Matrix.mul_apply, Fin.sum_univ_four] <;> ring))

/-- For `A = E_12 - E_21`, `X + [A, [A, X]]` keeps the entries `X_12` and `X_34` of `X`. -/
private theorem proj_01 (a b c d e f : F) :
    alt4 a b c d e f + comm (alt4 1 0 0 0 0 0) (comm (alt4 1 0 0 0 0 0) (alt4 a b c d e f)) =
      alt4 a 0 0 0 0 f := by mat4

/-- For `U = α (E_12 - E_21) + β (E_34 - E_43)` and `B = E_13 - E_31`, the entries of
`[U, [B, U]]` are `α^2 + β^2` and `-2αβ`. -/
private theorem lie_01 (α β : F) :
    comm (alt4 α 0 0 0 0 β) (comm (alt4 0 1 0 0 0 0) (alt4 α 0 0 0 0 β)) =
      alt4 0 (α * α + β * β) 0 0 (-(2 * α * β)) 0 := by mat4

/-- For `A = E_13 - E_31`, `X + [A, [A, X]]` keeps the entries `X_13` and `X_24` of `X`. -/
private theorem proj_02 (a b c d e f : F) :
    alt4 a b c d e f + comm (alt4 0 1 0 0 0 0) (comm (alt4 0 1 0 0 0 0) (alt4 a b c d e f)) =
      alt4 0 b 0 0 e 0 := by mat4

/-- For `U = α (E_13 - E_31) + β (E_24 - E_42)` and `B = E_12 - E_21`, the entries of
`[U, [B, U]]` are `α^2 + β^2` and `-2αβ`. -/
private theorem lie_02 (α β : F) :
    comm (alt4 0 α 0 0 β 0) (comm (alt4 1 0 0 0 0 0) (alt4 0 α 0 0 β 0)) =
      alt4 (α * α + β * β) 0 0 0 0 (-(2 * α * β)) := by mat4

/-- For `A = E_14 - E_41`, `X + [A, [A, X]]` keeps the entries `X_14` and `X_23` of `X`. -/
private theorem proj_03 (a b c d e f : F) :
    alt4 a b c d e f + comm (alt4 0 0 1 0 0 0) (comm (alt4 0 0 1 0 0 0) (alt4 a b c d e f)) =
      alt4 0 0 c d 0 0 := by mat4

/-- For `U = α (E_14 - E_41) + β (E_23 - E_32)` and `B = E_12 - E_21`, the entries of
`[U, [B, U]]` are `α^2 + β^2` and `2αβ`. -/
private theorem lie_03 (α β : F) :
    comm (alt4 0 0 α β 0 0) (comm (alt4 1 0 0 0 0 0) (alt4 0 0 α β 0 0)) =
      alt4 (α * α + β * β) 0 0 0 0 (2 * α * β) := by mat4

/-- In an ideal of `so_4(F)` whose elements have zero brackets with each other, with `X = φ(x)` for
some element `x`, alternating matrices `A` and `B` with `X + [A, [A, X]] = U` give
`[U, [B, U]] = 0`. -/
private theorem step4 (I : LieIdeal F (OrthogonalLieAlgebras 4 F))
    (habel : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) {x : OrthogonalLieAlgebras 4 F} (hx : x ∈ I)
    {A B U : Matrix (Fin 4) (Fin 4) F} (hA : A.transpose = -A) (hAd : ∀ i, A i i = 0)
    (hB : B.transpose = -B) (hBd : ∀ i, B i i = 0)
    (hU : toMatrix x + comm A (comm A (toMatrix x)) = U) : comm U (comm B U) = 0 := by
  obtain ⟨a, rfl⟩ := exists_toMatrix_eq A hA hAd
  obtain ⟨b, rfl⟩ := exists_toMatrix_eq B hB hBd
  have hu : x + a * (a * x) ∈ I := I.add_mem hx (I.lie_mem (I.lie_mem hx))
  have hw : b * (x + a * (a * x)) ∈ I := I.lie_mem hu
  have h := congrArg toMatrix (habel _ hu _ hw)
  change toMatrix ((x + a * (a * x)) * (b * (x + a * (a * x)))) = toMatrix 0 at h
  have hux : toMatrix (x + a * (a * x)) = U := by
    rw [← hU, map_add, toMatrix_mul, toMatrix_mul]
    rfl
  rw [toMatrix_mul, toMatrix_mul, hux, map_zero] at h
  exact h

/-- Over a field in which `2 ≠ 0`, `α^2 + β^2 = 0` and `2αβ = 0` force `α = β = 0`. -/
private theorem eq_zero_of_sq (h2 : (2 : F) ≠ 0) {α β : F} (h1 : α * α + β * β = 0)
    (h : 2 * α * β = 0) : α = 0 ∧ β = 0 := by
  have hab : α * β = 0 := (mul_eq_zero.mp (by rw [← mul_assoc]; exact h)).resolve_left h2
  rcases mul_eq_zero.mp hab with ha | hb
  · rw [ha, zero_mul, zero_add] at h1
    exact ⟨ha, mul_self_eq_zero.mp h1⟩
  · rw [hb, mul_zero, add_zero] at h1
    exact ⟨mul_self_eq_zero.mp h1, hb⟩

/-- Over a field in which `2 ≠ 0`, `so_4(F)` is semisimple: an ideal whose elements have zero
brackets with each other is zero. -/
theorem isSemisimpleLie_four (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    IsSemisimpleLie F (OrthogonalLieAlgebras 4 F) := by
  refine isSemisimpleLie_of_abelian fun I habel x hx => toMatrix_injective ?_
  rw [map_zero]
  have hX := eq_alt4 (toMatrix x) (toMatrix_skew x) (toMatrix_diag x)
  have s1 := step4 I habel hx (alt4_transpose 1 0 0 0 0 0) (alt4_diag 1 0 0 0 0 0)
    (alt4_transpose 0 1 0 0 0 0) (alt4_diag 0 1 0 0 0 0) (by rw [hX, proj_01])
  have s2 := step4 I habel hx (alt4_transpose 0 1 0 0 0 0) (alt4_diag 0 1 0 0 0 0)
    (alt4_transpose 1 0 0 0 0 0) (alt4_diag 1 0 0 0 0 0) (by rw [hX, proj_02])
  have s3 := step4 I habel hx (alt4_transpose 0 0 1 0 0 0) (alt4_diag 0 0 1 0 0 0)
    (alt4_transpose 1 0 0 0 0 0) (alt4_diag 1 0 0 0 0 0) (by rw [hX, proj_03])
  rw [lie_01] at s1
  rw [lie_02] at s2
  rw [lie_03] at s3
  have e1 := eq_zero_of_sq h2 (by simpa [alt4] using congrFun (congrFun s1 0) 2)
    (by simpa [alt4] using congrFun (congrFun s1 1) 3)
  have e2 := eq_zero_of_sq h2 (by simpa [alt4] using congrFun (congrFun s2 0) 1)
    (by simpa [alt4] using congrFun (congrFun s2 2) 3)
  have e3 := eq_zero_of_sq h2 (by simpa [alt4] using congrFun (congrFun s3 0) 1)
    (by simpa [alt4] using congrFun (congrFun s3 2) 3)
  rw [hX, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alt4]

/-- For `n ≥ 3`, over every field of characteristic zero, `so_n(F)` is semisimple. -/
theorem isSemisimpleLie (n : ℕ) (hn : 3 ≤ n) (F : Type*) [Field F] [CharZero F] :
    IsSemisimpleLie F (OrthogonalLieAlgebras n F) := by
  by_cases h4 : n = 4
  · subst h4
    exact isSemisimpleLie_four F two_ne_zero
  · refine isSemisimpleLie_of_ne_four n F two_ne_zero (fun h => ?_) (fun h => ?_)
    · have : n = 2 := by exact_mod_cast h
      omega
    · exact h4 (by exact_mod_cast h)

/-- The alternating `4 × 4` matrices with `X_12 = X_34`, `X_13 = -X_24`, and `X_14 = X_23`, the
eigenspace of the Hodge star for the eigenvalue `1`: an ideal of `so_4(F)`. -/
def selfDualIdeal (F : Type*) [Field F] : LieIdeal F (OrthogonalLieAlgebras 4 F) where
  carrier := {x | toMatrix x 0 1 = toMatrix x 2 3 ∧ toMatrix x 0 2 = -toMatrix x 1 3 ∧
    toMatrix x 0 3 = toMatrix x 1 2}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at hx hy ⊢
    exact ⟨by rw [hx.1, hy.1], by rw [hx.2.1, hy.2.1, neg_add], by rw [hx.2.2, hy.2.2]⟩
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, map_smul, Matrix.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨by rw [hx.1], by rw [hx.2.1, mul_neg], by rw [hx.2.2]⟩
  lie_mem := fun {y x} hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    change toMatrix (y * x) 0 1 = toMatrix (y * x) 2 3 ∧
      toMatrix (y * x) 0 2 = -toMatrix (y * x) 1 3 ∧ toMatrix (y * x) 0 3 = toMatrix (y * x) 1 2
    rw [toMatrix_mul, eq_alt4 (toMatrix y) (toMatrix_skew y) (toMatrix_diag y),
      eq_alt4 (toMatrix x) (toMatrix_skew x) (toMatrix_diag x), ← hx.1,
      show toMatrix x 1 3 = -toMatrix x 0 2 by rw [hx.2.1, neg_neg], ← hx.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> simp [alt4] <;> ring

/-- Over every field `F`, `so_4(F)` is not simple: the self-dual alternating matrices form an ideal
other than `0` and `so_4(F)`. -/
theorem not_isSimpleLie_four (F : Type*) [Field F] :
    ¬ IsSimpleLie F (OrthogonalLieAlgebras 4 F) := by
  obtain ⟨u, hu⟩ := exists_toMatrix_eq (alt4 (1 : F) 0 0 0 0 1) (alt4_transpose _ _ _ _ _ _)
    (alt4_diag _ _ _ _ _ _)
  obtain ⟨v, hv⟩ := exists_toMatrix_eq (alt4 (1 : F) 0 0 0 0 0) (alt4_transpose _ _ _ _ _ _)
    (alt4_diag _ _ _ _ _ _)
  refine not_isSimpleLie_of_ideal (selfDualIdeal F) (fun h => ?_) (fun h => ?_)
  · have hmem : u ∈ selfDualIdeal F := by
      show _ ∧ _ ∧ _
      rw [hu]
      simp [alt4]
    rw [h, LieSubmodule.mem_bot] at hmem
    have := congrFun (congrFun hu 0) 1
    rw [hmem, map_zero] at this
    simp [alt4] at this
  · have hmem : v ∈ selfDualIdeal F := h ▸ LieSubmodule.mem_top v
    have := hmem.1
    rw [hv] at this
    simp [alt4] at this

end OrthogonalLieAlgebras

end Catalogue
