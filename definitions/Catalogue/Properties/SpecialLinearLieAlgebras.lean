import Catalogue.SpecialLinearLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the special linear Lie algebras `sl_n(F)` that the record O000200 asserts.

The map `φ : x ↦ ∑ k, x_k B_k` to the matrices, where `B_k` is the `k`-th basis matrix, an
off-diagonal matrix unit `E_ij` or a difference `E_ii - E_{i+1,i+1}`, is injective and carries the
bracket to the commutator `XY - YX` (`toMatrix_injective`, `toMatrix_mul`); every off-diagonal
matrix unit is a basis matrix (`exists_basisMatrix_eq_single`), and every basis matrix has trace
zero (`trace_basisMatrix`).

* Over every field `F`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* For `n ≥ 2`, over every field in which `2 ≠ 0` and `n ≠ 0`, in particular over every field of
  characteristic zero, `sl_n(F)` is simple (`isSimpleLie`). Let `I` be an ideal with an element
  `x ≠ 0`, and `X := φ(x)`. If an off-diagonal entry `X_ji` is not zero, then
  `[E_ij, [E_ij, X]] = -2 X_ji E_ij` (`single_lie_lie`), so `φ(I)` contains `E_ij`. Otherwise `X`
  is diagonal with trace zero, and since `n ≠ 0` some `X_ii` differs from `X_11`, so that
  `[E_i1, X] = (X_11 - X_ii) E_i1` (`single_lie_diagonal`) and `φ(I)` contains `E_i1`. From one
  off-diagonal matrix unit, brackets with the others give every off-diagonal matrix unit and every
  `E_ii - E_{i+1,i+1} = [E_{i,i+1}, E_{i+1,i}]`, so `I` contains every basis element. -/

namespace Catalogue

open OpenTanuki Properties
open OpenTanuki.Tensor (offDiagonalPositions slBasis)

namespace SpecialLinearLieAlgebras

variable {n : ℕ} {F : Type*} [Field F]

/-- The bracket of `sl_n(F)` is alternating. -/
private theorem mul_self' (x : SpecialLinearLieAlgebras n F) : x * x = 0 :=
  StructAlg.mul_self_of_commutator (basisMatrix n F) slBracket_commutator
    basisMatrix_linearIndependent x

/-- The bracket of `sl_n(F)` satisfies the Jacobi identity in Leibniz form. -/
private theorem leibniz' (x y z : SpecialLinearLieAlgebras n F) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_commutator (basisMatrix n F) slBracket_commutator
    basisMatrix_linearIndependent x y z

/-- The bracket of `sl_n(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (n : ℕ) (F : Type*) [Field F] : IsLie (SpecialLinearLieAlgebras n F) :=
  isLie_of_leibniz mul_self' leibniz'

/-- The bracket of `sl_n(F)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (n : ℕ) (F : Type*) [Field F] :
    IsAnticommutative (SpecialLinearLieAlgebras n F) :=
  mul_self'

/-- The map `φ : x ↦ ∑ k, x_k B_k` from `sl_n(F)` to the `n × n` matrices. -/
noncomputable def toMatrix : SpecialLinearLieAlgebras n F →ₗ[F] Matrix (Fin n) (Fin n) F :=
  StructAlg.sumSMul (basisMatrix n F)

/-- The map to matrices carries the bracket to the commutator. -/
theorem toMatrix_mul (x y : SpecialLinearLieAlgebras n F) :
    toMatrix (x * y) = toMatrix x * toMatrix y - toMatrix y * toMatrix x :=
  StructAlg.sumSMul_mul _ slBracket_commutator x y

/-- The map to matrices is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n) (F := F)) :=
  StructAlg.sumSMul_injective basisMatrix_linearIndependent

/-- The map to matrices sends the `k`-th basis element to the `k`-th basis matrix. -/
private theorem toMatrix_basis (k : Fin (n * n - 1)) :
    toMatrix (basis n F k) = basisMatrix n F k := by
  rw [toMatrix, StructAlg.sumSMul_apply]
  simp [basis, StructAlg.basis_apply]

/-- Every off-diagonal matrix unit `E_ij` is a basis matrix. -/
theorem exists_basisMatrix_eq_single {i j : Fin n} (hij : i ≠ j) :
    ∃ k, basisMatrix n F k = Matrix.single i j 1 := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_offDiag (p := (i, j))).mpr hij)
  have hlen := length_offDiag n
  have hn : 0 < n := Fin.pos i
  have hkn : k < n * n - 1 := by
    have : n ≤ n * n := Nat.le_mul_self n
    omega
  refine ⟨⟨k, hkn⟩, ?_⟩
  ext a b
  simp only [basisMatrix, Matrix.map_apply, slBasis_of_lt hk, hget, Matrix.single_apply]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = j
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

/-- The first basis matrices are the off-diagonal matrix units. -/
private theorem basisMatrix_of_lt {k : Fin (n * n - 1)}
    (hk : (k : ℕ) < (offDiagonalPositions n).length) :
    basisMatrix n F k =
      Matrix.single (offDiagonalPositions n)[(k : ℕ)].1 (offDiagonalPositions n)[(k : ℕ)].2 1 := by
  ext a b
  simp only [basisMatrix, Matrix.map_apply, slBasis_of_lt hk, Matrix.single_apply]
  by_cases ha : a = (offDiagonalPositions n)[(k : ℕ)].1
  · rw [ha]
    by_cases hb : b = (offDiagonalPositions n)[(k : ℕ)].2
    · rw [hb]; simp
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

/-- The basis matrix `E_ii - E_{i+1,i+1}` at the index `m + i`, where `m` is the number of
off-diagonal positions. -/
private theorem basisMatrix_diag {t : ℕ} (ht : (offDiagonalPositions n).length + t < n * n - 1) :
    ∃ p q : Fin n, (q : ℕ) = p + 1 ∧
      basisMatrix n F ⟨(offDiagonalPositions n).length + t, ht⟩ =
        Matrix.single p p 1 - Matrix.single q q 1 := by
  have hlen := length_offDiag n
  have htn : t + 1 < n := by
    have : n ≤ n * n := Nat.le_mul_self n
    omega
  refine ⟨⟨t, by omega⟩, ⟨t + 1, htn⟩, rfl, ?_⟩
  ext a b
  simp only [basisMatrix, Matrix.map_apply, slBasis_of_ge (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff]
  by_cases hab : a = b
  · subst hab
    by_cases h1 : (a : ℕ) = t
    · simp [h1]
    · by_cases h2 : (a : ℕ) = t + 1
      · simp [h2]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · have : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    simp only [this, ↓reduceIte, Int.cast_zero]
    split_ifs <;> first | omega | simp

/-- Every basis matrix has trace zero. -/
theorem trace_basisMatrix (k : Fin (n * n - 1)) : (basisMatrix n F k).trace = 0 := by
  by_cases hk : (k : ℕ) < (offDiagonalPositions n).length
  · rw [Matrix.trace]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Matrix.diag_apply, basisMatrix, Matrix.map_apply, slBasis_of_lt hk]
    rw [ite_eq_right fun h => offDiag_ne hk (h.1.symm.trans h.2), Int.cast_zero]
  · obtain ⟨t, ht⟩ : ∃ t, (k : ℕ) = (offDiagonalPositions n).length + t :=
      ⟨k - (offDiagonalPositions n).length, by omega⟩
    have hk' : k = ⟨(offDiagonalPositions n).length + t, ht ▸ k.2⟩ := Fin.ext ht
    obtain ⟨p, q, _, hpq⟩ := basisMatrix_diag (F := F) (ht ▸ k.2)
    rw [hk', hpq, Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same,
      sub_self]

/-- Every matrix in the image of `φ` has trace zero. -/
private theorem trace_toMatrix (x : SpecialLinearLieAlgebras n F) : (toMatrix x).trace = 0 := by
  rw [toMatrix, StructAlg.sumSMul_apply, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [Matrix.trace_smul, trace_basisMatrix, smul_zero]

/-- For `i ≠ j` and every matrix `X`, `[E_ij, [E_ij, X]] = -2 X_ji E_ij`. -/
theorem single_lie_lie {i j : Fin n} (hij : i ≠ j) (X : Matrix (Fin n) (Fin n) F) :
    Matrix.single i j 1 * (Matrix.single i j 1 * X - X * Matrix.single i j 1) -
        (Matrix.single i j 1 * X - X * Matrix.single i j 1) * Matrix.single i j 1 =
      (-2 * X j i) • Matrix.single i j 1 := by
  have hEE : Matrix.single i j (1 : F) * Matrix.single i j 1 = 0 :=
    Matrix.single_mul_single_of_ne (h := hij.symm) ..
  have e : Matrix.single i j (1 : F) * (Matrix.single i j 1 * X - X * Matrix.single i j 1) -
      (Matrix.single i j 1 * X - X * Matrix.single i j 1) * Matrix.single i j 1 =
      Matrix.single i j 1 * Matrix.single i j 1 * X - 2 • (Matrix.single i j 1 * X *
        Matrix.single i j 1) + X * (Matrix.single i j 1 * Matrix.single i j 1) := by noncomm_ring
  rw [e, hEE, Matrix.single_mul_mul_single, zero_mul, mul_zero, zero_sub, add_zero]
  ext a b
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, one_mul,
    mul_one]
  split_ifs
  · simp only [two_smul, neg_add_rev]
    ring
  · simp

/-- For a diagonal matrix `X` and `i ≠ j`, `[E_ij, X] = (X_jj - X_ii) E_ij`. -/
theorem single_lie_diagonal {i j : Fin n} (X : Matrix (Fin n) (Fin n) F)
    (hX : ∀ a b, a ≠ b → X a b = 0) :
    Matrix.single i j 1 * X - X * Matrix.single i j 1 = (X j j - X i i) • Matrix.single i j 1 := by
  ext a b
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha hb
    simp
  · subst ha
    simp [hb, Ne.symm hb, hX j b (Ne.symm hb)]
  · subst hb
    simp [ha, Ne.symm ha, hX a i ha]
  · simp [ha, hb, Ne.symm ha]

/-- The matrix units multiply as `E_ij E_kl = δ_jk E_il`. -/
private theorem single_mul_single' (i j k l : Fin n) :
    Matrix.single i j (1 : F) * Matrix.single k l 1 =
      if j = k then Matrix.single i l 1 else 0 := by
  split_ifs with h
  · subst h; rw [Matrix.single_mul_single_same, mul_one]
  · exact Matrix.single_mul_single_of_ne (h := h) ..

section Ideal

variable (I : LieIdeal F (SpecialLinearLieAlgebras n F))

/-- The matrices in the image of the ideal `I` under `φ`. -/
private def InI (M : Matrix (Fin n) (Fin n) F) : Prop := ∃ x ∈ I, toMatrix x = M

/-- The image of `I` is closed under bracketing with the image of every element. -/
private theorem InI.lie {M : Matrix (Fin n) (Fin n) F} (hM : InI I M)
    (y : SpecialLinearLieAlgebras n F) :
    InI I (toMatrix y * M - M * toMatrix y) := by
  obtain ⟨x, hx, rfl⟩ := hM
  exact ⟨⁅y, x⁆, I.lie_mem hx, toMatrix_mul y x⟩

/-- The image of `I` is closed under bracketing with every off-diagonal matrix unit. -/
private theorem InI.lie_single {M : Matrix (Fin n) (Fin n) F} (hM : InI I M) {i j : Fin n}
    (hij : i ≠ j) : InI I (Matrix.single i j 1 * M - M * Matrix.single i j 1) := by
  obtain ⟨k, hk⟩ := exists_basisMatrix_eq_single (F := F) hij
  have := hM.lie I (basis n F k)
  rwa [toMatrix_basis, hk] at this

/-- The image of `I` is closed under nonzero scalar factors. -/
private theorem InI.of_smul {M : Matrix (Fin n) (Fin n) F} {c : F} (hc : c ≠ 0)
    (hM : InI I (c • M)) : InI I M := by
  obtain ⟨x, hx, hxM⟩ := hM
  refine ⟨c⁻¹ • x, I.smul_mem _ hx, ?_⟩
  rw [map_smul, hxM, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The image of `I` is closed under negation. -/
private theorem InI.of_neg {M : Matrix (Fin n) (Fin n) F} (hM : InI I (-M)) : InI I M := by
  obtain ⟨x, hx, hxM⟩ := hM
  exact ⟨-x, I.neg_mem hx, by rw [map_neg, hxM, neg_neg]⟩

/-- If the image of `I` contains an off-diagonal matrix unit `E_ij`, it contains `E_il` for every
`l ≠ i`, since `[E_jl, E_ij] = -E_il`. -/
private theorem InI.row {i j : Fin n} (h : InI I (Matrix.single i j 1)) {l : Fin n} (hil : i ≠ l) :
    InI I (Matrix.single i l 1) := by
  by_cases hjl : j = l
  · subst hjl; exact h
  · have := h.lie_single I hjl
    rw [single_mul_single', single_mul_single', ite_eq_right (Ne.symm hil), ite_eq_left rfl,
      zero_sub] at this
    exact this.of_neg

/-- If the image of `I` contains an off-diagonal matrix unit `E_il`, it contains `E_kl` for every
`k ≠ l`, since `[E_ki, E_il] = E_kl`. -/
private theorem InI.col {i l : Fin n} (h : InI I (Matrix.single i l 1)) {k : Fin n} (hkl : k ≠ l) :
    InI I (Matrix.single k l 1) := by
  by_cases hki : k = i
  · subst hki; exact h
  · have := h.lie_single I hki
    rwa [single_mul_single', single_mul_single', ite_eq_left rfl, ite_eq_right (Ne.symm hkl),
      sub_zero] at this

/-- If the image of `I` contains one off-diagonal matrix unit, it contains all of them. -/
private theorem InI.all (h2 : (2 : F) ≠ 0) {i j : Fin n} (hij : i ≠ j)
    (h : InI I (Matrix.single i j 1)) {k l : Fin n} (hkl : k ≠ l) :
    InI I (Matrix.single k l 1) := by
  by_cases hl : l = i
  · subst hl
    -- `[E_kl, [E_kl, E_lk]] = -2 E_kl`
    have hlk := h.row I (Ne.symm hkl)
    have := (hlk.lie_single I hkl).lie_single I hkl
    rw [single_lie_lie hkl, Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩, mul_one] at this
    exact this.of_smul I (neg_ne_zero.mpr h2)
  · exact (h.row I (Ne.symm hl)).col I hkl

/-- Over a field in which `2 ≠ 0` and `n ≠ 0`, the image of an ideal with a nonzero element contains
an off-diagonal matrix unit. -/
private theorem InI.exists_single (h2 : (2 : F) ≠ 0) (hnF : (n : F) ≠ 0)
    {x : SpecialLinearLieAlgebras n F} (hx : x ∈ I) (hx0 : x ≠ 0) :
    ∃ i j : Fin n, i ≠ j ∧ InI I (Matrix.single i j 1) := by
  set X := toMatrix x with hXdef
  have hX : InI I X := ⟨x, hx, rfl⟩
  have hX0 : X ≠ 0 := fun h => hx0 (toMatrix_injective (by rw [← hXdef, h, map_zero]))
  by_cases hoff : ∃ i j : Fin n, i ≠ j ∧ X j i ≠ 0
  · obtain ⟨i, j, hij, hji⟩ := hoff
    have := (hX.lie_single I hij).lie_single I hij
    rw [single_lie_lie hij] at this
    exact ⟨i, j, hij, this.of_smul I (mul_ne_zero (neg_ne_zero.mpr h2) hji)⟩
  · push Not at hoff
    have hdiag : ∀ a b, a ≠ b → X a b = 0 := fun a b hab => hoff b a (Ne.symm hab)
    have hn : 0 < n := by
      by_contra hn
      apply hX0
      ext a
      exact absurd a.2 (by omega)
    set o : Fin n := ⟨0, hn⟩
    obtain ⟨i, hi⟩ : ∃ i, X i i ≠ X o o := by
      by_contra hc
      push Not at hc
      apply hX0
      have htr : X.trace = n * X o o := by
        simp only [Matrix.trace, Matrix.diag_apply]
        rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [trace_toMatrix] at htr
      have hoo : X o o = 0 := (mul_eq_zero.mp htr.symm).resolve_left hnF
      ext a b
      by_cases hab : a = b
      · subst hab; rw [hc a, hoo, Matrix.zero_apply]
      · rw [hdiag a b hab, Matrix.zero_apply]
    have hio : i ≠ o := fun h => hi (by rw [h])
    have := hX.lie_single I hio
    rw [single_lie_diagonal X hdiag] at this
    exact ⟨i, o, hio, this.of_smul I (sub_ne_zero.mpr (Ne.symm hi))⟩

/-- Over a field in which `2 ≠ 0` and `n ≠ 0`, an ideal with a nonzero element contains every
basis element. -/
private theorem basis_mem (h2 : (2 : F) ≠ 0) (hnF : (n : F) ≠ 0)
    {x : SpecialLinearLieAlgebras n F} (hx : x ∈ I) (hx0 : x ≠ 0) (k : Fin (n * n - 1)) :
    basis n F k ∈ I := by
  obtain ⟨i, j, hij, hE⟩ := InI.exists_single I h2 hnF hx hx0
  have hB : InI I (basisMatrix n F k) := by
    by_cases hk : (k : ℕ) < (offDiagonalPositions n).length
    · rw [basisMatrix_of_lt hk]
      exact hE.all I h2 hij (offDiag_ne hk)
    · obtain ⟨t, ht⟩ : ∃ t, (k : ℕ) = (offDiagonalPositions n).length + t :=
        ⟨k - (offDiagonalPositions n).length, by omega⟩
      have hk' : k = ⟨(offDiagonalPositions n).length + t, ht ▸ k.2⟩ := Fin.ext ht
      obtain ⟨p, q, hq, hpq⟩ := basisMatrix_diag (F := F) (ht ▸ k.2)
      have hne : p ≠ q := fun h => by rw [h] at hq; omega
      rw [hk', hpq]
      have := (hE.all I h2 hij hne.symm).lie_single I hne
      rwa [single_mul_single', single_mul_single', ite_eq_left rfl, ite_eq_left rfl] at this
  obtain ⟨y, hy, hyB⟩ := hB
  rw [← toMatrix_basis] at hyB
  rwa [← toMatrix_injective hyB]

end Ideal

/-- For `n ≥ 2`, over every field `F` in which `2 ≠ 0` and `n ≠ 0`, in particular over every field
of characteristic zero, `sl_n(F)` is simple: its bracket is not zero, and its only ideals are `0`
and `sl_n(F)`. -/
theorem isSimpleLie (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (hnF : (n : F) ≠ 0) : IsSimpleLie F (SpecialLinearLieAlgebras n F) := by
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => by simp [i, j, Fin.ext_iff] at h
  obtain ⟨a, ha⟩ := exists_basisMatrix_eq_single (F := F) hij
  obtain ⟨b, hb⟩ := exists_basisMatrix_eq_single (F := F) (Ne.symm hij)
  refine isSimpleLie_of_mem ⟨basis n F a, basis n F b, fun h => ?_⟩
    fun I x hx hx0 => lieIdeal_eq_top_of_basis (basis n F) I (basis_mem I h2 hnF hx hx0)
  have h' := congrArg toMatrix h
  change toMatrix (basis n F a * basis n F b) = toMatrix 0 at h'
  rw [toMatrix_mul, toMatrix_basis, toMatrix_basis, ha, hb, map_zero] at h'
  have := congrFun (congrFun h' i) i
  rw [single_mul_single', single_mul_single', ite_eq_left rfl, ite_eq_left rfl] at this
  simp [Ne.symm hij] at this

end SpecialLinearLieAlgebras

end Catalogue
