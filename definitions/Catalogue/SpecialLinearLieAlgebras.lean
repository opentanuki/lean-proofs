import Catalogue.Support.CliffordLie
import OpenTanuki.Catalogue.IntTables
import Mathlib.Algebra.Lie.Killing

/-! The special linear Lie algebras `sl_n(F)` and their maps: O000200 (Special linear Lie
algebras), M000450 (Special linear Lie bracket), M000700 (Special linear Lie algebra Killing form),
and M000950 (Special linear Lie algebra p-map).

The Lie algebra `sl_n(F)` is given by its structure constants `OpenTanuki.Tensor.slBracket F n`, the
coordinates of the commutators of the basis matrices `OpenTanuki.Tensor.slBasis n k`: the
off-diagonal matrix units `E_ij` in lexicographic order of `(i, j)`, listed by
`OpenTanuki.Tensor.offDiagonalPositions n`, followed by `H_i := E_ii - E_{i+1,i+1}`. The
coordinates `OpenTanuki.Tensor.slCoord n k` of a trace-zero matrix are its off-diagonal entries
followed by the partial sums of its diagonal, and they reconstruct it
(`SpecialLinearLieAlgebras.sum_slCoord_smul_slBasis`), so the map to `M_n(F)` sending the `k`-th
basis element to the `k`-th basis matrix carries the bracket to the commutator `XY - YX`, which
makes `sl_n(F)` a Lie algebra. Its dimension `n^2 - 1` is written `n * n - 1`.

The record takes `n ≥ 2` and a field `F`; the algebra and its bracket are defined for every `n`,
the definitions agreeing with the record for `n ≥ 2`. The Killing form, with values vectors with one
coordinate, is Mathlib's `killingForm`, the trace of `ad_x ad_y`. The `p`-map takes the
characteristic `p` of `F` as a parameter and gives the coordinates of the matrix power `x^p` of the
generic element as polynomials in its coordinates. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module
open OpenTanuki.Tensor (offDiagonalPositions slBasis slCoord slBracket)

/-- The special linear Lie algebra `sl_n(F)` of trace-zero `n × n` matrices over a field `F`, with
the bracket `[X, Y] := XY - YX` as product, in the basis of the off-diagonal matrix units `E_ij` in
lexicographic order followed by `H_i := E_ii - E_{i+1,i+1}`: the algebra with structure constants
`Tensor.slBracket F n`. -/
abbrev SpecialLinearLieAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (slBracket F n)

/-- The basis `E_ij` (`i ≠ j`, in lexicographic order), `H_1, …, H_{n-1}` of `sl_n(F)`. -/
noncomputable def SpecialLinearLieAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n * n - 1)) F (SpecialLinearLieAlgebras n F) :=
  StructAlg.basis

/-- The basis matrices `E_ij` (`i ≠ j`, in lexicographic order), `H_1, …, H_{n-1}` of `sl_n`, with
entries in a commutative ring `R`. -/
def SpecialLinearLieAlgebras.basisMatrix (n : ℕ) (R : Type*) [CommRing R] (k : Fin (n * n - 1)) :
    Matrix (Fin n) (Fin n) R :=
  (slBasis n k).map (Int.cast : ℤ → R)

/-- The coordinates of a trace-zero matrix in the basis of `sl_n`, over a commutative ring `R`: the
entry at the `k`-th off-diagonal position for `k` below their number `m`, and the partial sum of
the diagonal up to row `k - m` otherwise. -/
def SpecialLinearLieAlgebras.coord (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R →ₗ[R] (Fin (n * n - 1) → R) where
  toFun M k := if h : (k : ℕ) < (offDiagonalPositions n).length then
      M (offDiagonalPositions n)[(k : ℕ)].1 (offDiagonalPositions n)[(k : ℕ)].2
    else ∑ a : Fin n, if (a : ℕ) ≤ k - (offDiagonalPositions n).length then M a a else 0
  map_add' M N := funext fun k => by
    simp only [Matrix.add_apply, Pi.add_apply]
    split_ifs
    · rfl
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  map_smul' c M := funext fun k => by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    split_ifs
    · rfl
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

namespace SpecialLinearLieAlgebras

variable {n : ℕ}


/-- The positions in `offDiagonalPositions n` are the off-diagonal positions. -/
theorem mem_offDiag {n : ℕ} {p : Fin n × Fin n} : p ∈ offDiagonalPositions n ↔ p.1 ≠ p.2 := by
  obtain ⟨i, j⟩ := p
  simp [offDiagonalPositions]

/-- The off-diagonal positions are listed without repetition. -/
theorem nodup_offDiag (n : ℕ) : (offDiagonalPositions n).Nodup := by
  unfold offDiagonalPositions
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_finRange n).filter _).map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [Function.onFun]
  intro p hp hq
  simp only [List.mem_map, List.mem_filter] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hq
  exact hij (congrArg Prod.fst h).symm

/-- There are `n * n - n` off-diagonal positions. -/
theorem length_offDiag (n : ℕ) : (offDiagonalPositions n).length = n * n - n := by
  rw [← List.toFinset_card_of_nodup (nodup_offDiag n)]
  have : (offDiagonalPositions n).toFinset = (univ : Finset (Fin n)).offDiag := by
    ext p; simp [mem_offDiag, Finset.mem_offDiag]
  rw [this, Finset.offDiag_card]
  simp



/-- The first basis matrices are the off-diagonal matrix units. -/
theorem slBasis_of_lt {k : ℕ} (hk : k < (offDiagonalPositions n).length) (a b : Fin n) :
    slBasis n k a b =
      if a = (offDiagonalPositions n)[k].1 ∧ b = (offDiagonalPositions n)[k].2 then 1 else 0 := by
  simp only [slBasis, dite_eq_left hk]

/-- The last basis matrices are the differences `E_ii - E_{i+1,i+1}`. -/
theorem slBasis_of_ge {k : ℕ} (hk : (offDiagonalPositions n).length ≤ k) (a b : Fin n) :
    slBasis n k a b = if a = b then (if (a : ℕ) = k - (offDiagonalPositions n).length then 1
      else if (a : ℕ) = k - (offDiagonalPositions n).length + 1 then -1 else 0) else 0 := by
  simp only [slBasis, dite_eq_right (Nat.not_lt.mpr hk)]

/-- The first coordinates are off-diagonal entries. -/
theorem slCoord_of_lt {k : ℕ} (hk : k < (offDiagonalPositions n).length)
    (M : Matrix (Fin n) (Fin n) ℤ) :
    slCoord n k M = M (offDiagonalPositions n)[k].1 (offDiagonalPositions n)[k].2 := by
  simp only [slCoord, dite_eq_left hk]

/-- The last coordinates are partial sums of the diagonal. -/
theorem slCoord_of_ge {k : ℕ} (hk : (offDiagonalPositions n).length ≤ k)
    (M : Matrix (Fin n) (Fin n) ℤ) :
    slCoord n k M =
      ∑ a : Fin n, if (a : ℕ) ≤ k - (offDiagonalPositions n).length then M a a else 0 := by
  simp only [slCoord, dite_eq_right (Nat.not_lt.mpr hk)]

/-- An off-diagonal position has distinct row and column. -/
theorem offDiag_ne {k : ℕ} (hk : k < (offDiagonalPositions n).length) :
    (offDiagonalPositions n)[k].1 ≠ (offDiagonalPositions n)[k].2 :=
  mem_offDiag.mp (List.getElem_mem hk)

/-- The coordinates of the basis matrices are the Kronecker delta. -/
theorem slCoord_slBasis {k c : ℕ} (hk : k < n * n - 1) (hc : c < n * n - 1) :
    slCoord n k (slBasis n c) = if k = c then 1 else 0 := by
  have hm := length_offDiag n
  by_cases hkm : k < (offDiagonalPositions n).length <;>
    by_cases hcm : c < (offDiagonalPositions n).length
  · rw [slCoord_of_lt hkm, slBasis_of_lt hcm]
    have : ((offDiagonalPositions n)[k] = (offDiagonalPositions n)[c]) ↔ k = c :=
      (nodup_offDiag n).getElem_inj_iff
    by_cases h : k = c
    · subst h; simp
    · have h' : ¬((offDiagonalPositions n)[k] = (offDiagonalPositions n)[c]) :=
        fun e => h (this.mp e)
      rw [ite_eq_right h]
      rw [ite_eq_right]
      intro ⟨h1, h2⟩
      exact h' (Prod.ext h1 h2)
  · rw [slCoord_of_lt hkm, slBasis_of_ge (Nat.le_of_not_lt hcm), ite_eq_right (offDiag_ne hkm),
      ite_eq_right (by omega)]
  · rw [slCoord_of_ge (Nat.le_of_not_lt hkm), ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [slBasis_of_lt hcm]
    split_ifs with h1 h2
    · exact absurd (h2.1.symm.trans h2.2) (offDiag_ne hcm)
    · rfl
    · rfl
  · rw [slCoord_of_ge (Nat.le_of_not_lt hkm)]
    simp only [slBasis_of_ge (Nat.le_of_not_lt hcm), ↓reduceIte]
    have hi : c - (offDiagonalPositions n).length + 1 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hc
      · have : n * n - 1 = n * n - n + (n - 1) := by
          have := Nat.le_mul_self n; omega
        omega
    have key : ∀ a : Fin n, (if (a : ℕ) ≤ k - (offDiagonalPositions n).length then
        (if (a : ℕ) = c - (offDiagonalPositions n).length then (1 : ℤ)
          else if (a : ℕ) = c - (offDiagonalPositions n).length + 1 then -1 else 0) else 0) =
        (if a = ⟨c - (offDiagonalPositions n).length, by omega⟩ then
          (if c - (offDiagonalPositions n).length ≤ k - (offDiagonalPositions n).length then 1
            else 0) else 0) +
        (if a = ⟨c - (offDiagonalPositions n).length + 1, hi⟩ then
          (if c - (offDiagonalPositions n).length + 1 ≤ k - (offDiagonalPositions n).length then -1
            else 0) else 0) := by
      intro a
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    split_ifs <;> omega


/-- The partial sums `∑_{a ≤ i} M a a` of the diagonal. -/
def diagSum (M : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) : ℤ :=
  ∑ a : Fin n, if (a : ℕ) ≤ i then M a a else 0

/-- Adding one diagonal entry to a partial sum. -/
theorem diagSum_succ (M : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) (hp : 1 ≤ (p : ℕ)) :
    diagSum M p = diagSum M ((p : ℕ) - 1) + M p p := by
  have key : ∀ a : Fin n, (if (a : ℕ) ≤ p then M a a else 0) =
      (if (a : ℕ) ≤ (p : ℕ) - 1 then M a a else 0) + (if a = p then M a a else 0) := by
    intro a
    by_cases h : a = p
    · subst h; simp only [le_refl, ↓reduceIte]; rw [ite_eq_right (by omega)]; simp
    · have : (a : ℕ) ≠ p := fun e => h (Fin.ext e)
      simp only [h, ↓reduceIte, add_zero]
      split_ifs <;> omega
  rw [diagSum, Finset.sum_congr rfl fun a _ => key a, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp [diagSum]

/-- The first partial sum of the diagonal. -/
theorem diagSum_zero (M : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) :
    diagSum M 0 = M ⟨0, hn⟩ ⟨0, hn⟩ := by
  rw [diagSum, Finset.sum_eq_single ⟨0, hn⟩ (fun a _ ha => by
    rw [ite_eq_right]
    intro h
    exact absurd (Fin.ext (Nat.le_zero.mp h)) ha) (by simp)]
  simp

/-- The last partial sum of the diagonal is the trace. -/
theorem diagSum_last (M : Matrix (Fin n) (Fin n) ℤ) : diagSum M (n - 1) = M.trace := by
  rw [diagSum, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ite_eq_left (by omega)]
  rfl

/-- A matrix of trace zero is the combination of the basis matrices with its coordinates. -/
theorem sum_slCoord_smul_slBasis (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.trace = 0) :
    ∑ c : Fin (n * n - 1), slCoord n c M • slBasis n c = M := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun c => slCoord n c M * slBasis n c p q)]
  have hn : 0 < n := Fin.pos p
  have hm := length_offDiag n
  have hsplit : n * n - 1 = (offDiagonalPositions n).length + (n - 1) := by
    rw [hm]
    have := Nat.le_mul_self n
    have : n ≤ n * n := Nat.le_mul_self n
    omega
  rw [hsplit, Finset.sum_range_add]
  have hA : ∑ c ∈ range (offDiagonalPositions n).length, slCoord n c M * slBasis n c p q =
      if p = q then 0 else M p q := by
    by_cases hpq : p = q
    · rw [ite_eq_left hpq]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [slBasis_of_lt (mem_range.mp hc), ite_eq_right, mul_zero]
      intro ⟨h1, h2⟩
      exact offDiag_ne (mem_range.mp hc) (h1.symm.trans (hpq.trans h2))
    · rw [ite_eq_right hpq]
      obtain ⟨c₀, hc₀, hget⟩ := List.getElem_of_mem ((mem_offDiag (p := (p, q))).mpr hpq)
      rw [Finset.sum_eq_single c₀]
      · simp only [slCoord_of_lt hc₀, slBasis_of_lt hc₀, hget, and_self, ↓reduceIte, mul_one]
      · intro c hc hne
        rw [slBasis_of_lt (mem_range.mp hc), ite_eq_right, mul_zero]
        intro ⟨h1, h2⟩
        have hcl := mem_range.mp hc
        refine hne (((nodup_offDiag n).getElem_inj_iff (hi := hcl) (hj := hc₀)).mp ?_)
        rw [hget]
        exact (Prod.ext h1 h2).symm
      · intro h
        exact absurd (mem_range.mpr hc₀) h
  have hB : ∑ i ∈ range (n - 1), slCoord n ((offDiagonalPositions n).length + i) M *
      slBasis n ((offDiagonalPositions n).length + i) p q = if p = q then M p p else 0 := by
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl]
      have key : ∀ i ∈ range (n - 1), slCoord n ((offDiagonalPositions n).length + i) M *
          slBasis n ((offDiagonalPositions n).length + i) p p =
          (if i = (p : ℕ) then diagSum M i else 0) -
            (if i + 1 = (p : ℕ) then diagSum M i else 0) := by
        intro i _
        rw [slCoord_of_ge (Nat.le_add_right _ _), slBasis_of_ge (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, ← diagSum]
        simp only [↓reduceIte]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      by_cases hp0 : (p : ℕ) = 0
      · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)]
        by_cases hn1 : n = 1
        · have : M.trace = M p p := by
            rw [Matrix.trace, Finset.sum_eq_single p (fun b _ hb => absurd (Fin.ext (by omega)) hb)
              (by simp)]
            rfl
          rw [ite_eq_right (by simp; omega)]
          rw [← this, hM]
          simp
        · rw [ite_eq_left (by simp; omega), hp0, diagSum_zero M hn]
          have : p = ⟨0, hn⟩ := Fin.ext hp0
          subst this
          simp
      · have hp := p.isLt
        rw [Finset.sum_eq_single ((p : ℕ) - 1) (fun i _ hi => ite_eq_right (by omega))
          (fun h => absurd (mem_range.mpr (by omega)) h),
          ite_eq_left (show (p : ℕ) - 1 + 1 = p by omega)]
        have hs := diagSum_succ M p (by omega)
        by_cases hpl : (p : ℕ) < n - 1
        · rw [ite_eq_left (mem_range.mpr hpl), hs]
          ring
        · rw [ite_eq_right (fun h => hpl (mem_range.mp h))]
          have h0 : diagSum M p = 0 := by
            rw [show (p : ℕ) = n - 1 by omega, diagSum_last, hM]
          linarith
    · rw [ite_eq_right hpq]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [slBasis_of_ge (Nat.le_add_right _ _), ite_eq_right hpq, mul_zero]
  rw [hA, hB]
  split_ifs <;> simp_all


/-- The coordinates of a matrix with integer entries are the images of its integer coordinates. -/
theorem coord_map {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) ℤ) (k : Fin (n * n - 1)) :
    coord n R (M.map (Int.cast : ℤ → R)) k = (slCoord n k M : R) := by
  simp only [coord, LinearMap.coe_mk, AddHom.coe_mk, slCoord, Matrix.map_apply]
  split_ifs
  · rfl
  · push_cast
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- The structure constants express the commutators of the basis matrices:
`∑ c, T a b c • B c = B a B b - B b B a`. -/
theorem slBracket_commutator {R : Type*} [CommRing R] (a b : Fin (n * n - 1)) :
    ∑ c, slBracket R n a b c • basisMatrix n R c =
      basisMatrix n R a * basisMatrix n R b - basisMatrix n R b * basisMatrix n R a := by
  set M := slBasis n a * slBasis n b - slBasis n b * slBasis n a with hMdef
  have hM : M.trace = 0 := by
    rw [hMdef, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have h := sum_slCoord_smul_slBasis M hM
  have hmap : basisMatrix n R a * basisMatrix n R b - basisMatrix n R b * basisMatrix n R a =
      M.map (Int.cast : ℤ → R) := by
    ext p q
    simp only [basisMatrix, hMdef, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [hmap, ← h]
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, basisMatrix, Matrix.map_apply,
    slBracket]
  push_cast
  rfl

/-- The coordinates of the basis matrices are the Kronecker delta. -/
theorem coord_basisMatrix {R : Type*} [CommRing R] (c k : Fin (n * n - 1)) :
    coord n R (basisMatrix n R c) k = if k = c then 1 else 0 := by
  rw [basisMatrix, coord_map, slCoord_slBasis k.2 c.2]
  simp only [Fin.val_inj]
  split_ifs <;> simp

/-- The basis matrices are linearly independent over every commutative ring. -/
theorem basisMatrix_linearIndependent {R : Type*} [CommRing R] :
    LinearIndependent R (basisMatrix n R) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro g h hgh
  funext k
  have key : ∀ g : Fin (n * n - 1) → R,
      coord n R (Fintype.linearCombination R (basisMatrix n R) g) k = g k := by
    intro g
    rw [Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, coord_basisMatrix, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← key g, ← key h, hgh]

end SpecialLinearLieAlgebras

/-- `sl_n(F)` is a Lie ring whose bracket is its product. -/
instance SpecialLinearLieAlgebras.instLieRing (n : ℕ) (F : Type*) [Field F] :
    LieRing (SpecialLinearLieAlgebras n F) :=
  StructAlg.lieRing
    (StructAlg.mul_self_of_commutator (SpecialLinearLieAlgebras.basisMatrix n F)
      SpecialLinearLieAlgebras.slBracket_commutator
      SpecialLinearLieAlgebras.basisMatrix_linearIndependent)
    (StructAlg.leibniz_of_commutator (SpecialLinearLieAlgebras.basisMatrix n F)
      SpecialLinearLieAlgebras.slBracket_commutator
      SpecialLinearLieAlgebras.basisMatrix_linearIndependent)

/-- `sl_n(F)` is a Lie algebra over `F`. -/
instance SpecialLinearLieAlgebras.instLieAlgebra (n : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (SpecialLinearLieAlgebras n F) :=
  StructAlg.lieAlgebra
    (StructAlg.mul_self_of_commutator (SpecialLinearLieAlgebras.basisMatrix n F)
      SpecialLinearLieAlgebras.slBracket_commutator
      SpecialLinearLieAlgebras.basisMatrix_linearIndependent)
    (StructAlg.leibniz_of_commutator (SpecialLinearLieAlgebras.basisMatrix n F)
      SpecialLinearLieAlgebras.slBracket_commutator
      SpecialLinearLieAlgebras.basisMatrix_linearIndependent)

/-- The bracket of `sl_n(F)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def specialLinearLieBracket (n : ℕ) (F : Type*) [Field F] :
    SpecialLinearLieAlgebras n F →ₗ[F] SpecialLinearLieAlgebras n F →ₗ[F]
      SpecialLinearLieAlgebras n F :=
  LinearMap.mul F (SpecialLinearLieAlgebras n F)

/-- The bracket map of `sl_n(F)` is the Lie bracket. -/
theorem specialLinearLieBracket_apply {n : ℕ} {F : Type*} [Field F]
    (x y : SpecialLinearLieAlgebras n F) : specialLinearLieBracket n F x y = ⁅x, y⁆ :=
  rfl

/-- The Killing form `κ(x, y) := tr(ad_x ad_y)` of `sl_n(F)`, as a bilinear map to vectors with one
coordinate. It is defined for every `n` and every field; the record takes `n ≥ 2` and a field of
characteristic `0`. -/
noncomputable def specialLinearLieKillingForm (n : ℕ) (F : Type*) [Field F] :
    SpecialLinearLieAlgebras n F →ₗ[F] SpecialLinearLieAlgebras n F →ₗ[F] (Fin 1 → F) :=
  (killingForm F (SpecialLinearLieAlgebras n F)).compr₂ (LinearMap.pi fun _ => LinearMap.id)

/-- The `p`-map `x^[p] := x^p` of `sl_n(F)` over a field `F` of characteristic `p`: the coordinates
of the `p`-th matrix power of the generic trace-zero matrix `x = ∑_k x_k B_k` given by
`SpecialLinearLieAlgebras.coord`, its off-diagonal entries and the partial sums of its diagonal, as
polynomials in the coordinates `x_k`. The record notes that `x^p` has trace zero in characteristic
`p`; this is not proved here. It is defined for every `n`; the record takes `n ≥ 2`. -/
noncomputable def specialLinearLiePMap (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [CharP F p] : Fin (n * n - 1) → MvPolynomial (Fin (n * n - 1)) F :=
  SpecialLinearLieAlgebras.coord n _
    ((∑ k, (X k : MvPolynomial (Fin (n * n - 1)) F) •
      SpecialLinearLieAlgebras.basisMatrix n (MvPolynomial (Fin (n * n - 1)) F) k) ^ p)

/-- The Killing form of `sl_n(F)` computed in the basis: `κ(x, y) = ∑ c, (x (y e_c))_c`. -/
theorem specialLinearLieKillingForm_apply {n : ℕ} {F : Type*} [Field F]
    (x y : SpecialLinearLieAlgebras n F) :
    specialLinearLieKillingForm n F x y 0 =
      ∑ c, (x * (y * (StructAlg.equivFun.symm (Pi.single c 1) : SpecialLinearLieAlgebras n F))) c :=
  StructAlg.killingForm_eq _ _ x y

/-- A ring homomorphism commutes with the coordinates. -/
theorem SpecialLinearLieAlgebras.map_coord {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (k : Fin (n * n - 1)) :
    f (SpecialLinearLieAlgebras.coord n R M k) =
      SpecialLinearLieAlgebras.coord n S (M.map f) k := by
  simp only [SpecialLinearLieAlgebras.coord, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
  split_ifs
  · rfl
  · simp only [map_sum, apply_ite f, map_zero]

/-- Evaluating the `p`-map at the coordinates `v` of `x` gives the coordinates of `x^p`. -/
theorem eval_specialLinearLiePMap {n p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (v : Fin (n * n - 1) → F) (k : Fin (n * n - 1)) :
    eval v (specialLinearLiePMap n p F k) =
      SpecialLinearLieAlgebras.coord n F
        ((∑ c, v c • SpecialLinearLieAlgebras.basisMatrix n F c) ^ p) k := by
  rw [specialLinearLiePMap, SpecialLinearLieAlgebras.map_coord, ← RingHom.mapMatrix_apply, map_pow,
    map_sum]
  have h : ∀ c, (eval v).mapMatrix ((X c : MvPolynomial (Fin (n * n - 1)) F) •
      SpecialLinearLieAlgebras.basisMatrix n
        (MvPolynomial (Fin (n * n - 1)) F) c) =
          v c • SpecialLinearLieAlgebras.basisMatrix n F c := by
    intro c
    ext a b
    simp [SpecialLinearLieAlgebras.basisMatrix]
  simp only [h]

end Catalogue
