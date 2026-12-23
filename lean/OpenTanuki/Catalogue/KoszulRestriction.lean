import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! Degree-one Koszul bounds through a restriction of the first mode. For an integer tensor `T`
and an integer matrix `P`, the border rank of `T` is at least that of the restriction `P · T` in
the first mode. A square submatrix of the Koszul flattening of the restriction, with a scaled
integer right inverse, therefore bounds the border rank of `T` over every field in which the
scale is nonzero. The restriction is passed as an explicit integer tensor together with a proof
that it equals `P · T`. -/

namespace OpenTanuki

/-- A square submatrix of the degree-one Koszul flattening of an integer restriction `T'` of the
first mode of an integer tensor `T`, with a scaled integer right inverse, bounds the border rank
of `T` from below over every field in which the scale is nonzero. -/
theorem le_borderRank_of_restricted_koszul {F : Type} [Field F] {m n k m' q : ℕ}
    (T : Tensor m n k ℤ) (P : Matrix (Fin m') (Fin m) ℤ) (T' : Tensor m' n k ℤ)
    (hT' : Tensor.mapFirst P T = T')
    (rows : Fin q → Fin m' × Fin n) (cols : Fin q → (Fin m' × Fin m') × Fin k)
    (B : Matrix (Fin q) (Fin q) ℤ) (D : ℤ)
    (h : (Tensor.koszulFirst T').submatrix rows cols * B = D • 1) (hD : (D : F) ≠ 0) :
    q ≤ (m' - 1) * borderRank (fun i j o => (T i j o : F)) := by
  have key := NaturalFlattening.koszulFirst.le_borderRank_of_int_mul_eq_smul_one (F := F) T' rows
    cols B (by rw [NaturalFlattening.intMatrix_eq]; exact h) hD
  have hcast : (fun i j o => ((T' i j o : ℤ) : F)) =
      Tensor.mapFirst (P.map (Int.castRingHom F)) (fun i j o => (T i j o : F)) := by
    rw [← hT']
    funext i j o
    simp only [Tensor.mapFirst, Int.cast_sum, Int.cast_mul, Matrix.map_apply, eq_intCast]
  rw [hcast] at key
  exact key.trans (Nat.mul_le_mul_left _
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)))

end OpenTanuki
