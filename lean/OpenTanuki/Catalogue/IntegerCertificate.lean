import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! Exact ranks from integer certificates. An integer decomposition of an integer tensor gives an
upper bound on the tensor rank after casting to any field. An integer `r × r` submatrix of one of
the three ordinary flattenings with an integer right inverse up to a scale `d` gives border rank
at least `r` over every field in which `d` is nonzero. When the two numbers agree, the tensor rank
and the border rank are both equal to `r`. All hypotheses are finite integer identities. -/

namespace OpenTanuki

variable {m n k r : ℕ}

/-- An integer certificate in the first flattening: the selected `r × r` submatrix times `B` is
`d` times the identity. -/
theorem le_borderRank_of_int_first (F : Type) [Field F] (T : Tensor m n k ℤ)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n × Fin k) (B : Fin r → Fin r → ℤ) (d : ℤ)
    (hB : ∀ x y, ∑ z, T (rows x) (cols z).1 (cols z).2 * B z y = if x = y then d else 0)
    (hd : (d : F) ≠ 0) : r ≤ borderRank (fun i j o => (T i j o : F)) := by
  have h := NaturalFlattening.flatFirst.{0}.le_borderRank_of_int_mul_eq_smul_one (F := F) T rows
    cols (Matrix.of B) (d := d) ?_ hd
  · simpa using h
  · rw [NaturalFlattening.intMatrix_eq]
    funext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, NaturalFlattening.flatFirst, Tensor.flatFirst, hB]
    split_ifs <;> simp

/-- An integer certificate in the second flattening. -/
theorem le_borderRank_of_int_second (F : Type) [Field F] (T : Tensor m n k ℤ)
    (rows : Fin r → Fin n) (cols : Fin r → Fin k × Fin m) (B : Fin r → Fin r → ℤ) (d : ℤ)
    (hB : ∀ x y, ∑ z, T (cols z).2 (rows x) (cols z).1 * B z y = if x = y then d else 0)
    (hd : (d : F) ≠ 0) : r ≤ borderRank (fun i j o => (T i j o : F)) := by
  have h := le_borderRank_of_int_first F T.cycle rows cols B d hB hd
  rwa [show (fun i j o => (T.cycle i j o : F)) = Tensor.cycle (fun i j o => (T i j o : F)) from rfl,
    borderRank_cycle] at h

/-- An integer certificate in the third flattening. -/
theorem le_borderRank_of_int_third (F : Type) [Field F] (T : Tensor m n k ℤ)
    (rows : Fin r → Fin k) (cols : Fin r → Fin m × Fin n) (B : Fin r → Fin r → ℤ) (d : ℤ)
    (hB : ∀ x y, ∑ z, T (cols z).1 (cols z).2 (rows x) * B z y = if x = y then d else 0)
    (hd : (d : F) ≠ 0) : r ≤ borderRank (fun i j o => (T i j o : F)) := by
  have h := le_borderRank_of_int_first F T.cycle.cycle rows cols B d hB hd
  rwa [show (fun i j o => (T.cycle.cycle i j o : F)) =
      Tensor.cycle (Tensor.cycle (fun i j o => (T i j o : F))) from rfl,
    borderRank_cycle, borderRank_cycle] at h

/-- An integer decomposition with `r` terms bounds the tensor rank after casting to any field. -/
theorem tensorRank_le_of_int (F : Type) [Field F] (T : Tensor m n k ℤ) (a : Fin r → Fin m → ℤ)
    (b : Fin r → Fin n → ℤ) (c : Fin r → Fin k → ℤ)
    (h : ∀ i j o, T i j o = ∑ t, a t i * b t j * c t o) :
    tensorRank (fun i j o => (T i j o : F)) ≤ r :=
  tensorRank_le
    { a := fun t i => (a t i : F)
      b := fun t j => (b t j : F)
      c := fun t o => (c t o : F)
      coefficients := fun i j o => by
        simp only [h i j o, Int.cast_sum, Int.cast_mul] }

/-- A lower bound `r` on the border rank and an upper bound `r` on the tensor rank give both
ranks exactly. -/
theorem rank_eq_of_bounds {F : Type*} [Field F] (T : Tensor m n k F)
    (hup : tensorRank T ≤ r) (hlow : r ≤ borderRank T) :
    tensorRank T = r ∧ borderRank T = r := by
  have := borderRank_le_tensorRank T
  omega

end OpenTanuki
