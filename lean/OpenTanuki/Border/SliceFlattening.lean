import OpenTanuki.Border.Flattening

/-! A family of coefficient matrices on the first tensor mode defines a flattening.
The pure-tensor rank bound reduces to the rank of their linear combination on one vector.
Integer coefficient matrices give natural flattenings. -/

namespace OpenTanuki

open Matrix Finset

variable {m n k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Tensor

variable {R : Type*} [CommRing R]

/-- The linear combination of a table of slice matrices with the coordinates of a vector. -/
def sliceMatrix (C : Fin m → Matrix ι κ R) (a : Vec m R) : Matrix ι κ R :=
  fun i j => ∑ l, C l i j * a l

omit [Fintype ι] [Fintype κ] in
theorem sliceMatrix_transpose (C : Fin m → Matrix ι κ R) (a : Vec m R) :
    sliceMatrix (fun l => (C l).transpose) a = (sliceMatrix C a).transpose := rfl

/-- Apply the slice matrices to the first mode of a tensor and retain its other two indices. -/
def sliceFlattening (C : Fin m → Matrix ι κ R) (T : Tensor m n k R) : Matrix (ι × Fin n) (κ × Fin k) R :=
  fun i j => sliceMatrix C (fun l => T l i.2 j.2) i.1 j.1

omit [Fintype ι] [Fintype κ] in
theorem sliceFlattening_pure (C : Fin m → Matrix ι κ R) (a : Vec m R) (b : Vec n R) (c : Vec k R)
    (i : ι × Fin n) (j : κ × Fin k) :
    sliceFlattening C (Tensor.pure a b c) i j = b i.2 * sliceMatrix C a i.1 j.1 * c j.2 := by
  simp only [sliceFlattening, sliceMatrix, Tensor.pure, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Tensor

variable {F : Type*} [Field F]

/-- A bound on the one-vector slice matrices is a pure-tensor rank bound for the flattening. -/
theorem sliceFlattening_method (C : Fin m → Matrix ι κ F) (s : ℕ)
    (h : ∀ a, (Tensor.sliceMatrix C a).rank ≤ s) :
    FlatteningMethod (Tensor.sliceFlattening C (n := n) (k := k)) s := by
  classical
  refine ⟨?_, ?_, fun a b c => ?_⟩
  · funext i j
    simp [Tensor.sliceFlattening, Tensor.sliceMatrix]
  · intro T S
    funext i j
    simp [Tensor.sliceFlattening, Tensor.sliceMatrix, Finset.sum_add_distrib, mul_add]
  · let L : Matrix (ι × Fin n) ι F := fun i t => if t = i.1 then b i.2 else 0
    let R : Matrix κ (κ × Fin k) F := fun t j => if t = j.1 then c j.2 else 0
    have he : Tensor.sliceFlattening C (Tensor.pure a b c) = L * Tensor.sliceMatrix C a * R := by
      funext i j
      rw [Tensor.sliceFlattening_pure, Matrix.mul_apply, Finset.sum_eq_single j.1]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i.1]
        · simp [L, R]
        · intro t _ ht
          simp [L, ht]
        · simp
      · intro t _ ht
        simp [R, ht]
      · simp
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (h a))

namespace NaturalFlattening

universe u

/-- An integer coefficient table with a uniform slice-rank bound gives a natural flattening. -/
def ofSlices (C : Fin m → Matrix ι κ ℤ) (s : ℕ)
    (h : ∀ (F : Type u) [Field F] (a : Vec m F),
      (Tensor.sliceMatrix (fun l => (C l).map (Int.castRingHom F)) a).rank ≤ s) :
    NaturalFlattening.{u} m n k (ι × Fin n) (κ × Fin k) s where
  toFun := fun {R} _ T => Tensor.sliceFlattening (fun l => (C l).map (Int.castRingHom R)) T
  map_ringHom f T := by
    funext i j
    simp [Tensor.sliceFlattening, Tensor.sliceMatrix, Matrix.map_apply, map_sum, map_mul]
  method := by
    intro F _
    exact sliceFlattening_method (fun l => (C l).map (Int.castRingHom F)) s (h F)

end NaturalFlattening

end OpenTanuki
