import OpenTanuki.Border.Flattening

/-! Exact ranks of tensors whose first flattening has a diagonal minor as large as a
decomposition. A diagonal `r × r` submatrix with nonzero diagonal entries in the first
flattening gives border rank at least `r`. This file applies it to the evolution algebras, in
which distinct basis vectors multiply to zero and the square of each basis vector is a row of a
structure matrix, and to the null-filiform Leibniz algebras `NF_n`, whose only nonzero products
of basis vectors are `e_i e_1 = e_{i+1}`. In both families the tensor rank and the border rank
equal the number of nonzero squares or products. -/

namespace OpenTanuki

open Finset

/-- A diagonal `r × r` submatrix of the first flattening with nonzero diagonal entries gives
border rank at least `r`. -/
theorem le_borderRank_of_diagonal_first {F : Type*} [Field F] {m n k r : ℕ}
    (T : Tensor m n k F) (s : Fin r → Fin m) (g : Fin r → Fin n × Fin k) (d : Fin r → F)
    (hd : ∀ t, d t ≠ 0) (h : ∀ t t', T (s t) (g t').1 (g t').2 = if t = t' then d t else 0) :
    r ≤ borderRank T := by
  have hb := NaturalFlattening.flatFirst.le_borderRank_of_det_ne_zero T (q := r) s g (by
    have e : (NaturalFlattening.flatFirst.toFun T).submatrix s g = Matrix.diagonal d := by
      funext t t'
      simp only [NaturalFlattening.flatFirst, Tensor.flatFirst, Matrix.submatrix_apply, h,
        Matrix.diagonal_apply]
    rw [e, Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun t _ => hd t)
  simpa using hb

variable {R : Type*} [CommRing R]

namespace Tensor

/-- The structure tensor of the evolution algebra with structure matrix `A`: the square of the
`i`-th basis vector is the `i`-th row of `A`, and distinct basis vectors multiply to zero. -/
def evolutionTensor {d : ℕ} (A : Matrix (Fin d) (Fin d) R) : Tensor d d d R :=
  fun i j o => if i = j then A i o else 0

/-- A decomposition of the evolution tensor with one term for each row in the range of an
injective map that contains every nonzero row. -/
def evolutionTensorDecomposition {d r : ℕ} (A : Matrix (Fin d) (Fin d) R) (s : Fin r → Fin d)
    (hs : Function.Injective s) (hzero : ∀ i, (∀ t, s t ≠ i) → A i = 0) :
    Decomposition (evolutionTensor A) r where
  a t := Pi.single (s t) 1
  b t := Pi.single (s t) 1
  c t := A (s t)
  coefficients i j o := by
    simp only [evolutionTensor, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : ∃ t, s t = i
      · obtain ⟨t, rfl⟩ := hi
        rw [sum_eq_single t]
        · simp
        · intro t' _ ht'
          simp [hs.ne (Ne.symm ht')]
        · simp
      · push Not at hi
        rw [hzero i hi]
        simp [fun t => Ne.symm (hi t)]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
      refine (sum_eq_zero fun t _ => ?_).symm
      by_cases hi : i = s t
      · subst hi
        simp [Ne.symm hij]
      · simp [hi]

/-- If every nonzero row of `A` lies in the range of an injective map `s` from `Fin r`, and
each row `s t` has a nonzero entry, then the evolution tensor of `A` has tensor rank and border
rank `r`. -/
theorem rank_evolution {F : Type*} [Field F] {d r : ℕ} (A : Matrix (Fin d) (Fin d) F)
    (s : Fin r → Fin d) (o : Fin r → Fin d) (hs : Function.Injective s)
    (hzero : ∀ i, (∀ t, s t ≠ i) → A i = 0) (hA : ∀ t, A (s t) (o t) ≠ 0) :
    tensorRank (evolutionTensor A) = r ∧ borderRank (evolutionTensor A) = r := by
  have hup := tensorRank_le (evolutionTensorDecomposition A s hs hzero)
  have hlow : r ≤ borderRank (evolutionTensor A) := by
    refine le_borderRank_of_diagonal_first _ s (fun t => (s t, o t)) (fun t => A (s t) (o t)) hA ?_
    intro t t'
    by_cases ht : t = t'
    · subst ht
      simp [evolutionTensor]
    · simp [evolutionTensor, ht, hs.ne ht]
  have hbt := borderRank_le_tensorRank (evolutionTensor A)
  omega

/-- The structure tensor of the null-filiform Leibniz algebra `NF_n`, whose only nonzero products
of basis vectors are `e_i e_1 = e_{i+1}`. -/
def nullFiliformLeibniz (n : ℕ) : Tensor n n n R :=
  fun i j o => if j.val = 0 ∧ o.val = i.val + 1 then 1 else 0

/-- The decomposition of `NF_{k+1}` with one term for each product `e_i e_1 = e_{i+1}`. -/
def nullFiliformLeibnizDecomposition (k : ℕ) :
    Decomposition (nullFiliformLeibniz (R := R) (k + 1)) k where
  a t := Pi.single t.castSucc 1
  b _ := Pi.single 0 1
  c t := Pi.single t.succ 1
  coefficients i j o := by
    simp only [nullFiliformLeibniz, Pi.single_apply]
    by_cases hi : i = Fin.last k
    · subst hi
      have hne : ∀ t : Fin k, Fin.last k ≠ t.castSucc := fun t => (Fin.castSucc_lt_last t).ne'
      have ho : ¬ o.val = k + 1 := by omega
      simp [hne, ho]
    · obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [sum_eq_single t]
      · simp only [ite_true, one_mul]
        by_cases hj : j = 0 <;> by_cases ho : o = t.succ
        · subst ho hj
          simp
        · have : ¬ o.val = t.val + 1 := fun h => ho (Fin.ext (by simp [h]))
          simp [hj, ho, this]
        · have : ¬ j.val = 0 := fun h => hj (Fin.ext h)
          simp [hj, this]
        · have : ¬ j.val = 0 := fun h => hj (Fin.ext h)
          simp [hj, this]
      · intro t' _ ht'
        simp [Fin.castSucc_inj, Ne.symm ht']
      · simp

/-- The null-filiform Leibniz algebra `NF_{k+1}` has tensor rank and border rank `k` over every
field. -/
theorem rank_nullFiliformLeibniz {F : Type*} [Field F] (k : ℕ) :
    tensorRank (nullFiliformLeibniz (R := F) (k + 1)) = k ∧
      borderRank (nullFiliformLeibniz (R := F) (k + 1)) = k := by
  have hup := tensorRank_le (nullFiliformLeibnizDecomposition (R := F) k)
  have hlow : k ≤ borderRank (nullFiliformLeibniz (R := F) (k + 1)) := by
    refine le_borderRank_of_diagonal_first _ Fin.castSucc (fun t => (0, t.succ)) (fun _ => 1)
      (fun _ => one_ne_zero) ?_
    intro t t'
    by_cases ht : t = t'
    · subst ht
      simp [nullFiliformLeibniz]
    · have : ¬ t'.val = t.val := fun h => ht (Fin.ext h.symm)
      simp [nullFiliformLeibniz, ht, this]
  have hbt := borderRank_le_tensorRank (nullFiliformLeibniz (R := F) (k + 1))
  omega

end Tensor

end OpenTanuki
