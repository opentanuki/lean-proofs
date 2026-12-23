import Catalogue.Basic

/-! The multiplication of the two-step nilpotent algebras of a bilinear map: M001002
(Multiplication of the two-step nilpotent algebras of a bilinear map).

For structure constants `b_{ijk}` of a bilinear map `β : R^r × R^r → R^s`, the map multiplies
pairs `(u, w) ∈ R^r × R^s`, given by their `r + s` coordinates with those of `u` first, by
`(u, w) (u', w') := (0, β(u, u'))`. It is the bilinear map of the tensor whose only nonzero entries
are `c_{i, j, r+k} := b_{ijk}`. The record asks that the values of `β` span `R^s`; the definition
makes sense for every `b`. -/

namespace Catalogue

open OpenTanuki

/-- The structure constants of the two-step nilpotent algebra of `β`: with the coordinates of
`R^r` at the indices `0, …, r - 1` and those of `R^s` at `r, …, r + s - 1`, the entry at
`(i, j, r + k)` is `b_{ijk}` for `i, j < r` and `k < s`, and every other entry is zero. -/
def twoStepNilpotentBilinearTensor (r s : ℕ) {R : Type*} [CommRing R]
    (b : Fin r → Fin r → Fin s → R) : Tensor (r + s) (r + s) (r + s) R :=
  fun i j k =>
    if h : (i : ℕ) < r ∧ (j : ℕ) < r ∧ r ≤ (k : ℕ) then
      b ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k - r, by omega⟩
    else 0

/-- The multiplication of the two-step nilpotent algebra `R^r × R^s` of the bilinear map `β` with
`β(e_i, e_j) := ∑ k, b_{ijk} f_k`, the bilinear map `(x, y) ↦ z := (0, β(u, u'))` for `x = (u, w)`
and `y = (u', w')`, on coordinate vectors with the coordinates in `R^r` first. For `r = 0` or
`s = 0` the map is zero; the record takes `r, s ≥ 1`. -/
def twoStepNilpotentBilinearMultiplication (r s : ℕ) (R : Type*) [CommRing R]
    (b : Fin r → Fin r → Fin s → R) :
    (Fin (r + s) → R) →ₗ[R] (Fin (r + s) → R) →ₗ[R] (Fin (r + s) → R) :=
  tensorBilin (twoStepNilpotentBilinearTensor r s b)

/-- The value of the multiplication: its coordinate `r + k` is
`β(u, u')_k = ∑ i j, b_{ijk} x_i y_j`, and its first `r` coordinates are zero. -/
theorem twoStepNilpotentBilinearMultiplication_apply (r s : ℕ) {R : Type*} [CommRing R]
    (b : Fin r → Fin r → Fin s → R) (x y : Fin (r + s) → R) :
    twoStepNilpotentBilinearMultiplication r s R b x y =
      Fin.append (0 : Fin r → R) fun k => ∑ i : Fin r, ∑ j : Fin r,
        b i j k * x (Fin.castAdd s i) * y (Fin.castAdd s j) := by
  funext o
  refine Fin.addCases (fun o => ?_) (fun k => ?_) o
  · simp only [twoStepNilpotentBilinearMultiplication, tensorBilin_apply, Tensor.eval,
      twoStepNilpotentBilinearTensor, Fin.append_left, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp
  · simp [twoStepNilpotentBilinearMultiplication, tensorBilin_apply, Tensor.eval,
      twoStepNilpotentBilinearTensor, Fin.sum_univ_add]

end Catalogue
