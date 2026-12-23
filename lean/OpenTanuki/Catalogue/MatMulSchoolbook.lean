import OpenTanuki.Catalogue.Schoolbook

/-! Evaluation of matrix multiplication by its definition. Each of the `mp` entries of the
product of an `m × n` and an `n × p` matrix is a sum of `n` products, so a straight-line program
computes the product with `mp(2n - 1)` operations. -/

namespace OpenTanuki

open Finset

namespace Tensor

/-- Each output of `⟨m, n, p⟩` has exactly `n` coefficients equal to one. -/
theorem card_matMul_support (m n p : ℕ) (o : Fin (m * p)) :
    (univ.filter fun ij : Fin (m * n) × Fin (n * p) =>
      (matMul m n p : Tensor _ _ _ ℤ) ij.1 ij.2 o = 1).card = n := by
  classical
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective o
  let f : Fin n ↪ Fin (m * n) × Fin (n * p) :=
    ⟨fun b => (finProdFinEquiv (a, b), finProdFinEquiv (b, c)), fun b b' h => by
      have h1 := congrArg (fun x => (finProdFinEquiv.symm x.1).2) h
      simpa using h1⟩
  have hs : (univ.filter fun ij : Fin (m * n) × Fin (n * p) =>
      (matMul m n p : Tensor _ _ _ ℤ) ij.1 ij.2 (finProdFinEquiv (a, c)) = 1) = univ.map f := by
    ext ⟨x, y⟩
    obtain ⟨⟨a', b⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨b', c'⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      rw [matMul_apply] at h
      split_ifs at h with hc
      · obtain ⟨rfl, rfl, rfl⟩ := hc
        exact ⟨b, rfl⟩
      · exact absurd h (by decide)
    · rintro ⟨b'', hb⟩
      have h1 : (a, b'') = (a', b) := finProdFinEquiv.injective (congrArg Prod.fst hb)
      have h2 : (b'', c) = (b', c') := finProdFinEquiv.injective (congrArg Prod.snd hb)
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      simp [matMul_apply]
  rw [hs, card_map, card_univ, Fintype.card_fin]

/-- Over every commutative ring, the product of an `m × n` and an `n × p` matrix is computed
with `mp(2n - 1)` operations. -/
theorem totalComplexity_matMul_le (R : Type*) [CommRing R] (m n p : ℕ) :
    StraightLine.totalComplexity (matMul m n p : Tensor _ _ _ R).bilinearPolynomial ≤
      m * p * (2 * n - 1) := by
  refine (totalComplexity_le_schoolbook (matMul m n p) _ (matMul_eq_cast m n p)
    (matMul_zero_or_one m n p)).trans (le_of_eq ?_)
  simp only [card_matMul_support, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Tensor

end OpenTanuki
