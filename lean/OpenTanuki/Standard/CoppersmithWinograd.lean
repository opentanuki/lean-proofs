import OpenTanuki.Border.Approximation

/-! The simple Coppersmith–Winograd tensor and its polynomial approximation of order three
with `q + 2` terms. The approximation gives a border-rank bound over every field. -/

namespace OpenTanuki

open Finset Polynomial

variable {R : Type*} [CommRing R]

namespace Tensor

/-- The simple Coppersmith–Winograd tensor has coefficient one on the triples with one zero
index and two matching nonzero indices. -/
def coppersmithWinograd (q : ℕ) : Tensor (q + 1) (q + 1) (q + 1) R :=
  fun i j k => if (i = 0 ∧ j = k ∧ j ≠ 0) ∨ (j = 0 ∧ i = k ∧ i ≠ 0) ∨
    (k = 0 ∧ i = j ∧ i ≠ 0) then 1 else 0

theorem coppersmithWinograd_apply (q : ℕ) (i j k : Fin (q + 1)) :
    (coppersmithWinograd (R := R) q) i j k =
      if (i = 0 ∧ j = k ∧ j ≠ 0) ∨ (j = 0 ∧ i = k ∧ i ≠ 0) ∨
        (k = 0 ∧ i = j ∧ i ≠ 0) then 1 else 0 := rfl

end Tensor

private noncomputable def cwPerturbed {q : ℕ} (v : Fin q) : Vec (q + 1) R[X] :=
  Fin.cases 1 (fun i => if i = v then X else 0)

private noncomputable def cwCommon (q : ℕ) : Vec (q + 1) R[X] := Fin.cases 1 (fun _ => X ^ 2)

private noncomputable def cwOrigin (q : ℕ) : Vec (q + 1) R[X] := Fin.cases 1 (fun _ => 0)

private noncomputable def cwFamily {q : ℕ} : Tensor (q + 1) (q + 1) (q + 1) R[X] :=
  fun i j k =>
    if i = 0 then
      if j = 0 ∨ k = 0 then 0 else C (if j = k then 1 else 0) - X
    else if j = 0 then
      if k = 0 then 0 else C (if i = k then 1 else 0) - X
    else if k = 0 then C (if i = j then 1 else 0) - X
    else C (if i = j ∧ j = k then 1 else 0) * X - X ^ 3

private theorem cwPerturbed_sum {q : ℕ} (i : Fin q) (u : Fin q → R[X]) :
    (∑ v, cwPerturbed v i.succ * u v) = X * u i := by
  rw [sum_eq_single i]
  · simp [cwPerturbed]
  · intro j _ hij
    simp [cwPerturbed, Ne.symm hij]
  · exact fun h => (h (mem_univ i)).elim

private theorem cwFamily_coeff_zero (q : ℕ) :
    (cwFamily (R := R) (q := q)).polynomialCoeff 0 = Tensor.coppersmithWinograd q := by
  funext i j k
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp (config := { contextual := true }) [cwFamily, Tensor.polynomialCoeff, Tensor.coppersmithWinograd,
      Polynomial.coeff_zero_eq_eval_zero, apply_ite]

private theorem cwFamily_identity {q : ℕ} (i j k : Fin (q + 1)) :
    X ^ 3 * cwFamily (R := R) i j k =
      (∑ v : Fin q, X * cwPerturbed v i * cwPerturbed v j * cwPerturbed v k) -
        cwCommon q i * cwCommon q j * cwCommon q k +
        (1 - (q : R[X]) * X) * cwOrigin q i * cwOrigin q j * cwOrigin q k := by
  simp only [mul_assoc]
  rw [← mul_sum]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => simp [cwFamily, cwPerturbed, cwCommon, cwOrigin]; ring
      | succ k => simp [cwFamily, cwPerturbed, cwCommon, cwOrigin, eq_comm, pow_two]
    | succ j =>
      simp only [show ∀ v : Fin q, cwPerturbed (R := R) v 0 = 1 by intro v; rfl, one_mul]
      rw [cwPerturbed_sum]
      cases k using Fin.cases with
      | zero => simp [cwFamily, cwPerturbed, cwCommon, cwOrigin, pow_two]
      | succ k =>
        by_cases hjk : j = k
        · subst k
          simp [cwFamily, cwPerturbed, cwCommon, cwOrigin]
          ring
        · simp [cwFamily, cwPerturbed, cwCommon, cwOrigin, hjk, Ne.symm hjk]
          ring
  | succ i =>
    rw [cwPerturbed_sum]
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => simp [cwFamily, cwPerturbed, cwCommon, cwOrigin, pow_two]
      | succ k =>
        by_cases hik : i = k
        · subst k
          simp [cwFamily, cwPerturbed, cwCommon, cwOrigin]
          ring
        · simp [cwFamily, cwPerturbed, cwCommon, cwOrigin, hik, Ne.symm hik]
          ring
    | succ j =>
      by_cases hij : i = j
      · subst j
        cases k using Fin.cases with
        | zero => simp [cwFamily, cwPerturbed, cwCommon, cwOrigin]; ring
        | succ k =>
          by_cases hik : i = k
          · subst k
            simp [cwFamily, cwPerturbed, cwCommon, cwOrigin]
            ring
          · simp [cwFamily, cwPerturbed, cwCommon, cwOrigin, hik, Ne.symm hik]
            ring
      · cases k using Fin.cases <;>
          simp [cwFamily, cwPerturbed, cwCommon, cwOrigin, hij, Ne.symm hij] <;> ring

/-- The simple Coppersmith–Winograd tensor admits an order-three approximation with
`q + 2` terms. -/
theorem coppersmithWinograd_hasPolynomialApproximation (R : Type*) [CommRing R] (q : ℕ) :
    HasPolynomialApproximation (Tensor.coppersmithWinograd (R := R) q) (q + 2) 3 := by
  refine ⟨cwFamily, cwFamily_coeff_zero q, ⟨?_⟩⟩
  let a : Fin (q + 2) → Vec (q + 1) R[X] :=
    Fin.snoc (Fin.snoc (fun v : Fin q => (X : R[X]) • cwPerturbed (R := R) v)
      (-cwCommon q)) ((1 - (q : R[X]) * X) • cwOrigin q)
  let b : Fin (q + 2) → Vec (q + 1) R[X] :=
    Fin.snoc (Fin.snoc cwPerturbed (cwCommon q)) (cwOrigin q)
  refine ⟨a, b, b, fun i j k => ?_⟩
  simp only [a, b, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply,
    smul_eq_mul, Pi.neg_apply, neg_mul]
  rw [← sub_eq_add_neg]
  exact cwFamily_identity i j k

/-- The simple Coppersmith–Winograd tensor has a polynomial degeneration with `q + 2` terms. -/
theorem coppersmithWinograd_hasPolynomialDegeneration (F : Type*) [Field F] (q : ℕ) :
    HasPolynomialDegeneration (Tensor.coppersmithWinograd (R := F) q) (q + 2) :=
  (coppersmithWinograd_hasPolynomialApproximation F q).hasPolynomialDegeneration

end OpenTanuki
