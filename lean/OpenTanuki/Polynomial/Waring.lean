import OpenTanuki.Tensor.Flattening
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Waring rank and catalecticant bounds. Let `f` be a polynomial in `n` variables and let
`ℓ` range over linear forms. A Waring decomposition of length `r` of `f` as a form of
degree `d` writes `f = ∑ c_t ℓ_t ^ d`. The coefficients `c_t` allow signs and other
non-powers over fields that are not closed. The Waring rank is the least such `r`. Over
some fields of small characteristic a form need not have any Waring decomposition, so the
lower bounds below are stated for decompositions.

For `a + b = d`, the catalecticant `Cat_{a,b}(f)` has rows indexed by monomials `α` of
degree `a`, columns by monomials `β` of degree `b`, and entries
`(α + β)! · coeff_{α + β}(f)`, where `γ! := ∏ i, (γ i)!`. Up to the factor `d!` this is the
matrix of partial derivatives of order `a`. The factorials make the catalecticant of
`ℓ ^ d` the rank-one matrix `d! · ℓ^α ℓ^β` over every commutative ring, so the rank of the
catalecticant bounds the length of every Waring decomposition from below. -/

namespace OpenTanuki

open MvPolynomial Finset

variable {F : Type*} [Field F] {n a b d r : ℕ}

/-- The linear form `∑ i, ℓ i * X i`. -/
noncomputable def linearForm (ℓ : Fin n → F) : MvPolynomial (Fin n) F := ∑ i, C (ℓ i) * X i

/-- A Waring decomposition of length `r` of `f` as a form of degree `d`. -/
structure WaringDecomposition (f : MvPolynomial (Fin n) F) (d r : ℕ) where
  coeff : Fin r → F
  form : Fin r → Fin n → F
  eq : f = ∑ t, C (coeff t) * linearForm (form t) ^ d

/-- `f` has a Waring decomposition of length `r`. -/
def HasWaringDecomposition (f : MvPolynomial (Fin n) F) (d r : ℕ) : Prop :=
  Nonempty (WaringDecomposition f d r)

/-- The Waring rank of `f` as a form of degree `d`. -/
noncomputable def waringRank (f : MvPolynomial (Fin n) F) (d : ℕ) : ℕ :=
  sInf {r | HasWaringDecomposition f d r}

theorem waringRank_le {f : MvPolynomial (Fin n) F} (w : WaringDecomposition f d r) :
    waringRank f d ≤ r :=
  Nat.sInf_le ⟨w⟩

/-- A lower bound on the Waring rank from a lower bound on every decomposition, provided that
some decomposition exists. -/
theorem le_waringRank {f : MvPolynomial (Fin n) F} {q : ℕ}
    (hne : ∃ r, HasWaringDecomposition f d r) (h : ∀ r, WaringDecomposition f d r → q ≤ r) :
    q ≤ waringRank f d := by
  obtain ⟨w⟩ := (Nat.sInf_mem hne : HasWaringDecomposition f d (waringRank f d))
  exact h _ w

/-- The monomials of degree `a` in `n` variables, as exponent vectors. -/
abbrev Monomials (n a : ℕ) := ↥(finsuppAntidiag (univ : Finset (Fin n)) a)

/-- The factorial `γ! := ∏ i, (γ i)!` of an exponent vector. -/
def expFactorial (γ : Fin n →₀ ℕ) : ℕ := ∏ i, (γ i).factorial

/-- The catalecticant of `f` with rows of degree `a` and columns of degree `b`. -/
noncomputable def catalecticant (f : MvPolynomial (Fin n) F) (a b : ℕ) :
    Matrix (Monomials n a) (Monomials n b) F :=
  fun α β => (expFactorial (α.1 + β.1) : F) * f.coeff (α.1 + β.1)

/-- The exponent vector `γ` with one fewer factor of variable `i`. -/
noncomputable def lowerExp (γ : Fin n →₀ ℕ) (i : Fin n) : Fin n →₀ ℕ := γ - Finsupp.single i 1

/-- The coordinates of `lowerExp γ i`. -/
theorem lowerExp_apply (γ : Fin n →₀ ℕ) (i j : Fin n) :
    lowerExp γ i j = if j = i then γ j - 1 else γ j := by
  by_cases h : j = i
  · subst h
    simp [lowerExp]
  · simp [lowerExp, h]

theorem lowerExp_self (γ : Fin n →₀ ℕ) (i : Fin n) : lowerExp γ i i = γ i - 1 := by
  simp [lowerExp_apply]

theorem lowerExp_of_ne (γ : Fin n →₀ ℕ) {i j : Fin n} (h : j ≠ i) : lowerExp γ i j = γ j := by
  simp [lowerExp_apply, h]

private theorem expFactorial_split (γ : Fin n →₀ ℕ) (i : Fin n) (hi : 1 ≤ γ i) :
    (expFactorial γ : F) = (γ i : F) * expFactorial (lowerExp γ i) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi
  simp only [expFactorial, Nat.cast_prod]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, (((γ j).factorial : ℕ) : F) =
      ∏ j ∈ univ.erase i, ((((lowerExp γ i) j).factorial : ℕ) : F) :=
    Finset.prod_congr rfl fun j hj => by
      rw [lowerExp_of_ne γ (Finset.ne_of_mem_erase hj)]
  rw [hrest, lowerExp_self, hk, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  ring

private theorem prod_pow_split (ℓ : Fin n → F) (γ : Fin n →₀ ℕ) (i : Fin n) (hi : 1 ≤ γ i) :
    ∏ j, ℓ j ^ γ j = ℓ i * ∏ j, ℓ j ^ (lowerExp γ i) j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, ℓ j ^ γ j = ∏ j ∈ univ.erase i, ℓ j ^ (lowerExp γ i) j :=
    Finset.prod_congr rfl fun j hj => by
      rw [lowerExp_of_ne γ (Finset.ne_of_mem_erase hj)]
  rw [hrest, lowerExp_self, hk, Nat.add_sub_cancel, pow_succ]
  ring

/-- `γ! · coeff_γ(ℓ ^ d) = d! · ℓ^γ` for every exponent vector `γ` of degree `d`. -/
theorem expFactorial_mul_coeff_linearForm_pow (ℓ : Fin n → F) :
    ∀ (d : ℕ) (γ : Fin n →₀ ℕ), ∑ i, γ i = d →
      (expFactorial γ : F) * (linearForm ℓ ^ d).coeff γ = d.factorial * ∏ i, ℓ i ^ γ i := by
  intro d
  induction d with
  | zero =>
    intro γ hγ
    have h0 : γ = 0 := Finsupp.ext fun i => by
      simpa using (Finset.sum_eq_zero_iff.mp hγ) i (mem_univ i)
    subst h0
    simp [expFactorial]
  | succ d ih =>
    intro γ hγ
    have hterm : ∀ i, (expFactorial γ : F) * (linearForm ℓ ^ d * (C (ℓ i) * X i)).coeff γ =
        (γ i : F) * (d.factorial * ∏ j, ℓ j ^ γ j) := by
      intro i
      rw [show linearForm ℓ ^ d * (C (ℓ i) * X i) = C (ℓ i) * (linearForm ℓ ^ d * X i) by ring,
        coeff_C_mul, coeff_mul_X']
      change _ * (_ * (if i ∈ γ.support then (linearForm ℓ ^ d).coeff (lowerExp γ i) else 0)) = _
      split_ifs with hi
      · have h1 : 1 ≤ γ i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        have hdeg : ∑ j, (lowerExp γ i) j = d := by
          have hsplit : ∀ j, (lowerExp γ i) j + (if j = i then 1 else 0) = γ j := fun j => by
            rw [lowerExp_apply]
            split_ifs with hj
            · subst hj
              omega
            · rfl
          have hsum := Finset.sum_congr rfl fun j (_ : j ∈ univ) => hsplit j
          rw [Finset.sum_add_distrib, hγ] at hsum
          have hone : ∑ j : Fin n, (if j = i then 1 else 0) = 1 := by
            simp
          omega
        rw [expFactorial_split γ i h1, prod_pow_split ℓ γ i h1]
        have h := ih (lowerExp γ i) hdeg
        calc (γ i : F) * (expFactorial (lowerExp γ i) : F) *
              (ℓ i * (linearForm ℓ ^ d).coeff (lowerExp γ i))
            = (γ i : F) * ℓ i * ((expFactorial (lowerExp γ i) : F) *
              (linearForm ℓ ^ d).coeff (lowerExp γ i)) := by ring
          _ = _ := by rw [h]; ring
      · have h0 : γ i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [h0]
    have hlin : linearForm ℓ = ∑ i, C (ℓ i) * X i := rfl
    rw [pow_succ]
    nth_rewrite 2 [hlin]
    rw [Finset.mul_sum, coeff_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => hterm i]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hγ, Nat.factorial_succ]
    push_cast
    ring

/-- The catalecticant of a multiple of a power of a linear form has rank at most one. -/
theorem rank_catalecticant_linearForm_pow_le (ℓ : Fin n → F) (c : F) :
    (catalecticant (C c * linearForm ℓ ^ (a + b)) a b).rank ≤ 1 := by
  have e : catalecticant (C c * linearForm ℓ ^ (a + b)) a b =
      Matrix.vecMulVec (fun α : Monomials n a => c * (a + b).factorial * ∏ i, ℓ i ^ α.1 i)
        (fun β : Monomials n b => ∏ i, ℓ i ^ β.1 i) := by
    funext α β
    have hα := (mem_finsuppAntidiag.mp α.2).1
    have hβ := (mem_finsuppAntidiag.mp β.2).1
    have hdeg : ∑ i, (α.1 + β.1) i = a + b := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      rw [hα, hβ]
    have h := expFactorial_mul_coeff_linearForm_pow ℓ (a + b) (α.1 + β.1) hdeg
    simp only [catalecticant, coeff_C_mul, Matrix.vecMulVec_apply]
    calc (expFactorial (α.1 + β.1) : F) * (c * (linearForm ℓ ^ (a + b)).coeff (α.1 + β.1))
        = c * ((expFactorial (α.1 + β.1) : F) * (linearForm ℓ ^ (a + b)).coeff (α.1 + β.1)) := by
          ring
      _ = _ := by
          rw [h]
          simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
          ring
  rw [e]
  exact Matrix.rank_vecMulVec_le _ _

theorem catalecticant_sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin n) F) :
    catalecticant (∑ t ∈ s, g t) a b = ∑ t ∈ s, catalecticant (g t) a b := by
  funext α β
  simp [catalecticant, Finset.mul_sum, Matrix.sum_apply]

/-- The catalecticant bound: its rank is at most the length of every Waring decomposition. -/
theorem rank_catalecticant_le {f : MvPolynomial (Fin n) F} (w : WaringDecomposition f (a + b) r) :
    (catalecticant f a b).rank ≤ r := by
  rw [w.eq, catalecticant_sum]
  calc (∑ t, catalecticant (C (w.coeff t) * linearForm (w.form t) ^ (a + b)) a b).rank
      ≤ ∑ t, (catalecticant (C (w.coeff t) * linearForm (w.form t) ^ (a + b)) a b).rank :=
        matrix_rank_sum_le _ _
    _ ≤ ∑ _t : Fin r, 1 := Finset.sum_le_sum fun t _ => rank_catalecticant_linearForm_pow_le _ _
    _ = r := by simp

/-- The catalecticant bound on the Waring rank, when some decomposition exists. -/
theorem rank_catalecticant_le_waringRank {f : MvPolynomial (Fin n) F}
    (hne : ∃ r, HasWaringDecomposition f (a + b) r) :
    (catalecticant f a b).rank ≤ waringRank f (a + b) :=
  le_waringRank hne fun _ w => rank_catalecticant_le w

end OpenTanuki
