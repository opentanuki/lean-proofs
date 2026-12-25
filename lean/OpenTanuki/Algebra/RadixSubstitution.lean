import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Radix substitution

Let `f` be a polynomial with integer coefficients in variables `z_i`, and write `‖f‖₁` for the sum
of the absolute values of its coefficients. Suppose that every individual degree of `f` is less
than `E` and that `‖f‖₁ < B`. Substitute `z_i = B^{E^{ι i}}`, where `ι` is an injective numbering
of the variables by natural numbers. A monomial with exponents `α` becomes the power of `B` whose
exponent `∑ i, α_i E^{ι i}` has the radix-`E` digits `α`, so distinct monomials become distinct
powers of `B`. If `f ≠ 0`, the largest of these powers is larger in absolute value than the sum of
all the others, so the substituted value is nonzero.

The same argument shows that a determinant whose entries are powers of `B` is nonzero when the
terms of its Leibniz expansion are distinct powers of `B` and the number of permutations is less
than `B`. This gives a convenient test for square matrices whose entries are products of
substituted variables.
-/

namespace OpenTanuki.Radix

open Finset

/-! ## Digits -/

/-- A sum `∑ i < N, f i E^i` whose digits `f i` are less than `E` is less than `E^N`. -/
theorem sum_mul_pow_lt {E : ℕ} (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i < N, f i < E) :
    ∑ i ∈ range N, f i * E ^ i < E ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    have h₁ := ih fun i hi => hf i (by omega)
    have h₂ := hf N (by omega)
    have h₃ : f N * E ^ N + E ^ N ≤ E ^ N * E := by
      have : (f N + 1) * E ^ N ≤ E * E ^ N := Nat.mul_le_mul_right _ h₂
      nlinarith
    omega

/-- Radix-`E` digits are unique: if `∑ i < N, f i E^i = ∑ i < N, g i E^i` and all digits `f i` and
`g i` are less than `E`, then `f i = g i` for every `i < N`. -/
theorem eq_of_sum_mul_pow_eq {E N : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < N, f i < E)
    (hg : ∀ i < N, g i < E) (h : ∑ i ∈ range N, f i * E ^ i = ∑ i ∈ range N, g i * E ^ i) :
    ∀ i < N, f i = g i := by
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ] at h
    have hf' := sum_mul_pow_lt (N := N) f fun i hi => hf i (by omega)
    have hg' := sum_mul_pow_lt (N := N) g fun i hi => hg i (by omega)
    have hE : 0 < E := lt_of_le_of_lt (Nat.zero_le _) (hf N (by omega))
    have hpos : 0 < E ^ N := pow_pos hE N
    have htop : f N = g N := by
      have e₁ : (∑ i ∈ range N, f i * E ^ i + f N * E ^ N) / E ^ N = f N := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hf', zero_add]
      have e₂ : (∑ i ∈ range N, g i * E ^ i + g N * E ^ N) / E ^ N = g N := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hg', zero_add]
      rw [← e₁, ← e₂, h]
    have hlow : ∑ i ∈ range N, f i * E ^ i = ∑ i ∈ range N, g i * E ^ i := by
      rw [htop] at h
      omega
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega)) hlow i hi
    · exact htop

/-- The value `∑ n, α n E^n` of a finitely supported family of digits `α`. -/
def radixValue (E : ℕ) (α : ℕ →₀ ℕ) : ℕ := α.sum fun n k => k * E ^ n

/-- The value of a family of digits is the sum over any range containing its support. -/
theorem radixValue_eq_sum_range {E N : ℕ} {α : ℕ →₀ ℕ} (hα : ∀ n ∈ α.support, n < N) :
    radixValue E α = ∑ n ∈ range N, α n * E ^ n := by
  unfold radixValue
  refine Finsupp.sum_of_support_subset α (fun n hn => mem_range.mpr (hα n hn)) _ ?_
  intro n _
  simp

/-- Families of digits less than `E` are determined by their values. -/
theorem radixValue_injOn {E : ℕ} {α β : ℕ →₀ ℕ} (hα : ∀ n, α n < E) (hβ : ∀ n, β n < E)
    (h : radixValue E α = radixValue E β) : α = β := by
  classical
  set N := (α.support ∪ β.support).sup id + 1
  have hN : ∀ n ∈ α.support ∪ β.support, n < N := fun n hn =>
    Nat.lt_succ_of_le (le_sup (f := id) hn)
  rw [radixValue_eq_sum_range fun n hn => hN n (mem_union_left _ hn),
    radixValue_eq_sum_range fun n hn => hN n (mem_union_right _ hn)] at h
  have e := eq_of_sum_mul_pow_eq (fun i _ => hα i) (fun i _ => hβ i) h
  ext n
  by_cases hn : n < N
  · exact e n hn
  · have h₁ : n ∉ α.support := fun h' => hn (hN n (mem_union_left _ h'))
    have h₂ : n ∉ β.support := fun h' => hn (hN n (mem_union_right _ h'))
    rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]

/-- Sums of distinct powers of a base `E ≥ 2` are distinct: if `∑ x ∈ S, E^x = ∑ x ∈ S', E^x`
for finite sets of exponents `S` and `S'`, then `S = S'`. -/
theorem eq_of_sum_pow_eq {E : ℕ} (hE : 2 ≤ E) {S S' : Finset ℕ}
    (h : ∑ x ∈ S, E ^ x = ∑ x ∈ S', E ^ x) : S = S' := by
  classical
  set N := (S ∪ S').sup id + 1
  have hN : ∀ n ∈ S ∪ S', n < N := fun n hn => Nat.lt_succ_of_le (le_sup (f := id) hn)
  have key : ∀ T : Finset ℕ, T ⊆ S ∪ S' →
      ∑ x ∈ T, E ^ x = ∑ i ∈ range N, (if i ∈ T then 1 else 0) * E ^ i := by
    intro T hT
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun hi => ⟨hN i (hT hi), hi⟩, fun hi => hi.2⟩
  rw [key S subset_union_left, key S' subset_union_right] at h
  have e := eq_of_sum_mul_pow_eq (f := fun i => if i ∈ S then 1 else 0)
    (g := fun i => if i ∈ S' then 1 else 0) (fun i _ => by split_ifs <;> omega)
    (fun i _ => by split_ifs <;> omega) h
  ext i
  by_cases hi : i < N
  · have := e i hi
    by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ S' <;> simp_all
  · have h₁ : i ∉ S := fun h' => hi (hN i (mem_union_left _ h'))
    have h₂ : i ∉ S' := fun h' => hi (hN i (mem_union_right _ h'))
    simp [h₁, h₂]

/-! ## Sums of powers with small coefficients -/

/-- Let `s` be a finite set of exponents, all less than `N`, with integer coefficients `c e` whose
absolute values sum to at most `B - 1`, where `B ≥ 1`. Then `|∑ e ∈ s, c e B^e| < B^N`. -/
theorem abs_sum_mul_pow_lt {B N : ℕ} (hB : 1 ≤ B) (s : Finset ℕ) (c : ℕ → ℤ)
    (hs : ∀ e ∈ s, e < N) (hc : ∑ e ∈ s, |c e| ≤ (B : ℤ) - 1) :
    |∑ e ∈ s, c e * (B : ℤ) ^ e| < (B : ℤ) ^ N := by
  rcases N with _ | M
  · have : s = ∅ := eq_empty_of_forall_notMem fun e he => by have := hs e he; omega
    simp [this]
  · have hB' : (1 : ℤ) ≤ B := by exact_mod_cast hB
    calc |∑ e ∈ s, c e * (B : ℤ) ^ e| ≤ ∑ e ∈ s, |c e| * (B : ℤ) ^ M := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
          rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ B)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB' (by have := hs e he; omega))
            (abs_nonneg _)
      _ = (∑ e ∈ s, |c e|) * (B : ℤ) ^ M := by rw [sum_mul]
      _ ≤ ((B : ℤ) - 1) * (B : ℤ) ^ M := mul_le_mul_of_nonneg_right hc (by positivity)
      _ < (B : ℤ) ^ (M + 1) := by
          have : (0 : ℤ) < (B : ℤ) ^ M := by positivity
          rw [pow_succ]
          nlinarith

/-- The radix lemma for sums. Let `s` be a finite set of exponents with integer coefficients
`c e`, not all zero on `s`, whose absolute values sum to less than `B`. Then
`∑ e ∈ s, c e B^e ≠ 0`. -/
theorem sum_mul_pow_ne_zero {B : ℕ} (s : Finset ℕ) (c : ℕ → ℤ)
    (hB : ∑ e ∈ s, |c e| < (B : ℤ)) (hc : ∃ e ∈ s, c e ≠ 0) :
    ∑ e ∈ s, c e * (B : ℤ) ^ e ≠ 0 := by
  classical
  set s' := s.filter fun e => c e ≠ 0
  have hne : s'.Nonempty := by
    obtain ⟨e, he, hce⟩ := hc
    exact ⟨e, mem_filter.mpr ⟨he, hce⟩⟩
  set e₀ := s'.max' hne
  have he₀ : e₀ ∈ s' := max'_mem _ _
  have hce₀ : c e₀ ≠ 0 := (mem_filter.mp he₀).2
  have hsum : ∑ e ∈ s, c e * (B : ℤ) ^ e = ∑ e ∈ s', c e * (B : ℤ) ^ e := by
    rw [sum_filter_of_ne]
    intro e _ h hc0
    exact h (by rw [hc0, zero_mul])
  have hsplit : ∑ e ∈ s', c e * (B : ℤ) ^ e =
      c e₀ * (B : ℤ) ^ e₀ + ∑ e ∈ s'.erase e₀, c e * (B : ℤ) ^ e :=
    (add_sum_erase _ _ he₀).symm
  have habs : ∑ e ∈ s', |c e| ≤ ∑ e ∈ s, |c e| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have habs' : |c e₀| + ∑ e ∈ s'.erase e₀, |c e| ≤ (B : ℤ) - 1 := by
    rw [add_sum_erase s' (fun e => |c e|) he₀]
    linarith
  have hc₀ : (1 : ℤ) ≤ |c e₀| := Int.one_le_abs hce₀
  have hB1 : 1 ≤ B := by
    have : (1 : ℤ) ≤ B := by
      have := sum_nonneg (s := s'.erase e₀) fun e _ => abs_nonneg (c e)
      linarith
    exact_mod_cast this
  have hlow : |∑ e ∈ s'.erase e₀, c e * (B : ℤ) ^ e| < (B : ℤ) ^ e₀ := by
    refine abs_sum_mul_pow_lt hB1 _ c (fun e he => ?_) (by linarith)
    have hes := mem_of_mem_erase he
    exact lt_of_le_of_ne (le_max' _ _ hes) (ne_of_mem_erase he)
  have htop : (B : ℤ) ^ e₀ ≤ |c e₀ * (B : ℤ) ^ e₀| := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ B)]
    have : (0 : ℤ) ≤ (B : ℤ) ^ e₀ := by positivity
    nlinarith
  rw [hsum, hsplit]
  intro h0
  have : c e₀ * (B : ℤ) ^ e₀ = -∑ e ∈ s'.erase e₀, c e * (B : ℤ) ^ e := by linarith
  rw [this, abs_neg] at htop
  linarith

/-- The radix lemma for sums indexed by an arbitrary finite set. Let `e` be injective on a finite
set `s`, and let `c` be integer coefficients on `s`, not all zero, whose absolute values sum to
less than `B`. Then `∑ x ∈ s, c x B^{e x} ≠ 0`. -/
theorem sum_mul_pow_ne_zero_of_injOn {ι : Type*} {B : ℕ} (s : Finset ι) (e : ι → ℕ)
    (he : Set.InjOn e s) (c : ι → ℤ) (hB : ∑ x ∈ s, |c x| < (B : ℤ))
    (hc : ∃ x ∈ s, c x ≠ 0) : ∑ x ∈ s, c x * (B : ℤ) ^ e x ≠ 0 := by
  classical
  set c' : ℕ → ℤ := fun y => ∑ x ∈ s.filter fun x => e x = y, c x
  have hc' : ∀ x ∈ s, c' (e x) = c x := by
    intro x hx
    have : s.filter (fun x' => e x' = e x) = {x} := by
      ext x'
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => he h.1 hx h.2, fun h => by subst h; exact ⟨hx, rfl⟩⟩
    simp [c', this]
  have e₁ : ∑ x ∈ s, c x * (B : ℤ) ^ e x = ∑ y ∈ s.image e, c' y * (B : ℤ) ^ y := by
    rw [sum_image he]
    exact sum_congr rfl fun x hx => by rw [hc' x hx]
  have e₂ : ∑ y ∈ s.image e, |c' y| = ∑ x ∈ s, |c x| := by
    rw [sum_image he]
    exact sum_congr rfl fun x hx => by rw [hc' x hx]
  rw [e₁]
  refine sum_mul_pow_ne_zero _ c' (e₂ ▸ hB) ?_
  obtain ⟨x, hx, hcx⟩ := hc
  exact ⟨e x, mem_image_of_mem e hx, by rw [hc' x hx]; exact hcx⟩

/-! ## Polynomials -/

/-- The sum `‖f‖₁` of the absolute values of the coefficients of an integer polynomial `f`. -/
def l1Norm {σ : Type*} (f : MvPolynomial σ ℤ) : ℕ := ∑ d ∈ f.support, (f.coeff d).natAbs

/-- The radix lemma. Let `f` be a nonzero polynomial with integer coefficients in variables
indexed by `σ`, and let `ι` be an injective numbering of the variables by natural numbers.
Suppose that every individual degree of `f` is less than `E` and that the sum `‖f‖₁` of the
absolute values of its coefficients is less than `B`. Then the value of `f` at the point
`z_i = B^{E^{ι i}}` is nonzero. -/
theorem eval_radix_ne_zero {σ : Type*} (ι : σ → ℕ) (hι : Function.Injective ι) {E B : ℕ}
    {f : MvPolynomial σ ℤ} (hf : f ≠ 0) (hdeg : ∀ i, f.degreeOf i < E) (hnorm : l1Norm f < B) :
    MvPolynomial.eval (fun i => (B : ℤ) ^ (E ^ ι i)) f ≠ 0 := by
  classical
  set φ : (σ →₀ ℕ) → ℕ := fun d => radixValue E (d.mapDomain ι)
  have hterm : ∀ d : σ →₀ ℕ,
      ∏ i ∈ d.support, ((B : ℤ) ^ (E ^ ι i)) ^ d i = (B : ℤ) ^ φ d := by
    intro d
    simp only [φ, radixValue]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    simp only [Finsupp.sum, ← pow_mul, prod_pow_eq_pow_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  have hval : MvPolynomial.eval (fun i => (B : ℤ) ^ (E ^ ι i)) f =
      ∑ d ∈ f.support, f.coeff d * (B : ℤ) ^ φ d := by
    rw [MvPolynomial.eval_eq]
    exact sum_congr rfl fun d _ => by rw [hterm]
  have hinj : Set.InjOn φ f.support := by
    intro d hd d' hd' h
    rcases Nat.eq_zero_or_pos E with hE | hE
    · ext i
      exact absurd (hdeg i) (by omega)
    have hdig : ∀ d ∈ f.support, ∀ n, (d.mapDomain ι) n < E := by
      intro d hd n
      by_cases hn : n ∈ Set.range ι
      · obtain ⟨i, rfl⟩ := hn
        rw [Finsupp.mapDomain_apply_of_injective hι]
        exact lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hd) (hdeg i)
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hn]
        exact hE
    exact Finsupp.mapDomain_injective hι (radixValue_injOn (hdig d hd) (hdig d' hd') h)
  rw [hval]
  refine sum_mul_pow_ne_zero_of_injOn _ φ hinj _ ?_ ?_
  · have : ∑ d ∈ f.support, |f.coeff d| = (l1Norm f : ℤ) := by
      simp [l1Norm]
    rw [this]
    exact_mod_cast hnorm
  · obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hf
    exact ⟨d, MvPolynomial.mem_support_iff.mpr hd, hd⟩

/-! ## Determinants -/

/-- The determinant test. Let `n` be a finite index set and let the entry of a square matrix in
row `i` and column `j` be `B^{∑ l, E^{a l i j}}`, where `l` runs through a finite set of
components and `E ≥ 2`. Suppose that a value `a l i j` determines the component `l` and the
column `j`, and that, within one column, the values in all components determine the row. If the
number of permutations of `n` is less than `B`, then the determinant is nonzero. -/
theorem det_radix_ne_zero {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] {E B : ℕ}
    (hE : 2 ≤ E) (a : κ → n → n → ℕ)
    (ha : ∀ l l' i i' j j', a l i j = a l' i' j' → l = l' ∧ j = j')
    (hsep : ∀ j i i', (∀ l, a l i j = a l i' j) → i = i')
    (hB : (Fintype.card n).factorial < B) :
    (Matrix.of fun i j => (B : ℤ) ^ (∑ l, E ^ a l i j)).det ≠ 0 := by
  classical
  set e : Equiv.Perm n → ℕ := fun σ => ∑ j, ∑ l, E ^ a l (σ j) j
  have hdet : (Matrix.of fun i j => (B : ℤ) ^ (∑ l, E ^ a l i j)).det =
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (B : ℤ) ^ e σ := by
    rw [Matrix.det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, smul_eq_mul]
    simp only [Matrix.of_apply, prod_pow_eq_pow_sum, e]
  -- the exponent of a permutation is a sum of distinct powers of `E`
  have himage : ∀ σ : Equiv.Perm n,
      e σ = ∑ x ∈ (univ : Finset (κ × n)).image (fun p => a p.1 (σ p.2) p.2), E ^ x := by
    intro σ
    rw [sum_image]
    · rw [← univ_product_univ, sum_product_right]
    · intro p _ p' _ h
      obtain ⟨h₁, h₂⟩ := ha _ _ _ _ _ _ h
      exact Prod.ext h₁ h₂
  have hinj : Set.InjOn e (univ : Finset (Equiv.Perm n)) := by
    intro σ _ σ' _ h
    rw [himage, himage] at h
    have hS := eq_of_sum_pow_eq hE h
    ext j
    refine hsep j _ _ fun l => ?_
    have hm : a l (σ j) j ∈ (univ : Finset (κ × n)).image (fun p => a p.1 (σ' p.2) p.2) := by
      rw [← hS]
      exact mem_image_of_mem _ (mem_univ (l, j))
    obtain ⟨⟨l', j'⟩, _, hl⟩ := mem_image.mp hm
    obtain ⟨rfl, rfl⟩ := ha _ _ _ _ _ _ hl
    exact hl.symm
  rw [hdet]
  refine sum_mul_pow_ne_zero_of_injOn _ e hinj _ ?_ ⟨1, mem_univ _, by simp⟩
  have : ∑ σ : Equiv.Perm n, |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = (Fintype.card n).factorial := by
    simp [fun σ : Equiv.Perm n => Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit,
      Fintype.card_perm]
  rw [this]
  exact_mod_cast hB

/-- The determinant test with one component. Let the entry of a square matrix in row `i` and
column `j` be `B^{E^{a i j}}`, where `(i, j) ↦ a i j` is injective and `E ≥ 2`. If the number of
permutations of the index set is less than `B`, then the determinant is nonzero. -/
theorem det_radix_ne_zero_single {n : Type*} [Fintype n] [DecidableEq n] {E B : ℕ} (hE : 2 ≤ E)
    (a : n → n → ℕ) (ha : ∀ i i' j j', a i j = a i' j' → i = i' ∧ j = j')
    (hB : (Fintype.card n).factorial < B) :
    (Matrix.of fun i j => (B : ℤ) ^ (E ^ a i j)).det ≠ 0 := by
  have h := det_radix_ne_zero (κ := Unit) hE (fun _ => a)
    (fun _ _ i i' j j' h => ⟨rfl, (ha i i' j j' h).2⟩)
    (fun j i i' h => (ha i i' j j (h ())).1) hB
  simpa using h

end OpenTanuki.Radix
