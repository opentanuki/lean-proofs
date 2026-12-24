import Catalogue.MultivariateTruncatedPolynomialAlgebras
import Catalogue.Properties.Families.PolynomialQuotientAlgebras

/-! The properties of the multivariate truncated polynomial algebras
`R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` that the record O000112 asserts.

The basis element of index `a < n_1 ⋯ n_r` is the monomial whose exponent vector is the vector of
mixed-radix digits of `a` (`mixedDigit`). With `P_j := ∏_{s ≥ j} n_s` (`tailProd`), the index is
recovered from its digits as `a = ∑_t α_t P_{t+1}` (`eq_sum_mixedDigit`), so distinct indices have
distinct digit vectors (`mixedDigit_injective`), and since there are as many indices as digit
vectors with `α_t < n_t`, every such vector is the digit vector of an index (`exists_mixedDigit`).
So the algebra is a monomial algebra in the sense of
`Catalogue.Properties.Families.PolynomialQuotientAlgebras` whose exponent vectors form the box
`{α | α_t < n_t}`.

* Over every commutative ring `R`, the algebra is unital, associative, and commutative
  (`isUnital`, `isAssociative`, `isCommutative`), so it is a ring (`instRing`).
* Over a field `K` and for positive `n_1, …, n_r`, it is Frobenius (`isFrobenius`), with the
  coefficient of `x_1^{n_1 - 1} ⋯ x_r^{n_r - 1}` as linear form, and local (`isLocal`). -/

namespace Catalogue

open OpenTanuki Finset Properties

namespace MultivariateTruncatedPolynomialAlgebras

/-! ### Mixed-radix digits -/

section Digits

variable {r : ℕ} (n : Fin r → ℕ)

/-- The product `P_j := ∏_{s ≥ j} n_s` of the radices of index at least `j`. -/
def tailProd (j : ℕ) : ℕ :=
  ∏ s ∈ univ.filter (fun s : Fin r => j ≤ (s : ℕ)), n s

/-- `P_j = 1` for `j ≥ r`. -/
theorem tailProd_of_le {j : ℕ} (hj : r ≤ j) : tailProd n j = 1 := by
  rw [tailProd, Finset.filter_false_of_mem fun s _ => by have := s.isLt; omega, prod_empty]

/-- `P_0 = n_1 ⋯ n_r`. -/
theorem tailProd_zero : tailProd n 0 = ∏ s, n s := by
  rw [tailProd, Finset.filter_true_of_mem fun s _ => Nat.zero_le _]

/-- The indices `s ≥ t` are `t` and the indices `s ≥ t + 1`. -/
theorem filter_le_eq_insert (t : Fin r) :
    univ.filter (fun s : Fin r => (t : ℕ) ≤ s) =
      insert t (univ.filter fun s : Fin r => (t : ℕ) + 1 ≤ s) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- `P_t = n_t P_{t+1}`. -/
theorem tailProd_eq_mul (t : Fin r) : tailProd n t = n t * tailProd n (t + 1) := by
  rw [tailProd, filter_le_eq_insert, prod_insert (by simp), tailProd]

/-- The digit `t` of `a` is `⌊a / P_{t+1}⌋ mod n_t`. -/
theorem mixedDigit_eq (a : ℕ) (t : Fin r) : mixedDigit n a t = a / tailProd n (t + 1) % n t := by
  rw [mixedDigit, tailProd]
  congr 3

/-- `a mod P_j = ∑_{t ≥ j} α_t P_{t+1}` for the digits `α_t` of `a`, by downward induction on `j`,
written with `j + k = r`. -/
theorem mod_tailProd_eq_sum (a : ℕ) : ∀ k j : ℕ, j + k = r →
    a % tailProd n j =
      ∑ t ∈ univ.filter (fun t : Fin r => j ≤ (t : ℕ)), mixedDigit n a t * tailProd n (t + 1)
  | 0, j, h => by
    rw [tailProd_of_le n (by omega), Nat.mod_one,
      Finset.filter_false_of_mem fun s _ => by have := s.isLt; omega, sum_empty]
  | k + 1, j, h => by
    have hj : j < r := by omega
    have e := filter_le_eq_insert (t := ⟨j, hj⟩)
    simp only at e
    rw [show tailProd n j = tailProd n (j + 1) * n ⟨j, hj⟩ from
        (tailProd_eq_mul n ⟨j, hj⟩).trans (mul_comm _ _), Nat.mod_mul,
      mod_tailProd_eq_sum a k (j + 1) (by omega), e, sum_insert (by simp), mixedDigit_eq]
    ring

/-- An index `a < n_1 ⋯ n_r` is recovered from its digits as `a = ∑_t α_t P_{t+1}`. -/
theorem eq_sum_mixedDigit {a : ℕ} (ha : a < ∏ s, n s) :
    a = ∑ t, mixedDigit n a t * tailProd n (t + 1) := by
  have h := mod_tailProd_eq_sum n a r 0 (zero_add r)
  rwa [tailProd_zero, Nat.mod_eq_of_lt ha,
    Finset.filter_true_of_mem fun s _ => Nat.zero_le _] at h

/-- Distinct indices `a < n_1 ⋯ n_r` have distinct digit vectors. -/
theorem mixedDigit_injective :
    Function.Injective fun (a : Fin (∏ s, n s)) (t : Fin r) => mixedDigit n a t := by
  intro a b h
  refine Fin.ext ?_
  rw [eq_sum_mixedDigit n a.isLt, eq_sum_mixedDigit n b.isLt]
  exact Finset.sum_congr rfl fun t _ => by rw [show mixedDigit n a t = mixedDigit n b t from
    congrFun h t]

/-- The digit `t` of an index `a < n_1 ⋯ n_r` is less than `n_t`. -/
theorem mixedDigit_lt (a : Fin (∏ s, n s)) (t : Fin r) : mixedDigit n a t < n t := by
  have hne : ∏ s, n s ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt a.isLt)
  rw [mixedDigit_eq]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.1 hne t (Finset.mem_univ t)))

/-- Every vector `α` with `α_t < n_t` for every `t` is the digit vector of an index
`a < n_1 ⋯ n_r`, since the digit map is injective between sets with `n_1 ⋯ n_r` elements. -/
theorem exists_mixedDigit {u : Fin r → ℕ} (hu : ∀ t, u t < n t) :
    ∃ a : Fin (∏ s, n s), (fun t => mixedDigit n a t) = u := by
  let f : Fin (∏ s, n s) → ∀ t, Fin (n t) := fun a t => ⟨mixedDigit n a t, mixedDigit_lt n a t⟩
  have hf : Function.Injective f := fun a b h =>
    mixedDigit_injective n (funext fun t => congrArg Fin.val (congrFun h t))
  have hcard : Fintype.card (Fin (∏ s, n s)) = Fintype.card (∀ t, Fin (n t)) := by
    rw [Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin]
  obtain ⟨a, ha⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩).2
    fun t => ⟨u t, hu t⟩
  exact ⟨a, funext fun t => congrArg Fin.val (congrFun ha t)⟩

end Digits

/-! ### The properties -/

/-- The structure constants are those of a monomial algebra: `T a b c = 1` when
`α_a + α_b = α_c` for the digit vectors `α_a`, `α_b`, `α_c` of the indices, and `0` otherwise. -/
theorem tensor_eq (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] (a b c : Fin (∏ i, n i)) :
    tensor r n R a b c = if (fun t => mixedDigit n a t) + (fun t => mixedDigit n b t) =
      (fun t => mixedDigit n c t) then 1 else 0 :=
  if_congr ⟨fun h => funext h, fun h t => congrFun h t⟩ rfl rfl

/-- Every vector below the digit vector of an index is the digit vector of an index. -/
theorem mixedDigit_down {r : ℕ} {n : Fin r → ℕ} (a : Fin (∏ i, n i)) (u : Fin r → ℕ)
    (hu : u ≤ fun t => mixedDigit n a t) : ∃ b : Fin (∏ i, n i), (fun t => mixedDigit n b t) = u :=
  exists_mixedDigit n fun t => (hu t).trans_lt (mixedDigit_lt n a t)

/-- `R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` is unital for all `r` and `n_1, …, n_r` and every
commutative ring `R`. -/
theorem isUnital (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (MultivariateTruncatedPolynomialAlgebras r n R) :=
  isUnital_of_monomial (tensor_eq r n R) (mixedDigit_injective n) mixedDigit_down

/-- `R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` is associative for all `r` and `n_1, …, n_r` and
every commutative ring `R`. -/
theorem isAssociative (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] :
    Properties.IsAssociative (MultivariateTruncatedPolynomialAlgebras r n R) :=
  isAssociative_of_monomial (tensor_eq r n R) (mixedDigit_injective n) mixedDigit_down

/-- `R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` is commutative for all `r` and `n_1, …, n_r` and
every commutative ring `R`. -/
theorem isCommutative (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] :
    Properties.IsCommutative (MultivariateTruncatedPolynomialAlgebras r n R) :=
  isCommutative_of_monomial (tensor_eq r n R)

/-- `K[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` is a Frobenius algebra over `K` for every `r`, all
positive `n_1, …, n_r`, and every field `K`. -/
theorem isFrobenius (r : ℕ) {n : Fin r → ℕ} (hn : ∀ t, 0 < n t) (K : Type*) [Field K] :
    Properties.IsFrobenius K (MultivariateTruncatedPolynomialAlgebras r n K) := by
  refine isFrobenius_of_monomial_box (tensor_eq r n K) (mixedDigit_injective n)
    (fun t => n t - 1) fun u => ⟨?_, fun h => exists_mixedDigit n fun t => ?_⟩
  · rintro ⟨a, rfl⟩ t
    have := mixedDigit_lt n a t
    change mixedDigit n a t ≤ n t - 1
    omega
  · have h1 : u t ≤ n t - 1 := h t
    have h2 := hn t
    omega

/-- The ring structure of `R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})`, with the monomial `1` as
identity. -/
instance instRing (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] :
    Ring (MultivariateTruncatedPolynomialAlgebras r n R) :=
  monomialRing (tensor_eq r n R) (mixedDigit_injective n) mixedDigit_down

/-- `K[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` is local for every `r`, all positive
`n_1, …, n_r`, and every field `K`. -/
theorem isLocal (r : ℕ) {n : Fin r → ℕ} (hn : ∀ t, 0 < n t) (K : Type*) [Field K] :
    Properties.IsLocal (MultivariateTruncatedPolynomialAlgebras r n K) :=
  isLocal_of_monomial (tensor_eq r n K) (mixedDigit_injective n) mixedDigit_down
    (Finset.prod_pos fun t _ => hn t)

end MultivariateTruncatedPolynomialAlgebras

end Catalogue
