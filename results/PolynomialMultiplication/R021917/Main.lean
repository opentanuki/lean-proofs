import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.PolynomialMultiplication
import Mathlib.LinearAlgebra.Lagrange

/-! Over every field with at least `m + n - 2` elements, the product of a polynomial with `m`
coefficients and one with `n` coefficients has tensor rank at most `m + n - 1`, by the evaluation
and interpolation method of Toom (1963) and Cook (1966). Write `u := ∑ u_i x^i` and
`v := ∑ v_j x^j` for the two factors and `w := u v` for their product. For distinct scalars
`a_1, …, a_{m+n-2}`, the method forms the `m + n - 2` products `u(a_i) v(a_i)` and the product
`u_{m-1} v_{n-1}` of the leading coefficients. These are the values `w(a_i)` and the top
coefficient `w_{m+n-2}`, and they determine `w` linearly: a polynomial with at most `m + n - 2`
coefficients that vanishes at `m + n - 2` points is zero, so the map that sends `w` to these
values is invertible. -/

namespace PolynomialMultiplication.R021917

open OpenTanuki OpenTanuki.Phase1 Catalogue Module Polynomial

section Helpers

variable {F : Type*} [Field F]

/-- The value `∑ o, w o * s ^ o` at a scalar `s` of the polynomial with coefficient vector
`w : Fin k → F`, as a linear form in `w`. -/
def evalAt (k : ℕ) (s : F) : (Fin k → F) →ₗ[F] F where
  toFun w := ∑ o, w o * s ^ (o : ℕ)
  map_add' w w' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The value of the product at a scalar `s` is the product of the values of the factors. -/
theorem evalAt_polynomialMultiplication (m n : ℕ) (s : F) (u : Fin m → F) (v : Fin n → F) :
    evalAt (m + n - 1) s (polynomialMultiplication m n F u v) = evalAt m s u * evalAt n s v := by
  simp only [evalAt, LinearMap.coe_mk, AddHom.coe_mk, polynomialMultiplication, tensorBilin_apply,
    Tensor.eval, Tensor.polyMul]
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : (i : ℕ) + j < m + n - 1 := by have := i.isLt; have := j.isLt; omega
  rw [Fintype.sum_eq_single ⟨(i : ℕ) + j, hij⟩]
  · rw [ite_eq_left rfl, pow_add]
    ring
  · intro o ho
    rw [ite_eq_right (fun h => ho (Fin.ext h.symm))]
    ring

/-- The top coefficient of the product is the product of the leading coefficients. -/
theorem polynomialMultiplication_top (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (u : Fin m → F)
    (v : Fin n → F) :
    polynomialMultiplication m n F u v ⟨m + n - 1 - 1, by omega⟩ =
      u ⟨m - 1, by omega⟩ * v ⟨n - 1, by omega⟩ := by
  simp only [polynomialMultiplication, tensorBilin_apply, Tensor.eval, Tensor.polyMul]
  rw [Fintype.sum_eq_single ⟨m - 1, by omega⟩]
  · rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩]
    · rw [ite_eq_left (by simp only; omega)]
      ring
    · intro j hj
      rw [ite_eq_right (fun h => hj (Fin.ext (by simp only at h ⊢; have := j.isLt; omega)))]
      ring
  · intro i hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun h => hi (Fin.ext (by
      simp only at h ⊢; have := i.isLt; have := j.isLt; omega)))]
    ring

/-- The linear forms of the algorithm on coefficient vectors of length `k`, indexed by the points
of a finite set `S` of scalars and one more index `none`: the value at each point and, at `none`,
the top coefficient. -/
def forms (k : ℕ) (hk : 0 < k) (S : Finset F) : Option S → (Fin k → F) →ₗ[F] F
  | some s => evalAt k s
  | none => LinearMap.proj ⟨k - 1, by omega⟩

/-- Each linear form of the algorithm takes the product to the product of its values on the
factors. -/
theorem forms_polynomialMultiplication (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (S : Finset F)
    (t : Option S) (u : Fin m → F) (v : Fin n → F) :
    forms (m + n - 1) (by omega) S t (polynomialMultiplication m n F u v) =
      forms m hm S t u * forms n hn S t v := by
  cases t with
  | none => exact polynomialMultiplication_top m n hm hn u v
  | some s => exact evalAt_polynomialMultiplication m n (s : F) u v

/-- The coefficients of the polynomial `∑ o, w o X ^ o` with coefficient vector `w`. -/
theorem coeff_sum (k : ℕ) (w : Fin k → F) (j : ℕ) :
    (∑ o : Fin k, C (w o) * X ^ (o : ℕ)).coeff j = ∑ o : Fin k, if j = o then w o else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]

/-- A coefficient vector of length `k` is determined by its top coefficient and its values at
`k - 1` distinct points. -/
theorem forms_injective (k : ℕ) (hk : 0 < k) (S : Finset F) (hS : S.card = k - 1) :
    Function.Injective (LinearMap.pi (forms k hk S)) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  have htop : w ⟨k - 1, by omega⟩ = 0 := congrFun hw none
  have hval (s : F) (hs : s ∈ S) : ∑ o, w o * s ^ (o : ℕ) = 0 := congrFun hw (some ⟨s, hs⟩)
  set p : F[X] := ∑ o : Fin k, C (w o) * X ^ (o : ℕ) with hp
  have hdeg : p.degree < S.card := by
    rw [hS, degree_lt_iff_coeff_zero]
    intro j hj
    rw [hp, coeff_sum]
    refine Finset.sum_eq_zero fun o _ => ?_
    split_ifs with h
    · have ho : o = ⟨k - 1, by omega⟩ := Fin.ext (by show (o : ℕ) = k - 1; have := o.isLt; omega)
      rw [ho, htop]
    · rfl
  have hzero : p = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero S hdeg fun s hs => ?_
    simp only [hp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact hval s hs
  funext o
  have h := congrArg (fun q : F[X] => q.coeff o) hzero
  simp only [hp, coeff_sum, coeff_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at h
  exact h

/-- Let `m` and `n` be positive, and let `F` be a field with a set `S` of `m + n - 2` scalars.
Then polynomial multiplication of a polynomial with `m` coefficients by one with `n` coefficients
has tensor rank at most `m + n - 1`. -/
theorem le_of_finset (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (S : Finset F)
    (hS : S.card = m + n - 2) :
    bilinearRank (polynomialMultiplication m n F) ≤ m + n - 1 := by
  classical
  have hk : 0 < m + n - 1 := by omega
  have hinj := forms_injective (m + n - 1) hk S (by omega)
  have hdim : finrank F (Fin (m + n - 1) → F) = finrank F (Option S → F) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_option,
      Fintype.card_coe, hS]
    omega
  let e := (LinearMap.pi (forms (m + n - 1) hk S)).linearEquivOfInjective hinj hdim
  refine (bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Option S)) (forms m hm S)
    (forms n hn S) (fun t => e.symm (Pi.single t 1)) fun u v => ?_).trans ?_
  · set w := polynomialMultiplication m n F u v
    have h1 : w = e.symm (e w) := (e.symm_apply_apply w).symm
    rw [h1, pi_eq_sum_univ' (e w), map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
    congr 1
    exact forms_polynomialMultiplication m n hm hn S t u v
  · rw [Finset.card_univ, Fintype.card_option, Fintype.card_coe, hS]
    omega

end Helpers

/-- Let `m` and `n` be positive, and let `F` be a field with at least `m + n - 2` elements, that
is, whose cardinality `#F` satisfies `m + n - 2 ≤ #F`. Then polynomial multiplication of a
polynomial with `m` coefficients by one with `n` coefficients has tensor rank at most
`m + n - 1`. -/
theorem main (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (F : Type*) [Field F]
    (hF : ((m + n - 2 : ℕ) : Cardinal) ≤ Cardinal.mk F) :
    bilinearRank (polynomialMultiplication m n F) ≤ m + n - 1 := by
  obtain ⟨p, hp⟩ := Cardinal.le_mk_iff_exists_set.mp hF
  obtain ⟨S, -, hS⟩ := Cardinal.mk_set_eq_nat_iff_finset.mp hp
  exact le_of_finset m n hm hn S hS

end PolynomialMultiplication.R021917
