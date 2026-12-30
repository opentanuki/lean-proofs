import Catalogue.NullFiliformZinbielAlgebras
import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.PolynomialMultiplication
import OpenTanuki.Tensor.Transform
import OpenTanuki.Standard.Convolution
import OpenTanuki.Algebra.LocalRank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Zinbiel algebra `Z^d_1`, where
`e_i e_j = binom(i + j - 1, j) e_{i+j}`, has tensor rank `2d - 3` for `d ≥ 2`. Write `n := d - 1`.
Rescaling `e_i` by `(i - 1)!` in the first factor, by `i!` in the second, and by `1/i!` in the
product turns the products of `e_1, …, e_n` into those of `ℂ[t]/(t^n)` and back, so the rank lies
between that of `ℂ[t]/(t^n)` and that of the product of two polynomials with `n` coefficients. The
first is at least `2n - 1` by the Alder-Strassen bound for local algebras, and the second is at
most `2n - 1` by evaluation and interpolation (Toom 1963, Cook 1966). -/

namespace NullFiliformZinbielAlgebras.R004533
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

theorem choose_factorial (a b : ℕ) :
    ((a + b + 1).choose (b + 1) : ℂ) = ((a + b + 1).factorial : ℂ) / ((a.factorial : ℂ) * ((b + 1).factorial : ℂ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := a + b + 1) (k := b + 1) (by omega)
  rw [show a + b + 1 - (b + 1) = a by omega] at h
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
  exact_mod_cast (by rw [← h]; ring)

/-- The restriction and rescaling of the null-filiform Zinbiel tensor of dimension `n + 1`. -/
noncomputable def Pl (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℂ :=
  fun a i => if (i : ℕ) = a then ((a : ℕ).factorial : ℂ) else 0
noncomputable def Ql (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℂ :=
  fun b j => if (j : ℕ) = b then (((b : ℕ) + 1).factorial : ℂ) else 0
noncomputable def Sl (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℂ :=
  fun r c => if (c : ℕ) = r + 1 then (((r : ℕ) + 1).factorial : ℂ)⁻¹ else 0

theorem sum_single {k : ℕ} (f : Fin k → ℂ) (i : ℕ) (hi : i < k) (x : ℂ) :
    ∑ j : Fin k, (if (j : ℕ) = i then x else 0) * f j = x * f ⟨i, hi⟩ := by
  rw [Fintype.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j hj
    simp only [show ¬((j : ℕ) = i) from fun h => hj (Fin.ext h), ite_false, zero_mul]

theorem lower_transform (n : ℕ) :
    (fun a b r : Fin n => if (a : ℕ) + b = r then (1 : ℂ) else 0) =
      Tensor.transform (NullFiliformZinbielAlgebras.tensor (n + 1) ℂ) (Pl n) (Ql n) (Sl n) := by
  funext a b r
  rw [Tensor.transform_apply]
  simp only [Pl, Ql, Sl]
  rw [sum_single _ a (by omega)]
  rw [sum_single _ b (by omega)]
  rw [Fintype.sum_eq_single ⟨r + 1, by omega⟩]
  · simp only [NullFiliformZinbielAlgebras.tensor]
    split_ifs with h1 h2 h2
    · rw [show (a : ℕ) + 1 + ((b : ℕ) + 1) - 1 = a + b + 1 by omega, choose_factorial,
        show (r : ℕ) + 1 = a + b + 1 by omega]
      field_simp
      have hf : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [div_self (mul_ne_zero (mul_ne_zero (hf _) (hf _)) (hf _))]
    · omega
    · omega
    · simp
  · intro c hc
    simp only [show ¬((c : ℕ) = r + 1) from fun h => hc (Fin.ext (by simpa using h)), ite_false,
      zero_mul]

noncomputable def Pu (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℂ :=
  fun a a' => if (a' : ℕ) = a then ((a : ℕ).factorial : ℂ)⁻¹ else 0
noncomputable def Qu (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℂ :=
  fun b b' => if (b' : ℕ) = b then (((b : ℕ) + 1).factorial : ℂ)⁻¹ else 0
noncomputable def Su (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + n - 1)) ℂ :=
  fun c k => if (c : ℕ) = k + 1 then ((c : ℕ).factorial : ℂ) else 0

theorem sum_zero_of {k : ℕ} (f : Fin k → ℂ) (i : ℕ) (hi : ¬ i < k) (x : ℂ) :
    ∑ j : Fin k, (if (j : ℕ) = i then x else 0) * f j = 0 :=
  Finset.sum_eq_zero fun j _ => by
    simp only [show ¬((j : ℕ) = i) from fun h => hi (h ▸ j.isLt), ite_false, zero_mul]

theorem upper_transform (n : ℕ) (hn : 1 ≤ n) :
    NullFiliformZinbielAlgebras.tensor (n + 1) ℂ =
      Tensor.transform (Tensor.polyMul n n) (Pu n) (Qu n) (Su n) := by
  funext a b c
  rw [Tensor.transform_apply]
  simp only [Pu, Qu, Su, NullFiliformZinbielAlgebras.tensor]
  have hf : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  by_cases hcab : (c : ℕ) + 1 = a + 1 + (b + 1)
  · simp only [hcab, ↓reduceIte]
    have ha : (a : ℕ) < n := by omega
    have hb : (b : ℕ) < n := by omega
    rw [sum_single _ a ha, sum_single _ b hb, Fintype.sum_eq_single ⟨(c : ℕ) - 1, by omega⟩]
    · simp only [Tensor.polyMul]
      split_ifs with h1 h2
      · rw [show (a : ℕ) + 1 + ((b : ℕ) + 1) - 1 = a + b + 1 by omega, choose_factorial,
          show (c : ℕ) = a + b + 1 by omega]
        field_simp
      all_goals (exfalso; omega)
    · intro k hk
      simp only [show ¬((c : ℕ) = k + 1) from fun h => hk (Fin.ext (by simp only; omega)),
        ite_false, zero_mul]
  · simp only [hcab, ↓reduceIte]
    by_cases ha : (a : ℕ) < n
    · rw [sum_single _ a ha]
      by_cases hb : (b : ℕ) < n
      · rw [sum_single _ b hb]
        refine (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_))).symm
        simp only [Tensor.polyMul]
        split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
      · rw [sum_zero_of _ b hb, mul_zero]
    · rw [sum_zero_of _ a ha]

/-- Reindexing all three modes along an equality of sizes keeps the tensor rank. -/
theorem tensorRank_cast {F : Type} [Field F] {m m' : ℕ} (h : m = m') (T : Tensor m m m F) :
    tensorRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' F) = tensorRank T := by
  subst h
  rfl

/-- Every exponent vector with sum `t` has entries summing to `t`. -/
theorem sum_of_mem_vecsOfSum : ∀ (r t : ℕ) (v : Fin r → ℕ), v ∈ vecsOfSum r t → ∑ i, v i = t
  | 0, t, v, hv => by
    rw [vecsOfSum] at hv
    split_ifs at hv with ht
    · simp [ht]
    · simp at hv
  | r + 1, t, v, hv => by
    rw [vecsOfSum, List.mem_flatMap] at hv
    obtain ⟨a, ha, hv⟩ := hv
    rw [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [List.mem_range] at ha
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [sum_of_mem_vecsOfSum r (t - a) w hw]
    omega

theorem vecsOfSum_one (t : ℕ) : vecsOfSum 1 t = [fun _ => t] := by
  have hlen : (vecsOfSum 1 t).length = 1 := by
    rw [length_vecsOfSum_succ]; simp
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
  have hmem : x ∈ vecsOfSum 1 t := by rw [hx]; exact List.mem_singleton_self x
  have hs := sum_of_mem_vecsOfSum 1 t x hmem
  rw [hx]
  congr 1
  funext i
  fin_cases i
  simpa using hs

theorem totalDegreeMonomials_one_var (D : ℕ) :
    totalDegreeMonomials 1 D = (List.range (D + 1)).map fun t _ => t := by
  rw [totalDegreeMonomials]
  rw [show vecsOfSum 1 = fun t => [fun _ => t] from funext vecsOfSum_one]
  induction (List.range (D + 1)) with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem length_one_var (D : ℕ) : (totalDegreeMonomials 1 D).length = D + 1 := by
  rw [totalDegreeMonomials_one_var]; simp

theorem main (d : ℕ) (h_d : 2 ≤ d) :
    OpenTanuki.bilinearRank (Catalogue.nullFiliformZinbielMultiplication d ℂ) = (2 * d - 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  rw [show OpenTanuki.bilinearRank (Catalogue.nullFiliformZinbielMultiplication (n + 1) ℂ) =
    tensorRank (NullFiliformZinbielAlgebras.tensor (n + 1) ℂ) from algebraRank_structAlg _]
  apply le_antisymm
  · rw [upper_transform n hn]
    refine (tensorRank_transform_le _ _ _ _).trans ?_
    rw [← bilinearRank_tensorBilin]
    let S : Finset ℂ := (Finset.range (n + n - 2)).image fun i : ℕ => (i : ℂ)
    have hS : S.card = n + n - 2 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have h := le_of_finset n n hn hn S hS
    change OpenTanuki.bilinearRank (polynomialMultiplication n n ℂ) ≤ _ at h
    unfold polynomialMultiplication at h
    omega
  · let := Algebra.ofModule (R := ℂ) (A := TotalDegreeTruncatedPolynomialAlgebras 1 (n - 1) ℂ)
      smul_mul_assoc mul_smul_comm
    have : IsLocalRing (TotalDegreeTruncatedPolynomialAlgebras 1 (n - 1) ℂ) :=
      TotalDegreeTruncatedPolynomialAlgebras.isLocal 1 (n - 1) ℂ
    have h := algebraRank_alderStrassen_local ℂ (TotalDegreeTruncatedPolynomialAlgebras 1 (n - 1) ℂ)
    rw [finrank_eq_of_basis (TotalDegreeTruncatedPolynomialAlgebras.basis 1 (n - 1) ℂ)] at h
    have hlen : (totalDegreeMonomials 1 (n - 1)).length = n := by
      rw [length_one_var]; omega
    have h5 : 2 * (n + 1) - 3 = 2 * (totalDegreeMonomials 1 (n - 1)).length - 1 := by
      rw [hlen]; omega
    have h' : 2 * (n + 1) - 3 ≤ tensorRank (TotalDegreeTruncatedPolynomialAlgebras.tensor 1 (n - 1) ℂ) :=
      le_of_le_of_eq (h5 ▸ h) (algebraRank_structAlg _)
    rw [← tensorRank_cast hlen] at h'
    have hTD : (fun a b c => TotalDegreeTruncatedPolynomialAlgebras.tensor 1 (n - 1) ℂ
        (Fin.cast hlen.symm a) (Fin.cast hlen.symm b) (Fin.cast hlen.symm c) : Tensor n n n ℂ) =
        fun a b r : Fin n => if (a : ℕ) + b = r then (1 : ℂ) else 0 := by
      funext a b c
      unfold TotalDegreeTruncatedPolynomialAlgebras.tensor
      have key : ∀ (L : List (Fin 1 → ℕ)) (hL : L = (List.range (n - 1 + 1)).map fun t _ => t)
          (i j k : ℕ) (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
          (L[i] + L[j] = L[k] ↔ i + j = k) := by
        intro L hL i j k hi hj hk
        subst hL
        simp only [List.getElem_map, List.getElem_range]
        constructor
        · intro e; simpa using congrFun e 0
        · intro e; funext x; simp [e]
      simp only [Fin.getElem_fin, Fin.val_cast]
      rw [if_congr (key _ (totalDegreeMonomials_one_var (n - 1)) a b c _ _ _) rfl rfl]
    rw [hTD, lower_transform n] at h'
    exact h'.trans (tensorRank_transform_le _ _ _ _)

end NullFiliformZinbielAlgebras.R004533