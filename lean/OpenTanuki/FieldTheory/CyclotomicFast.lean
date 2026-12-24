import OpenTanuki.FieldTheory.CyclotomicModel

/-! Exact arithmetic in `CycModel m` on integer coefficient lists, by computations that reduce
quickly in the kernel. A list of integers stands for the element of `CycModel m` whose
power-basis coordinates are its first `φ(m)` entries. The cyclotomic polynomial is computed from
the smallest prime factor `p` of `m` by expansion `Φ_{np}(X) = Φ_n(X^p)` when `p ∣ n` and by
exact division `Φ_{np}(X) = Φ_n(X^p) / Φ_n(X)` otherwise, each division checked by multiplying
back. Products use Horner's rule with the reduction `ζ^φ(m) = -(c₀ + c₁ζ + ⋯ + c_{φ(m)-1}ζ^{φ(m)-1})`
given by the coefficients `cᵢ` of the cyclotomic polynomial, and conjugation uses Horner's rule
in `ζ⁻¹`. Each operation is proved to agree with the arithmetic of `CycModel m`, so an equation
between such elements of `CycModel m` follows from an equality of integer lists checked by
`decide +kernel`. Expressions `CycTerm` built from coordinate lists by sums, products, integer
multiples, and conjugation of the lists are checked against coordinate lists with the kernel's
big-integer arithmetic instead: each list `l` is packed into the integer `l(2^B)`, the expression
is evaluated modulo `2^(Bm) - 1`, and the difference from the expected value is multiplied by the
cofactor `(X^m - 1)/Φ_m`, which vanishes modulo `X^m - 1` exactly when the difference vanishes
modulo `Φ_m`. -/

namespace OpenTanuki.FieldTheory

open Polynomial Catalogue

namespace CycFast

/-! ### Integer coefficient lists -/

/-- The rational polynomial with integer coefficient list `l`, lowest degree first. -/
noncomputable def intPoly : List ℤ → ℚ[X]
  | [] => 0
  | a :: l => C (a : ℚ) + X * intPoly l
termination_by structural l => l

@[simp] theorem intPoly_nil : intPoly [] = 0 := rfl

@[simp] theorem intPoly_cons (a : ℤ) (l : List ℤ) :
    intPoly (a :: l) = C (a : ℚ) + X * intPoly l := rfl

/-- The coefficients of `intPoly l` are the entries of `l`, followed by zeros. -/
theorem coeff_intPoly (l : List ℤ) (i : ℕ) : (intPoly l).coeff i = (l.getD i 0 : ℚ) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => rw [intPoly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]; rfl
    | succ i => rw [intPoly_cons, coeff_add, coeff_C_succ, coeff_X_mul, ih, zero_add]; rfl

private theorem getD_of_length_le {l : List ℤ} {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- The polynomial of a list has degree below its length. -/
theorem degree_intPoly_lt (l : List ℤ) : (intPoly l).degree < l.length :=
  (degree_lt_iff_coeff_zero _ _).mpr fun i hi => by
    rw [coeff_intPoly, getD_of_length_le hi, Int.cast_zero]

/-- Lists with the same entries up to trailing zeros give the same polynomial. -/
theorem intPoly_ext {s t : List ℤ} (h : ∀ i, s.getD i 0 = t.getD i 0) : intPoly s = intPoly t :=
  Polynomial.ext fun i => by rw [coeff_intPoly, coeff_intPoly, h]

theorem intPoly_append (s t : List ℤ) :
    intPoly (s ++ t) = intPoly s + X ^ s.length * intPoly t := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.cons_append, intPoly_cons, ih, List.length_cons, pow_succ]
    ring

@[simp] theorem intPoly_replicate_zero (n : ℕ) : intPoly (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Coefficientwise sum `s + t` of coefficient lists, padded with zeros. -/
def add : List ℤ → List ℤ → List ℤ
  | s, [] => s
  | [], b :: t => b :: add [] t
  | a :: s, b :: t => (a + b) :: add s t
termination_by structural _ t => t

/-- The combination `s + c t` of coefficient lists, padded with zeros. -/
def axpy (c : ℤ) : List ℤ → List ℤ → List ℤ
  | s, [] => s
  | [], b :: t => c * b :: axpy c [] t
  | a :: s, b :: t => (a + c * b) :: axpy c s t
termination_by structural _ t => t

theorem getD_add (s t : List ℤ) (i : ℕ) : (add s t).getD i 0 = s.getD i 0 + t.getD i 0 := by
  induction t generalizing s i with
  | nil => simp [add]
  | cons b t ih =>
    cases s with
    | nil =>
      cases i with
      | zero => simp [add]
      | succ i => simp only [add, List.getD_cons_succ, ih, List.getD_nil, zero_add]
    | cons a s =>
      cases i with
      | zero => simp [add]
      | succ i => simp only [add, List.getD_cons_succ, ih]

theorem getD_axpy (c : ℤ) (s t : List ℤ) (i : ℕ) :
    (axpy c s t).getD i 0 = s.getD i 0 + c * t.getD i 0 := by
  induction t generalizing s i with
  | nil => simp [axpy]
  | cons b t ih =>
    cases s with
    | nil =>
      cases i with
      | zero => simp [axpy]
      | succ i => simp only [axpy, List.getD_cons_succ, ih, List.getD_nil, zero_add]
    | cons a s =>
      cases i with
      | zero => simp [axpy]
      | succ i => simp only [axpy, List.getD_cons_succ, ih]

theorem length_axpy (c : ℤ) (s t : List ℤ) :
    (axpy c s t).length = max s.length t.length := by
  induction t generalizing s with
  | nil => simp [axpy]
  | cons b t ih =>
    cases s with
    | nil => simp [axpy, ih]
    | cons a s => simp [axpy, ih, Nat.succ_max_succ]

/-- The list sum is the sum of polynomials. -/
theorem intPoly_add (s t : List ℤ) : intPoly (add s t) = intPoly s + intPoly t :=
  Polynomial.ext fun i => by simp only [coeff_intPoly, getD_add, coeff_add, Int.cast_add]

/-- The list combination is the combination of polynomials. -/
theorem intPoly_axpy (c : ℤ) (s t : List ℤ) :
    intPoly (axpy c s t) = intPoly s + C (c : ℚ) * intPoly t :=
  Polynomial.ext fun i => by
    simp only [coeff_intPoly, getD_axpy, coeff_add, coeff_C_mul, Int.cast_add, Int.cast_mul]

/-- The product of two coefficient lists. -/
def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: s, t => axpy a (0 :: polyMul s t) t
termination_by structural s => s

/-- The list product is the product of polynomials. -/
theorem intPoly_polyMul (s t : List ℤ) : intPoly (polyMul s t) = intPoly s * intPoly t := by
  induction s with
  | nil => simp [polyMul]
  | cons a s ih =>
    simp only [polyMul, intPoly_axpy, intPoly_cons, ih, Int.cast_zero, map_zero, zero_add]
    ring

/-- The coefficient list of `f(X^p)` from that of `f`. -/
def expandList (p : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: t => a :: (if t.isEmpty then [] else List.replicate (p - 1) 0 ++ expandList p t)
termination_by structural l => l

/-- The expanded list is the coefficient list of `f(X^p)`. -/
theorem intPoly_expandList {p : ℕ} (hp : 0 < p) (l : List ℤ) :
    intPoly (expandList p l) = expand ℚ p (intPoly l) := by
  induction l with
  | nil => simp [expandList]
  | cons a t ih =>
    cases t with
    | nil => simp [expandList]
    | cons b t =>
      rw [expandList]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [intPoly_cons, intPoly_append, intPoly_replicate_zero, zero_add, ih,
        List.length_replicate, intPoly_cons (a := a), map_add, map_mul, expand_C, expand_X,
        ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]

/-- Subtract the second list from the initial segment of the first. -/
private def subPrefix : List ℤ → List ℤ → List ℤ
  | a :: s, b :: t => (a - b) :: subPrefix s t
  | s, _ => s
termination_by structural s => s

/-- Long division by a monic polynomial, on coefficient lists with the highest degree first;
`qt` lists the coefficients of the divisor after its leading one. -/
private def divHigh (qt : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, c :: rest =>
    if rest.length < qt.length then [] else c :: divHigh qt f (subPrefix rest (qt.map (c * ·)))
termination_by structural f => f

/-- The quotient of `p` by the monic polynomial `q`, both lowest degree first. -/
def exactDiv (q p : List ℤ) : List ℤ :=
  (divHigh q.reverse.tail p.length p.reverse).reverse

/-- Whether every entry of a coefficient list is zero. -/
def isZero (l : List ℤ) : Bool := l.all (· == 0)

theorem intPoly_eq_zero_of_isZero {l : List ℤ} (h : isZero l = true) : intPoly l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

/-! ### The cyclotomic polynomial -/

/-- Search for the smallest divisor of `m` that is at least `d`, with `f` steps. -/
def smallestFactorAux (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => m
  | f + 1, d => if m % d = 0 then d else smallestFactorAux m f (d + 1)
termination_by structural f => f

/-- The smallest divisor of `m` that is at least two. -/
def smallestFactor (m : ℕ) : ℕ := smallestFactorAux m m 2

private theorem smallestFactorAux_eq (m : ℕ) (hm : 2 ≤ m) :
    ∀ f d, 2 ≤ d → d ≤ m → m + 1 ≤ d + f → (∀ e, 2 ≤ e → e < d → ¬e ∣ m) →
      smallestFactorAux m f d = m.minFac := by
  intro f
  induction f with
  | zero => intro d _ hdm hf; omega
  | succ f ih =>
    intro d hd hdm hf hmin
    rw [smallestFactorAux]
    split_ifs with h
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero h
      have h1 := Nat.minFac_le_of_dvd hd hdvd
      have h2 := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
      by_contra hne
      exact hmin _ h2 (lt_of_le_of_ne h1 (Ne.symm hne)) (Nat.minFac_dvd m)
    · have hne : d ≠ m := fun hdm' => h (hdm' ▸ Nat.mod_self m)
      refine ih (d + 1) (by omega) (by omega) (by omega) fun e he hed => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hed with hed | rfl
      · exact hmin e he hed
      · exact fun hdvd => h (Nat.mod_eq_zero_of_dvd hdvd)

/-- The search finds the smallest prime factor. -/
theorem smallestFactor_eq_minFac {m : ℕ} (hm : 2 ≤ m) : smallestFactor m = m.minFac :=
  smallestFactorAux_eq m hm m 2 le_rfl hm (by omega) fun _ h1 h2 => absurd h1 (by omega)

/-- The coefficients of the cyclotomic polynomial obtained from the verified polynomial
division of `CycModel`, used only if the fast computation fails its check. -/
def slowCoeffs (m : ℕ) : List ℤ :=
  (List.range ((cyclotomicPolynomial m).natDegree + 1)).map fun i =>
    ((cyclotomicPolynomial m).coeff i).num

private theorem coeff_cyclotomic_num (m i : ℕ) :
    ((((cyclotomic m ℚ).coeff i).num : ℤ) : ℚ) = (cyclotomic m ℚ).coeff i := by
  rw [← map_cyclotomic_int m ℚ, coeff_map, eq_intCast, Rat.num_intCast]

private theorem getD_map_range (f : ℕ → ℤ) (n i : ℕ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

/-- The fallback list is the coefficient list of the cyclotomic polynomial. -/
theorem intPoly_slowCoeffs (m : ℕ) : intPoly (slowCoeffs m) = cyclotomic m ℚ := by
  ext i
  rw [coeff_intPoly, slowCoeffs, getD_map_range, cyclotomicPolynomial_eq]
  split_ifs with h
  · exact coeff_cyclotomic_num m i
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero]

/-- The coefficient list of the cyclotomic polynomial, computed with `f` recursion steps. -/
def cycCoeffsAux : ℕ → ℕ → List ℤ
  | 0, _ => [1]
  | f + 1, m =>
    if m = 0 then [1] else if m = 1 then [-1, 1] else
      let p := smallestFactor m
      let n := m / p
      let c := cycCoeffsAux f n
      let e := expandList p c
      if n % p = 0 then e else
        let q := exactDiv c e
        if isZero (axpy (-1) (polyMul q c) e) then q else slowCoeffs m
termination_by structural f => f

/-- The coefficient list of the `m`-th cyclotomic polynomial, lowest degree first. -/
def cycCoeffs (m : ℕ) : List ℤ := cycCoeffsAux m m

private theorem intPoly_cycCoeffsAux (f m : ℕ) (hm : m ≤ f) :
    intPoly (cycCoeffsAux f m) = cyclotomic m ℚ := by
  induction f generalizing m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hm
    simp [cycCoeffsAux]
  | succ f ih =>
    rw [cycCoeffsAux]
    split_ifs with h0 h1
    · subst m
      simp
    · subst m
      simp only [intPoly_cons, intPoly_nil, cyclotomic_one]
      simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, map_neg, map_one, mul_zero, add_zero,
        mul_one]
      ring
    · have h2 : 2 ≤ m := by omega
      rw [smallestFactor_eq_minFac h2]
      have hp : (m.minFac).Prime := Nat.minFac_prime (by omega)
      have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hm' : m / m.minFac * m.minFac = m := Nat.div_mul_cancel hdvd
      have hlt : m / m.minFac < m := Nat.div_lt_self (by omega) hp.one_lt
      have hc := ih (m / m.minFac) (by omega)
      have he : intPoly (expandList m.minFac (cycCoeffsAux f (m / m.minFac))) =
          expand ℚ m.minFac (cyclotomic (m / m.minFac) ℚ) := by
        rw [intPoly_expandList hp.pos, hc]
      dsimp only
      split_ifs with hn hz
      · rw [he, cyclotomic_expand_eq_cyclotomic hp (Nat.dvd_of_mod_eq_zero hn), hm']
      · have hq := intPoly_eq_zero_of_isZero hz
        rw [intPoly_axpy, intPoly_polyMul, he, hc, cyclotomic_expand_eq_cyclotomic_mul hp
          (fun hd => hn (Nat.mod_eq_zero_of_dvd hd)), hm', Int.cast_neg, Int.cast_one, map_neg,
          map_one, neg_one_mul, add_neg_eq_zero] at hq
        exact mul_right_cancel₀ (cyclotomic_ne_zero _ ℚ) hq
      · exact intPoly_slowCoeffs m

/-- The computed list is the coefficient list of the cyclotomic polynomial. -/
theorem intPoly_cycCoeffs (m : ℕ) : intPoly (cycCoeffs m) = cyclotomic m ℚ :=
  intPoly_cycCoeffsAux m m le_rfl

/-- The coefficients of the cyclotomic polynomial below its leading one, obtained from the
verified polynomial division of `CycModel`, used only if the fast computation fails. -/
def slowLow (m : ℕ) : List ℤ :=
  (List.range (cyclotomicPolynomial m).natDegree).map fun i =>
    ((cyclotomicPolynomial m).coeff i).num

/-- The coefficients `c₀, …, c_{φ(m)-1}` of the `m`-th cyclotomic polynomial below its leading
coefficient, so that `ζ^φ(m) = -(c₀ + c₁ζ + ⋯)`. -/
def cycLow (m : ℕ) : List ℤ :=
  let c := cycCoeffs m
  if c.getLast? = some 1 then c.dropLast else slowLow m

/-- The low coefficients and the leading monomial make up the cyclotomic polynomial. -/
theorem intPoly_cycLow (m : ℕ) :
    intPoly (cycLow m) + X ^ (cycLow m).length = cyclotomic m ℚ := by
  rw [cycLow]
  split_ifs with h
  · have hc := List.dropLast_append_getLast? 1 h
    rw [← intPoly_cycCoeffs m, ← hc, intPoly_append, List.dropLast_append_getLast? 1 h]
    simp
  · ext i
    rw [coeff_add, coeff_intPoly, slowLow, getD_map_range, coeff_X_pow, List.length_map,
      List.length_range, cyclotomicPolynomial_eq]
    rcases lt_trichotomy i (cyclotomic m ℚ).natDegree with hi | rfl | hi
    · rw [ite_eq_left hi, ite_eq_right hi.ne, add_zero]
      exact coeff_cyclotomic_num m i
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Int.cast_zero, zero_add]
      exact ((cyclotomic.monic m ℚ).coeff_natDegree).symm
    · rw [ite_eq_right (by omega), ite_eq_right hi.ne', Int.cast_zero, add_zero,
        coeff_eq_zero_of_natDegree_lt hi]

/-- There are `φ(m)` low coefficients. -/
theorem length_cycLow (m : ℕ) : (cycLow m).length = m.totient := by
  have h := congrArg natDegree (intPoly_cycLow m)
  rwa [natDegree_add_eq_right_of_degree_lt, natDegree_X_pow, natDegree_cyclotomic] at h
  rw [degree_X_pow]
  exact degree_intPoly_lt _

/-! ### Coordinate lists -/

/-- The first `n` entries of a list, padded with zeros to length `n`. -/
def fit : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n + 1, [] => 0 :: fit n []
  | n + 1, a :: l => a :: fit n l
termination_by structural n => n

@[simp] theorem length_fit (n : ℕ) (l : List ℤ) : (fit n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [fit, ih]

theorem getD_fit (n : ℕ) (l : List ℤ) (i : ℕ) :
    (fit n l).getD i 0 = if i < n then l.getD i 0 else 0 := by
  induction n generalizing l i with
  | zero => simp [fit]
  | succ n ih =>
    cases l with
    | nil =>
      cases i with
      | zero => simp [fit]
      | succ i => simp only [fit, List.getD_cons_succ, ih, List.getD_nil, ite_self]
    | cons a l =>
      cases i with
      | zero => simp [fit]
      | succ i => simp only [fit, List.getD_cons_succ, ih, Nat.add_lt_add_iff_right]

theorem getD_take (n : ℕ) (l : List ℤ) (i : ℕ) :
    (l.take n).getD i 0 = if i < n then l.getD i 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getD_eq_getElem?_getD]
  split_ifs <;> rfl

theorem intPoly_fit {n : ℕ} {l : List ℤ} (h : l.length ≤ n) : intPoly (fit n l) = intPoly l :=
  intPoly_ext fun i => by
    rw [getD_fit]
    split_ifs with hi
    · rfl
    · rw [getD_of_length_le (by omega)]

private theorem eq_of_getD_eq {s t : List ℤ} (hl : s.length = t.length)
    (h : ∀ i, s.getD i 0 = t.getD i 0) : s = t := by
  induction s generalizing t with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons a s ih =>
    cases t with
    | nil => exact absurd hl (by simp)
    | cons b t =>
      have h0 := h 0
      simp only [List.getD_cons_zero] at h0
      rw [h0, ih (by simpa using hl) fun i => by simpa using h (i + 1)]

/-- Multiplication by `ζ` on a coordinate list of length `φ(m)`, given the low coefficients `r`
of the cyclotomic polynomial. -/
def mulRoot (r a : List ℤ) : List ℤ := axpy (-a.getLastD 0) (0 :: a.dropLast) r

/-- Horner's rule for `x(ζ) · y` on coordinate lists, given the low coefficients `r` of the
cyclotomic polynomial. -/
def horner (r y : List ℤ) (x : List ℤ) : List ℤ :=
  x.foldr (fun c acc => axpy c (mulRoot r acc) y) (List.replicate r.length 0)

/-- The coordinates of `ζ⁻¹` from the low coefficients `r₀ :: rt` of the cyclotomic polynomial,
namely `-r₀ (rt + ζ^(φ(m)-1))`. -/
def invRoot : List ℤ → List ℤ
  | [] => []
  | r₀ :: rt => axpy (-r₀) [] (rt ++ [1])

/-- Multiplication by `ζ⁻¹` on coordinate lists, given the coordinates `w` of `ζ⁻¹`. -/
def mulInvRoot (w : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: t => axpy a (t ++ [0]) w

/-- Add an integer to the constant coordinate. -/
def addConst (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: t => (a + c) :: t

/-- The product in `CycModel m` on coordinate lists. -/
def mul (m : ℕ) (x y : List ℤ) : List ℤ :=
  let r := cycLow m
  horner r (fit r.length y) (x.take r.length)

/-- Complex conjugation in `CycModel m` on coordinate lists, by Horner's rule in `ζ⁻¹`. -/
def conj (m : ℕ) (x : List ℤ) : List ℤ :=
  let r := cycLow m
  let w := invRoot r
  (x.take r.length).foldr (fun c acc => addConst c (mulInvRoot w acc)) (List.replicate r.length 0)

/-- The coordinates of `ζ^k` in `CycModel m`. -/
def zetaPow (m k : ℕ) : List ℤ :=
  let r := cycLow m
  horner r (fit r.length [1]) (List.replicate (k % m) 0 ++ [1])

/-- The negative of a coordinate list. -/
def neg (x : List ℤ) : List ℤ := axpy (-1) [] x

/-- The difference of two coordinate lists. -/
def sub (x y : List ℤ) : List ℤ := axpy (-1) x y

/-- An integer multiple of a coordinate list. -/
def smul (c : ℤ) (x : List ℤ) : List ℤ := axpy c [] x

/-- The sum of a list of coordinate lists. -/
def sum (xs : List (List ℤ)) : List ℤ := xs.foldr add []

/-- Whether two coordinate lists give the same element of `CycModel m`. -/
def beq (m : ℕ) (x y : List ℤ) : Bool :=
  let n := (cycLow m).length
  decide (fit n x = fit n y)

end CycFast

namespace CycModel

/-- The element of `CycModel m` whose power-basis coordinates are the first `φ(m)` entries of an
integer list, the missing entries being zero. -/
def ofInts (m : ℕ) (l : List ℤ) : CycModel m := fun i => ((l.getD i.val 0 : ℤ) : ℚ)

@[simp] theorem ofInts_apply (m : ℕ) (l : List ℤ) (i : Fin m.totient) :
    ofInts m l i = (l.getD i.val 0 : ℚ) := rfl

end CycModel

namespace CycFast

open CycModel

variable {m : ℕ}

/-- Coordinate lists that agree below `φ(m)` give the same element. -/
theorem ofInts_congr {s t : List ℤ} (h : ∀ i < m.totient, s.getD i 0 = t.getD i 0) :
    ofInts m s = ofInts m t :=
  StructAlg.ext fun i => by rw [ofInts_apply, ofInts_apply, h i i.isLt]

@[simp] theorem ofInts_nil : ofInts m [] = 0 :=
  StructAlg.ext fun i => by rw [ofInts_apply, List.getD_nil, Int.cast_zero, StructAlg.zero_apply]

/-- The list sum agrees with the sum of `CycModel m`. -/
theorem ofInts_add (s t : List ℤ) : ofInts m (add s t) = ofInts m s + ofInts m t :=
  StructAlg.ext fun i => by
    rw [StructAlg.add_apply, ofInts_apply, ofInts_apply, ofInts_apply, getD_add, Int.cast_add]

/-- The list combination agrees with the combination in `CycModel m`. -/
theorem ofInts_axpy (c : ℤ) (s t : List ℤ) :
    ofInts m (axpy c s t) = ofInts m s + (c : ℚ) • ofInts m t :=
  StructAlg.ext fun i => by
    show ((axpy c s t).getD i 0 : ℚ) = (s.getD i 0 : ℚ) + (c : ℚ) * (t.getD i 0 : ℚ)
    rw [getD_axpy, Int.cast_add, Int.cast_mul]

theorem ofInts_neg (x : List ℤ) : ofInts m (neg x) = -ofInts m x := by
  rw [neg, ofInts_axpy, ofInts_nil, zero_add, Int.cast_neg, Int.cast_one, neg_one_smul]

theorem ofInts_sub (x y : List ℤ) : ofInts m (sub x y) = ofInts m x - ofInts m y := by
  rw [sub, ofInts_axpy, Int.cast_neg, Int.cast_one, neg_one_smul, sub_eq_add_neg]

theorem ofInts_smul (c : ℤ) (x : List ℤ) : ofInts m (smul c x) = (c : ℚ) • ofInts m x := by
  rw [smul, ofInts_axpy, ofInts_nil, zero_add]

theorem ofInts_sum (xs : List (List ℤ)) : ofInts m (sum xs) = (xs.map (ofInts m)).sum := by
  induction xs with
  | nil => exact ofInts_nil
  | cons x xs ih => rw [sum, List.foldr_cons, ← sum, ofInts_add, ih, List.map_cons, List.sum_cons]

theorem ofInts_fit (l : List ℤ) : ofInts m (fit (cycLow m).length l) = ofInts m l :=
  ofInts_congr fun i hi => by rw [getD_fit, length_cycLow, ite_eq_left hi]

theorem ofInts_take (l : List ℤ) : ofInts m (l.take (cycLow m).length) = ofInts m l :=
  ofInts_congr fun i hi => by rw [getD_take, length_cycLow, ite_eq_left hi]

/-- The comparison of coordinate lists decides equality in `CycModel m`. -/
theorem beq_iff {x y : List ℤ} : beq m x y = true ↔ ofInts m x = ofInts m y := by
  rw [beq, decide_eq_true_iff]
  constructor
  · intro h
    rw [← ofInts_fit x, h, ofInts_fit]
  · intro h
    refine eq_of_getD_eq (by simp) fun i => ?_
    rw [getD_fit, getD_fit, length_cycLow]
    split_ifs with hi
    · have hi' := congrFun h ⟨i, hi⟩
      rw [ofInts_apply, ofInts_apply] at hi'
      exact_mod_cast hi'
    · rfl

/-- An accepted comparison proves the equation in `CycModel m`. -/
theorem ofInts_eq_of_beq {x y : List ℤ} (h : beq m x y = true) : ofInts m x = ofInts m y :=
  beq_iff.mp h

section Field

variable [NeZero m]

private theorem totient_pos : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos m)

/-- A coordinate list of length at most `φ(m)` is the value of its polynomial at `ζ`. -/
theorem ofInts_eq_aeval {l : List ℤ} (h : l.length ≤ m.totient) :
    ofInts m l = aeval (root m) (intPoly l) := by
  have hdeg : (intPoly l).natDegree < m.totient := by
    by_cases h0 : intPoly l = 0
    · rw [h0, natDegree_zero]
      exact totient_pos
    · exact (natDegree_lt_iff_degree_lt h0).mpr
        ((degree_intPoly_lt l).trans_le (by exact_mod_cast h))
  rw [aeval_eq_sum_range' hdeg, ← (powerBasis m).basis.sum_repr (ofInts m l), Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(powerBasis m).basis_eq_pow, coeff_intPoly]
  rfl

private theorem aeval_root_cyclotomic : aeval (root m) (cyclotomic m ℚ) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact IsPrimitiveRoot.isRoot_cyclotomic (NeZero.pos m) (root_isPrimitive m)

/-- The reduction rule `ζ^φ(m) = -(c₀ + c₁ζ + ⋯)` given by the low coefficients. -/
theorem root_pow_totient :
    root m ^ m.totient = -aeval (root m) (intPoly (cycLow m)) := by
  have h := congrArg (aeval (root m)) (intPoly_cycLow m)
  rw [map_add, map_pow, aeval_X, length_cycLow, aeval_root_cyclotomic] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem aeval_mulRoot {a : List ℤ} (h : a.length = m.totient) :
    (mulRoot (cycLow m) a).length = m.totient ∧
      aeval (root m) (intPoly (mulRoot (cycLow m) a)) = root m * aeval (root m) (intPoly a) := by
  have hpos := totient_pos (m := m)
  have hne : a ≠ [] := fun h' => by rw [h', List.length_nil] at h; omega
  have ha : a = a.dropLast ++ [a.getLastD 0] := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact (List.dropLast_append_getLast hne).symm
  have hlen : a.dropLast.length = m.totient - 1 := by rw [List.length_dropLast, h]
  constructor
  · rw [mulRoot, length_axpy, List.length_cons, hlen, length_cycLow]
    omega
  · have hpoly : intPoly a = intPoly a.dropLast + X ^ (m.totient - 1) * C ((a.getLastD 0 : ℤ) : ℚ) := by
      conv_lhs => rw [ha]
      rw [intPoly_append, hlen]
      simp
    have hpow : root m * root m ^ (m.totient - 1) = root m ^ m.totient := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [mulRoot, intPoly_axpy, hpoly, intPoly_cons]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Int.cast_zero, map_zero, zero_add,
      Int.cast_neg, map_neg]
    linear_combination (-(algebraMap ℚ (CycModel m) ((a.getLastD 0 : ℤ) : ℚ))) *
      (root_pow_totient (m := m) + hpow)

private theorem horner_spec (y : List ℤ) (hy : y.length = m.totient) (x : List ℤ) :
    (horner (cycLow m) y x).length = m.totient ∧
      aeval (root m) (intPoly (horner (cycLow m) y x)) =
        aeval (root m) (intPoly x) * aeval (root m) (intPoly y) := by
  induction x with
  | nil =>
    refine ⟨by simp [horner, length_cycLow], ?_⟩
    simp [horner]
  | cons c x ih =>
    obtain ⟨hl, he⟩ := aeval_mulRoot ih.1
    have hfold : horner (cycLow m) y (c :: x) = axpy c (mulRoot (cycLow m) (horner (cycLow m) y x)) y :=
      rfl
    rw [hfold, length_axpy, hl, hy, max_self, intPoly_axpy, map_add, he, ih.2, intPoly_cons]
    refine ⟨rfl, ?_⟩
    simp only [map_add, map_mul, aeval_C, aeval_X]
    ring

private theorem coeff_cyclotomic_zero_sq : ((cyclotomic m ℚ).coeff 0) ^ 2 = 1 := by
  rcases Nat.lt_or_ge 1 m with h | h
  · rw [cyclotomic_coeff_zero ℚ h, one_pow]
  · obtain rfl : m = 1 := by have := NeZero.pos m; omega
    simp [cyclotomic_one]

private theorem aeval_invRoot :
    (invRoot (cycLow m)).length = m.totient ∧
      aeval (root m) (intPoly (invRoot (cycLow m))) = (root m)⁻¹ := by
  have hpos := totient_pos (m := m)
  obtain ⟨r₀, rt, hr⟩ : ∃ r₀ rt, cycLow m = r₀ :: rt :=
    List.exists_cons_of_ne_nil fun h => by rw [← length_cycLow m, h, List.length_nil] at hpos; omega
  have hlen : rt.length + 1 = m.totient := by rw [← length_cycLow m, hr, List.length_cons]
  have h0 : ((r₀ : ℤ) : ℚ) = (cyclotomic m ℚ).coeff 0 := by
    rw [← intPoly_cycLow m, coeff_add, coeff_intPoly, hr, List.getD_cons_zero, coeff_X_pow,
      ite_eq_right (by rw [List.length_cons, hlen]; omega), add_zero]
  have hsq : (algebraMap ℚ (CycModel m) (r₀ : ℚ)) ^ 2 = 1 := by
    rw [← map_pow, h0, coeff_cyclotomic_zero_sq, map_one]
  have hA := root_pow_totient (m := m)
  rw [hr, intPoly_cons] at hA
  simp only [map_add, map_mul, aeval_C, aeval_X] at hA
  rw [hr, invRoot]
  refine ⟨by rw [length_axpy, List.length_append, List.length_singleton, List.length_nil, hlen,
    Nat.zero_max], ?_⟩
  refine eq_inv_of_mul_eq_one_right ?_
  rw [intPoly_axpy, intPoly_nil, zero_add, intPoly_append, intPoly_cons, intPoly_nil]
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Int.cast_neg, map_neg, Int.cast_one,
    map_one, mul_zero, add_zero, mul_one]
  have hpow : root m * root m ^ rt.length = root m ^ m.totient := by rw [← pow_succ', hlen]
  linear_combination (-(algebraMap ℚ (CycModel m) (r₀ : ℚ))) * hA +
    (-(algebraMap ℚ (CycModel m) (r₀ : ℚ))) * hpow + hsq

private theorem root_ne_zero : root m ≠ 0 := (root_isPrimitive m).ne_zero (NeZero.ne m)

private theorem aeval_mulInvRoot {a : List ℤ} (h : a.length = m.totient) :
    (mulInvRoot (invRoot (cycLow m)) a).length = m.totient ∧
      aeval (root m) (intPoly (mulInvRoot (invRoot (cycLow m)) a)) =
        (root m)⁻¹ * aeval (root m) (intPoly a) := by
  obtain ⟨hw, hwv⟩ := aeval_invRoot (m := m)
  cases a with
  | nil => rw [List.length_nil] at h; have := totient_pos (m := m); omega
  | cons a t =>
    rw [List.length_cons] at h
    rw [mulInvRoot, length_axpy, List.length_append, List.length_singleton, h, hw, max_self]
    refine ⟨rfl, ?_⟩
    rw [intPoly_axpy, intPoly_append, intPoly_cons, intPoly_nil, intPoly_cons]
    simp only [map_add, map_mul, aeval_C, aeval_X, hwv, Int.cast_zero, map_zero, mul_zero,
      add_zero]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ root_ne_zero, one_mul]
    ring

private theorem conj_spec (x : List ℤ) :
    (x.foldr (fun c acc => addConst c (mulInvRoot (invRoot (cycLow m)) acc))
        (List.replicate (cycLow m).length 0)).length = m.totient ∧
      aeval (root m) (intPoly (x.foldr (fun c acc => addConst c (mulInvRoot (invRoot (cycLow m)) acc))
        (List.replicate (cycLow m).length 0))) = aeval (root m)⁻¹ (intPoly x) := by
  induction x with
  | nil => exact ⟨by rw [List.foldr_nil, List.length_replicate, length_cycLow], by simp⟩
  | cons c x ih =>
    rw [List.foldr_cons]
    obtain ⟨hl, he⟩ := aeval_mulInvRoot ih.1
    generalize mulInvRoot (invRoot (cycLow m)) _ = acc at hl he
    cases acc with
    | nil => rw [List.length_nil] at hl; have := totient_pos (m := m); omega
    | cons a t =>
      refine ⟨by rw [addConst, List.length_cons, ← hl, List.length_cons], ?_⟩
      have hc : intPoly (addConst c (a :: t)) = intPoly (a :: t) + C (c : ℚ) := by
        simp only [addConst, intPoly_cons, Int.cast_add, map_add]
        ring
      rw [hc, map_add, he, ih.2, intPoly_cons]
      simp only [map_add, map_mul, aeval_C, aeval_X]
      ring

/-- The constant integer `c` has the coordinate list `[c]`. -/
theorem ofInts_singleton (c : ℤ) : ofInts m [c] = (c : CycModel m) := by
  rw [ofInts_eq_aeval (by have := totient_pos (m := m); simp; omega), intPoly_cons, intPoly_nil,
    mul_zero, add_zero, aeval_C, map_intCast]

theorem ofInts_one : ofInts m [1] = 1 := by rw [ofInts_singleton, Int.cast_one]

end Field

/-- The list conjugation agrees with complex conjugation of `CycModel m`. -/
theorem ofInts_conj (x : List ℤ) : ofInts m (conj m x) = conjugate (ofInts m x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim _ _
  have : NeZero m := ⟨hm.ne'⟩
  have hx : (x.take (cycLow m).length).length ≤ m.totient := by
    rw [← length_cycLow m]
    exact List.length_take_le _ _
  obtain ⟨hl, he⟩ := conj_spec (m := m) (x.take (cycLow m).length)
  rw [conj, ofInts_eq_aeval hl.le, he, ← ofInts_take x, ofInts_eq_aeval hx]
  change _ = conjugation m _
  rw [← aeval_algHom_apply]
  change _ = aeval (conjugate (root m)) _
  rw [conjugate_root]

/-- The list power of the root agrees with the power in `CycModel m`. -/
theorem ofInts_zetaPow (k : ℕ) : ofInts m (zetaPow m k) = root m ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim _ _
  have : NeZero m := ⟨hm.ne'⟩
  have hy : (fit (cycLow m).length [1]).length = m.totient := by rw [length_fit, length_cycLow]
  obtain ⟨hl, he⟩ := horner_spec _ hy (List.replicate (k % m) 0 ++ [1])
  have h1 : [(1 : ℤ)].length ≤ (cycLow m).length := by
    have := totient_pos (m := m)
    rw [length_cycLow, List.length_singleton]
    omega
  rw [zetaPow, ofInts_eq_aeval hl.le, he, intPoly_fit h1, intPoly_append, intPoly_replicate_zero,
    List.length_replicate]
  simp only [intPoly_cons, intPoly_nil, Int.cast_one, map_one, mul_zero, add_zero, zero_add,
    mul_one, map_pow, aeval_X]
  conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, (root_isPrimitive m).pow_eq_one,
    one_pow, one_mul]

/-- The list product agrees with the product of `CycModel m`. -/
theorem ofInts_mul (x y : List ℤ) : ofInts m (mul m x y) = ofInts m x * ofInts m y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim _ _
  have : NeZero m := ⟨hm.ne'⟩
  have hy : (fit (cycLow m).length y).length = m.totient := by rw [length_fit, length_cycLow]
  have hx : (x.take (cycLow m).length).length ≤ m.totient := by
    rw [← length_cycLow m]
    exact List.length_take_le _ _
  obtain ⟨hl, he⟩ := horner_spec _ hy (x.take (cycLow m).length)
  rw [mul, ofInts_eq_aeval hl.le, he, ← ofInts_eq_aeval hx, ← ofInts_eq_aeval hy.le, ofInts_take,
    ofInts_fit]

/-! ### Packed arithmetic

A coordinate list `l` is packed into the integer `l(t)` for `t = 2^B`. Integer polynomials then
add and multiply as integers, and computing modulo `t^m - 1` reduces modulo `X^m - 1`. An
expression of 1-norm at most `b` is compared with a coordinate list `e` by multiplying the
difference with the cofactor `Ψ = (X^m - 1)/Φ_m`: the product vanishes modulo `X^m - 1` exactly
when the difference vanishes modulo `Φ_m`, and its coefficients are recovered from the packed
value once `2 (b + |e|₁) |Ψ|₁ < t`. -/

/-- The value at `t` of the polynomial with coefficient list `l`. -/
def pack (t : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + t * pack t l
termination_by structural l => l

/-- The 1-norm of a coefficient list. -/
def l1 (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

@[simp] theorem pack_nil (t : ℤ) : pack t [] = 0 := rfl

@[simp] theorem pack_cons (t a : ℤ) (l : List ℤ) : pack t (a :: l) = a + t * pack t l := rfl

@[simp] theorem l1_nil : l1 [] = 0 := rfl

@[simp] theorem l1_cons (a : ℤ) (l : List ℤ) : l1 (a :: l) = a.natAbs + l1 l := by
  simp [l1]

theorem pack_append (t : ℤ) (s u : List ℤ) :
    pack t (s ++ u) = pack t s + t ^ s.length * pack t u := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.cons_append, pack_cons, ih, List.length_cons, pow_succ]
    ring

@[simp] theorem pack_replicate_zero (t : ℤ) (n : ℕ) : pack t (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem pack_add (t : ℤ) (s u : List ℤ) : pack t (add s u) = pack t s + pack t u := by
  induction u generalizing s with
  | nil => simp [add]
  | cons b u ih =>
    cases s with
    | nil => simp only [add, pack_cons, ih, pack_nil]; ring
    | cons a s => simp only [add, pack_cons, ih]; ring

theorem pack_axpy (t c : ℤ) (s u : List ℤ) : pack t (axpy c s u) = pack t s + c * pack t u := by
  induction u generalizing s with
  | nil => simp [axpy]
  | cons b u ih =>
    cases s with
    | nil => simp only [axpy, pack_cons, ih, pack_nil]; ring
    | cons a s => simp only [axpy, pack_cons, ih]; ring

theorem pack_polyMul (t : ℤ) (s u : List ℤ) : pack t (polyMul s u) = pack t s * pack t u := by
  induction s with
  | nil => simp [polyMul]
  | cons a s ih =>
    simp only [polyMul, pack_axpy, pack_cons, ih]
    ring

private theorem foldl_eq_pack (t : ℤ) (u : List ℤ) (a : ℤ) :
    u.foldl (fun acc c => acc * t + c) a = a * t ^ u.length + pack t u.reverse := by
  induction u generalizing a with
  | nil => simp
  | cons c u ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, pack_append, List.length_reverse, List.length_cons,
      pack_cons, pack_nil]
    ring

theorem l1_append (s u : List ℤ) : l1 (s ++ u) = l1 s + l1 u := by
  simp [l1]

@[simp] theorem l1_replicate_zero (n : ℕ) : l1 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem l1_reverse (l : List ℤ) : l1 l.reverse = l1 l := by
  simp [l1, List.map_reverse, List.sum_reverse]

theorem l1_take_le (n : ℕ) (l : List ℤ) : l1 (l.take n) ≤ l1 l := by
  conv_rhs => rw [← List.take_append_drop n l]
  rw [l1_append]
  omega

theorem l1_add_le (s u : List ℤ) : l1 (add s u) ≤ l1 s + l1 u := by
  induction u generalizing s with
  | nil => simp [add]
  | cons b u ih =>
    cases s with
    | nil => simp only [add, l1_cons, l1_nil]; have := ih []; simp at this; omega
    | cons a s => simp only [add, l1_cons]; have := ih s; have := Int.natAbs_add_le a b; omega

theorem l1_axpy_le (c : ℤ) (s u : List ℤ) : l1 (axpy c s u) ≤ l1 s + c.natAbs * l1 u := by
  induction u generalizing s with
  | nil => simp [axpy]
  | cons b u ih =>
    cases s with
    | nil =>
      simp only [axpy, l1_cons, l1_nil, Int.natAbs_mul]
      have := ih []
      simp only [l1_nil] at this
      nlinarith
    | cons a s =>
      simp only [axpy, l1_cons]
      have := ih s
      have := Int.natAbs_add_le a (c * b)
      rw [Int.natAbs_mul] at this
      nlinarith

theorem l1_polyMul_le (s u : List ℤ) : l1 (polyMul s u) ≤ l1 s * l1 u := by
  induction s with
  | nil => simp [polyMul]
  | cons a s ih =>
    have h := l1_axpy_le a (0 :: polyMul s u) u
    simp only [l1_cons, Int.natAbs_zero, zero_add] at h
    simp only [polyMul, l1_cons]
    nlinarith

theorem natAbs_getD_le (l : List ℤ) (i : ℕ) : (l.getD i 0).natAbs ≤ l1 l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.getD_cons_succ, l1_cons]; have := ih i; omega

/-- Sum of the successive blocks of length `m` of a list, in `f` steps. -/
private def cycFold (m : ℕ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | f + 1, l => add (l.take m) (cycFold m f (l.drop m))
termination_by structural f => f

private theorem length_add (s u : List ℤ) : (add s u).length = max s.length u.length := by
  induction u generalizing s with
  | nil => simp [add]
  | cons b u ih =>
    cases s with
    | nil => simp [add, ih]
    | cons a s => simp [add, ih, Nat.succ_max_succ]

private theorem cycFold_spec {m : ℕ} (t : ℤ) : ∀ (f : ℕ) (l : List ℤ),
    l.length ≤ f * m → (cycFold m f l).length ≤ m ∧ l1 (cycFold m f l) ≤ l1 l ∧
      (X ^ m - 1 : ℚ[X]) ∣ intPoly l - intPoly (cycFold m f l) ∧
      pack t (cycFold m f l) ≡ pack t l [ZMOD t ^ m - 1] := by
  intro f
  induction f with
  | zero =>
    intro l hl
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [cycFold]
  | succ f ih =>
    intro l hl
    have hR : (l.drop m).length ≤ f * m := by rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (l.drop m) hR
    have hsplit := List.take_append_drop m l
    have hcase : (l.take m).length = m ∨ l.drop m = [] := by
      by_cases h : m ≤ l.length
      · left; rw [List.length_take]; omega
      · right; exact List.drop_eq_nil_of_le (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cycFold, length_add]
      exact max_le (List.length_take_le _ _) h1
    · rw [cycFold]
      calc l1 (add (l.take m) (cycFold m f (l.drop m)))
          ≤ l1 (l.take m) + l1 (cycFold m f (l.drop m)) := l1_add_le _ _
        _ ≤ l1 (l.take m) + l1 (l.drop m) := by omega
        _ = l1 l := by rw [← l1_append, hsplit]
    · have hl' : intPoly l = intPoly (l.take m) + X ^ (l.take m).length * intPoly (l.drop m) := by
        rw [← intPoly_append, hsplit]
      rw [cycFold, intPoly_add, hl']
      have he : intPoly (l.take m) + X ^ (l.take m).length * intPoly (l.drop m) -
          (intPoly (l.take m) + intPoly (cycFold m f (l.drop m))) =
          (X ^ (l.take m).length - 1) * intPoly (l.drop m) +
            (intPoly (l.drop m) - intPoly (cycFold m f (l.drop m))) := by ring
      rw [he]
      refine dvd_add ?_ h3
      rcases hcase with hc | hc
      · rw [hc]; exact dvd_mul_right _ _
      · rw [hc, intPoly_nil, mul_zero]; exact dvd_zero _
    · have hl' : pack t l = pack t (l.take m) + t ^ (l.take m).length * pack t (l.drop m) := by
        rw [← pack_append, hsplit]
      rw [cycFold, pack_add, hl']
      have hmod : pack t (l.take m) + t ^ (l.take m).length * pack t (l.drop m) ≡
          pack t (l.take m) + pack t (l.drop m) [ZMOD t ^ m - 1] := by
        rcases hcase with hc | hc
        · rw [hc]
          refine Int.ModEq.add_left _ ?_
          have h1 : t ^ m ≡ 1 [ZMOD t ^ m - 1] := (Int.modEq_iff_dvd.mpr (by simp)).symm
          simpa using h1.mul_right (pack t (l.drop m))
        · rw [hc, pack_nil, mul_zero]
      exact ((Int.ModEq.add_left _ h4).trans hmod.symm)

private theorem abs_pack_le {t : ℤ} (ht : 1 ≤ t) :
    ∀ (q : List ℤ) (k : ℕ), q.length ≤ k + 1 → |pack t q| ≤ (l1 q : ℤ) * t ^ k := by
  intro q
  induction q with
  | nil => intro k _; simp
  | cons a q ih =>
    intro k hk
    have hpk : 1 ≤ t ^ k := one_le_pow₀ ht
    cases q with
    | nil =>
      simp only [pack_cons, pack_nil, mul_zero, add_zero, l1_cons, l1_nil, Int.natCast_natAbs]
      nlinarith [abs_nonneg a]
    | cons b q =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
      have h := ih k (by simpa using hk)
      rw [pack_cons, l1_cons, Nat.cast_add, Int.natCast_natAbs, pow_succ]
      calc |a + t * pack t (b :: q)| ≤ |a| + |t * pack t (b :: q)| :=
            abs_add_le a (t * pack t (b :: q))
        _ = |a| + t * |pack t (b :: q)| := by rw [abs_mul, abs_of_pos (show 0 < t by omega)]
        _ ≤ |a| * (t ^ k * t) + t * ((l1 (b :: q) : ℤ) * t ^ k) := by
            have : 1 ≤ t ^ k * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) ht
            nlinarith [abs_nonneg a]
        _ = (|a| + (l1 (b :: q) : ℤ)) * (t ^ k * t) := by ring

private theorem intPoly_eq_zero_of_pack {t : ℤ} :
    ∀ {q : List ℤ}, 2 * (l1 q : ℤ) < t → pack t q = 0 → intPoly q = 0
  | [], _, _ => rfl
  | a :: q, hq, h => by
    rw [l1_cons, Nat.cast_add, Int.natCast_natAbs] at hq
    rw [pack_cons] at h
    have h0 : (0 : ℤ) ≤ l1 q := Nat.cast_nonneg _
    have h1 := abs_nonneg a
    have ht : 0 < t := by omega
    have ha : a = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := t) ⟨-pack t q, by rw [mul_neg]; linarith⟩ ?_
      omega
    subst ha
    rw [abs_zero, zero_add] at hq
    have hq' : pack t q = 0 := by
      rcases mul_eq_zero.mp (by linarith : t * pack t q = 0) with h' | h'
      · omega
      · exact h'
    rw [intPoly_cons, intPoly_eq_zero_of_pack (by omega) hq']
    simp

/-- The coefficient list of `X^m - 1`. -/
private def xPowSubOne (m : ℕ) : List ℤ := -1 :: (List.replicate (m - 1) 0 ++ [1])

/-- The first `k` balanced digits of an integer in base `2^B`, lowest first. -/
def digits (B : ℕ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | k + 1, V =>
    let t : ℤ := ((2 ^ B : ℕ) : ℤ)
    let r := V % t
    let c := if 2 * r < t then r else r - t
    c :: digits B k ((V - c) / t)
termination_by structural k => k

/-- The cofactor `(X^m - 1)/Φ_m`, read off from the integer quotient `(t^m - 1)/Φ_m(t)` at
`t = 2^64`. -/
def cofactor (m : ℕ) : List ℤ :=
  let c := cycCoeffs m
  digits 64 (m + 2 - c.length) ((((2 ^ (64 * m) : ℕ) : ℤ) - 1) / pack ((2 ^ 64 : ℕ) : ℤ) c)

/-- Whether the cofactor times the cyclotomic polynomial is `X^m - 1`, compared at a base
`t = 2^B` large enough to recover the coefficients. -/
def cofactorOK (m : ℕ) : Bool :=
  let ψ := cofactor m
  let c := cycCoeffs m
  let B := Nat.log2 (2 * (l1 ψ * l1 c + 2)) + 1
  decide (2 * (l1 ψ * l1 c + 2) < 2 ^ B) &&
    decide (pack ((2 ^ B : ℕ) : ℤ) ψ * pack ((2 ^ B : ℕ) : ℤ) c = ((2 ^ (B * m) : ℕ) : ℤ) - 1)

private theorem intPoly_xPowSubOne {m : ℕ} (hm : 0 < m) : intPoly (xPowSubOne m) = X ^ m - 1 := by
  rw [xPowSubOne, intPoly_cons, intPoly_append, intPoly_replicate_zero, zero_add,
    List.length_replicate, intPoly_cons, intPoly_nil]
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, map_neg, map_one, mul_zero, add_zero,
    mul_one]
  rw [← pow_succ', Nat.sub_add_cancel hm]
  ring

private theorem pack_xPowSubOne {m : ℕ} (hm : 0 < m) (t : ℤ) : pack t (xPowSubOne m) = t ^ m - 1 := by
  rw [xPowSubOne, pack_cons, pack_append, pack_replicate_zero, zero_add, List.length_replicate,
    pack_cons, pack_nil, mul_zero, add_zero, mul_one, ← pow_succ', Nat.sub_add_cancel hm]
  ring

private theorem cofactor_mul {m : ℕ} (hm : 0 < m) (h : cofactorOK m = true) :
    intPoly (cofactor m) * cyclotomic m ℚ = X ^ m - 1 := by
  simp only [cofactorOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, he⟩ := h
  set B := Nat.log2 (2 * (l1 (cofactor m) * l1 (cycCoeffs m) + 2)) + 1
  set d := axpy (-1) (polyMul (cofactor m) (cycCoeffs m)) (xPowSubOne m)
  have ht : (((2 ^ B : ℕ) : ℤ)) ^ m = ((2 ^ (B * m) : ℕ) : ℤ) := by push_cast; rw [pow_mul]
  have hd : pack ((2 ^ B : ℕ) : ℤ) d = 0 := by
    rw [pack_axpy, pack_polyMul, he, pack_xPowSubOne hm, ht]
    ring
  have hl : l1 d ≤ l1 (cofactor m) * l1 (cycCoeffs m) + 2 := by
    have h1 : l1 d ≤ l1 (polyMul (cofactor m) (cycCoeffs m)) + (-1 : ℤ).natAbs * l1 (xPowSubOne m) :=
      l1_axpy_le (-1) (polyMul (cofactor m) (cycCoeffs m)) (xPowSubOne m)
    have h2 := l1_polyMul_le (cofactor m) (cycCoeffs m)
    have h3 : l1 (xPowSubOne m) = 2 := by simp [xPowSubOne, l1_append]
    simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, one_mul, h3] at h1
    omega
  have hd0 := intPoly_eq_zero_of_pack (t := ((2 ^ B : ℕ) : ℤ)) (by
    have : ((2 * (l1 (cofactor m) * l1 (cycCoeffs m) + 2) : ℕ) : ℤ) < ((2 ^ B : ℕ) : ℤ) := by
      exact_mod_cast hb
    push_cast at this ⊢
    have : (l1 d : ℤ) ≤ ((l1 (cofactor m) * l1 (cycCoeffs m) + 2 : ℕ) : ℤ) := by exact_mod_cast hl
    push_cast at this
    linarith) hd
  rw [intPoly_axpy, intPoly_polyMul, intPoly_cycCoeffs, intPoly_xPowSubOne hm, Int.cast_neg,
    Int.cast_one, map_neg, map_one, neg_one_mul, add_neg_eq_zero] at hd0
  exact hd0

/-- Packed comparison: `V`, of 1-norm bound `b`, against the coordinate list `e`, at
`t = 2^B`. -/
def checkPacked (m B : ℕ) (V : ℤ) (b : ℕ) (e : List ℤ) : Bool :=
  let t : ℤ := ((2 ^ B : ℕ) : ℤ)
  let N : ℤ := ((2 ^ (B * m) : ℕ) : ℤ) - 1
  let ψ := cofactor m
  cofactorOK m && decide (e.length ≤ (cycLow m).length) &&
    decide (2 * ((b + l1 e) * l1 ψ) < 2 ^ B) && decide ((V - pack t e) * pack t ψ % N = 0)

section Packed

variable [NeZero m]

/-- The integer `V` represents `z` at base `t` with bound `b` when some integer polynomial of
1-norm at most `b` takes the value `z` at `ζ` and a value congruent to `V` at `t` modulo
`t^m - 1`. -/
def Represents (t V : ℤ) (b : ℕ) (z : CycModel m) : Prop :=
  ∃ p : List ℤ, V ≡ pack t p [ZMOD t ^ m - 1] ∧ l1 p ≤ b ∧ aeval (root m) (intPoly p) = z

/-- An accepted packed comparison identifies the represented element. -/
theorem eq_ofInts_of_checkPacked {B : ℕ} {V : ℤ} {b : ℕ} {z : CycModel m} {e : List ℤ}
    (hV : Represents (2 ^ B) V b z) (h : checkPacked m B V b e = true) : z = ofInts m e := by
  obtain ⟨p, hVp, hb, rfl⟩ := hV
  simp only [checkPacked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hψ, he⟩, hbound⟩, hzero⟩ := h
  have hm := NeZero.pos m
  set t : ℤ := 2 ^ B with ht
  have hN : (((2 ^ (B * m) : ℕ) : ℤ) - 1) = t ^ m - 1 := by push_cast; rw [pow_mul]
  rw [hN] at hzero
  have hcast : (((2 ^ B : ℕ) : ℤ)) = t := by push_cast; rfl
  rw [hcast] at hzero
  set ψ := cofactor m
  set s := polyMul (sub p e) ψ
  -- the packed value of `s` vanishes modulo `t^m - 1`
  have hs : pack t s ≡ 0 [ZMOD t ^ m - 1] := by
    have h1 : pack t s = (pack t p - pack t e) * pack t ψ := by
      rw [pack_polyMul, sub, pack_axpy]; ring
    have h2 : (V - pack t e) * pack t ψ ≡ 0 [ZMOD t ^ m - 1] :=
      Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero hzero)
    rw [h1]
    exact ((hVp.symm.sub_right _).mul_right _).trans h2
  have hl1 : 2 * (l1 s : ℤ) < t := by
    have h1 : l1 s ≤ (b + l1 e) * l1 ψ := by
      calc l1 s ≤ l1 (sub p e) * l1 ψ := l1_polyMul_le _ _
        _ ≤ (b + l1 e) * l1 ψ := by
          apply Nat.mul_le_mul_right
          have := l1_axpy_le (-1) p e
          simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, one_mul] at this
          rw [sub]; omega
    have h2 : ((2 * ((b + l1 e) * l1 ψ) : ℕ) : ℤ) < ((2 ^ B : ℕ) : ℤ) := by exact_mod_cast hbound
    push_cast at h2
    have : (l1 s : ℤ) ≤ ((b + l1 e) * l1 ψ : ℕ) := by exact_mod_cast h1
    push_cast at this
    rw [ht]; linarith
  -- fold `s` cyclically into a polynomial of degree below `m`
  obtain ⟨hq1, hq2, hq3, hq4⟩ := cycFold_spec (m := m) t s.length s (by nlinarith)
  set q := cycFold m s.length s
  have ht1 : 1 ≤ t := by rw [ht]; exact one_le_pow₀ (by norm_num)
  have hqs : (l1 q : ℤ) ≤ l1 s := by exact_mod_cast hq2
  have hl1q : 2 * (l1 q : ℤ) < t := by linarith
  have hq0 : pack t q = 0 := by
    have hdvd : t ^ m - 1 ∣ pack t q := Int.modEq_zero_iff_dvd.mp (hq4.trans hs)
    have habs := abs_pack_le ht1 q (m - 1) (by omega)
    have hpow : t ^ (m - 1) * t = t ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have h2 : 2 * |pack t q| < t ^ m := by
      have hp : 0 < t ^ (m - 1) := by positivity
      nlinarith
    by_contra hne
    have h3 : |pack t q| < t ^ m - 1 := by
      have := abs_pos.mpr hne
      omega
    exact hne (Int.eq_zero_of_abs_lt_dvd hdvd h3)
  have hq := intPoly_eq_zero_of_pack hl1q hq0
  rw [hq, sub_zero] at hq3
  -- cancel the cofactor
  have hcof := cofactor_mul hm hψ
  rw [intPoly_polyMul, sub, intPoly_axpy, ← hcof] at hq3
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul,
    ← sub_eq_add_neg] at hq3
  have hψ0 : intPoly ψ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcof
    exact X_pow_sub_C_ne_zero hm (1 : ℚ) (by simpa using hcof.symm)
  rw [mul_comm (intPoly ψ), mul_dvd_mul_iff_right hψ0] at hq3
  obtain ⟨g, hg⟩ := hq3
  rw [ofInts_eq_aeval (by rw [← length_cycLow m]; exact he)]
  have := congrArg (aeval (root m)) hg
  rw [map_sub, map_mul, aeval_root_cyclotomic, zero_mul, sub_eq_zero] at this
  exact this

/-- Zero represents zero. -/
theorem represents_zero (t : ℤ) : Represents (m := m) t 0 0 0 :=
  ⟨[], by simp, le_rfl, by simp⟩

/-- A packed coordinate list represents its element. -/
theorem represents_lit (t : ℤ) (l : List ℤ) :
    Represents t (pack t (l.take (cycLow m).length)) (l1 l) (ofInts m l) := by
  refine ⟨l.take (cycLow m).length, Int.ModEq.refl _, l1_take_le _ _, ?_⟩
  rw [← ofInts_eq_aeval (by rw [← length_cycLow m]; exact List.length_take_le _ _), ofInts_take]

/-- Packed values of a sum add modulo `t^m - 1`. -/
theorem Represents.add {t V W : ℤ} {b c : ℕ} {y z : CycModel m}
    (hV : Represents t V b y) (hW : Represents t W c z) :
    Represents t ((V + W) % (t ^ m - 1)) (b + c) (y + z) := by
  obtain ⟨p, hp, hpb, rfl⟩ := hV
  obtain ⟨q, hq, hqb, rfl⟩ := hW
  refine ⟨CycFast.add p q, ?_, (l1_add_le p q).trans (Nat.add_le_add hpb hqb), by rw [intPoly_add, map_add]⟩
  rw [pack_add]
  exact (Int.mod_modEq _ _).trans (hp.add hq)

/-- Packed values of a product multiply modulo `t^m - 1`. -/
theorem Represents.mul {t V W : ℤ} {b c : ℕ} {y z : CycModel m}
    (hV : Represents t V b y) (hW : Represents t W c z) :
    Represents t ((V * W) % (t ^ m - 1)) (b * c) (y * z) := by
  obtain ⟨p, hp, hpb, rfl⟩ := hV
  obtain ⟨q, hq, hqb, rfl⟩ := hW
  refine ⟨polyMul p q, ?_, (l1_polyMul_le p q).trans (Nat.mul_le_mul hpb hqb),
    by rw [intPoly_polyMul, map_mul]⟩
  rw [pack_polyMul]
  exact (Int.mod_modEq _ _).trans (hp.mul hq)

/-- Packed values of an integer multiple scale modulo `t^m - 1`. -/
theorem Represents.smul {t V : ℤ} {b : ℕ} {z : CycModel m} (c : ℤ)
    (hV : Represents t V b z) :
    Represents t ((c * V) % (t ^ m - 1)) (c.natAbs * b) ((c : ℚ) • z) := by
  obtain ⟨p, hp, hpb, rfl⟩ := hV
  refine ⟨axpy c [] p, ?_, ?_, ?_⟩
  · rw [pack_axpy, pack_nil, zero_add]
    exact (Int.mod_modEq _ _).trans (hp.mul_left c)
  · have := l1_axpy_le c [] p
    rw [l1_nil, zero_add] at this
    exact this.trans (Nat.mul_le_mul_left _ hpb)
  · rw [intPoly_axpy, intPoly_nil, zero_add, map_mul, aeval_C, Algebra.smul_def]

private theorem aeval_reverse (u : List ℤ) (j : ℕ) :
    root m * aeval (root m) (X ^ j * intPoly u.reverse) =
      root m ^ (j + u.length) * aeval (root m)⁻¹ (intPoly u) := by
  induction u generalizing j with
  | nil => simp
  | cons c u ih =>
    rw [List.reverse_cons, intPoly_append, List.length_reverse, mul_add, map_add, mul_add, ih,
      intPoly_cons, List.length_cons]
    simp only [intPoly_cons, intPoly_nil, mul_zero, add_zero, map_mul, map_pow, aeval_X, aeval_C,
      map_add]
    have hz : root m ^ (j + (u.length + 1)) * (root m)⁻¹ = root m ^ (j + u.length) := by
      rw [← add_assoc, pow_succ, mul_assoc, mul_inv_cancel₀ root_ne_zero, mul_one]
    rw [← hz]
    ring

/-- The coordinate list of `l(X^(m-1))` with `X^m = 1`, the conjugate of `l` in power-basis
form before reduction modulo `Φ_m`. -/
private def conjWitness (m : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: u => a :: (List.replicate (m - 1 - u.length) 0 ++ u.reverse)

/-- The packed conjugate `l(t^(m-1))` with `t^m = 1`, at `t = 2^B`. -/
def packConj (m B : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: u => a + ((2 ^ (B * (m - u.length)) : ℕ) : ℤ) *
      u.foldl (fun acc c => acc * ((2 ^ B : ℕ) : ℤ) + c) 0

/-- The packed conjugate of a coordinate list represents the complex conjugate. -/
theorem represents_conjLit (B : ℕ) (l : List ℤ) :
    Represents (2 ^ B) (packConj m B (l.take (cycLow m).length)) (l1 l)
      (conjugate (ofInts m l)) := by
  have hm := NeZero.pos m
  have hlen : (l.take (cycLow m).length).length ≤ m.totient := by
    rw [← length_cycLow m]
    exact List.length_take_le _ _
  have hφ : m.totient ≤ m := Nat.totient_le m
  refine ⟨conjWitness m (l.take (cycLow m).length), ?_, ?_, ?_⟩
  · generalize l.take (cycLow m).length = l' at hlen
    cases l' with
    | nil => rfl
    | cons a u =>
      rw [List.length_cons] at hlen
      rw [packConj, conjWitness, pack_cons, pack_append, pack_replicate_zero, zero_add,
        List.length_replicate, foldl_eq_pack, zero_mul, zero_add]
      have he : (((2 ^ (B * (m - u.length)) : ℕ) : ℤ)) =
          (2 ^ B : ℤ) * (2 ^ B : ℤ) ^ (m - 1 - u.length) := by
        rw [← pow_succ', ← pow_mul]
        push_cast
        congr 2
        omega
      have hc : (((2 ^ B : ℕ) : ℤ)) = (2 ^ B : ℤ) := by push_cast; rfl
      rw [he, hc, mul_assoc]
  · refine le_trans ?_ (l1_take_le (cycLow m).length l)
    generalize l.take (cycLow m).length = l'
    cases l' with
    | nil => rfl
    | cons a u => simp [conjWitness, l1_append, l1_reverse]
  · rw [← ofInts_take l, ofInts_eq_aeval hlen]
    change _ = conjugation m _
    rw [← aeval_algHom_apply]
    change _ = aeval (conjugate (root m)) _
    rw [conjugate_root]
    generalize l.take (cycLow m).length = l' at hlen
    cases l' with
    | nil => simp [conjWitness]
    | cons a u =>
      rw [List.length_cons] at hlen
      have hr := aeval_reverse (m := m) u (m - 1 - u.length)
      have hj : m - 1 - u.length + u.length = m - 1 := by omega
      rw [hj] at hr
      have hinv : root m ^ (m - 1) = (root m)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_succ, Nat.sub_add_cancel hm, (root_isPrimitive m).pow_eq_one]
      rw [conjWitness, intPoly_cons, intPoly_append, intPoly_replicate_zero, zero_add,
        List.length_replicate, map_add, map_mul, aeval_X, hr, hinv, intPoly_cons, map_add, map_mul,
        aeval_X, aeval_C, aeval_C]

end Packed

/-- Expressions in `CycModel m` built from coordinate lists and their conjugates, for checking
by packed arithmetic. -/
inductive CycTerm where
  /-- The zero element. -/
  | zero : CycTerm
  /-- The element with the given coordinate list. -/
  | lit : List ℤ → CycTerm
  /-- The complex conjugate of the element with the given coordinate list. -/
  | conjLit : List ℤ → CycTerm
  /-- A sum. -/
  | add : CycTerm → CycTerm → CycTerm
  /-- A product. -/
  | mul : CycTerm → CycTerm → CycTerm
  /-- An integer multiple. -/
  | smul : ℤ → CycTerm → CycTerm

namespace CycTerm

/-- The value of an expression in `CycModel m`. -/
def eval (m : ℕ) : CycTerm → CycModel m
  | zero => 0
  | lit l => ofInts m l
  | conjLit l => conjugate (ofInts m l)
  | add a b => eval m a + eval m b
  | mul a b => eval m a * eval m b
  | smul c a => (c : ℚ) • eval m a

/-- A bound for the 1-norm of the integer polynomial computed by an expression. -/
def bound : CycTerm → ℕ
  | zero => 0
  | lit l => l1 l
  | conjLit l => l1 l
  | add a b => bound a + bound b
  | mul a b => bound a * bound b
  | smul c a => c.natAbs * bound a

/-- The packed value of an expression at `t = 2^B`, modulo `N = t^m - 1`. -/
def packed (m B : ℕ) (N : ℤ) : CycTerm → ℤ
  | zero => 0
  | lit l => pack ((2 ^ B : ℕ) : ℤ) (l.take (cycLow m).length)
  | conjLit l => packConj m B (l.take (cycLow m).length)
  | add a b => (packed m B N a + packed m B N b) % N
  | mul a b => (packed m B N a * packed m B N b) % N
  | smul c a => (c * packed m B N a) % N

/-- The packed value of an expression represents its value, with its bound. -/
theorem represents_packed [NeZero m] (B : ℕ) (a : CycTerm) :
    Represents (2 ^ B) (a.packed m B ((2 ^ B : ℤ) ^ m - 1)) a.bound (a.eval m) := by
  induction a with
  | zero => exact represents_zero _
  | lit l =>
    have := represents_lit (m := m) (2 ^ B) l
    rwa [packed, show (((2 ^ B : ℕ) : ℤ)) = (2 ^ B : ℤ) by push_cast; rfl]
  | conjLit l => exact represents_conjLit B l
  | add a b iha ihb => exact iha.add ihb
  | mul a b iha ihb => exact iha.mul ihb
  | smul c a iha => exact iha.smul c

/-- The packed check of an expression against a coordinate list, with the digit width chosen
from the bounds. -/
def check (m : ℕ) (a : CycTerm) (e : List ℤ) : Bool :=
  let B := Nat.log2 (2 * ((a.bound + l1 e) * l1 (cofactor m))) + 1
  checkPacked m B (a.packed m B (((2 ^ (B * m) : ℕ) : ℤ) - 1)) a.bound e

/-- An accepted check proves that the expression has the given coordinate list. -/
theorem eval_eq_of_check {a : CycTerm} {e : List ℤ} (h : a.check m e = true) :
    a.eval m = ofInts m e := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim _ _
  have : NeZero m := ⟨hm.ne'⟩
  rw [check] at h
  refine eq_ofInts_of_checkPacked ?_ h
  have hN : (((2 ^ ((Nat.log2 (2 * ((a.bound + l1 e) * l1 (cofactor m))) + 1) * m) : ℕ) : ℤ) - 1) =
      (2 ^ (Nat.log2 (2 * ((a.bound + l1 e) * l1 (cofactor m))) + 1) : ℤ) ^ m - 1 := by
    push_cast
    rw [pow_mul]
  rw [hN]
  exact represents_packed _ a

/-- An accepted packed check of `x y = 1` identifies `y` as the inverse of `x`. -/
theorem ofInts_eq_inv_of_check [NeZero m] {x y : List ℤ}
    (h : (mul (lit x) (lit y)).check m [1] = true) : ofInts m y = (ofInts m x)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((eval_eq_of_check h).trans ofInts_one)

/-- The expression `∑ₖ cₖ xₖ conj(yₖ)` along three lists. -/
def innerTerm : List ℤ → List (List ℤ) → List (List ℤ) → CycTerm
  | c :: w, x :: xs, y :: ys => add (smul c (mul (lit x) (conjLit y))) (innerTerm w xs ys)
  | _, _, _ => zero

/-- The value of `innerTerm` is the sum of `cₖ xₖ conj(yₖ)`. -/
theorem eval_innerTerm (w : List ℤ) (xs ys : List (List ℤ)) :
    (innerTerm w xs ys).eval m = (List.zipWith3 (fun (c : ℤ) x y =>
      (c : ℚ) • (ofInts m x * conjugate (ofInts m y))) w xs ys).sum := by
  induction w generalizing xs ys with
  | nil => simp [innerTerm, eval, List.zipWith3]
  | cons c w ih =>
    cases xs with
    | nil => simp [innerTerm, eval, List.zipWith3]
    | cons x xs =>
      cases ys with
      | nil => simp [innerTerm, eval, List.zipWith3]
      | cons y ys => simp [innerTerm, eval, ih, List.zipWith3]

end CycTerm

end CycFast

end OpenTanuki.FieldTheory
