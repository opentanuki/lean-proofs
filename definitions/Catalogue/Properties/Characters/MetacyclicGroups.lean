import Catalogue.MetacyclicGroups
import OpenTanuki.RepresentationTheory.CharacterDegrees
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The complex characters of the metacyclic groups
`G := ⟨a, b | a^m = 1, b^n = a^t, b a b⁻¹ = a^r⟩` of record O000714 whose characters of the cyclic
subgroup `⟨a⟩` have orbits of size `1` or `n` under `b`. Let `ψ` be the standard character
`i ↦ e^{2πi i/m}` of `ℤ/m`. The characters of `⟨a⟩` are `ψ_x : a^i ↦ ψ(xi)` for `x ∈ ℤ/m`, and
conjugation by `b` maps `ψ_x` to `ψ_{xr}`.

* Each `x` with `xr = x` and each `c ∈ ℂ` with `c^n = ψ(xt)` give the linear character
  `a^i b^j ↦ ψ(xi) c^j` (`linChar`); for each `x` there are `n` such `c`.
* Each `x` gives the representation of degree `n` induced from `ψ_x` (`indRep`), on the functions
  `f : ℤ/n → ℂ`, by `(a^i b^j f)(k) := ψ(x(r^k i + ε t)) f(k + j)` with the carry `ε` of `k + j`.
  Its character vanishes off `⟨a⟩` and is `∑_k ψ(x r^k i)` at `a^i`.

When every `x` with `xr ≠ x` has `n` distinct images `x r^k`, the linear characters and one induced
representation for each orbit have orthonormal characters, and their squared degrees add up to
`mn = |G|`. With `g` the number of `x` with `xr = x`, the group has `gn + (m - g)/n` conjugacy
classes, `gn` linear characters, and `(m - g)/n` characters of degree `n`
(`MetacyclicGroups.characterData`). -/

namespace Catalogue.MetacyclicGroups

open OpenTanuki.RepresentationTheory

/-- The standard character `ψ(i) := e^{2πi i/m}` of `ℤ/m`. -/
noncomputable abbrev psi (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ := ZMod.stdAddChar

section Characters

variable {m : ℕ} [NeZero m]

/-- The conjugate of a value of `ψ` is its value at the negative. -/
theorem star_psi (a : ZMod m) : star (psi m a) = psi m (-a) := by
  rw [AddChar.map_neg_eq_conj]
  rfl

/-- The characters `ψ_a` and `ψ_b` of `ℤ/m` satisfy `∑_i ψ(ai) conj(ψ(bi)) = m` if `a = b` and `0`
otherwise. -/
theorem sum_psi_mul_star (a b : ZMod m) :
    ∑ i : ZMod m, psi m (a * i) * star (psi m (b * i)) = if a = b then (m : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (a - b) (ZMod.isPrimitive_stdAddChar m)
  simp only [ZMod.card, sub_eq_zero, Nat.cast_ite, Nat.cast_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_psi, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The value `ψ(x)` is not zero. -/
theorem psi_ne_zero (a : ZMod m) : psi m a ≠ 0 := by
  intro h
  have h1 := AddChar.map_add_eq_mul (psi m) a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h1
  exact one_ne_zero h1

end Characters

variable {m n r t : ℕ} [NeZero m] [NeZero n]
variable [hr : Fact ((r : ZMod m) ^ n = 1)] [ht : Fact ((t : ZMod m) * r = t)]

omit [NeZero m] [NeZero n] in
/-- The power `r^{k + j}` with the sum `k + j` read modulo `n` is `r^k r^j`. -/
theorem pow_fin_add (k j : Fin n) :
    (r : ZMod m) ^ ((k + j : Fin n) : ℕ) = (r : ZMod m) ^ (k : ℕ) * (r : ZMod m) ^ (j : ℕ) := by
  rw [Fin.val_add, ← pow_eq_pow_mod _ hr.out, pow_add]

omit [NeZero m] [hr : Fact ((r : ZMod m) ^ n = 1)] [ht : Fact ((t : ZMod m) * r = t)] in
/-- The carry of `k + 0` is zero. -/
theorem carry_zero_right (k : Fin n) : carry m n t k 0 = 0 := by
  have := k.isLt
  simp only [carry, Fin.val_zero, add_zero]
  rw [ite_eq_right (by omega)]

section Induced

/-- The representation of degree `n` induced from the character `ψ_x` of `⟨a⟩`: the matrix of
`a^i b^j` has the entry `ψ(x(r^k i + ε t))` in row `k` and column `k + j`, where `ε t` is the carry
of `k + j`, and zeros elsewhere. -/
noncomputable def indRep (x : ZMod m) : MatrixRep ℂ (MetacyclicGroups m n r t) n where
  toFun g := Matrix.of fun k l =>
    if l = k + g.j then psi m (x * ((r : ZMod m) ^ (k : ℕ) * g.i + carry m n t k g.j)) else 0
  map_one' := by
    ext k l
    simp only [one_def, Matrix.of_apply, add_zero, mul_zero, carry_zero_right,
      AddChar.map_zero_eq_one, Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_i, mul_j]
    rw [Finset.sum_eq_single (k + g.j)]
    · rw [ite_eq_left rfl]
      by_cases hl : l = k + g.j + h.j
      · rw [ite_eq_left hl, ite_eq_left (hl.trans (add_assoc _ _ _)), ← AddChar.map_add_eq_mul]
        congr 1
        rw [pow_fin_add]
        have h1 := carry_assoc (m := m) (t := t) k g.j h.j
        have h2 := pow_mul_carry ht.out (k : ℕ) g.j h.j
        linear_combination x * h2 - x * h1
      · rw [ite_eq_right hl, ite_eq_right (fun h' => hl (h'.trans (add_assoc _ _ _).symm)), mul_zero]
    · intro b _ hb
      rw [ite_eq_right hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The character of the induced representation vanishes off `⟨a⟩` and is `∑_k ψ(x r^k i)` at
`a^i`. -/
theorem trace_indRep (x : ZMod m) (g : MetacyclicGroups m n r t) :
    Matrix.trace (indRep x g) =
      if g.j = 0 then ∑ k : Fin n, psi m (x * (r : ZMod m) ^ (k : ℕ) * g.i) else 0 := by
  simp only [Matrix.trace, Matrix.diag, indRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hj, add_zero, ite_eq_left rfl, carry_zero_right, add_zero, mul_assoc]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]
    intro h
    exact hj (by simpa using h)

end Induced

section Linear

omit [NeZero m] [NeZero n] hr ht in
/-- A fixed point of multiplication by `r` is fixed by every power of `r`. -/
theorem fixed_pow {x : ZMod m} (hx : x * r = x) (k : ℕ) : x * (r : ZMod m) ^ k = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, hx]

/-- The linear character `a^i b^j ↦ ψ(xi) c^j` for `x` with `xr = x` and `c` with `c^n = ψ(xt)`. -/
noncomputable def linChar (x : ZMod m) (hx : x * r = x) (c : ℂ) (hc : c ^ n = psi m (x * t)) :
    MetacyclicGroups m n r t →* ℂ where
  toFun g := psi m (x * g.i) * c ^ (g.j : ℕ)
  map_one' := by simp [one_def]
  map_mul' g h := by
    simp only [mul_i, mul_j]
    have hx' : x * ((r : ZMod m) ^ (g.j : ℕ) * h.i) = x * h.i := by
      rw [← mul_assoc, fixed_pow hx]
    rw [mul_add, mul_add, hx', AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      Fin.val_add_eq_ite]
    unfold carry
    split_ifs with hge
    · have hpow : c ^ n * c ^ ((g.j : ℕ) + h.j - n) = c ^ (g.j : ℕ) * c ^ (h.j : ℕ) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [← hc]
      linear_combination (psi m (x * g.i) * psi m (x * h.i)) * hpow
    · rw [mul_zero, AddChar.map_zero_eq_one, pow_add]
      ring

/-- The linear character takes the value `ψ(xi) c^j` at `a^i b^j`. -/
theorem linChar_apply (x : ZMod m) (hx : x * r = x) (c : ℂ) (hc : c ^ n = psi m (x * t))
    (g : MetacyclicGroups m n r t) : linChar x hx c hc g = psi m (x * g.i) * c ^ (g.j : ℕ) := rfl

end Linear

section Sums

omit [NeZero n] hr ht in
/-- A sum over the metacyclic group is a sum over the exponents `i` and `j` of `a^i b^j`. -/
theorem sum_eq (f : MetacyclicGroups m n r t → ℂ) :
    ∑ g, f g = ∑ i : ZMod m, ∑ j : Fin n, f ⟨i, j⟩ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv equivProd _ _ fun _ => rfl

/-- The pairing of a character of `G` with the character of an induced representation reduces
to the subgroup `⟨a⟩`. -/
theorem sum_mul_star_trace_indRep (f : MetacyclicGroups m n r t → ℂ) (y : ZMod m) :
    ∑ g, f g * star (Matrix.trace (indRep y g)) =
      ∑ l : Fin n, ∑ i : ZMod m, f ⟨i, 0⟩ * star (psi m (y * (r : ZMod m) ^ (l : ℕ) * i)) := by
  rw [sum_eq, Finset.sum_comm]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp only [trace_indRep, ite_true, star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  · intro j _ hj
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [trace_indRep, ite_eq_right (show (⟨i, j⟩ : MetacyclicGroups m n r t).j ≠ 0 from hj), star_zero,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The characters of the induced representations of `ψ_y` and `ψ_z` satisfy
`∑_g χ_y(g) conj(χ_z(g)) = m · #{(k, l) : y r^k = z r^l}`. -/
theorem sum_trace_indRep_mul_star (y z : ZMod m) :
    ∑ g : MetacyclicGroups m n r t, Matrix.trace (indRep y g) * star (Matrix.trace (indRep z g)) =
      ∑ k : Fin n, ∑ l : Fin n,
        if y * (r : ZMod m) ^ (k : ℕ) = z * (r : ZMod m) ^ (l : ℕ) then (m : ℂ) else 0 := by
  rw [sum_mul_star_trace_indRep]
  calc ∑ l : Fin n, ∑ i : ZMod m, Matrix.trace (indRep (t := t) y ⟨i, 0⟩) *
          star (psi m (z * (r : ZMod m) ^ (l : ℕ) * i))
      = ∑ l : Fin n, ∑ k : Fin n, ∑ i : ZMod m, psi m (y * (r : ZMod m) ^ (k : ℕ) * i) *
          star (psi m (z * (r : ZMod m) ^ (l : ℕ) * i)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [trace_indRep, ite_eq_left rfl, Finset.sum_mul]
    _ = ∑ l : Fin n, ∑ k : Fin n,
          if y * (r : ZMod m) ^ (k : ℕ) = z * (r : ZMod m) ^ (l : ℕ) then (m : ℂ) else 0 := by
        simp only [sum_psi_mul_star]
    _ = _ := Finset.sum_comm

/-- A linear character with `xr = x` and the character of an induced representation satisfy
`∑_g λ(g) conj(χ_y(g)) = m · #{l : x = y r^l}`. -/
theorem sum_linChar_mul_star_trace_indRep (x : ZMod m) (hx : x * r = x) (c : ℂ)
    (hc : c ^ n = psi m (x * t)) (y : ZMod m) :
    ∑ g : MetacyclicGroups m n r t, linChar x hx c hc g * star (Matrix.trace (indRep y g)) =
      ∑ l : Fin n, if x = y * (r : ZMod m) ^ (l : ℕ) then (m : ℂ) else 0 := by
  rw [sum_mul_star_trace_indRep]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_psi_mul_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [linChar_apply]
  simp

end Sums

section Orbits

/-- The hypothesis that `b` moves the characters of `⟨a⟩` that it does not fix in orbits of the
full size `n`: if `x r^k = x` for some `0 < k < n`, then `xr = x`. -/
abbrev FreeAction (m n r : ℕ) [NeZero n] : Prop :=
  ∀ (x : ZMod m) (k : Fin n), x * (r : ZMod m) ^ (k : ℕ) = x → k = 0 ∨ x * (r : ZMod m) = x

omit [NeZero m] ht in
/-- Multiplying by `r^k` and then by `r^{-k}` is the identity. -/
theorem mul_pow_neg (x : ZMod m) (k : Fin n) :
    x * (r : ZMod m) ^ (k : ℕ) * (r : ZMod m) ^ ((-k : Fin n) : ℕ) = x := by
  rw [mul_assoc, ← pow_fin_add, add_neg_cancel, Fin.val_zero, pow_zero, mul_one]

omit [NeZero m] ht in
/-- The image `x r^k` of a point `x` with `xr ≠ x` is again moved by `r`. -/
theorem moved_mul_pow {x : ZMod m} (hx : x * r ≠ x) (k : Fin n) :
    x * (r : ZMod m) ^ (k : ℕ) * r ≠ x * (r : ZMod m) ^ (k : ℕ) := by
  intro h
  apply hx
  calc x * r = x * (r : ZMod m) ^ (k : ℕ) * (r : ZMod m) ^ ((-k : Fin n) : ℕ) * r := by
        rw [mul_pow_neg]
    _ = x * (r : ZMod m) ^ (k : ℕ) * r * (r : ZMod m) ^ ((-k : Fin n) : ℕ) := by ring
    _ = x * (r : ZMod m) ^ (k : ℕ) * (r : ZMod m) ^ ((-k : Fin n) : ℕ) := by rw [h]
    _ = x := mul_pow_neg x k

omit [NeZero m] ht in
/-- Under the free action, the images `x r^k` of a moved point `x` are distinct. -/
theorem pow_injective_of_moved (hfree : FreeAction m n r) {x : ZMod m} (hx : x * r ≠ x)
    {k l : Fin n} (h : x * (r : ZMod m) ^ (k : ℕ) = x * (r : ZMod m) ^ (l : ℕ)) : k = l := by
  have h1 : x * (r : ZMod m) ^ ((k + -l : Fin n) : ℕ) = x := by
    rw [pow_fin_add, ← mul_assoc, h, mul_pow_neg]
  rcases hfree x _ h1 with h2 | h2
  · exact add_neg_eq_zero.mp h2
  · exact absurd h2 hx

variable (m n r) in
/-- The orbits of the multiplication by `r` on the points `x ∈ ℤ/m` with `xr ≠ x`: `x ≈ y` when
`y = x r^k` for some `k`. -/
def orbitSetoid : Setoid {x : ZMod m // x * (r : ZMod m) ≠ x} :=
  Setoid.mk (fun x y => ∃ k : Fin n, (y : ZMod m) = x * (r : ZMod m) ^ (k : ℕ))
    ⟨fun x => ⟨0, by simp⟩,
      fun {x y} ⟨k, hk⟩ => ⟨-k, by rw [hk, mul_pow_neg]⟩,
      fun {x y z} ⟨k, hk⟩ ⟨k', hk'⟩ => ⟨k + k', by rw [hk', hk, pow_fin_add, mul_assoc]⟩⟩

variable (m n r) in
/-- The orbits of the moved points, one for each induced irreducible representation. -/
abbrev Orbits := Quotient (orbitSetoid m n r)

/-- Under the free action, the moved points are the pairs of an orbit and an exponent. -/
noncomputable def orbitProdEquiv (hfree : FreeAction m n r) :
    Orbits m n r × Fin n ≃ {x : ZMod m // x * (r : ZMod m) ≠ x} :=
  Equiv.ofBijective
    (fun p => ⟨p.1.out.1 * (r : ZMod m) ^ (p.2 : ℕ), moved_mul_pow p.1.out.2 p.2⟩)
    (by
      constructor
      · rintro ⟨q, k⟩ ⟨q', k'⟩ h
        have h' : q.out.1 * (r : ZMod m) ^ (k : ℕ) = q'.out.1 * (r : ZMod m) ^ (k' : ℕ) :=
          congrArg Subtype.val h
        have hq : q = q' := by
          rw [← Quotient.out_eq q, ← Quotient.out_eq q']
          refine Quotient.sound ⟨k + -k', ?_⟩
          rw [pow_fin_add, ← mul_assoc, h', mul_pow_neg]
        subst hq
        rw [pow_injective_of_moved hfree q.out.2 h']
      · rintro x
        obtain ⟨k, hk⟩ := Quotient.mk_out (s := orbitSetoid m n r) x
        exact ⟨(⟦x⟧, k), Subtype.ext hk.symm⟩)

end Orbits

section Assembly

variable (m r) in
/-- The number `g` of the points `x ∈ ℤ/m` with `xr = x`, the characters of `⟨a⟩` fixed by `b`. -/
abbrev fixedCount : ℕ := Fintype.card {x : ZMod m // x * (r : ZMod m) = x}

/-- An `n`-th root of `ψ(xt)`. -/
noncomputable def root (x : ZMod m) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (psi m (x * t)) (Nat.pos_of_ne_zero (NeZero.ne n))).choose

omit hr ht in
theorem root_pow (x : ZMod m) : root (n := n) (t := t) x ^ n = psi m (x * t) :=
  (IsAlgClosed.exists_pow_nat_eq (psi m (x * t)) (Nat.pos_of_ne_zero (NeZero.ne n))).choose_spec

/-- The primitive `n`-th root of unity `e^{2πi/n}`. -/
noncomputable def omega (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

omit [NeZero m] hr ht in
theorem omega_isPrimitiveRoot : IsPrimitiveRoot (omega n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- The value `c := root(x) ω^l` of the linear character at `b`, a root of `c^n = ψ(xt)`. -/
noncomputable def cval (x : ZMod m) (l : Fin n) : ℂ := root (n := n) (t := t) x * omega n ^ (l : ℕ)

omit hr ht in
theorem cval_pow (x : ZMod m) (l : Fin n) : cval (t := t) x l ^ n = psi m (x * t) := by
  rw [cval, mul_pow, root_pow, ← pow_mul, mul_comm (l : ℕ), pow_mul,
    omega_isPrimitiveRoot.pow_eq_one, one_pow, mul_one]

/-- The linear character attached to a fixed point `x` and an exponent `l`. -/
noncomputable def linFamily (a : {x : ZMod m // x * (r : ZMod m) = x} × Fin n) :
    MetacyclicGroups m n r t →* ℂ :=
  linChar a.1.1 a.1.2 (cval (t := t) a.1.1 a.2) (cval_pow a.1.1 a.2)

theorem linFamily_injective : Function.Injective (linFamily (m := m) (n := n) (r := r) (t := t)) := by
  rintro ⟨⟨x, hx⟩, l⟩ ⟨⟨y, hy⟩, l'⟩ h
  have h1 := DFunLike.congr_fun h ⟨1, 0⟩
  simp only [linFamily, linChar_apply, mul_one, Fin.val_zero, pow_zero] at h1
  have hxy : x = y := ZMod.injective_stdAddChar h1
  subst hxy
  have hl : l = l' := by
    rcases Nat.lt_or_ge 1 n with hn | hn
    · have h2 := DFunLike.congr_fun h ⟨0, ⟨1, hn⟩⟩
      simp only [linFamily, linChar_apply, mul_zero, AddChar.map_zero_eq_one, one_mul,
        pow_one, cval] at h2
      have hroot : root (n := n) (t := t) x ≠ 0 := by
        intro h0
        have := root_pow (n := n) (t := t) x
        rw [h0, zero_pow (NeZero.ne n)] at this
        exact psi_ne_zero _ this.symm
      have h3 := mul_left_cancel₀ hroot h2
      exact Fin.ext (omega_isPrimitiveRoot.pow_inj l.isLt l'.isLt h3)
    · have : n = 1 := by have := NeZero.pos n; omega
      subst this
      exact Subsingleton.elim _ _
  rw [hl]

omit [NeZero n] hr ht in
/-- The order of the metacyclic group is `mn`. -/
theorem card_eq : Fintype.card (MetacyclicGroups m n r t) = m * n := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- Let `G` be the metacyclic group `⟨a, b | a^m = 1, b^n = a^t, b a b⁻¹ = a^r⟩`, and suppose that
every `x ∈ ℤ/m` with `xr ≠ x` has `n` distinct images `x r^k`. Let `g` be the number of `x ∈ ℤ/m`
with `xr = x`. Then `G` has `gn + (m - g)/n` conjugacy classes, `gn` linear characters, and
`(m - g)/n` irreducible characters of degree `n`. -/
theorem characterData (hfree : FreeAction m n r) :
    CharacterData (MetacyclicGroups m n r t)
      (fixedCount m r * n + (m - fixedCount m r) / n)
      (Multiset.replicate (fixedCount m r * n) 1 +
        Multiset.replicate ((m - fixedCount m r) / n) n) := by
  classical
  let F := {x : ZMod m // x * (r : ZMod m) = x}
  let L := F × Fin n
  let Q := Orbits m n r
  let ι := L ⊕ Q
  let d : ι → ℕ := Sum.elim (fun _ => 1) (fun _ => n)
  let ρ : (i : ι) → MatrixRep ℂ (MetacyclicGroups m n r t) (d i) := fun i =>
    match i with
    | .inl a => linearRep (linFamily (t := t) a)
    | .inr q => indRep q.out.1
  have hQ : Fintype.card Q * n = m - fixedCount m r := by
    have h := Fintype.card_congr (orbitProdEquiv hfree)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, ZMod.card] at h
    exact h
  have hG := card_eq (m := m) (n := n) (r := r) (t := t)
  have hcount : fixedCount m r ≤ m :=
    (Fintype.card_subtype_le _).trans (ZMod.card m).le
  -- the linear characters against the induced representations
  have hLQ (a : L) (q : Q) : ∑ g : MetacyclicGroups m n r t,
      linFamily (t := t) a g * star (Matrix.trace (indRep q.out.1 g)) = 0 := by
    rw [linFamily, sum_linChar_mul_star_trace_indRep]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right]
    intro h
    exact moved_mul_pow q.out.2 l (by rw [← h]; exact a.1.2)
  have horth (i j : ι) : ∑ g : MetacyclicGroups m n r t,
      Matrix.trace (ρ i g) * star (Matrix.trace (ρ j g)) =
        if i = j then (Fintype.card (MetacyclicGroups m n r t) : ℂ) else 0 := by
    rcases i with a | q <;> rcases j with b | q'
    · change ∑ g, Matrix.trace (linearRep (linFamily (t := t) a) g) *
          star (Matrix.trace (linearRep (linFamily (t := t) b) g)) = _
      simp only [trace_linearRep]
      rw [sum_hom_mul_star]
      by_cases hab : a = b
      · rw [ite_eq_left (congrArg _ hab), ite_eq_left (congrArg _ hab)]
      · rw [ite_eq_right (fun h => hab (linFamily_injective h)),
          ite_eq_right (fun h => hab (Sum.inl_injective h))]
    · change ∑ g, Matrix.trace (linearRep (linFamily (t := t) a) g) *
          star (Matrix.trace (indRep (t := t) q'.out.1 g)) = _
      simp only [trace_linearRep]
      rw [hLQ, ite_eq_right Sum.inl_ne_inr]
    · change ∑ g, Matrix.trace (indRep (t := t) q.out.1 g) *
          star (Matrix.trace (linearRep (linFamily (t := t) b) g)) = _
      rw [sum_mul_star_swap]
      simp only [trace_linearRep]
      rw [hLQ, star_zero, ite_eq_right Sum.inr_ne_inl]
    · change ∑ g, Matrix.trace (indRep (t := t) q.out.1 g) *
          star (Matrix.trace (indRep (t := t) q'.out.1 g)) = _
      rw [sum_trace_indRep_mul_star]
      by_cases hqq : q = q'
      · subst hqq
        rw [ite_eq_left rfl]
        have hkl (k l : Fin n) : (q.out.1 * (r : ZMod m) ^ (k : ℕ) =
            q.out.1 * (r : ZMod m) ^ (l : ℕ)) ↔ k = l :=
          ⟨pow_injective_of_moved hfree q.out.2, fun h => h ▸ rfl⟩
        simp only [hkl, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hG, Nat.cast_mul]
        ring
      · rw [ite_eq_right (fun h => hqq (Sum.inr_injective h))]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ite_eq_right ?_
        intro h
        apply hqq
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        refine Quotient.sound ⟨k + -l, ?_⟩
        rw [pow_fin_add, ← mul_assoc, h, mul_pow_neg]
  have hsum : ∑ i, d i ^ 2 = Fintype.card (MetacyclicGroups m n r t) := by
    rw [Fintype.sum_sum_type]
    simp only [d, Sum.elim_inl, Sum.elim_inr, one_pow, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, hG]
    rw [Fintype.card_prod, Fintype.card_fin]
    change fixedCount m r * n + Fintype.card Q * n ^ 2 = m * n
    rw [pow_two, ← mul_assoc, hQ, ← add_mul, Nat.add_sub_cancel' hcount]
  have hc := CharacterData.of_orthonormal d ρ horth hsum
  have hQ' : Fintype.card Q = (m - fixedCount m r) / n := by
    rw [← hQ, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne n))]
  have hcard : Fintype.card ι = fixedCount m r * n + (m - fixedCount m r) / n := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hQ']
  have hD : Multiset.map d Finset.univ.val = Multiset.replicate (fixedCount m r * n) 1 +
      Multiset.replicate ((m - fixedCount m r) / n) n := by
    change Multiset.map d (Multiset.map Sum.inl Finset.univ.val +
      Multiset.map Sum.inr Finset.univ.val) = _
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    have hL : Fintype.card L = fixedCount m r * n := by
      simp only [L, F, Fintype.card_prod, Fintype.card_fin]
    simp only [Function.comp_def, d, Sum.elim_inl, Sum.elim_inr, Multiset.map_const',
      Finset.card_val, Finset.card_univ, hL, hQ']
  rwa [hcard, hD] at hc

end Assembly

section Counting

/-- In `ℤ/M`, the equation `x c = 0` has `gcd(M, c)` solutions. -/
theorem card_mul_eq_zero (M c : ℕ) [NeZero M] :
    Fintype.card {x : ZMod M // x * (c : ZMod M) = 0} = Nat.gcd M c := by
  let f : ZMod M →+ ZMod M := AddMonoidHom.mulRight (c : ZMod M)
  have hrange : f.range = AddSubgroup.zmultiples (c : ZMod M) := by
    ext y
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, f,
      AddMonoidHom.coe_mulRight]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x.val : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod M), by rw [zsmul_eq_mul]⟩
  have hker := AddSubgroup.card_ker_mul_card_range f
  rw [hrange, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne M), Nat.card_zmod] at hker
  have hg : 0 < Nat.gcd M c := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne M))
  have hdvd : Nat.gcd M c ∣ M := Nat.gcd_dvd_left M c
  have hpos : 0 < M / Nat.gcd M c := Nat.div_pos (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (NeZero.ne M)) hdvd) hg
  have hk : Nat.card f.ker = Nat.gcd M c := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [hker, Nat.mul_div_cancel' hdvd]
  rw [← hk, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [f])

/-- If `r - 1 = ±c` in `ℤ/m`, then `xr = x` has `gcd(m, c)` solutions. -/
theorem fixedCount_eq (c : ℕ) (hc : (r : ZMod m) - 1 = c ∨ (r : ZMod m) - 1 = -c) :
    fixedCount m r = Nat.gcd m c := by
  rw [fixedCount, ← card_mul_eq_zero m c]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  have hx : x * (r : ZMod m) = x ↔ x * ((r : ZMod m) - 1) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
  rw [hx]
  rcases hc with h | h <;> rw [h]
  rw [mul_neg, neg_eq_zero]

end Counting

section FreeActions

omit [NeZero m] ht in
/-- Every action with `n = 2` is free on the moved points. -/
theorem freeAction_two [Fact ((r : ZMod m) ^ 2 = 1)] : FreeAction m 2 r := by
  intro x k hk
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (by simpa using hk)

omit [NeZero m] ht in
/-- For a prime `n` every action is free on the moved points. -/
theorem freeAction_of_prime (hn : n.Prime) : FreeAction m n r := by
  intro x k hk
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  right
  have hk0' : 0 < (k : ℕ) := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
  have hcop : Nat.Coprime k n :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hn).mpr
      (Nat.not_dvd_of_pos_of_lt hk0' k.isLt)))
  have hpow (a : ℕ) : x * ((r : ZMod m) ^ (k : ℕ)) ^ a = x := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, ← mul_assoc, ih, hk]
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn.one_lt
  have h := hpow a
  rw [← pow_mul, pow_eq_pow_mod _ hr.out, ha, pow_one] at h
  exact h

end FreeActions

end Catalogue.MetacyclicGroups
