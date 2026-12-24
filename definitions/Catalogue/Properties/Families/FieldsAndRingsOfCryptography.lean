import Catalogue.Support.PolynomialCrypto
import Catalogue.Properties.Support.PolynomialCrypto

/-! Irreducibility of polynomials over a finite field by Ben-Or's test, checked by evaluation for
the field polynomials of the AES and GHASH fields over the field with two elements.

* Ben-Or's test: a polynomial `f` of degree `n ≥ 1` over a finite field `K` with `q` elements is
  irreducible when `y^(q^d) - y` is a unit of `K[y]/(f)` for every `d` with `1 ≤ d ≤ n/2`, where `y`
  is the class of the variable (`irreducible_of_isUnit_root_pow_sub_root`). An irreducible factor
  `p` of `f` of degree `d ≤ n/2` would map `y^(q^d) - y` to `0` in the field `K[y]/(p)` with `q^d`
  elements.
* Over the field with two elements, an element `∑ k_i y^i` of `K[y]/(f)` is the bit string `k`
  (`bitsEval`), the product modulo `f` is computed on bit strings (`mulModBits`), and
  `benOrCheck n g ws` squares `y` repeatedly and checks that each `w ∈ ws` is an inverse of
  `y^(2^d) - y`. When the check passes, these elements are units (`benOrCheck_spec`), and if it
  passes for `n/2` inverses, `f` is irreducible (`irreducible_of_benOrCheck`). -/

namespace Catalogue.Properties

open Polynomial

/-! ### Ben-Or's irreducibility test -/

/-- Ben-Or's irreducibility test: a polynomial `f` of degree `n ≥ 1` over a finite field `K` with
`q` elements is irreducible when `y^(q^d) - y` is a unit of `K[y]/(f)` for every `d` with
`1 ≤ d ≤ n/2`, where `y` is the class of the variable. -/
theorem irreducible_of_isUnit_root_pow_sub_root {K : Type*} [Field K] [Fintype K] {f : K[X]}
    (hf : 0 < f.natDegree)
    (h : ∀ d, 0 < d → d ≤ f.natDegree / 2 →
      IsUnit (AdjoinRoot.root f ^ (Fintype.card K ^ d) - AdjoinRoot.root f)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  refine ⟨not_isUnit_of_natDegree_pos f hf, fun a b hab => ?_⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨ha, hb⟩ := hne
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hab, zero_mul])
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hab, mul_zero])
  have hdeg : f.natDegree = a.natDegree + b.natDegree := by rw [hab, natDegree_mul ha0 hb0]
  -- a factor `c` of `f` that is not a unit and has degree at most `n/2`
  obtain ⟨c, hcf, hc, hc0, hcdeg⟩ :
      ∃ c, c ∣ f ∧ ¬IsUnit c ∧ c ≠ 0 ∧ c.natDegree ≤ f.natDegree / 2 := by
    rcases le_total a.natDegree b.natDegree with hle | hle
    · exact ⟨a, ⟨b, hab⟩, ha, ha0, by omega⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hb, hb0, by omega⟩
  obtain ⟨p, hp, hpc⟩ := WfDvdMonoid.exists_irreducible_factor hc hc0
  have hpf : p ∣ f := hpc.trans hcf
  have hpdeg : p.natDegree ≤ c.natDegree := natDegree_le_of_dvd hpc hc0
  have hd : 0 < p.natDegree := hp.natDegree_pos
  have := Fact.mk hp
  -- the map `K[y]/(f) → K[y]/(p)`, which sends the class of `y` to the class of `y`
  let φ : AdjoinRoot f →+* AdjoinRoot p :=
    AdjoinRoot.lift (algebraMap K (AdjoinRoot p)) (AdjoinRoot.root p) (by
      rw [← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hpf)
  have hu := (h p.natDegree hd (by omega)).map φ
  rw [map_sub, map_pow, AdjoinRoot.lift_root] at hu
  -- `K[y]/(p)` is a field with `q^d` elements, in which every element `z` satisfies `z^(q^d) = z`
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.symm
  have hcard : Fintype.card (AdjoinRoot p) = Fintype.card K ^ p.natDegree := by
    rw [Module.card_fintype pb.basis, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  rw [← hcard, FiniteField.pow_card, sub_self] at hu
  exact not_isUnit_zero hu

/-! ### Bit strings over the field with two elements -/

/-- The bit string `2` stands for `y`. -/
theorem bitsEval_two {A : Type*} [CommRing A] (y : A) : bitsEval y 2 = y := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, bitsEval_two_mul, bitsEval_one, mul_one]

/-- The bit string `2^k + c` with `c < 2^k` stands for `y^k` plus the element of `c`. -/
theorem bitsEval_two_pow_add {A : Type*} [CommRing A] (y : A) (k c : ℕ) (hc : c < 2 ^ k) :
    bitsEval y (2 ^ k + c) = y ^ k + bitsEval y c := by
  have := bitsEval_two_pow_mul_add y k 1 c hc
  rwa [mul_one, bitsEval_one, mul_one] at this

/-- The check of Ben-Or's test on bit strings, for a polynomial with bit string `g` of degree `n`
over the field with two elements: starting from the bit string `s` of `y^(2^e)`, square it modulo
`g` to get the bit string `s'` of `y^(2^(e+1))`, add the bit string `2` of `y` to get the bit
string `t` of `y^(2^(e+1)) - y`, check that `t w = 1` modulo `g` for the first element `w` of the
list, and continue with `s'` and the rest of the list. -/
def benOrCheck (n g : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | s, w :: ws =>
    let s' := mulModBits n g n s s
    let t := s' ^^^ 2
    decide (s' < 2 ^ n) && decide (t < 2 ^ n) && (mulModBits n g n t w == 1) &&
      benOrCheck n g s' ws

/-- In a commutative ring `A` in which `2 = 0`, let `y ∈ A` be a root of the polynomial with bit
string `g`. If `benOrCheck n g s ws` passes for the bit string `s < 2^n` of `y^(2^e)`, then
`y^(2^(e+i+1)) - y` is a unit of `A` for every `i` less than the length of `ws`. -/
theorem benOrCheck_spec {A : Type*} [CommRing A] (y : A) (h2 : (2 : A) = 0) {n g : ℕ}
    (hg : bitsEval y g = 0) :
    ∀ (ws : List ℕ) (s e : ℕ), benOrCheck n g s ws = true → bitsEval y s = y ^ 2 ^ e →
      s < 2 ^ n → ∀ i < ws.length, IsUnit (y ^ 2 ^ (e + i + 1) - y) := by
  intro ws
  induction ws with
  | nil => intro s e _ _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons w ws ih =>
    intro s e hcheck hs hsn i hi
    simp only [benOrCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hs'n, htn⟩, hinv⟩, hrest⟩ := hcheck
    have hs' : bitsEval y (mulModBits n g n s s) = y ^ 2 ^ (e + 1) := by
      rw [bitsEval_mulModBits y h2 n g hg, Nat.mod_eq_of_lt hsn, hs, pow_succ, pow_mul, sq]
    have ht : bitsEval y (mulModBits n g n s s ^^^ 2) = y ^ 2 ^ (e + 1) - y := by
      rw [bitsEval_xor y h2, hs', bitsEval_two]
      linear_combination y * h2
    rcases i with _ | i
    · refine IsUnit.of_mul_eq_one (bitsEval y w) ?_
      have := congrArg (bitsEval y) hinv
      rwa [bitsEval_mulModBits y h2 n g hg, Nat.mod_eq_of_lt htn, ht, bitsEval_one,
        ← add_zero e] at this
    · have := ih _ (e + 1) hrest hs' hs'n i (by simpa using hi)
      rwa [show e + 1 + i + 1 = e + (i + 1) + 1 by omega] at this

/-- A polynomial `f` of degree `n ≥ 2` over the field `K` with two elements, with bit string `g`,
is irreducible when `benOrCheck n g 2 ws` passes for a list `ws` of `n/2` bit strings. -/
theorem irreducible_of_benOrCheck {f : (ZMod 2)[X]} {n g : ℕ} (hn : f.natDegree = n)
    (h2n : 2 ≤ n) (hg : bitsEval (AdjoinRoot.root f) g = 0) (ws : List ℕ)
    (hlen : ws.length = n / 2) (hcheck : benOrCheck n g 2 ws = true) : Irreducible f := by
  have h2 : (2 : AdjoinRoot f) = 0 := by
    rw [show (2 : AdjoinRoot f) = algebraMap (ZMod 2) (AdjoinRoot f) 2 by
      rw [map_ofNat], show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hs : bitsEval (AdjoinRoot.root f) 2 = AdjoinRoot.root f ^ 2 ^ 0 := by
    rw [bitsEval_two, pow_zero, pow_one]
  have h2lt : 2 < 2 ^ n := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2n
  have hunit := benOrCheck_spec (AdjoinRoot.root f) h2 hg ws 2 0 hcheck hs h2lt
  refine irreducible_of_isUnit_root_pow_sub_root (by omega) fun d hd hdn => ?_
  rw [ZMod.card]
  have := hunit (d - 1) (by omega)
  rwa [show 0 + (d - 1) + 1 = d by omega] at this

end Catalogue.Properties
