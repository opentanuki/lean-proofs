import Catalogue.HeisenbergGroupsOverFiniteFields
import Catalogue.ExtraspecialGroups
import OpenTanuki.RepresentationTheory.HeisenbergCharacters

/-! The complex characters of the Heisenberg groups `H_{2n+1}(q)` over finite fields of record
O000712 and of the extraspecial groups `p^{1+2n}_±` of record O000711. Both are groups of
Heisenberg type: the triples `(a, b, c)` multiply by
`(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a · b' + δ)` with `δ = 0` for `H_{2n+1}(q)` and
for `p^{1+2n}_+`. For `p^{1+2n}_-` the correction `δ` is `a_1 a'_1 + b_1 b'_1` when `p = 2` and the
carry of `a_1 + a'_1` when `p` is odd; it becomes a coboundary after applying a nontrivial
character `ψ` of `𝔽_p`:

* for `p = 2`, `ψ(u u') = i^u i^{u'} / i^{u + u'}` with exponents in `{0, 1}`, since `ψ(1) = -1`;
* for odd `p`, `ψ(carry(u, u')) = ω^u ω^{u'} / ω^{u + u'}` with exponents in `{0, …, p - 1}`, for
  a root `ω^p = ψ(1)`.

These twists give the Schrödinger representations of degree `p^n`, so all these groups of order
`q^{2n+1}` have `q^{2n} + q - 1` conjugacy classes, `q^{2n}` linear characters, and `q - 1`
characters of degree `q^n` (`Heisenberg.characterData`). -/

namespace Catalogue.HeisenbergGroupsOverFiniteFields

open OpenTanuki.RepresentationTheory

variable (n : ℕ) (K : Type) [Field K]

/-- The coordinates `(a, b, c)` of `H_{2n+1}(K)`, with the correction `δ = 0`. -/
def coords : Heisenberg.Coords (HeisenbergGroupsOverFiniteFields n K) K n where
  equiv := equivProd
  delta _ _ _ _ := 0
  map_one := rfl
  map_mul g h := by simp [equivProd, mul_def]

/-- Let `K` be a finite field with `q` elements and `n ≥ 1`. Then the Heisenberg group
`H_{2n+1}(q)` of order `q^{2n+1}` has `q^{2n} + q - 1` conjugacy classes, and its irreducible complex
characters are `q^{2n}` of degree `1` and `q - 1` of degree `q^n`. -/
theorem characterData [Fintype K] [DecidableEq K] :
    CharacterData (HeisenbergGroupsOverFiniteFields n K)
      (Fintype.card K ^ (2 * n) + Fintype.card K - 1)
      (Multiset.replicate (Fintype.card K ^ (2 * n)) 1 +
        Multiset.replicate (Fintype.card K - 1) (Fintype.card K ^ n)) :=
  Heisenberg.characterData (coords n K)
    (fun ψ _ => Heisenberg.Twist.trivial (coords n K) (fun _ _ _ _ => rfl) ψ)

end Catalogue.HeisenbergGroupsOverFiniteFields

namespace Catalogue.ExtraspecialGroups

open OpenTanuki.RepresentationTheory

variable (p n : ℕ) [Fact p.Prime] [NeZero p]

/-- The coordinates `(a, b, c)` of `p^{1+2n}_±`, with the correction `δ_±`. -/
def coords (minus : Bool) : Heisenberg.Coords (ExtraspecialGroups p n minus) (ZMod p) n where
  equiv := equivProd
  delta := delta p n minus
  map_one := rfl
  map_mul _ _ := rfl

/-- A nontrivial character of `ℤ/2` takes the value `-1` at `1`. -/
theorem addChar_one_of_two {p : ℕ} (hp : p = 2) (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    ψ 1 = -1 := by
  subst hp
  have h2 : ψ 1 * ψ 1 = 1 := by
    rw [← AddChar.map_add_eq_mul]
    exact (congrArg ψ (by decide : (1 + 1 : ZMod 2) = 0)).trans (AddChar.map_zero_eq_one ψ)
  have h1 : ψ 1 ≠ 1 := by
    intro h
    apply hψ
    ext x
    fin_cases x
    · exact AddChar.map_zero_eq_one ψ
    · exact h
  have : (ψ 1 - 1) * (ψ 1 + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact eq_neg_of_add_eq_zero_left h

/-- For `p = 2` and a nontrivial character `ψ`, the product `u u'` is a coboundary:
`i^u i^{u'} = ψ(u u') i^{u + u'}` with exponents in `{0, 1}`. -/
theorem twist_two {p : ℕ} (hp : p = 2) (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) (u v : ZMod p) :
    Complex.I ^ u.val * Complex.I ^ v.val = ψ (u * v) * Complex.I ^ (u + v).val := by
  have h1 := addChar_one_of_two hp ψ hψ
  subst hp
  have hval : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have v11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases hval u with rfl | rfl <;> rcases hval v with rfl | rfl <;>
    simp only [mul_zero, mul_one, zero_add, add_zero, v0, v1, v11, pow_zero, pow_one,
      AddChar.map_zero_eq_one, h1, Complex.I_mul_I, one_mul]

/-- For a character `ψ` of `ℤ/p` and a root `ω^p = ψ(1)`, the carry is a coboundary:
`ω^u ω^{u'} = ψ(carry(u, u')) ω^{u + u'}` with exponents in `{0, …, p - 1}`. -/
theorem twist_carry {p : ℕ} [NeZero p] (ψ : AddChar (ZMod p) ℂ) (ω : ℂ) (hω : ω ^ p = ψ 1)
    (u v : ZMod p) :
    ω ^ u.val * ω ^ v.val = ψ (carry p u v) * ω ^ (u + v).val := by
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  rw [← pow_add, ZMod.val_add, carry]
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), ← hω, ← pow_add]
    congr 1
    omega
  · rw [Nat.mod_eq_of_lt (by omega), AddChar.map_zero_eq_one, one_mul]

/-- A `p`-th root of `ψ(1)`. -/
noncomputable def root (ψ : AddChar (ZMod p) ℂ) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (ψ 1) (NeZero.pos p)).choose

theorem root_pow (ψ : AddChar (ZMod p) ℂ) : root p ψ ^ p = ψ 1 :=
  (IsAlgClosed.exists_pow_nat_eq (ψ 1) (NeZero.pos p)).choose_spec

/-- The twist of `p^{1+2n}_-` for a nontrivial character `ψ`: `μ(a, b) := i^{a_1} i^{b_1}` for
`p = 2` and `μ(a, b) := ω^{a_1}` with `ω^p = ψ(1)` for odd `p`. -/
noncomputable def twistMinus (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    Heisenberg.Twist (coords p n true) ψ where
  mu a b := if h : 0 < n then
      (if p = 2 then Complex.I ^ (a ⟨0, h⟩).val * Complex.I ^ (b ⟨0, h⟩).val
        else root p ψ ^ (a ⟨0, h⟩).val)
    else 1
  mu_zero := by
    split_ifs <;> simp
  mu_mul a b a' b' := by
    change _ = ψ (delta p n true a b a' b') * _
    unfold delta
    by_cases hn : 0 < n
    · simp only [dite_eq_left hn, ite_true, Pi.add_apply]
      by_cases hp2 : p = 2
      · simp only [ite_eq_left hp2]
        rw [AddChar.map_add_eq_mul]
        have ha := twist_two hp2 ψ hψ (a ⟨0, hn⟩) (a' ⟨0, hn⟩)
        have hb := twist_two hp2 ψ hψ (b ⟨0, hn⟩) (b' ⟨0, hn⟩)
        linear_combination (Complex.I ^ (b ⟨0, hn⟩).val * Complex.I ^ (b' ⟨0, hn⟩).val) * ha +
          ψ (a ⟨0, hn⟩ * a' ⟨0, hn⟩) * Complex.I ^ (a ⟨0, hn⟩ + a' ⟨0, hn⟩).val * hb
      · simp only [ite_eq_right hp2]
        exact twist_carry ψ (root p ψ) (root_pow p ψ) _ _
    · simp [dite_eq_right hn]

/-- Let `p` be a prime, `n ≥ 1`, and `±` a sign. Then the extraspecial group `p^{1+2n}_±` of order
`p^{2n+1}` has `p^{2n} + p - 1` conjugacy classes, and its irreducible complex characters are
`p^{2n}` of degree `1` and `p - 1` of degree `p^n`. -/
theorem characterData (minus : Bool) :
    CharacterData (ExtraspecialGroups p n minus) (p ^ (2 * n) + p - 1)
      (Multiset.replicate (p ^ (2 * n)) 1 + Multiset.replicate (p - 1) (p ^ n)) := by
  cases minus
  · have h := Heisenberg.characterData (coords p n false)
      (fun ψ _ => Heisenberg.Twist.trivial (coords p n false) (fun _ _ _ _ => rfl) ψ)
    rwa [ZMod.card] at h
  · have h := Heisenberg.characterData (coords p n true) (fun ψ hψ => twistMinus p n ψ hψ)
    rwa [ZMod.card] at h

end Catalogue.ExtraspecialGroups
