import Catalogue.ElementaryAbelian2GroupAlgebras
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.Interpolation
import OpenTanuki.Algebra.Product

/-! Over every field `R` in which `2 ≠ 0`, dyadic convolution of length `2^n` has tensor rank `2^n`.
The group algebra `R[C_2^n]` is unital of dimension `2^n`, which bounds the rank from below. The
characters `χ_h(g) := (-1)^{g · h}` give an algebra map onto `R^{2^n}`; it is onto because
`∑_g χ_h(g) = 2^n` for `h = 0` and `0` otherwise, so the inverse Walsh-Hadamard transform reaches
every coordinate vector. Hence `R[C_2^n] ≅ R^{2^n}`, whose rank is at most `2^n`. -/

namespace ElementaryAbelianTwoGroupAlgebras.R021928
open OpenTanuki Catalogue Module

section

variable {R : Type} [Field R]

/-- The sign `(-1)^{ab}` of two bits. -/
def sgn (a b : ZMod 2) : R := if a * b = 0 then 1 else -1

theorem sgn_add (a b c : ZMod 2) : (sgn a (b + c) : R) = sgn a b * sgn a c := by
  have k : a * (b + c) = 0 ↔ (a * b = 0 ↔ a * c = 0) := by revert a b c; decide
  unfold sgn
  by_cases hb : a * b = 0 <;> by_cases hc : a * c = 0 <;> simp [hb, hc, k]

theorem sgn_comm (a b : ZMod 2) : (sgn a b : R) = sgn b a := by
  rw [sgn, sgn, mul_comm]

theorem sum_sgn (b : ZMod 2) : ∑ a : ZMod 2, (sgn a b : R) = if b = 0 then 2 else 0 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl
  · simp only [sgn, mul_zero, ite_true]
    norm_num
  · simp only [sgn, mul_one, ite_true, one_ne_zero, ite_false]
    norm_num

/-- The character `χ_h(g) := (-1)^{g · h}` of `C_2^n`. -/
def chi (n : ℕ) (h g : Fin n → ZMod 2) : R := ∏ k, sgn (h k) (g k)

theorem chi_add (n : ℕ) (h g g' : Fin n → ZMod 2) :
    (chi n h (g + g') : R) = chi n h g * chi n h g' := by
  simp only [chi, Pi.add_apply, sgn_add, Finset.prod_mul_distrib]

theorem chi_comm (n : ℕ) (h g : Fin n → ZMod 2) : (chi n h g : R) = chi n g h := by
  simp only [chi, sgn_comm]

theorem chi_zero (n : ℕ) (h : Fin n → ZMod 2) : (chi n h 0 : R) = 1 := by
  simp [chi, sgn]

theorem sum_chi (n : ℕ) (g : Fin n → ZMod 2) :
    ∑ h, (chi n h g : R) = if g = 0 then 2 ^ n else 0 := by
  unfold chi
  rw [show (∑ h : Fin n → ZMod 2, ∏ k, (sgn (h k) (g k) : R)) =
      ∏ k, ∑ a : ZMod 2, (sgn a (g k) : R) from (Fintype.prod_sum fun k a => (sgn a (g k) : R)).symm]
  simp only [sum_sgn]
  split_ifs with hg
  · simp [hg]
  · obtain ⟨k, hk⟩ : ∃ k, g k ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hg (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- The characters as a monoid map to functions on `C_2^n`. -/
def charHom (n : ℕ) : Multiplicative (Fin n → ZMod 2) →* ((Fin n → ZMod 2) → R) where
  toFun g h := chi n h (Multiplicative.toAdd g)
  map_one' := by funext h; exact chi_zero n h
  map_mul' g g' := by funext h; exact chi_add n h _ _

end

theorem main (n : ℕ) (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.bilinearRank (Catalogue.dyadicConvolution n R) = (2 ^ n) := by
  apply le_antisymm
  · let Φ : ElementaryAbelian2GroupAlgebras n R →ₐ[R] ((Fin n → ZMod 2) → R) :=
      MonoidAlgebra.lift R ((Fin n → ZMod 2) → R) (Multiplicative (Fin n → ZMod 2)) (charHom n)
    have h2n : ((2 : R) ^ n) ≠ 0 := pow_ne_zero _ hchar2
    have hsurj : Function.Surjective Φ := by
      have hrange : ∀ h' : (Fin n → ZMod 2), Pi.single h' 1 ∈ LinearMap.range Φ.toLinearMap := by
        intro h'
        refine ⟨∑ g : (Fin n → ZMod 2), (((2 : R) ^ n)⁻¹ * chi n h' g) • MonoidAlgebra.single
          (Multiplicative.ofAdd g) 1, ?_⟩
        funext h
        simp only [AlgHom.toLinearMap_apply, map_sum, map_smul, Φ, MonoidAlgebra.lift_single,
          one_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change ∑ g : (Fin n → ZMod 2), ((2 : R) ^ n)⁻¹ * chi n h' g * chi n h g = _
        have key : ∀ g : (Fin n → ZMod 2), ((2 : R) ^ n)⁻¹ * chi n h' g * chi n h g =
            ((2 : R) ^ n)⁻¹ * chi n g (h' + h) := by
          intro g
          rw [mul_assoc, chi_comm n h' g, chi_comm n h g, ← chi_add]
        simp only [key, ← Finset.mul_sum, sum_chi]
        by_cases hh : h = h'
        · subst hh
          have : h + h = 0 := by funext k; simp [ZModModule.add_self]
          simp [this, h2n]
        · have : h' + h ≠ 0 := by
            intro e
            apply hh
            funext k
            have := congrFun e k
            simp only [Pi.add_apply, Pi.zero_apply] at this
            have hk : h' k = -h k := eq_neg_of_add_eq_zero_left this
            rw [hk, ZModModule.neg_eq_self]
          simp [this, hh]
      have htop : LinearMap.range Φ.toLinearMap = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun R (Fin n → ZMod 2)).span_eq, Submodule.span_le]
        rintro _ ⟨h', rfl⟩
        simpa [Pi.basisFun_apply] using hrange h'
      intro w
      have hw : w ∈ LinearMap.range Φ.toLinearMap := htop ▸ Submodule.mem_top
      obtain ⟨x, hx⟩ := hw
      exact ⟨x, hx⟩
    have hdimA : finrank R (ElementaryAbelian2GroupAlgebras n R) = 2 ^ n :=
      finrank_eq_of_basis (ElementaryAbelian2GroupAlgebras.basis n R)
    have hdimH : finrank R ((Fin n → ZMod 2) → R) = 2 ^ n := by
      rw [Module.finrank_fintype_fun_eq_card]; simp
    have hinj : Function.Injective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap)
        (hdimA.trans hdimH.symm)).mpr hsurj
    let e := AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩
    have hcongr := algebraRank_congr e.toLinearEquiv (map_mul e)
    change algebraRank R (ElementaryAbelian2GroupAlgebras n R) ≤ 2 ^ n
    rw [← hcongr]
    refine (algebraRank_pi_le (R := R) (fun _ : (Fin n → ZMod 2) => R)).trans ?_
    calc ∑ _h : (Fin n → ZMod 2), algebraRank R R ≤ ∑ _h : (Fin n → ZMod 2), 1 :=
          Finset.sum_le_sum fun _ _ => algebraRank_self_le_one R
      _ = 2 ^ n := by simp
  · have h := finrank_le_algebraRank R (ElementaryAbelian2GroupAlgebras n R)
    rw [finrank_eq_of_basis (ElementaryAbelian2GroupAlgebras.basis n R)] at h
    exact h

end ElementaryAbelianTwoGroupAlgebras.R021928