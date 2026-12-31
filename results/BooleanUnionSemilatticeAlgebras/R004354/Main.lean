import Catalogue.RankHelpers.FiniteInstances
import Catalogue.BooleanUnionSemilatticeAlgebras
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.Interpolation
import OpenTanuki.Algebra.Product

/-! Over every field, multiplication in the Boolean union semilattice algebra `F[2^[n], ∪]` has tensor
rank `2^n`. It is unital of dimension `2^n`, which bounds the rank from below. The maps
`e_S ↦ [S ⊆ U]` are multiplicative, since `S ∪ T ⊆ U` exactly when `S ⊆ U` and `T ⊆ U`, so they
give an algebra map to `F^(2^n)`; it is injective, since at a subset `S` of least number in the
support of `x` its value is the coefficient of `e_S`. Hence `F[2^[n], ∪] ≅ F^(2^n)`, whose rank is
at most `2^n`. -/

namespace BooleanUnionSemilatticeAlgebras.R004354
open OpenTanuki Catalogue Module

/-- `s ⊆ u` for subsets written as binary numbers. -/
theorem or_eq_right_iff (s u : ℕ) : s ||| u = u ↔ ∀ i, s.testBit i = true → u.testBit i = true := by
  constructor
  · intro h i hi
    rw [← h, Nat.testBit_or, hi, Bool.true_or]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases hs : s.testBit i
    · simp
    · simp [h i hs]

theorem or_sub_iff (s t u : ℕ) : (s ||| t) ||| u = u ↔ s ||| u = u ∧ t ||| u = u := by
  rw [or_eq_right_iff, or_eq_right_iff, or_eq_right_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by rw [Nat.testBit_or, hi, Bool.true_or]),
      fun i hi => h i (by rw [Nat.testBit_or, hi, Bool.or_true])⟩
  · rintro ⟨h1, h2⟩ i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact h1 i hi
    · exact h2 i hi

/-- The indicator of inclusion, as a monoid map to functions on the subsets. -/
def incl (n : ℕ) (F : Type) [Field F] :
    (BooleanUnionSemilatticeAlgebras.monoid n).Carrier →*
      (Fin (BooleanUnionSemilatticeAlgebras.monoid n).elems.length → F) where
  toFun s i := if s.1 ||| ((BooleanUnionSemilatticeAlgebras.monoid n).equivFin.symm i).1 =
      ((BooleanUnionSemilatticeAlgebras.monoid n).equivFin.symm i).1 then 1 else 0
  map_one' := by
    funext i
    change (if 0 ||| _ = _ then (1 : F) else 0) = 1
    simp
  map_mul' s t := by
    funext i
    change (if (s.1 ||| t.1) ||| _ = _ then (1 : F) else 0) = _
    simp only [Pi.mul_apply, or_sub_iff]
    split_ifs <;> simp_all

theorem main (n : ℕ) (F : Type) [Field F] :
    OpenTanuki.bilinearRank (Catalogue.booleanSemilatticeMultiplication n F) = (2 ^ n) := by
  let φ : BooleanUnionSemilatticeAlgebras n F →ₐ[F] (Fin (BooleanUnionSemilatticeAlgebras.monoid n).elems.length → F) :=
    MonoidAlgebra.lift F (Fin (BooleanUnionSemilatticeAlgebras.monoid n).elems.length → F) (BooleanUnionSemilatticeAlgebras.monoid n).Carrier (incl n F)
  have hdimA : finrank F (BooleanUnionSemilatticeAlgebras n F) = 2 ^ n :=
    finrank_eq_of_basis (BooleanUnionSemilatticeAlgebras.basis n F)
  apply le_antisymm
  · have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hne
      have hc : x.coeff ≠ 0 := fun h => hne (MonoidAlgebra.coeff_injective (by rw [h]; rfl))
      have hsupp : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
      obtain ⟨s, hs, hmin⟩ := x.coeff.support.exists_min_image (fun t => t.1) hsupp
      have hval := congrFun hx ((BooleanUnionSemilatticeAlgebras.monoid n).equivFin s)
      rw [MonoidAlgebra.lift_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply,
        Finset.sum_eq_single s] at hval
      · simp only [Pi.smul_apply, smul_eq_mul, incl, MonoidHom.coe_mk, OneHom.coe_mk,
          Equiv.symm_apply_apply, Nat.or_self, ite_true, mul_one] at hval
        exact (Finsupp.mem_support_iff.mp hs) hval
      · intro t ht hts
        simp only [Pi.smul_apply, smul_eq_mul, incl, MonoidHom.coe_mk, OneHom.coe_mk,
          Equiv.symm_apply_apply]
        have hnot : ¬ (t.1 ||| s.1 = s.1) := by
          intro hsub
          have hle : t.1 ≤ s.1 := by
            have := Nat.left_le_or (n := t.1) (m := s.1)
            rw [hsub] at this
            exact this
          have hne' : t.1 ≠ s.1 := fun h => hts (Subtype.ext h)
          have := hmin t ht
          omega
        simp [hnot]
      · intro h; exact absurd hs h
    have hdimT : finrank F (Fin (BooleanUnionSemilatticeAlgebras.monoid n).elems.length → F) = 2 ^ n := by
      rw [Module.finrank_fin_fun, BooleanUnionSemilatticeAlgebras.length_elems]
    have hsurj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
        (hdimA.trans hdimT.symm)).mp hinj
    let e := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
    have hcongr := algebraRank_congr e.toLinearEquiv (map_mul e)
    change algebraRank F (BooleanUnionSemilatticeAlgebras n F) ≤ 2 ^ n
    rw [← hcongr]
    refine (algebraRank_pi_le (R := F) (fun _ : Fin (BooleanUnionSemilatticeAlgebras.monoid n).elems.length => F)).trans ?_
    calc ∑ _i : Fin (BooleanUnionSemilatticeAlgebras.monoid n).elems.length, algebraRank F F ≤ ∑ _i : Fin (BooleanUnionSemilatticeAlgebras.monoid n).elems.length, 1 :=
          Finset.sum_le_sum fun _ _ => algebraRank_self_le_one F
      _ = 2 ^ n := by simp [BooleanUnionSemilatticeAlgebras.length_elems]
  · have h := finrank_le_algebraRank F (BooleanUnionSemilatticeAlgebras n F)
    rw [hdimA] at h
    exact h

end BooleanUnionSemilatticeAlgebras.R004354