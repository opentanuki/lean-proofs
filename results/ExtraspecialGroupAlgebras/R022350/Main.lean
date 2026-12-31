import Catalogue.ExtraspecialGroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.ClassEquation

namespace ExtraspecialGroupAlgebras.R022350
open OpenTanuki Catalogue

/-- The correction of the central coordinate is symmetric. -/
theorem delta_symm (p n : ℕ) (minus : Bool) (a b a' b' : Fin n → ZMod p) :
    ExtraspecialGroups.delta p n minus a b a' b' = ExtraspecialGroups.delta p n minus a' b' a b := by
  unfold ExtraspecialGroups.delta ExtraspecialGroups.carry
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- Two elements commute only if `y.a · g.b = g.a · y.b`. -/
theorem dot_eq_of_commute {p n : ℕ} {minus : Bool} (g y : ExtraspecialGroups p n minus)
    (h : y * g = g * y) : y.a ⬝ᵥ g.b = g.a ⬝ᵥ y.b := by
  have hc := congrArg ExtraspecialGroups.c h
  simp only [ExtraspecialGroups.mul_def] at hc
  rw [delta_symm p n minus y.a y.b g.a g.b] at hc
  linear_combination hc

/-- Central elements have `a = 0` and `b = 0`. -/
theorem center_ab {p n : ℕ} {minus : Bool} [NeZero p] (g : ExtraspecialGroups p n minus)
    (hg : g ∈ Subgroup.center (ExtraspecialGroups p n minus)) : g.a = 0 ∧ g.b = 0 := by
  classical
  rw [Subgroup.mem_center_iff] at hg
  constructor
  · funext i
    have h := dot_eq_of_commute g ⟨0, Pi.single i 1, 0⟩ (hg _)
    simpa using h.symm
  · funext i
    have h := dot_eq_of_commute g ⟨Pi.single i 1, 0, 0⟩ (hg _)
    simpa using h

/-- The center has at most `p` elements. -/
theorem card_center_le (p n : ℕ) (minus : Bool) [NeZero p] :
    Nat.card (Subgroup.center (ExtraspecialGroups p n minus)) ≤ p := by
  have hinj : Function.Injective
      (fun g : Subgroup.center (ExtraspecialGroups p n minus) => (g : ExtraspecialGroups p n minus).c) := by
    intro x y hxy
    obtain ⟨hxa, hxb⟩ := center_ab x.1 x.2
    obtain ⟨hya, hyb⟩ := center_ab y.1 y.2
    apply Subtype.ext
    exact ExtraspecialGroups.ext (by rw [hxa, hya]) (by rw [hxb, hyb]) hxy
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_zmod] at this

/-- The group has `p^(2n+1)` elements. -/
theorem card_xs (p n : ℕ) (minus : Bool) [NeZero p] :
    Nat.card (ExtraspecialGroups p n minus) = p ^ (2 * n + 1) := by
  rw [Nat.card_congr ExtraspecialGroups.equivProd]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  ring

/-- Every nontrivial conjugacy class has at least `p` elements, since its size divides
`p^(2n+1)`. -/
theorem le_card_carrier (p n : ℕ) (minus : Bool) [NeZero p] (hp : p.Prime)
    (x : ConjClasses (ExtraspecialGroups p n minus))
    (hx : x ∈ ConjClasses.noncenter (ExtraspecialGroups p n minus)) : p ≤ x.carrier.ncard := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
  have hdvd : (ConjClasses.mk g).carrier.ncard ∣ p ^ (2 * n + 1) := by
    rw [← card_xs p n minus, ← ConjAct.orbit_eq_carrier_conjClasses,
      ← MulAction.index_stabilizer]
    have h := Subgroup.index_dvd_card (MulAction.stabilizer (ConjAct (ExtraspecialGroups p n minus)) g)
    rwa [Nat.card_congr ConjAct.ofConjAct.toEquiv] at h
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have h1 : 1 < (ConjClasses.mk g).carrier.ncard :=
    Set.one_lt_ncard_iff_nontrivial.mpr hx
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [hj, pow_zero] at h1
    exact lt_irrefl 1 h1
  rw [hj]
  exact Nat.le_self_pow hj0 p

/-- The extraspecial group `p^{1+2n}_±` has at most `p^(2n) + p - 1` conjugacy classes. -/
theorem card_conjClasses_xs_le (p n : ℕ) (minus : Bool) [NeZero p] (hp : p.Prime) :
    Nat.card (ConjClasses (ExtraspecialGroups p n minus)) ≤ p ^ (2 * n) + p - 1 := by
  classical
  have heq := Group.nat_card_center_add_sum_card_noncenter_eq_card (ExtraspecialGroups p n minus)
  have hfin : (ConjClasses.noncenter (ExtraspecialGroups p n minus)).Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at heq
  have hsum : hfin.toFinset.card • p ≤ ∑ x ∈ hfin.toFinset, Nat.card x.carrier :=
    Finset.card_nsmul_le_sum _ _ _ fun x hx => by
      rw [Nat.card_coe_set_eq]
      exact le_card_carrier p n minus hp x (hfin.mem_toFinset.mp hx)
  have hnc : hfin.toFinset.card = (ConjClasses.noncenter (ExtraspecialGroups p n minus)).ncard :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  have htot := Set.ncard_add_ncard_compl (ConjClasses.noncenter (ExtraspecialGroups p n minus))
  have hcompl : (ConjClasses.noncenter (ExtraspecialGroups p n minus))ᶜ.ncard =
      Nat.card (Subgroup.center (ExtraspecialGroups p n minus)) := by
    rw [← (ConjClasses.mk_bijOn (ExtraspecialGroups p n minus)).image_eq,
      (ConjClasses.mk_bijOn (ExtraspecialGroups p n minus)).injOn.ncard_image]
    exact (Nat.card_coe_set_eq _).symm
  have hG := card_xs p n minus
  have hZ := card_center_le p n minus
  have hZ1 : 1 ≤ Nat.card (Subgroup.center (ExtraspecialGroups p n minus)) := Nat.card_pos
  rw [smul_eq_mul, mul_comm] at hsum
  -- `p · #noncentral ≤ |G| - |Z| < p · p^(2n)`, so `#noncentral ≤ p^(2n) - 1`
  have hP : p ^ (2 * n + 1) = p * p ^ (2 * n) := by ring
  have hlt : (ConjClasses.noncenter (ExtraspecialGroups p n minus)).ncard < p ^ (2 * n) := by
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul_left p hge
    rw [hnc] at hsum
    omega
  omega

theorem main (p n : ℕ) (minus : Bool) [NeZero p] (R : Type) [Field R] (h_p : Nat.Prime p) :
    (2 * p ^ (2 * n + 1) - p ^ (2 * n) - p + 1) ≤ OpenTanuki.bilinearRank (Catalogue.extraspecialPGroupAlgebraMultiplication p n minus R) := by
  have h : 2 * Nat.card (ExtraspecialGroups p n minus) -
      Nat.card (ConjClasses (ExtraspecialGroups p n minus)) ≤
      OpenTanuki.StraightLine.quadraticComplexity
        (OpenTanuki.bilinearPolynomials (Catalogue.extraspecialPGroupAlgebraMultiplication p n minus R)) :=
    two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R _
  have hr := quadraticComplexity_bilinearPolynomials_le_bilinearRank
    (Catalogue.extraspecialPGroupAlgebraMultiplication p n minus R)
  have hk := card_conjClasses_xs_le p n minus h_p
  have hG := card_xs p n minus
  have hp2 := h_p.two_le
  have hQ : 1 ≤ p ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
  have hP : p ^ (2 * n + 1) = p * p ^ (2 * n) := by ring
  have hP2 : 2 * p ^ (2 * n) ≤ p ^ (2 * n + 1) := by
    rw [hP]
    exact Nat.mul_le_mul_right _ hp2
  have hP3 : p ≤ p ^ (2 * n + 1) := by
    rw [hP]
    exact Nat.le_mul_of_pos_right p hQ
  omega

end ExtraspecialGroupAlgebras.R022350