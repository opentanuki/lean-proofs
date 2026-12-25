import OpenTanuki.Additivity.ExplicitPair.CoreProjection
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks
import OpenTanuki.Tensor.RestrictedTangent
import OpenTanuki.Tensor.ModeSwap

/-!
# The explicit pair: the restricted tangent test for modified cores with generic entries

Fix a side `s`, write `x_{ih}` for the core factors of side `s` and `y_{ih}` for those of the
opposite side, and let `L_0`, `L_1`, `L_2` be maps of the base spaces of the three modes, of ranks
`p_0`, `p_1`, `p_2`. With generic core entries, the modified core of side `s` is the modified sum
of the `x_{ih}`, the `y_{ih}` and the `L_i`. The coordinates of all the core factors are the
variables of the algebraic closure `F` of `ℚ(z)`, so the frozen-derivative test and the restricted
tangent test of `Tensor/RestrictedTangent.lean` apply over `F`.

The generic Jacobian rank `J(b; h)` of `Tensor/GenericJacobianRank.lean` is a natural-number
function of the format `b` and the number `h` of terms. The certified bounds on transcendence
degrees of `JacobianCertificates.lean` give `J(12, 12, 13; 53) ≥ 1851`,
`J(11, 11, 12; 41) ≥ 1312`, `J(11, 11, 12; 42) ≥ 1344`, `J(8, 11, 25; 53) ≥ 2200` and
`J(10, 10, 22; 53) ≥ 2116`. Each bound is converted at the algebraic closure of the field of
rational functions in the factor coordinates, where the transcendence degree of the entries equals
the generic Jacobian rank. These five bounds are the hypotheses of the case split
`ProfileCheck.profile_cases`, which therefore holds for `J`.

The restricted tangent test of a profile `p` compares
`J(12, 12, 13; 53) - 53 ∑ f_i + 106 - ∑ m_i + max_i m_i` with `26 (37 - 2) + D(p)`. Here
`f_i = n_i - p_i`, `m_i = 53` if `p_i = n_i` and `m_i = p_i` otherwise, and
`D(p) = ∑ p_i (2 n_i - p_i)`. The test is sound. If the profile of the maps passes
`ProfileCheck.RestrictedTest J₀` for some `J₀ ≤ J(12, 12, 13; 53)`, in particular for some
`J₀ ≤ 1851`, then the generic modified core has rank at least `27` over `F`. The test is
symmetric in the two modes of width `12`, so it also covers the profiles `(p_1, p_0, p_2)`.
Together with the projection test, this proves the generic form of assertion 1 for all maps whose
rank profile, or its image under the swap of the first two modes, is one of the `3` projection
profiles or the `251` tangent profiles. For the remaining `1020` strip profiles,
`genericAssertion₁_of_strips` reduces the generic assertion to the rank bound for maps whose
profile, or its image under the swap, is a strip profile.

The swap itself costs nothing. The core entries `z_{s,i,h,d}` of the generic parameters are the
variables of `Tensor/ModeSwap.lean`, with the side `s` as label, and the modes `0` and `1` have
the same width `12`. The automorphism of `F` that exchanges the variables of these two modes maps
the generic modified core with maps `(L_0, L_1, L_2)` to one of the same rank with maps of profile
`(p_1, p_0, p_2)`. Hence `genericAssertion₁_of_sortedStrips` reduces the generic assertion to the
rank bound for maps whose profile is one of the `1020` strip profiles, all of which satisfy
`p_0 ≤ p_1`.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix MvPolynomial

/-! ## The generic Jacobian ranks of the explicit pair -/

/-- Converting transcendence degree bounds into bounds for the generic Jacobian rank. Let `F'` be
the algebraic closure of the field of rational functions over `ℚ` in the factor coordinates of `h`
terms in format `m × n × k`. Suppose that for all factors `a`, `b`, `c` over `F'` whose
coordinates are algebraically independent over `ℚ`, the entries of `∑ t, a t ⊗ b t ⊗ c t`
generate a field of transcendence degree at least `ρ` over `ℚ`. Then `J(m, n, k; h) ≥ ρ`. -/
theorem le_genericJacobianRank_of_trdeg {m n k h ρ : ℕ}
    (H : ∀ (a : Fin h → Vec m (RatFuncClosure ℚ (FactorCoord m n k h)))
      (b : Fin h → Vec n (RatFuncClosure ℚ (FactorCoord m n k h)))
      (c : Fin h → Vec k (RatFuncClosure ℚ (FactorCoord m n k h))),
      AlgebraicIndependent ℚ (factorCoords a b c) →
      (ρ : Cardinal) ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (∑ t, Tensor.pure (a t) (b t) (c t)).entrySet)) :
    ρ ≤ genericJacobianRank m n k h := by
  have hz := algebraicIndependent_closureVar ℚ (FactorCoord m n k h)
  let a : Fin h → Vec m (RatFuncClosure ℚ (FactorCoord m n k h)) :=
    fun t i => closureVar ℚ (FactorCoord m n k h) (t, Sum.inl i)
  let b : Fin h → Vec n (RatFuncClosure ℚ (FactorCoord m n k h)) :=
    fun t i => closureVar ℚ (FactorCoord m n k h) (t, Sum.inr (Sum.inl i))
  let c : Fin h → Vec k (RatFuncClosure ℚ (FactorCoord m n k h)) :=
    fun t i => closureVar ℚ (FactorCoord m n k h) (t, Sum.inr (Sum.inr i))
  have he : factorCoords a b c = closureVar ℚ (FactorCoord m n k h) := by
    funext x
    rcases x with ⟨t, i | i | i⟩ <;> rfl
  have hx : AlgebraicIndependent ℚ (factorCoords a b c) := by
    rw [he]
    convert hz using 1
    exact Subsingleton.elim _ _
  have halg : ∀ y : RatFuncClosure ℚ (FactorCoord m n k h),
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (factorCoords a b c))) y := by
    intro y
    have hy := isAlgebraic_adjoin_closureVar ℚ (FactorCoord m n k h) y
    rw [he]
    -- The two `ℚ`-algebra structures on the closure are equal, since there is only one.
    generalize (DivisionRing.toRatAlgebra : Algebra ℚ (RatFuncClosure ℚ (FactorCoord m n k h))) = I
    obtain rfl : I = @AlgebraicClosure.instAlgebra
        (FractionRing (MvPolynomial (FactorCoord m n k h) ℚ)) _ ℚ _ OreLocalization.instAlgebra :=
      Subsingleton.elim _ _
    exact hy
  exact le_genericJacobianRank_of_le_trdeg hx halg (H a b c hx)

/-- `J(12, 12, 13; 53) ≥ 1851`, from the certified transcendence degree bound. -/
theorem le_genericJacobianRank_12_12_13 : 1851 ≤ genericJacobianRank 12 12 13 53 :=
  le_genericJacobianRank_of_trdeg fun _ _ _ hx => le_trdeg_entrySet_12_12_13 hx

/-- `J(11, 11, 12; 41) ≥ 1312`, from the certified transcendence degree bound. -/
theorem le_genericJacobianRank_11_11_12_terms41 : 1312 ≤ genericJacobianRank 11 11 12 41 :=
  le_genericJacobianRank_of_trdeg fun _ _ _ hx => le_trdeg_entrySet_11_11_12_terms41 hx

/-- `J(11, 11, 12; 42) ≥ 1344`, from the certified transcendence degree bound. -/
theorem le_genericJacobianRank_11_11_12_terms42 : 1344 ≤ genericJacobianRank 11 11 12 42 :=
  le_genericJacobianRank_of_trdeg fun _ _ _ hx => le_trdeg_entrySet_11_11_12_terms42 hx

/-- `J(8, 11, 25; 53) ≥ 2200`, from the certified transcendence degree bound. -/
theorem le_genericJacobianRank_8_11_25 : 2200 ≤ genericJacobianRank 8 11 25 53 :=
  le_genericJacobianRank_of_trdeg fun _ _ _ hx => le_trdeg_entrySet_8_11_25 hx

/-- `J(10, 10, 22; 53) ≥ 2116`, from the certified transcendence degree bound. -/
theorem le_genericJacobianRank_10_10_22 : 2116 ≤ genericJacobianRank 10 10 22 53 :=
  le_genericJacobianRank_of_trdeg fun _ _ _ hx => le_trdeg_entrySet_10_10_22 hx

/-- Every binary Jacobian rank is at most the generic Jacobian rank of the same format and number
of terms. -/
theorem binaryJacobianRank_le_genericJacobianRank (b₀ b₁ b₂ h : ℕ) :
    ProfileCheck.binaryJacobianRank b₀ b₁ b₂ h ≤ genericJacobianRank b₀ b₁ b₂ h :=
  le_genericJacobianRank (S := ZMod 2) (eval jacobianPoint)
    (ρ := ProfileCheck.binaryJacobianRank b₀ b₁ b₂ h) le_rfl

/-- The case split for the generic Jacobian rank. Every profile `p` with `p₀ ≤ p₁` passes the
projection test, the restricted tangent test or the strip comparison, with the generic Jacobian
ranks `J(b; h)` in place of the lower bounds. -/
theorem profile_cases_generic {p : ProfileCheck.Profile} (hp : p ∈ ProfileCheck.allProfiles) :
    ProfileCheck.ProjectionTest genericJacobianRank p ∨
      ProfileCheck.RestrictedTest (genericJacobianRank 12 12 13 53) p ∨
      ProfileCheck.StripComparison (genericJacobianRank 12 12 13 53)
        (genericJacobianRank 8 11 25 53) (genericJacobianRank 10 10 22 53) p :=
  ProfileCheck.profile_cases genericJacobianRank le_genericJacobianRank_12_12_13
    le_genericJacobianRank_11_11_12_terms41 le_genericJacobianRank_11_11_12_terms42
    le_genericJacobianRank_8_11_25 le_genericJacobianRank_10_10_22 hp

/-! ## Soundness of the restricted tangent test -/

namespace ProfileCheck

/-- The restricted tangent test is symmetric in the two modes of width `12`: the profile
`(p₁, p₀, p₂)` passes it exactly when `(p₀, p₁, p₂)` does. -/
theorem restrictedTest_swap {J₀ : ℕ} (p : Profile) :
    RestrictedTest J₀ (p.2.1, p.1, p.2.2) ↔ RestrictedTest J₀ p := by
  obtain ⟨a, b, c⟩ := p
  simp only [RestrictedTest, threshold, restrictedBound, cost, corank, membership, sum3, max3,
    Profile.get, width, List.getD_cons_zero, List.getD_cons_succ]
  rw [max_left_comm]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith

end ProfileCheck

namespace Params

/-- A family of maps indexed by the modes is the family of its three members. -/
theorem modeMaps_eta {S : Shape} {R : Type*}
    (L : (i : Fin 3) → Matrix (Fin (S.n i)) (Fin (S.n i)) R) :
    modeMaps (L 0) (L 1) (L 2) = L := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

end Params

namespace Explicit

/-- The coordinates of the core factors of side `s` and of the opposite side are all the core
entries. -/
theorem range_sides (s : Fin 2) :
    Set.range (Sum.elim
      (factorCoords (genericParams.x s 0) (genericParams.x s 1) (genericParams.x s 2))
      (factorCoords (genericParams.x (opp s) 0) (genericParams.x (opp s) 1)
        (genericParams.x (opp s) 2))) =
    Set.range fun v : explicitShape.CoreVar => genericParams.x v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨(⟨h, c | c | c⟩ | ⟨h, c | c | c⟩), rfl⟩
    · exact ⟨⟨s, 0, h, c⟩, rfl⟩
    · exact ⟨⟨s, 1, h, c⟩, rfl⟩
    · exact ⟨⟨s, 2, h, c⟩, rfl⟩
    · exact ⟨⟨opp s, 0, h, c⟩, rfl⟩
    · exact ⟨⟨opp s, 1, h, c⟩, rfl⟩
    · exact ⟨⟨opp s, 2, h, c⟩, rfl⟩
  · rintro _ ⟨⟨s', i, h, d⟩, rfl⟩
    have hs : s' = s ∨ s' = opp s := by
      fin_cases s <;> fin_cases s' <;> simp [opp]
    rcases hs with rfl | rfl
    · fin_cases i
      · exact ⟨Sum.inl (h, Sum.inl d), rfl⟩
      · exact ⟨Sum.inl (h, Sum.inr (Sum.inl d)), rfl⟩
      · exact ⟨Sum.inl (h, Sum.inr (Sum.inr d)), rfl⟩
    · fin_cases i
      · exact ⟨Sum.inr (h, Sum.inl d), rfl⟩
      · exact ⟨Sum.inr (h, Sum.inr (Sum.inl d)), rfl⟩
      · exact ⟨Sum.inr (h, Sum.inr (Sum.inr d)), rfl⟩

/-- The algebraic closure `F` of `ℚ(z)` is algebraic over the subfield generated by the
coordinates of the core factors of side `s` and of the opposite side. -/
theorem isAlgebraic_sides (s : Fin 2) (y : GenericField) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim
      (factorCoords (genericParams.x s 0) (genericParams.x s 1) (genericParams.x s 2))
      (factorCoords (genericParams.x (opp s) 0) (genericParams.x (opp s) 1)
        (genericParams.x (opp s) 2))))) y := by
  rw [range_sides s]
  exact isAlgebraic_genericParams y

/-- The arithmetic of the restricted tangent test. Let `p_i ≤ n_i` with `n = (12, 12, 13)`, let
`m_i = 53` if `p_i = n_i` and `m_i = p_i` otherwise, and let `i₀` be a mode where `m` is largest.
If the profile `(p_0, p_1, p_2)` passes the restricted tangent test with the bound `J₀`, then
`26 (37 - 2) + ∑ i, p_i (2 n_i - p_i) + 53 ∑ i, (n_i - p_i) + ∑_{i ≠ i₀} m_i < J₀ + 106`. -/
theorem restrictedTest_arith (p m : Fin 3 → ℕ) (hp : ∀ i, p i ≤ explicitShape.n i)
    (hm : ∀ i, m i = if p i = explicitShape.n i then 53 else p i) (i₀ : Fin 3)
    (hmax : ∀ i, m i ≤ m i₀) (J₀ : ℕ) (htest : ProfileCheck.RestrictedTest J₀ (p 0, p 1, p 2)) :
    26 * (explicitShape.n 0 + explicitShape.n 1 + explicitShape.n 2 - 2) +
        ∑ i, p i * (explicitShape.n i + explicitShape.n i - p i) +
        explicitShape.q * ∑ i, (explicitShape.n i - p i) + ∑ i ∈ Finset.univ.erase i₀, m i <
      J₀ + 2 * explicitShape.q := by
  have herase := Finset.sum_erase_add Finset.univ m (Finset.mem_univ i₀)
  rw [Fin.sum_univ_three] at herase
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have n0 : explicitShape.n 0 = 12 := rfl
  have n1 : explicitShape.n 1 = 12 := rfl
  have n2 : explicitShape.n 2 = 13 := rfl
  have nq : explicitShape.q = 53 := rfl
  have hm0 := hm 0
  have hm1 := hm 1
  have hm2 := hm 2
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  simp only [n0, n1, n2] at hm0 hm1 hm2 hp0 hp1 hp2
  simp only [n0, n1, n2, nq]
  have hMX : max (m 0) (max (m 1) (m 2)) ≤ m i₀ := max_le (hmax 0) (max_le (hmax 1) (hmax 2))
  unfold ProfileCheck.RestrictedTest ProfileCheck.threshold ProfileCheck.restrictedBound
    ProfileCheck.cost ProfileCheck.corank ProfileCheck.membership ProfileCheck.sum3
    ProfileCheck.max3 at htest
  simp only [ProfileCheck.Profile.get, ProfileCheck.width, ProfileCheck.q, List.getD_cons_zero,
    List.getD_cons_succ] at htest
  rw [← hm0, ← hm1, ← hm2] at htest
  rw [show (2 : ℕ) * 12 = 24 from rfl, show (2 : ℕ) * 13 = 26 from rfl] at htest
  rw [show (12 : ℕ) + 12 = 24 from rfl, show (13 : ℕ) + 13 = 26 from rfl]
  generalize ∑ i ∈ Finset.univ.erase i₀, m i = E at herase ⊢
  generalize m i₀ = M at herase hMX
  generalize max (m 0) (max (m 1) (m 2)) = MX at htest hMX
  generalize p 0 * (24 - p 0) = P₀ at htest ⊢
  generalize p 1 * (24 - p 1) = P₁ at htest ⊢
  generalize p 2 * (26 - p 2) = P₂ at htest ⊢
  omega

/-- Soundness of the restricted tangent test. Let `L_i` be maps over the algebraic closure `F` of
`ℚ(z)` with rank profile `p = (rank L_0, rank L_1, rank L_2)`. If `p` passes the restricted tangent
test with some bound `J₀ ≤ J(12, 12, 13; 53)`, then the generic modified core of either side with
maps `L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_restrictedTest (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField) {J₀ : ℕ}
    (hJ₀ : J₀ ≤ genericJacobianRank 12 12 13 53)
    (htest : ProfileCheck.RestrictedTest J₀ (L₀.rank, L₁.rank, L₂.rank)) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  let p : Fin 3 → ℕ := fun i => (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank
  let m : Fin 3 → ℕ := fun i => if p i = explicitShape.n i then 53 else p i
  obtain ⟨i₀, hmax⟩ := Finite.exists_max m
  have hx := (algebraicIndependent_sides s).comp Sum.inl Sum.inl_injective
  have hJx : J₀ ≤ (tangentMatrix (genericParams.x s)).rank :=
    hJ₀.trans (genericJacobianRank_le_rank_tangentMatrix (K := ℚ) _ hx)
  have e : genericModifiedCore s L₀ L₁ L₂ = modifiedSum (genericParams.x s)
      (genericParams.x (opp s)) (Params.modeMaps L₀ L₁ L₂) :=
    Params.modifiedCore_eq_modifiedSum genericParams s L₀ L₁ L₂
  rw [e]
  refine lt_tensorRank_modifiedSum_of_restricted_bound (K := ℚ) _ _ (algebraicIndependent_sides s)
    (isAlgebraic_sides s) _ p (fun _ => rfl) m (fun _ => rfl) i₀ hJx ?_
  exact restrictedTest_arith p m (fun _ => Matrix.rank_le_height _) (fun _ => rfl) i₀ hmax J₀
    htest

/-- The frozen-derivative test for the generic modified cores. Let `L_i` be maps over the algebraic
closure `F` of `ℚ(z)` with rank profile `p = (rank L_0, rank L_1, rank L_2)`. If the frozen
derivative of the generic modified core of side `s` in the directions of the opposite core
factors has rank greater than `26 (37 - 2) + D(p)`, where `D(p) = ∑ p_i (2 n_i - p_i)`, then that
modified core has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_frozenOpp (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : ProfileCheck.threshold (L₀.rank, L₁.rank, L₂.rank) <
      (frozenOpp (genericParams.x s) (Params.modeMaps (S := explicitShape) L₀ L₁ L₂)).rank) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  have e : genericModifiedCore s L₀ L₁ L₂ = modifiedSum (genericParams.x s)
      (genericParams.x (opp s)) (Params.modeMaps L₀ L₁ L₂) :=
    Params.modifiedCore_eq_modifiedSum genericParams s L₀ L₁ L₂
  rw [e]
  refine lt_tensorRank_modifiedSum_of_frozenOpp (K := ℚ) _ _ (algebraicIndependent_sides s)
    (isAlgebraic_sides s) _ (fun i => (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank)
    (fun _ => le_rfl) (fun _ => Matrix.rank_le_height _) ?_
  have hsum : 26 * (explicitShape.n 0 + explicitShape.n 1 + explicitShape.n 2 - 2) +
      ∑ i, (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank *
        (explicitShape.n i + explicitShape.n i -
          (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank) =
      ProfileCheck.threshold (L₀.rank, L₁.rank, L₂.rank) := by
    simp only [Fin.sum_univ_three, ProfileCheck.threshold, ProfileCheck.cost, ProfileCheck.sum3,
      ProfileCheck.Profile.get, ProfileCheck.width, List.getD_cons_zero, List.getD_cons_succ]
    rfl
  rw [hsum]
  exact h

/-- Soundness of the restricted tangent test with the certified bound. Let `L_i` be maps over the
algebraic closure `F` of `ℚ(z)` with rank profile `p`. If `p` passes the restricted tangent test
with some bound `J₀ ≤ 1851`, then the generic modified core of either side with maps `L_i` has
rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_restrictedTest_le_1851 (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField) {J₀ : ℕ} (hJ₀ : J₀ ≤ 1851)
    (htest : ProfileCheck.RestrictedTest J₀ (L₀.rank, L₁.rank, L₂.rank)) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) :=
  le_tensorRank_genericModifiedCore_of_restrictedTest s L₀ L₁ L₂
    (hJ₀.trans le_genericJacobianRank_12_12_13) htest

/-- Generic modified cores of the tangent profiles. Let `L_i` be maps over the algebraic closure `F`
of `ℚ(z)` whose rank profile `(rank L_0, rank L_1, rank L_2)`, or the profile
`(rank L_1, rank L_0, rank L_2)`, is one of the `251` tangent profiles. Then the generic modified
core of either side with maps `L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_mem_tangentProfiles (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.tangentProfiles ∨
      (L₁.rank, L₀.rank, L₂.rank) ∈ ProfileCheck.tangentProfiles) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  refine le_tensorRank_genericModifiedCore_of_restrictedTest_le_1851 s L₀ L₁ L₂ le_rfl ?_
  rcases h with h | h
  · exact (ProfileCheck.mem_tangentProfiles.1 h).2
  · exact (ProfileCheck.restrictedTest_swap (L₀.rank, L₁.rank, L₂.rank)).1
      (ProfileCheck.mem_tangentProfiles.1 h).2

/-- Generic modified cores of the projection profiles. Let `L_i` be maps over the algebraic closure
`F` of `ℚ(z)` whose rank profile, or its image under the swap of the first two modes, is one of the
projection profiles `(0, 0, 0)`, `(0, 0, 1)` and `(0, 1, 0)`. Then the generic modified core of
either side with maps `L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_mem_projectionProfiles (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.projectionProfiles ∨
      (L₁.rank, L₀.rank, L₂.rank) ∈ ProfileCheck.projectionProfiles) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  refine le_tensorRank_genericModifiedCore_of_rank_add_le_one s L₀ L₁ L₂ ?_
  simp only [ProfileCheck.projectionProfiles, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  omega

/-- The generic form of assertion 1 up to the strip profiles. Suppose that every generic modified
core of either side whose maps have a rank profile in the list of `1020` strip profiles, or such a
profile after the swap of the first two modes, has rank at least `27` over the algebraic closure
`F` of `ℚ(z)`. Then the generic form of assertion 1 holds. -/
theorem genericAssertion₁_of_strips
    (hstrip : ∀ (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
      (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField),
      (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.stripProfiles ∨
        (L₁.rank, L₀.rank, L₂.rank) ∈ ProfileCheck.stripProfiles →
      27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂)) :
    GenericAssertion₁ := by
  intro s L₀ L₁ L₂
  have h₀ : L₀.rank ≤ 12 := L₀.rank_le_height
  have h₁ : L₁.rank ≤ 12 := L₁.rank_le_height
  have h₂ : L₂.rank ≤ 13 := L₂.rank_le_height
  rcases ProfileCheck.mem_allProfiles_or_swap (p := (L₀.rank, L₁.rank, L₂.rank)) h₀ h₁ h₂ with
    h | h
  · rcases ProfileCheck.mem_cover h with h' | h' | h'
    · exact le_tensorRank_genericModifiedCore_of_mem_projectionProfiles s L₀ L₁ L₂ (Or.inl h')
    · exact le_tensorRank_genericModifiedCore_of_mem_tangentProfiles s L₀ L₁ L₂ (Or.inl h')
    · exact hstrip s L₀ L₁ L₂ (Or.inl h')
  · rcases ProfileCheck.mem_cover h with h' | h' | h'
    · exact le_tensorRank_genericModifiedCore_of_mem_projectionProfiles s L₀ L₁ L₂ (Or.inr h')
    · exact le_tensorRank_genericModifiedCore_of_mem_tangentProfiles s L₀ L₁ L₂ (Or.inr h')
    · exact hstrip s L₀ L₁ L₂ (Or.inr h')

/-! ## The swap of the two modes of width `12` -/

/-- The core factors of the generic parameters of side `s` are the generic factors of the label
`s` in the variables `z_{s,i,h,d}`. -/
theorem genericParams_x_eq_modeVarFactors (s : Fin 2) :
    genericParams.x s = modeVarFactors (J := Fin 2) (q := 53) (n := explicitShape.n) ℚ s :=
  rfl

/-- The generic modified core of side `s` with maps `L_0`, `L_1`, `L_2` is the modified sum of
the generic factors of the labels `s` and `opp s` with these maps. -/
theorem genericModifiedCore_eq_modifiedSum (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) GenericField) :
    genericModifiedCore s (L 0) (L 1) (L 2) =
      modifiedSum (modeVarFactors (J := Fin 2) (q := 53) (n := explicitShape.n) ℚ s)
        (modeVarFactors (J := Fin 2) (q := 53) (n := explicitShape.n) ℚ (opp s)) L := by
  have h := Params.modifiedCore_eq_modifiedSum genericParams s (L 0) (L 1) (L 2)
  rw [Params.modeMaps_eta] at h
  exact h

/-- The generic form of assertion 1 up to the sorted strip profiles. Suppose that every generic
modified core of either side whose maps have a rank profile in the list of `1020` strip profiles
has rank at least `27` over the algebraic closure `F` of `ℚ(z)`. Then the generic form of
assertion 1 holds. The profiles obtained from strip profiles by the swap of the first two modes
are covered by the automorphism of `F` that exchanges the variables of these two modes. -/
theorem genericAssertion₁_of_sortedStrips
    (hstrip : ∀ (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
      (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField),
      (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.stripProfiles →
      27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂)) :
    GenericAssertion₁ := by
  refine genericAssertion₁_of_strips fun s L₀ L₁ L₂ h => ?_
  rcases h with h | h
  · exact hstrip s L₀ L₁ L₂ h
  · have key := modifiedSum_modeVarFactors_profile_exchange (K := ℚ) (J := Fin 2) (q := 53)
      (n := explicitShape.n) rfl s (opp s) (P := fun p => p ∈ ProfileCheck.stripProfiles)
      (Q := fun r => 27 ≤ r) (fun L hL =>
        (hstrip s (L 0) (L 1) (L 2) hL).trans_eq
          (congrArg tensorRank (genericModifiedCore_eq_modifiedSum s L)))
      (Params.modeMaps (S := explicitShape) L₀ L₁ L₂) h
    exact key.trans_eq
      (congrArg tensorRank (genericModifiedCore_eq_modifiedSum s
        (Params.modeMaps (S := explicitShape) L₀ L₁ L₂)).symm)

end Explicit

end OpenTanuki.Additivity.ExplicitPair
