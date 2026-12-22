import OpenTanuki.Border.SliceFlattening
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-! Koszul flattenings in every degree. Rows and columns use bases indexed by subsets,
with the first tensor mode acting by exterior multiplication. The pure rank bound is
`(m - 1).choose p`. The slice matrices have integral entries and give natural flattenings. -/

namespace OpenTanuki

open Matrix Module Set.powersetCard

variable {m n k : ℕ}

private def singletonIndex {I : Type*} (i : I) : Set.powersetCard I 1 := ⟨{i}, by simp⟩

private theorem singleton_basis {R I M : Type*} [CommRing R] [LinearOrder I]
    [AddCommGroup M] [Module R M] (b : Basis I R M) (i : I) :
    b.exteriorPower 1 (singletonIndex i) = (exteriorPower.oneEquiv R M).symm (b i) := by
  apply (exteriorPower.oneEquiv R M).injective
  rw [LinearEquiv.apply_symm_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.oneEquiv_ιMulti]
  change b ((Finset.orderEmbOfFin {i} _) 0) = b i
  rw [Finset.orderEmbOfFin_singleton]

/-- The signed coefficient of a wedge basis vector after appending a coordinate vector. -/
def koszulSlices (p : ℕ) (i : Fin m) :
    Matrix (Set.powersetCard (Fin m) p) (Set.powersetCard (Fin m) (p + 1)) ℤ :=
  fun S T =>
    if i ∉ S.val ∧ insert i S.val = T.val then
      ∏ j ∈ S.val, if j < i then 1 else -1
    else 0

private theorem sign_adjoin_singleton {p : ℕ} (S : Set.powersetCard (Fin m) p) (i : Fin m)
    (h : Disjoint S.val (singletonIndex i).val) :
    (permOfDisjoint h).sign = ∏ j ∈ S.val, if j < i then (1 : ℤˣ) else -1 := by
  let U := disjUnion h
  let σ := permOfDisjoint h
  let e := orderIsoOfFin U
  let b : ↥S.val ⊕ ↥(singletonIndex i).val ≃ ↥U.val :=
    Equiv.Finset.disjUnionEquiv S.val (singletonIndex i).val h
  have hl (j : Fin p) : ((orderIsoOfFin U) (σ j.castSucc)).val = ((orderIsoOfFin S) j).val := by
    have hj : σ j.castSucc = e.symm (b (.inl ((orderIsoOfFin S) j))) := by
      simp only [σ, permOfDisjoint, Equiv.trans_apply, finSumFinEquiv_symm_apply_castSucc]
      rfl
    change (e (σ j.castSucc)).val = _
    rw [hj, OrderIso.apply_symm_apply]
    rfl
  have hr : ((orderIsoOfFin U) (σ (Fin.last p))).val = i := by
    have hj : σ (Fin.last p) = e.symm (b (.inr ((orderIsoOfFin (singletonIndex i)) 0))) := by
      simp only [σ, permOfDisjoint, Equiv.trans_apply, finSumFinEquiv_symm_last]
      rfl
    change (e (σ (Fin.last p))).val = _
    rw [hj, OrderIso.apply_symm_apply]
    exact Finset.mem_singleton.mp ((orderIsoOfFin (singletonIndex i)) 0).prop
  have hlt (j k : Fin p) (hjk : j < k) : σ j.castSucc < σ k.castSucc := by
    apply (orderIsoOfFin U).lt_iff_lt.mp
    change ((orderIsoOfFin U) (σ j.castSucc)).val < ((orderIsoOfFin U) (σ k.castSucc)).val
    rw [hl, hl]
    exact (orderIsoOfFin S).strictMono hjk
  change σ.sign = _
  rw [σ.sign_eq_prod_prod_Iio, Fin.prod_univ_castSucc]
  have hone (k : Fin p) :
      (∏ j ∈ Finset.Iio k.castSucc, if σ j < σ k.castSucc then (1 : ℤˣ) else -1) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hj' := Finset.mem_Iio.mp hj
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (hj'.trans k.castSucc_lt_last).ne
    exact ite_eq_left (hlt j k (Fin.castSucc_lt_castSucc_iff.mp hj'))
  simp only [hone, Finset.prod_const_one, one_mul]
  have hI : Finset.Iio (Fin.last p) = Finset.univ.map Fin.castSuccEmb := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Finset.mem_Iio.mp hj).ne
      exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
    · rintro h
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_Iio.mpr k.castSucc_lt_last
  rw [hI, Finset.prod_map]
  have hcompare (j : Fin p) : σ (Fin.castSuccEmb j) < σ (Fin.last p) ↔ ((orderIsoOfFin S) j).val < i := by
    change σ j.castSucc < σ (Fin.last p) ↔ _
    rw [← (orderIsoOfFin U).lt_iff_lt]
    change ((orderIsoOfFin U) (σ j.castSucc)).val < ((orderIsoOfFin U) (σ (Fin.last p))).val ↔ _
    rw [hl, hr]
  simp_rw [hcompare]
  conv_rhs => rw [← Finset.prod_coe_sort]
  exact Equiv.prod_comp (orderIsoOfFin S).toEquiv (fun j : ↥S.val => if j.val < i then (1 : ℤˣ) else -1)

private theorem koszulSlices_eq_sign (p : ℕ) (i : Fin m) (S : Set.powersetCard (Fin m) p)
    (T : Set.powersetCard (Fin m) (p + 1)) :
    koszulSlices p i S T =
      if h : Disjoint S.val (singletonIndex i).val then
        if disjUnion h = T then (↑(permOfDisjoint h).sign : ℤ) else 0
      else 0 := by
  by_cases h : Disjoint S.val (singletonIndex i).val
  · have hi : i ∉ S.val := Finset.disjoint_singleton_right.mp h
    have hU : (disjUnion h).val = insert i S.val := by
      rw [coe_disjUnion, Finset.disjUnion_eq_union, singletonIndex, Finset.union_singleton]
    have he : insert i S.val = T.val ↔ disjUnion h = T := hU ▸ Subtype.val_injective.eq_iff
    rw [koszulSlices, dite_eq_left h]
    by_cases hST : disjUnion h = T
    · rw [ite_eq_left ⟨hi, he.mpr hST⟩, ite_eq_left hST, sign_adjoin_singleton S i h, Units.coe_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    · rw [ite_eq_right (fun hf => hST (he.mp hf.2)), ite_eq_right hST]
  · have hi : i ∈ S.val := not_not.mp (mt Finset.disjoint_singleton_right.mpr h)
    simp [koszulSlices, hi, h]

/-- Right exterior multiplication by a vector on the exterior power of degree `p`. -/
noncomputable def wedgeRight {F M : Type*} [CommRing F] [AddCommGroup M] [Module F M]
    (p : ℕ) (a : M) : ⋀[F]^p M →ₗ[F] ⋀[F]^(p + 1) M :=
  (exteriorPower.wedge F M p 1).flip ((exteriorPower.oneEquiv F M).symm a)

private theorem wedge_basis_of_disjoint {R I M : Type*} [CommRing R] [LinearOrder I]
    [AddCommGroup M] [Module R M] (b : Basis I R M) {p : ℕ}
    (S : Set.powersetCard I p) (i : I) (h : Disjoint S.val (singletonIndex i).val) :
    wedgeRight p (b i) (b.exteriorPower p S) =
      (permOfDisjoint h).sign • b.exteriorPower (p + 1) (disjUnion h) := by
  apply Subtype.ext
  change (b.exteriorPower p S : ExteriorAlgebra R M) *
      ((exteriorPower.oneEquiv R M).symm (b i) : ExteriorAlgebra R M) = _
  rw [← singleton_basis b i]
  simpa only [← ExteriorAlgebra.basis_eq_coe_basis, SetLike.val_smul_of_tower]
    using ExteriorAlgebra.basis_mul_of_disjoint b S (singletonIndex i) h

private theorem wedge_basis_of_not_disjoint {R I M : Type*} [CommRing R] [LinearOrder I]
    [AddCommGroup M] [Module R M] (b : Basis I R M) {p : ℕ}
    (S : Set.powersetCard I p) (i : I) (h : ¬Disjoint S.val (singletonIndex i).val) :
    wedgeRight p (b i) (b.exteriorPower p S) = 0 := by
  change exteriorPower.wedge R M p 1 (b.exteriorPower p S) ((exteriorPower.oneEquiv R M).symm (b i)) = 0
  rw [← singleton_basis b i]
  exact exteriorPower.wedge_apply_of_not_disjoint b h

/-- The integer Koszul slices give the exterior-multiplication matrix in the coordinate basis. -/
theorem wedgeRight_coord {R : Type*} [CommRing R] (p : ℕ) (a : Vec m R)
    (S : Set.powersetCard (Fin m) p) (T : Set.powersetCard (Fin m) (p + 1)) :
    ((Pi.basisFun R (Fin m)).exteriorPower (p + 1)).coord T
      (wedgeRight p a (((Pi.basisFun R (Fin m)).exteriorPower p) S)) =
      Tensor.sliceMatrix (fun i => (koszulSlices p i).map (Int.castRingHom R)) a S T := by
  let b := Pi.basisFun R (Fin m)
  let L := ((b.exteriorPower (p + 1)).coord T).comp
    ((exteriorPower.wedge R (Vec m R) p 1 (b.exteriorPower p S)).comp
      (exteriorPower.oneEquiv R (Vec m R)).symm.toLinearMap)
  have hL (i : Fin m) : L (b i) = (koszulSlices p i S T : R) := by
    change (b.exteriorPower (p + 1)).coord T (wedgeRight p (b i) (b.exteriorPower p S)) = _
    rw [koszulSlices_eq_sign]
    by_cases h : Disjoint S.val (singletonIndex i).val
    · rw [wedge_basis_of_disjoint b S i h]
      have hc := Int.units_eq_one_or (permOfDisjoint h).sign
      rcases hc with hc | hc
      · rw [hc, one_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
        simp [h, hc]
      · rw [hc, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, map_neg,
          Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
        by_cases hST : disjUnion h = T <;> simp [h, hc, hST]
    · rw [wedge_basis_of_not_disjoint b S i h, map_zero]
      simp [h]
  change L a = ∑ i, (koszulSlices p i S T : R) * a i
  have ha : (∑ i, a i • b i) = a := by
    simpa only [b, ← Basis.equivFun_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using b.sum_repr a
  conv_lhs => rw [← ha]
  simp only [map_sum, map_smul, hL, smul_eq_mul, mul_comm]

private theorem finrank_range_wedgeRight_le {F : Type*} [Field F] (p : ℕ) (a : Vec m F) :
    finrank F (LinearMap.range (wedgeRight (F := F) p a)) ≤ (m - 1).choose p := by
  classical
  by_cases ha : a = 0
  · subst a
    have hz : wedgeRight (F := F) p (0 : Vec m F) = 0 := by
      ext x
      simp [wedgeRight]
    rw [hz, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le _
  · have hs : LinearIndepOn F id ({a} : Set (Vec m F)) := (linearIndepOn_singleton_iff (R := F)).mpr ha
    let I := ↥(hs.extend (Set.subset_univ _))
    let b : Basis I F (Vec m F) := Basis.extend hs
    let : Finite I := Module.Finite.finite_basis b
    let : Fintype I := Fintype.ofFinite I
    let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
    let i₀ : I := ⟨a, hs.subset_extend (Set.subset_univ _) (by simp)⟩
    have hb : b i₀ = a := Basis.extend_apply_self hs i₀
    let W := wedgeRight (F := F) p a
    let J := {S : Set.powersetCard I p // i₀ ∉ S.val}
    let f (S : J) := W (b.exteriorPower p S.val)
    have hr : LinearMap.range W ≤ Submodule.span F (Set.range f) := by
      rw [LinearMap.range_eq_map, ← (b.exteriorPower p).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨S, rfl⟩, rfl⟩
      by_cases hS : i₀ ∈ S.val
      · have hh : ¬Disjoint S.val (singletonIndex i₀).val := by simpa [singletonIndex] using hS
        have hz := wedge_basis_of_not_disjoint b S i₀ hh
        rw [hb] at hz
        rw [show W (b.exteriorPower p S) = 0 from hz]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩
    let s : Finset I := Finset.univ.erase i₀
    let e (S : J) : ↥(s.powersetCard p) :=
      ⟨S.val.val, Finset.mem_powersetCard.mpr ⟨by
        intro i hi
        exact Finset.mem_erase.mpr ⟨fun h => S.prop (h ▸ hi), Finset.mem_univ _⟩, S.val.prop⟩⟩
    have he : Function.Injective e := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun u : ↥(s.powersetCard p) => u.val) h))
    have hI : Fintype.card I = m := by rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
    calc
      finrank F (LinearMap.range W) ≤ finrank F (Submodule.span F (Set.range f)) := Submodule.finrank_mono hr
      _ ≤ Fintype.card J := finrank_range_le_card f
      _ ≤ Fintype.card ↥(s.powersetCard p) := Fintype.card_le_of_injective e he
      _ = (m - 1).choose p := by
        rw [Fintype.card_coe, Finset.card_powersetCard]
        simp [s, hI]

private theorem koszul_slice_rank_le (F : Type*) [Field F] (p : ℕ) (a : Vec m F) :
    (Tensor.sliceMatrix (fun i => (koszulSlices p i).map (Int.castRingHom F)) a).rank ≤ (m - 1).choose p := by
  let b := Pi.basisFun F (Fin m)
  let M := Tensor.sliceMatrix (fun i => (koszulSlices p i).map (Int.castRingHom F)) a
  have he : M.transpose = LinearMap.toMatrix (b.exteriorPower p) (b.exteriorPower (p + 1)) (wedgeRight p a) := by
    funext T S
    simpa only [LinearMap.toMatrix_apply, Basis.coord_apply, M, Matrix.transpose_apply, b] using
      (wedgeRight_coord p a S T).symm
  rw [← Matrix.rank_transpose, he, Matrix.rank_eq_finrank_range_toLin _ (b.exteriorPower (p + 1)) (b.exteriorPower p),
    Matrix.toLin_toMatrix]
  exact finrank_range_wedgeRight_le p a

universe u

namespace NaturalFlattening

/-- The degree-`p` Koszul flattening of the first mode. -/
noncomputable def koszulDegreeFirst (p : ℕ) :
    NaturalFlattening.{u} m n k (Set.powersetCard (Fin m) p × Fin n)
      (Set.powersetCard (Fin m) (p + 1) × Fin k) ((m - 1).choose p) :=
  ofSlices (koszulSlices p) _ fun F _ a => koszul_slice_rank_le F p a

/-- The degree-`p` Koszul flattening of the second mode. -/
noncomputable def koszulDegreeSecond (p : ℕ) :
    NaturalFlattening.{u} m n k (Set.powersetCard (Fin n) p × Fin k)
      (Set.powersetCard (Fin n) (p + 1) × Fin m) ((n - 1).choose p) :=
  (koszulDegreeFirst p).compCycle

/-- The degree-`p` Koszul flattening of the third mode. -/
noncomputable def koszulDegreeThird (p : ℕ) :
    NaturalFlattening.{u} m n k (Set.powersetCard (Fin k) p × Fin m)
      (Set.powersetCard (Fin k) (p + 1) × Fin n) ((k - 1).choose p) :=
  (koszulDegreeFirst p).compCycle.compCycle

end NaturalFlattening

end OpenTanuki
