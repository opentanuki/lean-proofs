import Catalogue.AffineGeneralLinearGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesAffine
import Catalogue.Properties.Support.GroupFamiliesMatrices
import Catalogue.Properties.GeneralLinearGroupsOverFiniteFields

/-! The properties of the affine general linear groups `AGL_n(q)` of the maps `x ↦ Ax + b` of
`𝔽_q^n` that the record O000738 asserts: `AGL_n(q)` is solvable for `n = 1` and for `n = 2` with
`q ≤ 3`, not solvable for `n ≥ 3`, neither abelian nor simple for `n ≥ 2`, not perfect for `n ≤ 2`,
and perfect for `n ≥ 3` and `q = 2`. In Lean `AGL_n(K)` is the group of the matrices `[[A, b], [0, 1]]` over a
field `K`, the points of the framework's affine extension of `GL_n`, which is the affine group
`affineSubgroup ⊤` of the support module: the translations form the kernel of the linear part
`[[A, b], [0, 1]] ↦ A`, and the matrices `[[A, 0], [0, 1]]` form a copy of `GL_n(K)`. -/

namespace Catalogue.AffineGeneralLinearGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesAffine
  Catalogue.Properties.GroupFamiliesMatrices OpenTanuki.AlgebraicGroups.MatrixAlgGroup

variable (n : ℕ) (K : Type) [Field K]

/-- The group `AGL_n(K)` is the affine group of `GL_n(K)`. -/
noncomputable def equivAffineSubgroup :
    AffineGeneralLinearGroupsOverFiniteFields n K ≃* affineSubgroup (⊤ : Subgroup (GL (Fin n) K)) :=
  MulEquiv.subgroupCongr (points_affine_generalLinear_eq (S := K) (n := n))

/-- The group `AGL_1(K)` is solvable: the translations form an abelian normal subgroup with the
abelian quotient `K^×`. -/
theorem isSolvableGroup_one : IsSolvableGroup (AffineGeneralLinearGroupsOverFiniteFields 1 K) :=
  (isSolvableGroup_congr (equivAffineSubgroup 1 K)).2 (GroupFamiliesAffine.isSolvableGroup_one ⊤)

/-- The matrices `[[A, 0], [0, 1]]` and `[[B, 0], [0, 1]]` commute exactly when `A` and `B` do. -/
theorem dil_mul_ne {a b : GL (Fin n) K} (h : a * b ≠ b * a) :
    dil ⊤ a (Subgroup.mem_top a) * dil ⊤ b (Subgroup.mem_top b) ≠
      dil ⊤ b (Subgroup.mem_top b) * dil ⊤ a (Subgroup.mem_top a) := by
  intro e
  apply h
  have := congrArg (lin ⊤) e
  rw [map_mul, map_mul] at this
  have hl : ∀ c : GL (Fin n) K, lin ⊤ (dil ⊤ c (Subgroup.mem_top c)) = c := fun c =>
    Units.ext (by rw [lin_val, dil_val, block_affineMatrix])
  rwa [hl, hl] at this

/-- Let `n ≥ 2`. Then `AGL_n(K)` is not abelian, since it contains `GL_n(K)`. -/
theorem not_isCommutative (hn : 2 ≤ n) : ¬ IsCommutative (AffineGeneralLinearGroupsOverFiniteFields n K) := by
  rw [isCommutative_congr (equivAffineSubgroup n K)]
  exact not_isCommutative_of_mul_ne (dil_mul_ne n K
    (transvectionGL_mul_ne (K := K) (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff])))

/-- Let `n ≥ 2`. Then `AGL_n(K)` is not simple: the translations form a proper nontrivial normal
subgroup. -/
theorem not_isSimpleGroup (hn2 : 2 ≤ n) :
    ¬ IsSimpleGroup (AffineGeneralLinearGroupsOverFiniteFields n K) := by
  rw [isSimpleGroup_congr (equivAffineSubgroup n K)]
  refine GroupFamiliesAffine.not_isSimpleGroup ⊤ (by omega)
    (transvectionGL (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff]) 1)
    (Subgroup.mem_top _) (fun h => ?_)
  have := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K) ⟨0, by omega⟩ ⟨1, by omega⟩) h
  simp [transvection_apply, Fin.ext_iff] at this

/-- The embedding `A ↦ [[A, 0], [0, 1]]` of `GL_n(K)` into the affine group of `GL_n(K)`. -/
def dilHom : GL (Fin n) K →* affineSubgroup (⊤ : Subgroup (GL (Fin n) K)) where
  toFun b := dil ⊤ b (Subgroup.mem_top b)
  map_one' := Subtype.ext (Units.ext (by simp [dil_val, affineMatrix_one]))
  map_mul' a b := Subtype.ext (Units.ext (by
    simp [dil_val, affineMatrix_mul, Matrix.mulVec_zero]))

/-- The linear part of `[[A, 0], [0, 1]]` is `A`, so the embedding of `GL_n(K)` is injective. -/
theorem lin_dilHom (b : GL (Fin n) K) : lin ⊤ (dilHom n K b) = b :=
  Units.ext (by rw [lin_val]; exact block_affineMatrix _ _)

/-- Let `K` be a finite field with at most three elements. Then `AGL_2(K)` is solvable: the
translations are abelian and the quotient `GL_2(K)` is solvable. -/
theorem isSolvableGroup_two [Fintype K] (hK : Fintype.card K ≤ 3) :
    IsSolvableGroup (AffineGeneralLinearGroupsOverFiniteFields 2 K) := by
  rw [isSolvableGroup_congr (equivAffineSubgroup 2 K)]
  refine GroupFamiliesAffine.isSolvableGroup ⊤ ?_
  exact (isSolvableGroup_congr Subgroup.topEquiv).2
    (GeneralLinearGroupsOverFiniteFields.isSolvableGroup_two K hK)

/-- Let `n ≥ 3`. Then `AGL_n(K)` is not solvable, since it contains `GL_n(K)`. -/
theorem not_isSolvableGroup (hn : 3 ≤ n) :
    ¬ IsSolvableGroup (AffineGeneralLinearGroupsOverFiniteFields n K) := by
  rw [isSolvableGroup_congr (equivAffineSubgroup n K)]
  exact fun h => GeneralLinearGroupsOverFiniteFields.not_isSolvableGroup n K hn
    (IsSolvableGroup.of_injective (dilHom n K)
      (fun a b e => by rw [← lin_dilHom n K a, ← lin_dilHom n K b, e]) h)

/-- Let `n ≤ 2` with `n ≥ 1`, and let `K` be a finite field. Then `AGL_n(K)` is not perfect: for
`n = 1` it is solvable and nontrivial, and for `n = 2` it maps onto `GL_2(K)`, which is not
perfect. -/
theorem not_isPerfectGroup [Fintype K] [DecidableEq K] (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ¬ IsPerfectGroup (AffineGeneralLinearGroupsOverFiniteFields n K) := by
  rw [isPerfectGroup_congr (equivAffineSubgroup n K)]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have : Nontrivial (affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) :=
      ⟨⟨GroupFamiliesAffine.trans ⊤ (fun _ => 1), 1, fun h => by
        rw [← GroupFamiliesAffine.trans_zero ⊤] at h
        have := congrFun (GroupFamiliesAffine.trans_injective ⊤ h) 0
        simp at this⟩⟩
    exact not_isPerfectGroup_of_isSolvableGroup (GroupFamiliesAffine.isSolvableGroup_one ⊤)
  · obtain rfl : n = 2 := by omega
    intro hp
    have : Group.IsPerfect (affineSubgroup (⊤ : Subgroup (GL (Fin 2) K))) := hp
    apply GeneralLinearGroupsOverFiniteFields.not_isPerfectGroup_two K
    exact Group.IsPerfect.ofSurjective (f := lin ⊤) fun b => ⟨dilHom 2 K b, lin_dilHom 2 K b⟩

/-- Every element `[[A, v], [0, 1]]` of the affine group of `GL_n(K)` is the product of the
translation by `v` and `[[A, 0], [0, 1]]`. -/
theorem eq_trans_mul_dil (g : affineSubgroup (⊤ : Subgroup (GL (Fin n) K))) :
    ∃ v b, g = GroupFamiliesAffine.trans ⊤ v * dilHom n K b := by
  obtain ⟨b, -, v, hv⟩ := g.2
  refine ⟨v, b, Subtype.ext (Units.ext ?_)⟩
  simp [hv, dilHom, dil_val, affineMatrix_mul]

/-- Let `n ≥ 3` and let `K` be a field with two elements. Then `AGL_n(K)` is perfect: `GL_n(K)` is
perfect, and the translation by `e_i` is the commutator of the translation by `e_j` and the
transvection `1 + e_{ij}`, since `e_j - (e_j + e_i) = e_i` in characteristic two. -/
theorem isPerfectGroup_of_card_two [Fintype K] [DecidableEq K] (hn : 3 ≤ n)
    (hK : Fintype.card K = 2) : IsPerfectGroup (AffineGeneralLinearGroupsOverFiniteFields n K) := by
  rw [isPerfectGroup_congr (equivAffineSubgroup n K)]
  have hchar : (2 : K) = 0 := by
    have : CharP K 2 := by
      have := ZMod.ringEquivOfPrime K Nat.prime_two hK
      exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by
        have h := Nat.cast_card_eq_zero K; rwa [hK] at h)
    exact_mod_cast CharP.cast_eq_zero K 2
  have hGL : Group.IsPerfect (GL (Fin n) K) :=
    GeneralLinearGroupsOverFiniteFields.isPerfectGroup_of_card_two n K hn hK
  have hdil : ∀ b, dilHom n K b ∈ commutator (affineSubgroup (⊤ : Subgroup (GL (Fin n) K))) := by
    intro b
    have hb : b ∈ commutator (GL (Fin n) K) := by rw [hGL.commutator_eq_top]; exact Subgroup.mem_top b
    have := Subgroup.map_le_iff_le_comap.1 (le_of_eq (Subgroup.map_commutator ⊤ ⊤ (dilHom n K)))
    have hmap : Subgroup.map (dilHom n K) (commutator (GL (Fin n) K)) ≤ commutator _ := by
      rw [commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hmap ⟨b, hb, rfl⟩
  have htrans_single : ∀ i : Fin n,
      GroupFamiliesAffine.trans ⊤ (Pi.single i 1) ∈ commutator (affineSubgroup (⊤ : Subgroup (GL (Fin n) K))) := by
    intro i
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h : (i : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
      · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    have key := commutator_trans_dil ⊤ (Pi.single j (1 : K)) (transvectionGL i j hji.symm (1 : K))
      (Subgroup.mem_top _)
    have hv : (Pi.single j (1 : K) : Fin n → K) -
        Matrix.mulVec (transvectionGL i j hji.symm (1 : K)).val (Pi.single j 1) = Pi.single i 1 := by
      funext k
      simp only [transvectionGL_val, Pi.sub_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
      simp only [Pi.single_eq_same, mul_one, transvection_apply]
      by_cases hk : k = i
      · subst hk
        simp [hji.symm]
        linear_combination -hchar
      · by_cases hkj : k = j
        · subst hkj; simp [hk, Ne.symm hk]
        · simp [hk, hkj, Ne.symm hk]
    rw [hv] at key
    rw [← key]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have htrans : ∀ v, GroupFamiliesAffine.trans ⊤ v ∈ commutator (affineSubgroup (⊤ : Subgroup (GL (Fin n) K))) := by
    intro v
    have hv : v = ∑ i, v i • Pi.single i (1 : K) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have : ∀ s : Finset (Fin n), GroupFamiliesAffine.trans ⊤ (∑ i ∈ s, v i • Pi.single i (1 : K)) ∈
        commutator (affineSubgroup (⊤ : Subgroup (GL (Fin n) K))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, GroupFamiliesAffine.trans_zero]; exact Subgroup.one_mem _
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ← GroupFamiliesAffine.trans_mul]
        refine Subgroup.mul_mem _ ?_ ih
        have h01 : ∀ c : K, c = 0 ∨ c = 1 := by
          intro c
          by_cases h : c = 0
          · exact Or.inl h
          · right
            have : Subsingleton Kˣ := by
              rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_units, hK]
            exact congrArg Units.val (Subsingleton.elim (Units.mk0 c h) 1)
        rcases h01 (v a) with h | h
        · rw [h, zero_smul, GroupFamiliesAffine.trans_zero]; exact Subgroup.one_mem _
        · rw [h, one_smul]; exact htrans_single a
    rw [hv]; exact this _
  refine ⟨eq_top_iff.2 fun g _ => ?_⟩
  obtain ⟨v, b, rfl⟩ := eq_trans_mul_dil n K g
  exact Subgroup.mul_mem _ (htrans v) (hdil b)

end Catalogue.AffineGeneralLinearGroupsOverFiniteFields
