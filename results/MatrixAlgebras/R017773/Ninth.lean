import MatrixAlgebras.R017773.Internal

/-!
The ninth label. If a plane has at least nine labels, retaining any
nine of them already gives a three-dimensional family of tests. If a
column is in the common kernel of these tests, then it is also killed
by every V factor on the retained labels.
-/
namespace MatrixAlgebras.R017773.Ninth

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups
open MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {I : Support r}
variable {l : Vec 3 K} {C : Mat K}

/-- Outside evaluations are detected by the nonbasis labels on tests
having image in the given plane. -/
theorem outside_zero (E : Evaluations d l) (hc : l ᵥ* C = 0)
    (zero : ∀ i ∈ outside d l \ E.Z, gamma d i C = 0) :
    ∀ i ∈ outside d l, gamma d i C = 0 := by
  intro i hi
  by_cases hz : i ∈ E.Z
  · obtain ⟨B, hb, away⟩ := dual E i hz
    obtain ⟨z, hn⟩ := (mem_outside d).mp hi
    have eq := evaluated d l z B C
    rw [sum_eq_single_of_mem i hi, hb, mul_one, hc] at eq
    · simp at eq
      exact eq.resolve_left hn
    · intro k hk ki
      by_cases h : k ∈ E.Z
      · rw [away k h ki, mul_zero, zero_mul]
      rw [zero k (mem_sdiff.mpr ⟨hk,h⟩),mul_zero]
  exact zero i (mem_sdiff.mpr ⟨hi,hz⟩)

theorem three (size : r ≤ 21) (hl : l ≠ 0)
    (hi : I.card = 9) (sub : I ⊆ labels d l) : Large d I := by
  intro p q x y
  obtain ⟨E⟩ := evaluations d hl
  let J := (outside d l \ E.Z) ∪ (labels d l \ I)
  have few : J.card ≤ 3 := by
    have bound := card_union_le (outside d l \ E.Z) (labels d l \ I)
    rw [card_sdiff_of_subset E.sub, card_sdiff_of_subset sub, hi, E.size] at bound
    have l1 := card_le_card sub
    have l2 := card_le_card E.sub
    rw [hi] at l1
    rw [E.size] at l2
    have total : (outside d l).card + (labels d l).card = r := by
      simp [outside]
    unfold J
    omega
  let f : (Fin 3 ⊕ Fin r) ⊕ Bool → Mat K →ₗ[K] K :=
    Sum.elim (Sum.elim (imageForm l) (gammaForm d))
      (fun z => if z then entry p x else entry q y)
  by_contra none
  have det (M : Mat K) (hz : ∀ i ∈ (univ.disjSum J).disjSum univ, f i M = 0) : M = 0 := by
    by_contra hm
    have lm : l ᵥ* M = 0 := funext fun i =>
      hz (.inl (.inl i)) (by simp)
    have zj : ∀ i ∈ J, gamma d i M = 0 := fun i iJ =>
      hz (.inl (.inr i)) (by simp [iJ])
    have supp : Supported d I M := by
      intro i ni
      by_cases il : i ∈ labels d l
      · exact zj i (mem_union_right _ (mem_sdiff.mpr ⟨il,ni⟩))
      exact outside_zero E lm (fun j hj => zj j (mem_union_left _ hj)) i (mem_compl.mpr il)
    exact none ⟨M,hm,supp,hz (.inr true) (by simp),hz (.inr false) (by simp)⟩
  obtain ⟨_, incl, count, _⟩ := exists_eval_basis_in _ f det
  have ge := card_le_card incl
  rw [count, card_disjSum, card_disjSum] at ge
  simp [Mat, Module.finrank_matrix] at ge
  omega

/-- Removing one V component along a common right-kernel vector does
not change the restricted product. -/
theorem remove {x : Vec 3 K} {i : Fin r} (hi : i ∈ I) (size : I.card = 9)
    (miss : ∀ C, Supported d I C → C *ᵥ x = 0)
    (active : V d i *ᵥ x ≠ 0) : Nonempty (Model d I) := by
  obtain ⟨j,hj⟩ := nonzero_coord active
  let y : Vec 3 K := Pi.single j 1
  let D := vecMulVec x y
  have hn : beta d D i ≠ 0 := by
    rw [show D = vecMulVec x y from rfl, eval_row, ← dotProduct_mulVec]
    simpa [y,single_dotProduct] using hj
  let adjust (B : Mat K) := B - (beta d B i / beta d D i) • D
  have atLabel (B : Mat K) : beta d (adjust B) i = 0 := by
    change betaForm d i (B - (beta d B i / beta d D i) • D) = 0
    rw [map_sub, map_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  let coeff (k : Fin r) := betaForm d k - (beta d D k / beta d D i) • betaForm d i
  have evaluates (k : Fin r) (B : Mat K) : coeff k B = beta d (adjust B) k := by
    unfold adjust
    change coeff k B = betaForm d k _
    rw [map_sub,map_smul]
    change beta d B k - (beta d D k / beta d D i) * beta d B i =
      beta d B k - (beta d B i / beta d D i) * beta d D k
    ring
  refine ⟨⟨I.erase i, by rw [card_erase_of_mem hi,size], coeff, ?_⟩⟩
  intro M hm p z B
  simp_rw [evaluates]
  rw [sum_erase_eq_sub hi, atLabel, mul_zero, zero_mul, sub_zero, pair hm]
  rw [show adjust B = B - _ from rfl, sub_mulVec, smul_mulVec,
    show D = vecMulVec x y from rfl, outer_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    miss M hm, smul_zero, smul_zero, sub_zero]

theorem right_kernel (size : r ≤ 21) (hl : l ≠ 0) (many : 9 ≤ (labels d l).card)
    {x : Vec 3 K} (hx : x ≠ 0) (miss : ∀ C, Supported d (labels d l) C → C *ᵥ x = 0) :
    ∀ i ∈ labels d l, V d i *ᵥ x = 0 := by
  intro i hi
  by_contra hn
  obtain ⟨J,sub,n⟩ := exists_subset_card_eq (s := (labels d l).erase i) (n := 8)
    (by rw [card_erase_of_mem hi]; omega)
  have ni : i ∉ J := fun h => (mem_erase.mp (sub h)).1 rfl
  have incl : insert i J ⊆ labels d l := insert_subset hi (sub.trans (erase_subset _ _))
  have count : (insert i J).card = 9 := by rw [card_insert_of_notMem ni, n]
  have kernel : ∀ C, Supported d (insert i J) C → C *ᵥ x = 0 :=
    fun C hc => miss C fun k hk => hc k fun h => hk (incl h)
  obtain ⟨P⟩ := remove (mem_insert_self _ _) count kernel hn
  exact not_large_of_model P hx kernel incl hl (three size hl count incl)

variable {x : Vec 3 K} {j : Fin r} {E : Evaluations d l}

/-- Some circuit test detects each functional nonzero on the target
plane. Subtraction of a circuit removes one nonbasis coordinate. -/
theorem find_circuit (budget : Budget d l) (E : Evaluations d l)
    (p : Vec 3 K) (miss : ∀ C, Supported d (labels d l) C → p ⬝ᵥ (C *ᵥ x) = 0)
    (M : Mat K) (hm : l ᵥ* M = 0) (active : p ⬝ᵥ (M *ᵥ x) ≠ 0) :
    ∃ j C, Circuit E j C ∧ p ⬝ᵥ (C *ᵥ x) ≠ 0 := by
  classical
  suffices ∀ S : Support r, S ⊆ outside d l \ E.Z →
      (∀ i ∈ outside d l \ E.Z, i ∉ S → gamma d i M = 0) →
      ∃ j C, Circuit E j C ∧ p ⬝ᵥ (C *ᵥ x) ≠ 0 from
    this _ (Subset.refl _) (fun _ hi ni => (ni hi).elim)
  intro S
  induction S using Finset.induction_on generalizing M with
  | empty =>
    intro _ zero
    have away := outside_zero E hm (fun i hi => zero i hi (notMem_empty _))
    have inS : Supported d (labels d l) M := fun i hi => away i (mem_compl.mpr hi)
    exact (active (miss M inS)).elim
  | @insert i S ni ih =>
    intro sub zero
    obtain ⟨his, hs⟩ := insert_subset_iff.mp sub
    obtain ⟨C,hc⟩ := circuit E budget his
    by_cases nz : p ⬝ᵥ (C *ᵥ x) = 0
    · let t := gamma d i M / gamma d i C
      refine ih (M - t • C) ?_ ?_ hs ?_
      · rw [vecMul_sub, vecMul_smul, hm, hc.plane, smul_zero, sub_self]
      · rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, nz, smul_zero, sub_zero]
        exact active
      · intro k hk nk
        change gammaForm d k (M - t • C) = 0
        rw [map_sub, map_smul]
        change gamma d k M - t * gamma d k C = 0
        by_cases ki : k = i
        · subst k
          exact sub_eq_zero.mpr (div_mul_cancel₀ _ (added_ne_zero E hc)).symm
        rw [zero k hk (by simp [ki,nk]), hc.support k hk ki, mul_zero, sub_zero]
    exact ⟨i,C,hc,nz⟩

theorem test_at {v p : Vec 3 K} (hx : x ≠ 0) (lv : l ⬝ᵥ v = 0) (pv : p ⬝ᵥ v ≠ 0) :
    ∃ M : Mat K, l ᵥ* M = 0 ∧ p ⬝ᵥ (M *ᵥ x) ≠ 0 := by
  obtain ⟨i, hi⟩ := nonzero_coord hx
  refine ⟨vecMulVec v (Pi.single i 1), ?_, ?_⟩
  · rw [vecMul_vecMulVec, lv, zero_smul]
  · rw [outer_mulVec, dotProduct_smul, single_dotProduct, one_mul, smul_eq_mul]
    exact mul_ne_zero hi pv

theorem separate_rows {u v : Vec 3 K} (hu : u ≠ 0) (hv : v ∉ K ∙ u) :
    ∃ p : Vec 3 K, p ⬝ᵥ u = 0 ∧ p ⬝ᵥ v ≠ 0 := by
  obtain ⟨i,hi⟩ := nonzero_coord hu
  by_contra! no
  apply hv
  refine Submodule.mem_span_singleton.mpr ⟨v i / u i, ?_⟩
  funext j
  have hh := no (Pi.single j (u i) - Pi.single i (u j))
    (by rw [sub_dotProduct,single_dotProduct,single_dotProduct,mul_comm,sub_self])
  rw [sub_dotProduct,single_dotProduct,single_dotProduct,sub_eq_zero] at hh
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi]
  exact (mul_comm _ _).trans (hh.symm.trans (mul_comm _ _))

/-- Two circuit columns with independent values at the common kernel
vector. -/
theorem two_circuits (budget : Budget d l) (E : Evaluations d l)
    (hl : l ≠ 0) (hx : x ≠ 0)
    (miss : ∀ C, Supported d (labels d l) C → C *ᵥ x = 0) :
    ∃ j k M N, ∃ p q : Vec 3 K, Circuit E j M ∧ Circuit E k N ∧
      p ⬝ᵥ (M *ᵥ x) ≠ 0 ∧ p ⬝ᵥ (N *ᵥ x) = 0 ∧
      q ⬝ᵥ (M *ᵥ x) = 0 ∧ q ⬝ᵥ (N *ᵥ x) ≠ 0 := by
  obtain ⟨u,hu,lu,_⟩ := common_kernel (Placement.row l) 0
  obtain ⟨i,hi⟩ := nonzero_coord hu
  have pu : Pi.single i (1 : K) ⬝ᵥ u ≠ 0 := by simpa [single_dotProduct] using hi
  obtain ⟨D,hd,da⟩ := test_at hx lu pu
  obtain ⟨j,M,hM,hp⟩ := find_circuit budget E _ (fun C h => by rw [miss C h,dotProduct_zero]) D hd da
  obtain ⟨r,hr⟩ := nonzero_coord hl
  obtain ⟨q,hq,qm,qr⟩ := common_kernel (Placement.row (M *ᵥ x)) (Placement.row (Pi.single r 1))
  have nq : q ∉ K ∙ l := by
    intro mem
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp mem
    rw [Placement.row_apply,single_dotProduct,one_mul,Pi.smul_apply,smul_eq_mul] at qr
    exact hq (by rw [(mul_eq_zero.mp qr).resolve_right hr,zero_smul])
  obtain ⟨w,wl,wq⟩ := separate_rows hl nq
  rw [dotProduct_comm] at wl wq
  obtain ⟨D',hd',da'⟩ := test_at hx wl wq
  obtain ⟨k,N,hN,qn⟩ := find_circuit budget E q (fun C h => by rw [miss C h,dotProduct_zero]) D' hd' da'
  have qm' : q ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_comm]; exact qm
  have nn : N *ᵥ x ≠ 0 := fun h => qn (by rw [h,dotProduct_zero])
  have out : M *ᵥ x ∉ K ∙ (N *ᵥ x) := by
    intro mem
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
    rw [← ha,dotProduct_smul,smul_eq_mul] at qm'
    rw [← ha,(mul_eq_zero.mp qm').resolve_right qn,zero_smul,dotProduct_zero] at hp
    exact hp rfl
  obtain ⟨p,pn,pm⟩ := separate_rows nn out
  exact ⟨j,k,M,N,p,q,hM,hN,pm,pn,qm',qn⟩

end
end MatrixAlgebras.R017773.Ninth
