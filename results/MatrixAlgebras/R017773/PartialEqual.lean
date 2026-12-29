import MatrixAlgebras.R017773.PartialGeneric
/-!
Equality of the first conductor and the physical test dimension
localizes tests to single projected directions. All such directions
would have to be exceptional, exhausting too many labels.
-/
namespace MatrixAlgebras.R017773.Rect.Model
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence
set_option Elab.async false
noncomputable section
variable {K ι T : Type*} [Field K] [Fintype ι]
variable [AddCommGroup T] [Module K T]
variable (P : Model K ι T 3)

namespace Projection
variable {P} (Q : P.Projection)

lemma clean_p (i : P.active) : Q.p i ≠ 0 :=
  fun h => (show Q.u ⬝ᵥ Q.p i ≠ 0 from Q.clean i) (by rw [h,dotProduct_zero])

lemma mix_formula (h : (Q.mix Q.u).range = Q.E)
    {C : T} (hc : C ∈ Q.E) (u : Vec 2 K) :
    ∃ D ∈ Q.E, ∀ i : P.active, P.γ i.val D =
      (u ⬝ᵥ Q.p i) * (P.γ i.val C / (Q.u ⬝ᵥ Q.p i)) := by
  rw [← h] at hc
  obtain ⟨f,rfl⟩ := hc
  refine ⟨_,Q.mix_mem u f,fun i => ?_⟩
  change P.γ i.val (∑ a, u a • f.val a) = (∑ a, u a * Q.p i a) * Q.coeff f i
  rw [map_sum,sum_mul]
  exact sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,mul_assoc,Q.coeff_eq]

lemma localize (h : (Q.mix Q.u).range = Q.E)
    {C : T} (hc : C ∈ Q.E) {i : P.active} (ni : P.γ i.val C ≠ 0) :
    ∃ D : T, D ≠ 0 ∧ ∀ j : P.active, P.γ j.val D ≠ 0 → Q.p j ∈ K ∙ Q.p i := by
  classical
  let S := univ.filter fun I : Finset ↥P.active => ∃ D ∈ Q.E, P.γ i.val D ≠ 0 ∧ P.On I D
  have ns : S.Nonempty := ⟨univ,mem_filter.mpr
    ⟨mem_univ _,C,hc,ni,fun i hi => (hi (mem_univ _)).elim⟩⟩
  obtain ⟨I,hi,min⟩ := exists_min_image S Finset.card ns
  obtain ⟨D,hd,ne,onD⟩ := (mem_filter.mp hi).2
  refine ⟨D,fun eq => ne (by rw [eq,map_zero]),fun j nj => ?_⟩
  by_contra hn
  have n : opp (Q.p j) ⬝ᵥ Q.p i ≠ 0 := by
    intro e
    apply hn
    apply opp_line (Q.clean_p i)
    simp [opp,dotProduct,Fin.sum_univ_two] at e ⊢
    linear_combination -e
  obtain ⟨Y,hy,he⟩ := Q.mix_formula h hd (opp (Q.p j))
  have mem : I.erase j ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,Y,hy,?_,?_⟩
    · rw [he]
      exact mul_ne_zero n (div_ne_zero ne (Q.clean i))
    · intro l hl
      rw [he]
      by_cases eq : l = j
      · rw [eq,opp_dot,zero_mul]
      · rw [onD l (fun h0 => hl (mem_erase.mpr ⟨eq,h0⟩)),zero_div,mul_zero]
  have ji : j ∈ I := by_contra fun hj => nj (onD j hj)
  exact (card_erase_lt_of_mem ji).not_ge (min _ mem)

lemma projected_kill {C : T} {u : Vec 2 K}
    (h : ∀ i : P.active, P.γ i.val C ≠ 0 → u ⬝ᵥ Q.p i = 0) :
    u ᵥ* P.test C = 0 := by
  obtain ⟨k,hk⟩ := nonzero_coord Q.hv
  funext j
  have e := P.contraction u Q.v (unit K k j) C
  rw [unit,outer,single_dotProduct,one_mul,dotProduct_smul,dotProduct_single,mul_one,
    smul_eq_mul,sum_eq_zero] at e
  · exact (mul_eq_zero.mp e.symm).resolve_left hk
  · intro i _
    by_cases hi : P.γ i.val C ≠ 0
    · rw [rowU,← Matrix.dotProduct_mulVec,show u ⬝ᵥ (P.U i.val *ᵥ Q.v) = 0 from h i hi,
        zero_mul,zero_mul]
    · rw [not_ne_iff.mp hi,mul_zero]

lemma shape {C : T} {a : Vec 2 K} (ha : a ≠ 0)
    (h : ∀ i : P.active, P.γ i.val C ≠ 0 → Q.p i ∈ K ∙ a) :
    ∃ s, P.test C = vecMulVec a s := by
  have eq : opp a ᵥ* P.test C = 0 := Q.projected_kill fun i hi => by
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (h i hi)
    rw [← ht,dotProduct_smul,opp_dot,smul_zero]
  choose s hs using fun j : Fin 3 => Submodule.mem_span_singleton.mp
    (opp_line ha (b := P.test C *ᵥ Pi.single j 1)
      (by rw [Matrix.dotProduct_mulVec,eq,zero_dotProduct]))
  refine ⟨s,Matrix.ext_of_mulVec_single fun j => ?_⟩
  rw [outer,dotProduct_single,mul_one,hs]

variable {Q} {L : Eqn K}

lemma exceptional (good : P.Good Q L) (e : P.test.range = L.ker)
    (cap : P.active.card ≤ 13) (h : (Q.mix Q.u).range = Q.E)
    {C : T} (hc : C ∈ Q.E) {i : P.active} (ni : P.γ i.val C ≠ 0) :
    normal L (Q.p i) = 0 := by
  classical
  by_contra n
  let a := Q.p i
  have ha : a ≠ 0 := Q.clean_p i
  obtain ⟨D,nd,ray⟩ := Q.localize h hc ni
  obtain ⟨s,eq⟩ := Q.shape ha ray
  have ns : s ≠ 0 := fun hz => nd (P.inj (by rw [eq,hz,map_zero]; ext x y; simp [vecMulVec_apply]))
  let I := univ.filter fun j : P.active => P.γ j.val D ≠ 0
  have inS := P.space_mem I (C := D)
    (fun j hj => not_ne_iff.mp fun nj => hj (mem_filter.mpr ⟨mem_univ _,nj⟩)) ns eq
  refine P.regular e n (opp_ne ha) (opp_dot _) cap ns eq fun j hj => ?_
  by_contra nj
  apply (P.mem_off _ _).mp hj
  apply dot_zero
  intro z
  rw [rowU,← Matrix.dotProduct_mulVec]
  have mem : Q.p j ∈ P.space I := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (ray j nj)
    rw [← hc]
    exact (P.space I).smul_mem c inS
  apply good.held I j mem z
  intro Y hy
  apply Q.projected_kill
  intro k nk
  have ki := by_contra (p := k ∈ I) fun hn => nk (hy _ hn)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (ray k (mem_filter.mp ki).2)
  rw [← ht,dotProduct_smul,opp_dot,smul_zero]


lemma singular {a b : Vec 2 K} (ha : a ≠ 0)
    (ea : normal L a = 0) (hb : normal L b ≠ 0) :
    (normal L).ker = K ∙ a ∧ (normal L).range = K ∙ normal L b := by
  have x : K ∙ a ≤ (normal L).ker := Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ea
  have y : K ∙ normal L b ≤ (normal L).range :=
    Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ⟨b,rfl⟩
  have l := (normal L).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at l
  have m := Submodule.finrank_mono x
  have n := Submodule.finrank_mono y
  rw [finrank_span_singleton ha] at m
  rw [finrank_span_singleton hb] at n
  constructor
  · exact (Submodule.eq_of_le_of_finrank_le x (by rw [finrank_span_singleton ha]; omega)).symm
  · exact (Submodule.eq_of_le_of_finrank_le y (by rw [finrank_span_singleton hb]; omega)).symm

lemma no_equal [Module.Finite K T] (good : P.Good Q L) (hl : L ≠ 0) (e : P.test.range = L.ker)
    (cap : P.active.card ≤ 13) (h : (Q.mix Q.u).range = Q.E)
    (r : 3 ≤ Module.finrank K Q.E) : False := by
  classical
  obtain ⟨b,hb⟩ := normal_ne hl
  obtain ⟨C,hc,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Q.E ≠ ⊥ from fun he => by have := Submodule.finrank_eq_zero.mpr he; omega)
  obtain ⟨j,hj⟩ : ∃ j : P.active, P.γ j.val C ≠ 0 := by
    by_contra! h
    exact nc (P.detect h)
  let a := Q.p j
  have na : a ≠ 0 := Q.clean_p _
  have za : normal L a = 0 := exceptional good e cap h hc hj
  have ker := (singular na za hb).1
  let u := opp a
  have annih {y : Vec 2 K} (hy : normal L y = 0) : u ⬝ᵥ y = 0 := by
    obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp (show y ∈ K ∙ a from ker ▸
      (show y ∈ (normal L).ker from hy))
    rw [← he,dotProduct_smul,show u ⬝ᵥ a = 0 from opp_dot _,smul_zero]
  have ub : u ⬝ᵥ b ≠ 0 := by
    intro h
    exact hb (show b ∈ (normal L).ker by rw [ker]; exact opp_line na h)
  have range : (P.test.comp Q.E.subtype).range = (outerMap a).range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨D,rfl⟩
      obtain ⟨s,hs⟩ := Q.shape (C := D.val) na (fun i hi => by
        rw [← ker]
        exact exceptional good e cap h D.property hi)
      exact ⟨s,hs.symm⟩
    · have inj : Function.Injective (P.test.comp Q.E.subtype) := fun _ _ h => Subtype.ext (P.inj h)
      rw [LinearMap.finrank_range_of_inj inj]
      exact (outerMap a).finrank_range_le.trans (by
        rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; exact r)
  have n : 9 ≤ (P.off u)ᶜ.card := by
    refine (P.fullRead _ ?_).1
    intro B beta
    apply Matrix.ext_of_mulVec_single
    intro l
    rw [zero_mulVec]
    funext k
    obtain ⟨D,hd⟩ := show vecMulVec a (Pi.single k 1) ∈ (P.test.comp Q.E.subtype).range by
      rw [range]
      exact ⟨_,rfl⟩
    have hh := P.outer_zero na (C := D.val) hd (B := B) (fun i => by
      by_cases hi : i ∈ P.off u
      · right
        by_contra ni
        apply (P.mem_off _ _).mp hi
        apply dot_zero
        intro z
        rw [rowU,← Matrix.dotProduct_mulVec]
        exact annih (good.stable _ (exceptional good e cap h D.property ni) z)
      · exact Or.inl (beta i (mem_compl.mpr hi))) (Pi.single l 1)
    simpa using hh
  have m : 6 ≤ (P.off u).card := by
    refine (P.plane _ hb ?_).1
    intro B beta s hs z
    obtain ⟨D,hd⟩ := P.col_test e b hs
    have eq := P.contraction u z B D
    rw [hd,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul,sum_eq_zero] at eq
    · exact (mul_eq_zero.mp eq.symm).resolve_left ub
    · intro i _
      by_cases hi : i ∈ P.off u
      · rw [beta i hi,mul_zero,zero_mul]
      · rw [not_ne_iff.mp (mt (P.mem_off _ _).mpr hi),zero_dotProduct,zero_mul,zero_mul]
  have l := P.active_sum (P.off u)
  omega
end Projection

end
end MatrixAlgebras.R017773.Rect.Model

