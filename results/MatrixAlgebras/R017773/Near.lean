import MatrixAlgebras.R017773.Nineteen

/-!
A conductor growing by at most one dimension has a test supported
on one projected direction whenever its dimension is at least three.
Use a detecting basis for the physical test space. Deleting two
coordinates from this basis always leaves a nonzero conductor
element vanishing at the remaining coordinates.
-/

namespace MatrixAlgebras.R017773.Near
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def Single : Prop :=
  ∃ (T : Mat K) (x : Vec 3 K), T ≠ 0 ∧ ∀ i, gamma d i T ≠ 0 → point d v i ∈ K ∙ x

lemma forms (hp : ∀ i, point d v i ≠ 0) :
    ∃ q : Fin r → ↥(D d v) →ₗ[K] K, ∀ i C, q i C ≠ 0 ↔ i ∈ support d C.val := by
  choose a ha using fun i => nonzero_coord (hp i)
  let q := fun i => (External.gammaForm d i).comp
    ((LinearMap.proj (a i)).comp (D d v).subtype)
  refine ⟨q,fun i C => ?_⟩
  change gamma d i (C.val (a i)) ≠ 0 ↔ _
  constructor
  · exact fun h => (mem_support d _ _).mpr ⟨_,h⟩
  intro hi
  obtain ⟨t,ht⟩ := (first_iff d v hp C.val).mp C.property
  obtain ⟨k,hk⟩ := (mem_support d _ _).mp hi
  rw [ht] at hk ⊢
  exact mul_ne_zero (mul_ne_zero_iff.mp hk).1 (ha i)

lemma pick (hp : ∀ i, point d v i ≠ 0) (J : Support r)
    (lt : J.card < Module.finrank K (D d v)) :
    ∃ C ∈ D d v, C ≠ 0 ∧ ∀ i ∈ J, i ∉ support d C := by
  obtain ⟨q,hq⟩ := forms d v hp
  by_contra h
  have inj (C : ↥(D d v)) (hc : ∀ i ∈ J, q i C = 0) : C = 0 := by
    apply Subtype.ext
    change C.val = 0
    by_contra hn
    exact h ⟨C.val,C.property,hn,fun i hi h => (hq i C).mpr h (hc i hi)⟩
  obtain ⟨S,sub,card,_⟩ := exists_eval_basis_in J q inj
  exact lt.not_ge (card.symm.le.trans (card_le_card sub))

lemma eval_zero (hp : ∀ i, point d v i ≠ 0) {C : Triple K} (hC : C ∈ D d v)
    (u : Vec 3 K) (i : Fin r) :
    gamma d i (combine (C := C) u) = 0 ↔ i ∈ support d C → u ⬝ᵥ point d v i = 0 := by
  by_cases hi : i ∈ support d C
  · simp only [hi,true_implies,combine_eval hp hC u i hi]
  have hz (a) : External.gammaForm d i (C a) = 0 := on_support d C a i hi
  change External.gammaForm d i (∑ a, u a • C a) = 0 ↔ _
  simp [map_sum,hz,hi]

structure Basis where
  S : Support r
  card : S.card = Module.finrank K (E d v)
  map : ↥(E d v) ≃ₗ[K] (↥S → K)
  eval : ∀ T (i : S), map T i = gamma d i.val T.val

theorem basis (hv : v ≠ 0) : Nonempty (Basis d v) := by
  let f := fun i => (External.gammaForm d i).comp (E d v).subtype
  have inj (T : ↥(E d v)) (ht : ∀ i ∈ univ, f i T = 0) : T = 0 := by
    apply Subtype.ext
    change T.val = 0
    by_contra hn
    obtain ⟨i,hi,_⟩ := visible_label d hn hv
    exact hi (ht i (mem_univ _))
  obtain ⟨S,_,hc,e,he⟩ := exists_eval_basis_in _ f inj
  exact ⟨⟨S,hc,e,he⟩⟩

namespace Basis
variable {d v} (P : Basis d v)

lemma detect (T : Mat K) (ht : T ∈ E d v) (zero : ∀ i ∈ P.S, gamma d i T = 0) : T = 0 := by
  have hz : (⟨T,ht⟩ : ↥(E d v)) = 0 := by
    apply P.map.injective
    rw [map_zero]
    funext i
    rw [P.eval]
    exact zero i.val i.property
  exact congrArg Subtype.val hz

lemma project (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    {C : Triple K} (hC : C ∈ D d v) {u : Vec 3 K}
    (h : ∀ i ∈ P.S, i ∈ support d C → u ⬝ᵥ point d v i = 0) :
    ∀ i ∈ support d C, u ⬝ᵥ point d v i = 0 := by
  have zero := P.detect _ (combine_mem hv hp hC (subset_univ _) u)
    (fun i hi => (eval_zero d v hp hC u i).mpr (h i hi))
  intro i hi
  apply (combine_eval hp hC u i hi).mp
  simp [zero,gamma]


lemma planar (size : r ≤ 21) (hv : Generic d v) (hp : ∀ i, point d v i ≠ 0)
    {u : Vec 3 K} (hu : u ≠ 0) (all : ∀ i ∈ P.S, u ⬝ᵥ point d v i = 0) :
    Module.finrank K (D d v) ≤ 2 := by
  obtain ⟨J,hJ,det⟩ := Sections.two size d u hu
  obtain ⟨q,hq⟩ := forms d v hp
  have inj (C : ↥(D d v)) (hc : ∀ i ∈ J, q i C = 0) : C = 0 := by
    have h := P.project hv.1 hp C.property (fun i hi _ => all i hi)
    apply Subtype.ext
    funext a
    apply det
    · intro i hi
      obtain ⟨z,hz⟩ := (External.mem_outside d).mp hi
      exact on_support d C.val a i (fun hi' => hz (stationary hv C.property u h i hi' z))
    · exact fun i hi => on_support d C.val a i (fun hi' => (hq i C).mpr hi' (hc i hi))
  obtain ⟨S,sub,card,_⟩ := exists_eval_basis_in J q inj
  exact card.symm.le.trans ((card_le_card sub).trans hJ)

lemma lone (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    {C : Triple K} (hC : C ∈ D d v) (hn : C ≠ 0) (k : Fin r)
    (one : ∀ i ∈ P.S, i ∈ support d C → i = k) : Single d v := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  refine ⟨C a,point d v k,ha,fun j hj => ?_⟩
  apply Extras.vector_in_line (hp k)
  intro u hu
  exact P.project hv hp hC (fun i hi hs => by rw [one i hi hs]; exact hu)
    j ((mem_support d _ _).mpr ⟨a,hj⟩)

/-- There is a conductor element with prescribed two-coordinate support
on the detecting set. -/
lemma pair (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (small : Module.finrank K (E d v) ≤ Module.finrank K (D d v) + 1)
    (none : ¬ Single d v) {i k : Fin r} (hi : i ∈ P.S) (hk : k ∈ P.S) (hik : i ≠ k) :
    ∃ C ∈ D d v, i ∈ support d C ∧ ∀ j ∈ P.S, j ∈ support d C → j = i ∨ j = k := by
  have sub : {i,k} ⊆ P.S := insert_subset hi (singleton_subset_iff.mpr hk)
  have lt : (P.S \ {i,k}).card < Module.finrank K (D d v) := by
    have two : ({i,k} : Support r).card = 2 := by simp [hik]
    have bound := card_le_card sub
    rw [card_sdiff_of_subset sub]
    have eq := P.card
    omega
  obtain ⟨C,hC,hn,hj⟩ := pick d v hp _ lt
  have h (l) (hl : l ∈ P.S) (hs : l ∈ support d C) : l = i ∨ l = k := by
    have mem : l ∈ ({i,k} : Support r) :=
      by_contra fun h => hj l (mem_sdiff.mpr ⟨hl,h⟩) hs
    simpa using mem
  refine ⟨C,hC,?_,h⟩
  by_contra nz
  exact none (P.lone hv hp hC hn k (fun l hl hs =>
    (h l hl hs).resolve_left (fun he => nz (he ▸ hs))))

def T (i : P.S) : ↥(E d v) := P.map.symm (Pi.single i 1)

lemma transfer (i : P.S) (M : Mat K) (hm : M ∈ E d v)
    (off : ∀ j ∈ P.S, j ≠ i.val → gamma d j M = 0) :
    M = gamma d i.val M • (P.T i).val := by
  have hh : (⟨M,hm⟩ : ↥(E d v)) = gamma d i.val M • P.T i := by
    apply P.map.injective
    rw [map_smul,T,LinearEquiv.apply_symm_apply]
    funext j
    rw [P.eval]
    by_cases hji : j = i
    · subst j; simp
    · have hne : j.val ≠ i.val := fun he => hji (Subtype.ext he)
      simp [hji,off _ j.property hne]
  exact congrArg Subtype.val hh

/-- Any evaluation not on the direction of its basis label forces
all basis points into a plane. -/
lemma project_pair (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (small : Module.finrank K (E d v) ≤ Module.finrank K (D d v) + 1)
    (none : ¬ Single d v) (i : P.S) (j : Fin r) (hj : gamma d j (P.T i).val ≠ 0)
    (u : Vec 3 K) (hu : u ⬝ᵥ point d v j = 0) (hu' : u ⬝ᵥ point d v i.val ≠ 0) :
    ∀ k ∈ P.S, u ⬝ᵥ point d v k ≠ 0 := by
  intro k hk zero
  have hik : i.val ≠ k := fun e => hu' (e.symm ▸ zero)
  obtain ⟨C,hC,hi,h⟩ := P.pair hv hp small none i.property hk hik
  let M := combine (C := C) u
  have off (l) (hl : l ∈ P.S) (hne : l ≠ i.val) : gamma d l M = 0 := by
    apply (eval_zero d v hp hC u l).mpr
    intro hs
    rw [(h l hl hs).resolve_left hne]
    exact zero
  have h₁ : gamma d i.val M ≠ 0 := fun he => hu' ((combine_eval hp hC u i.val hi).mp he)
  have h₂ : External.gammaForm d j M = 0 := (eval_zero d v hp hC u j).mpr (fun _ => hu)
  rw [P.transfer i M (combine_mem hv hp hC (subset_univ _) u) off,map_smul,smul_eq_mul] at h₂
  exact mul_ne_zero h₁ hj h₂

include P in
theorem single (size : r ≤ 21) (hv : Generic d v) (hp : ∀ i, point d v i ≠ 0)
    (small : Module.finrank K (E d v) ≤ Module.finrank K (D d v) + 1)
    (large : 3 ≤ Module.finrank K (D d v)) : Single d v := by
  by_contra none
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < P.S.card from by
    by_contra! h
    have all (i) (hi : i ∈ P.S) : v ⬝ᵥ point d v i = 0 :=
      (h.not_gt (card_pos.mpr ⟨i,hi⟩)).elim
    have := P.planar size hv hp hv.1 all
    omega)
  let i : P.S := ⟨l,hl⟩
  have ht : (P.T i).val ≠ 0 := by
    intro hz
    have h : gamma d i.val (P.T i).val = 1 := by
      rw [← P.eval,T,LinearEquiv.apply_symm_apply,Pi.single_eq_same]
    simp [hz,gamma] at h
  obtain ⟨j,hj,hout⟩ : ∃ j, gamma d j (P.T i).val ≠ 0 ∧ point d v j ∉ K ∙ point d v i.val := by
    by_contra! h
    exact none ⟨_,_,ht,h⟩
  have sep : ∃ u : Vec 3 K, u ⬝ᵥ point d v j = 0 ∧ u ⬝ᵥ point d v i.val ≠ 0 := by
    by_contra! h
    exact hout (Extras.reverse_line (hp _) (Extras.vector_in_line (hp j) h))
  obtain ⟨u,hu,hu'⟩ := sep
  obtain ⟨w,hw,h₁,h₂⟩ := common_kernel (Placement.row (point d v i.val))
    (Placement.row (point d v j))
  have hwi : w ⬝ᵥ point d v i.val = 0 := (dotProduct_comm _ _).trans h₁
  have hwj : w ⬝ᵥ point d v j = 0 := (dotProduct_comm _ _).trans h₂
  have all (k) (hk : k ∈ P.S) : w ⬝ᵥ point d v k = 0 := by
    by_contra hne
    let t := (u ⬝ᵥ point d v k) / (w ⬝ᵥ point d v k)
    apply P.project_pair hv.1 hp small none i j hj (u - t • w) _ _ k hk
    · rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hne,sub_self]
    · rw [sub_dotProduct,smul_dotProduct,hu,hwj,smul_zero,sub_zero]
    · rwa [sub_dotProduct,smul_dotProduct,hwi,smul_zero,sub_zero]
  have := P.planar size hv hp hw all
  omega

end Basis

theorem single (size : r ≤ 21) (hv : Generic d v) (hp : ∀ i, point d v i ≠ 0)
    (small : Module.finrank K (E d v) ≤ Module.finrank K (D d v) + 1)
    (large : 3 ≤ Module.finrank K (D d v)) : Single d v := by
  obtain ⟨P⟩ := basis d v hv.1
  exact P.single size hv hp small large

theorem atom (size : r ≤ 21) (cap : Alignment.LineCap d) (hv : Generic d v)
    (hp : ∀ i, point d v i ≠ 0)
    (small : Module.finrank K (E d v) ≤ Module.finrank K (D d v) + 1)
    (large : 3 ≤ Module.finrank K (D d v)) : (parts d 2).Nonempty := by
  obtain ⟨T,_,ht,hr⟩ := single d v size hv hp small large
  exact atom_of_point cap hv ht hr

end
end MatrixAlgebras.R017773.Near

