import MatrixAlgebras.R017773.PartialTest
/-!
A line of output columns with a supported test in a thirteen-term
algorithm must be exceptional for the hyperplane. Indeed a regular line
would produce two disjoint sets of six functionals with a common kernel.
-/
namespace MatrixAlgebras.R017773.Rect.Model
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence
set_option Elab.async false
noncomputable section
variable {K ι T : Type*} [Field K] [Fintype ι]
variable [AddCommGroup T] [Module K T]
variable (P : Model K ι T 3)

def off (u : Vec 2 K) : Finset ↥P.active := by
  classical
  exact univ.filter fun i => P.rowU u i ≠ 0

@[simp] lemma mem_off (u : Vec 2 K) (i : P.active) :
    i ∈ P.off u ↔ P.rowU u i ≠ 0 := by classical simp [off]

variable {u a : Vec 2 K} {L : Eqn K}

lemma recover (e : P.test.range = L.ker)
    (na : normal L a ≠ 0) (nu : u ≠ 0) (ua : u ⬝ᵥ a = 0)
    {B : Mat K} {z : Vec 3 K}
    (h : ∀ i : P.active, P.rowU u i ⬝ᵥ z = 0 ∨ P.β i.val B = 0) : B *ᵥ z = 0 := by
  funext j
  obtain ⟨C,hc⟩ := P.cover_test e na nu ua (Pi.single j 1)
  have hh := P.contraction u z B C
  rw [hc,single_dotProduct,one_mul,sum_eq_zero] at hh
  · exact hh.symm
  · intro i _
    rcases h i with hx | hx <;> rw [hx] <;> ring

lemma recover_off (e : P.test.range = L.ker)
    (na : normal L a ≠ 0) (nu : u ≠ 0) (ua : u ⬝ᵥ a = 0)
    {B : Mat K} (h : ∀ i ∈ P.off u, P.β i.val B = 0) : B = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [zero_mulVec]
  exact P.recover e na nu ua (fun i => or_iff_not_imp_right.mpr fun hn => by
    rw [not_ne_iff.mp (fun hi => hn (h i ((P.mem_off u i).mpr hi))),zero_dotProduct])

lemma active_sum [DecidableEq ↥P.active] (I : Finset ↥P.active) :
    I.card + Iᶜ.card = P.active.card := by
  rw [add_comm,card_compl_add_card,Fintype.card_coe]

lemma no_test (e : P.test.range = L.ker)
    (na : normal L a ≠ 0) (nu : u ≠ 0) (ua : u ⬝ᵥ a = 0)
    (cap : P.active.card ≤ 13) :
    ∃ k ∈ P.off u, ∃ C, u ᵥ* P.test C = 0 ∧ P.γ k.val C ≠ 0 := by
  classical
  by_contra! h
  have n := (P.fullRead (P.off u) fun B hb => P.recover_off e na nu ua hb).1
  have m := P.active_sum (P.off u)
  have aa : a ≠ 0 := fun eq => na (by rw [eq,map_zero])
  have l : 6 ≤ (P.off u)ᶜ.card := by
    refine (P.plane _ na ?_).1
    intro B hb s hs
    obtain ⟨C,hc⟩ := P.col_test e a hs
    refine P.outer_zero aa hc fun i => ?_
    by_cases hi : i ∈ P.off u
    · exact Or.inr (h i hi C (by rw [hc,vecMul_vecMulVec,ua,zero_smul]))
    · exact Or.inl (hb _ (mem_compl.mpr hi))
  omega

variable [DecidableEq ↥P.active] {k : ↥P.active} {C : T}

lemma delete (hk : k ∈ P.off u) (hc : u ᵥ* P.test C = 0) (nk : P.γ k.val C ≠ 0)
    {B : Mat K} (hb : ∀ i ∈ (P.off u).erase k, P.β i.val B = 0) : P.β k.val B = 0 := by
  obtain ⟨j,hj⟩ := nonzero_coord ((P.mem_off _ _).mp hk)
  have h := P.contraction u (Pi.single j 1) B C
  rw [hc,zero_dotProduct,sum_eq_single k,dotProduct_single,mul_one] at h
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right nk)).resolve_left hj
  · intro i _ hi
    by_cases ho : i ∈ P.off u
    · rw [hb i (mem_erase.mpr ⟨hi,ho⟩),mul_zero,zero_mul]
    · rw [not_ne_iff.mp (mt (P.mem_off _ _).mpr ho),zero_dotProduct,zero_mul,zero_mul]
  · exact fun hn => (hn (mem_univ _)).elim

lemma basis (e : P.test.range = L.ker)
    (na : normal L a ≠ 0) (nu : u ≠ 0) (ua : u ⬝ᵥ a = 0)
    (cap : P.active.card ≤ 13) (three : 3 ≤ (P.off u)ᶜ.card)
    (hk : k ∈ P.off u) (hc : u ᵥ* P.test C = 0) (nk : P.γ k.val C ≠ 0) :
    Function.Surjective (P.read ((P.off u).erase k)) := by
  have size := P.active_sum (P.off u)
  refine (P.fullRead _ ?_).2 (by rw [card_erase_of_mem hk]; omega)
  intro B hb
  apply P.recover_off e na nu ua
  intro i hi
  by_cases eq : i = k
  · rw [eq]
    exact P.delete hk hc nk hb
  · exact hb i (mem_erase.mpr ⟨eq,hi⟩)

lemma parallel (sur : Function.Surjective (P.read ((P.off u).erase k)))
    {D : T} (hd : u ᵥ* P.test D = 0) {i : P.active} (hn : P.γ i.val D ≠ 0) :
    ∀ z : Vec 3 K, z ⬝ᵥ P.rowU u k = 0 → P.rowU u i ⬝ᵥ z = 0 := by
  intro z hz
  rw [dotProduct_comm] at hz
  by_cases eq : i = k
  · rwa [eq]
  by_cases hi : i ∈ P.off u
  · let j : ↥((P.off u).erase k) := ⟨i,mem_erase.mpr ⟨eq,hi⟩⟩
    obtain ⟨B,hb⟩ := sur (Pi.single j 1)
    have eq1 : P.β i.val B = 1 := (congrFun hb j).trans (Pi.single_eq_same _ _)
    have h := P.contraction u z B D
    rw [hd,zero_dotProduct,sum_eq_single i,eq1,mul_one] at h
    · exact (mul_eq_zero.mp h).resolve_right hn
    · intro l _ ne
      by_cases el : l = k
      · rw [el,hz,zero_mul,zero_mul]
      by_cases lo : l ∈ P.off u
      · let m : ↥((P.off u).erase k) := ⟨l,mem_erase.mpr ⟨el,lo⟩⟩
        have nm : m ≠ j := fun ee => ne (congrArg Subtype.val ee)
        have bl : P.β l.val B = 0 := (congrFun hb m).trans (Pi.single_eq_of_ne nm _)
        rw [bl,mul_zero,zero_mul]
      · rw [not_ne_iff.mp (mt (P.mem_off _ _).mpr lo),zero_dotProduct,zero_mul,zero_mul]
    · exact fun h => (h (mem_univ _)).elim
  · rw [not_ne_iff.mp (mt (P.mem_off _ _).mpr hi),zero_dotProduct]

omit [DecidableEq ↥P.active] in
theorem regular (e : P.test.range = L.ker)
    (na : normal L a ≠ 0) (nu : u ≠ 0) (ua : u ⬝ᵥ a = 0)
    (cap : P.active.card ≤ 13) {s : Vec 3 K} (ns : s ≠ 0)
    (eq : P.test C = vecMulVec a s) (supp : ∀ i ∈ P.off u, P.γ i.val C = 0) :
    False := by
  classical
  have aa : a ≠ 0 := fun e0 => na (by rw [e0,map_zero])
  have three : 3 ≤ (P.off u)ᶜ.card := by
    apply P.three _ ns
    intro B hb
    refine P.outer_zero aa eq fun i => ?_
    by_cases hi : i ∈ P.off u
    · exact Or.inr (supp _ hi)
    · exact Or.inl (hb _ (mem_compl.mpr hi))
  obtain ⟨k,hk,D,hd,nk⟩ := P.no_test e na nu ua cap
  have sur := P.basis e na nu ua cap three hk hd nk
  let d := P.rowU u k
  have nd : d ≠ 0 := (P.mem_off _ _).mp hk
  let I := univ.filter fun i => ∀ z : Vec 3 K, z ⬝ᵥ d = 0 → P.rowU u i ⬝ᵥ z = 0
  have hit {Y : T} (hy : u ᵥ* P.test Y = 0) (i : P.active) (ni : P.γ i.val Y ≠ 0) :
      i ∈ I := mem_filter.mpr ⟨mem_univ _,P.parallel sur hy ni⟩
  have ki := hit hd k nk
  have force {B : Mat K} (hb : ∀ i ∈ I.erase k, P.β i.val B = 0) :
      ∀ i ∈ I, P.β i.val B = 0 := by
    intro i hi
    by_cases eq : i = k
    · rw [eq]
      obtain ⟨j,hj⟩ := nonzero_coord nd
      have h := P.contraction u (Pi.single j 1) B D
      rw [hd,zero_dotProduct,sum_eq_single k,dotProduct_single,mul_one] at h
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right nk)).resolve_left hj
      · intro l _ nel
        by_cases nl : P.γ l.val D ≠ 0
        · rw [hb l (mem_erase.mpr ⟨nel,hit hd l nl⟩),mul_zero,zero_mul]
        · rw [not_ne_iff.mp nl,mul_zero]
      · exact fun hn => (hn (mem_univ _)).elim
    · exact hb _ (mem_erase.mpr ⟨eq,hi⟩)
  have left := P.plane (I.erase k) na (by
    intro B hb t ht
    obtain ⟨Y,hy⟩ := P.col_test e a ht
    exact P.outer_zero aa hy fun i => or_iff_not_imp_right.mpr fun ni =>
      force hb i (hit (by rw [hy,vecMul_vecMulVec,ua,zero_smul]) i ni))
  have right := P.transPlane Iᶜ nd (by
    intro B hb z hz
    apply P.recover e na nu ua
    intro i
    by_cases hi : i ∈ I
    · exact Or.inl ((mem_filter.mp hi).2 z hz)
    · exact Or.inr (hb _ (mem_compl.mpr hi)))
  have n := P.active_sum I
  have m := card_erase_of_mem ki
  have e₁ := force ((P.read_zero _).mp (left.2 (by omega) d))
  have e₂ := (P.read_zero _).mp (right.2 (by omega) (normal L a))
  have zero : vecMulVec (normal L a) d = 0 := P.beta_detect (by
    intro i
    by_cases hi : i ∈ I
    · exact e₁ _ hi
    · exact e₂ _ (mem_compl.mpr hi))
  obtain ⟨j,hj⟩ := nonzero_coord na
  obtain ⟨l,hl⟩ := nonzero_coord nd
  exact mul_ne_zero hj hl (congrFun (congrFun zero j) l)

end
end MatrixAlgebras.R017773.Rect.Model

