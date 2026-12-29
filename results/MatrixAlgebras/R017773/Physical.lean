import MatrixAlgebras.R017773.FirstSupport

/-!
Physical dimension estimates for the first conductor. An active set I
spans all three output directions times each test in the conductor.
Globally the projection direction contributes the full nine test
dimensions. These estimates apply over any field. -/

namespace MatrixAlgebras.R017773.Physical
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K) (I : Support r)

/-- Physical contraction in coordinates (output, projected point, row). -/
def contract : (↥I → K) →ₗ[K] Triple K where
  toFun f b := of fun a e => ∑ i : I, point d v i.val a * V d i.val b e * f i
  map_add' f g := by
    funext b
    ext a e
    simp [mul_add,sum_add_distrib]
  map_smul' t f := by
    funext b
    ext a e
    simp only [of_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

abbrev H := (contract d v I).range

lemma rank : Module.finrank K (H d v I) ≤ I.card := by
  have h := (contract d v I).finrank_range_le
  simpa [Module.finrank_fintype_fun_eq_card] using h

def full : Submodule K (Mat K) where
  carrier := {T | ∀ w : Vec 3 K, (fun b => w b • T) ∈ H d v I}
  zero_mem' w := by simp only [smul_zero]; exact (H d v I).zero_mem
  add_mem' hx hy w := by simpa [smul_add,Pi.add_def] using (H d v I).add_mem (hx w) (hy w)
  smul_mem' t x hx w := by
    have hm := (H d v I).smul_mem t (hx w)
    exact (show (fun b => w b • t • x) = t • (fun b => w b • x) from
      funext fun b => smul_comm (w b) t x).symm ▸ hm

def copy : (Fin 3 → ↥(full d v I)) →ₗ[K] Triple K where
  toFun f b := (f b).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma copy_mem (f : Fin 3 → ↥(full d v I)) : copy d v I f ∈ H d v I := by
  classical
  have h : copy d v I f = ∑ i, (fun b => (Pi.single i (1 : K) : Vec 3 K) b • (f i).val) := by
    funext b
    simp [copy,Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ (fun i _ => (f i).property (Pi.single i 1))


theorem local_bound : 3 * Module.finrank K (full d v I) ≤ I.card := by
  let F := (copy d v I).codRestrict (H d v I) (copy_mem d v I)
  have inj : Function.Injective F := by
    intro f g e
    exact funext fun b => Subtype.ext (congrFun (congrArg Subtype.val e) b)
  have h := (LinearMap.finrank_le_finrank_of_injective inj).trans (rank d v I)
  simpa [Module.finrank_pi_fintype] using h

section
variable {d v I}

lemma criterion {T : Triple K} (f : Fin r → K) (hs : ∀ i ∉ I, f i = 0)
    (eq : ∀ b a e, (∑ i, point d v i a * V d i b e * f i) = T b a e) :
    T ∈ H d v I := by
  refine ⟨fun i => f i.val,?_⟩
  funext b
  ext a e
  rw [← eq,← sum_subset (subset_univ I) (fun i _ hi => by rw [hs i hi,mul_zero])]
  exact Finset.sum_attach I (fun i => point d v i a * V d i b e * f i)

lemma projected (T : Mat K) :
    (fun b => v b • T) ∈ H d v univ := by
  apply criterion (fun i => gamma d i T) (fun i hi => (hi (mem_univ _)).elim)
  exact fun b a e => projected_identity d v T a b e


/-- Physical reconstruction for a single conductor product, with support
kept explicitly in the domain of the contraction. -/
theorem conductor (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) {C : Triple K} (hC : C ∈ D d v)
    (sub : support d C ⊆ I) (a : Fin 3) : C a ∈ full d v I := by
  obtain ⟨t,ht⟩ := (first_iff d v hp C).mp hC
  intro w
  apply criterion (fun i => point d w i a * t i)
  · intro i hi
    obtain ⟨k,hk⟩ := nonzero_coord (hp i)
    have ht' : t i = 0 := by
      apply (mul_eq_zero.mp (show t i * point d v i k = 0 from ?_)).resolve_right hk
      rw [← ht]
      exact on_support d C k i (fun h => hi (sub h))
    rw [ht',mul_zero]
  · intro b c e
    change _ = w b * C a c e
    rw [reciprocity hv hC a c,← projected_identity d]
    exact sum_congr rfl fun i _ => by rw [ht]; unfold point; ring

end

abbrev E := full d v univ

/-- The whole test space in the direction v and two other copies
of the full-image tests. -/
def three (j k : Fin 3) : (Mat K × ↥(E d v) × ↥(E d v)) →ₗ[K] Triple K where
  toFun f b := v b • f.1 + (Pi.single j (1 : K) : Vec 3 K) b • f.2.1.val +
    (Pi.single k (1 : K) : Vec 3 K) b • f.2.2.val
  map_add' f g := by
    funext b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,smul_add]
    abel
  map_smul' t f := by
    funext b
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,smul_add,
      RingHom.id_apply]
    rw [smul_comm (v b),smul_comm ((Pi.single j (1 : K) : Vec 3 K) b),
      smul_comm ((Pi.single k (1 : K) : Vec 3 K) b)]

lemma three_mem (j k : Fin 3) (f : Mat K × ↥(E d v) × ↥(E d v)) :
    three d v j k f ∈ H d v univ :=
  (H d v univ).add_mem ((H d v univ).add_mem (projected f.1)
    (f.2.1.property (Pi.single j 1))) (f.2.2.property (Pi.single k 1))

theorem global_bound (hv : v ≠ 0) : 9 + 2 * Module.finrank K (E d v) ≤ r := by
  obtain ⟨i,hi⟩ := nonzero_coord hv
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let F := (three d v j k).codRestrict (H d v univ) (three_mem d v j k)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have zero : three d v j k f = 0 := congrArg Subtype.val hf
    have h₁ : f.1 = 0 := by
      simpa [three,Pi.single_apply,hij,hik,hi] using congrFun zero i
    have h₂ : f.2.1.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk] using congrFun zero j
    have h₃ : f.2.2.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk.symm] using congrFun zero k
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))
  have h := (LinearMap.finrank_le_finrank_of_injective inj).trans (rank d v univ)
  simp [Module.finrank_prod,Mat,Module.finrank_matrix] at h
  rw [two_mul]
  exact h

/-- A set of labels whose gamma evaluations separate all tests in
the specified physical space. -/
lemma detect (hv : v ≠ 0) :
    ∃ S : Support r, S.card = Module.finrank K (full d v I) ∧
    ∀ T ∈ full d v I, (∀ i ∈ S, gamma d i T = 0) → T = 0 := by
  let f := fun i => (External.gammaForm d i).comp (full d v I).subtype
  have inj (T : ↥(full d v I)) (hT : ∀ i ∈ univ, f i T = 0) : T = 0 := by
    apply Subtype.ext
    change T.val = 0
    by_contra hn
    obtain ⟨i,hi,_⟩ := visible_label d hn hv
    exact hi (hT i (mem_univ _))
  obtain ⟨S,_,hc,e,he⟩ := exists_eval_basis_in _ f inj
  refine ⟨S,hc,fun T ht hz => ?_⟩
  have h : (⟨T,ht⟩ : ↥(full d v I)) = 0 := by
    apply e.injective
    rw [map_zero]
    funext i
    rw [he]
    exact hz _ i.property
  exact congrArg Subtype.val h

section
variable {d v I} {C : Triple K}

def combine {C : Triple K} : Vec 3 K →ₗ[K] Mat K where
  toFun u := ∑ a, u a • C a
  map_add' u w := by simp [add_smul,sum_add_distrib]
  map_smul' t u := by simp [Finset.smul_sum,mul_smul]

lemma combine_eval (hp : ∀ i, point d v i ≠ 0) (hC : C ∈ D d v) (u : Vec 3 K)
    (i : Fin r) (hi : i ∈ support d C) :
    gamma d i (combine (C := C) u) = 0 ↔ u ⬝ᵥ point d v i = 0 := by
  obtain ⟨t,ht⟩ := (first_iff d v hp C).mp hC
  have nz : t i ≠ 0 := by
    obtain ⟨a,ha⟩ := (mem_support d C i).mp hi
    rw [ht] at ha
    exact (mul_ne_zero_iff.mp ha).1
  have he (a) : External.gammaForm d i (C a) = t i * point d v i a := ht i a
  change External.gammaForm d i (∑ a, u a • C a) = 0 ↔ _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,he]
  have eq : ∑ a, u a * (t i * point d v i a) = t i * (u ⬝ᵥ point d v i) := by
    rw [dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp [nz]

lemma combine_mem (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (hC : C ∈ D d v)
    (sub : support d C ⊆ I) (u : Vec 3 K) : combine (C := C) u ∈ full d v I := by
  change (∑ a, u a • C a) ∈ full d v I
  exact Submodule.sum_mem _ fun a _ => (full d v I).smul_mem (u a) (conductor hv hp hC sub a)

theorem short_atom (cap : Alignment.LineCap d) (hv : Generic d v) (hp : ∀ i, point d v i ≠ 0)
    (hC : C ∈ D d v) (hn : C ≠ 0) (size : (support d C).card < 6) : (parts d 2).Nonempty := by
  obtain ⟨S,hS,det⟩ := detect d v (support d C) hv.1
  have le : S.card ≤ 1 := by
    have := local_bound d v (support d C)
    omega
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  change C a ≠ 0 at ha
  obtain ⟨i,hi,hγ⟩ : ∃ i ∈ S, gamma d i (C a) ≠ 0 := by
    by_contra! zero
    exact ha (det _ (conductor hv.1 hp hC (Subset.refl _) a) zero)
  have hi' := (mem_support d C i).mpr ⟨a,hγ⟩
  apply atom_of_point cap hv ha (x := point d v i)
  intro j hj
  apply Extras.vector_in_line (hp i)
  intro u hu
  have hz : combine (C := C) u = 0 := by
    apply det _ (combine_mem hv.1 hp hC (Subset.refl _) u)
    intro k hk
    rw [card_le_one.mp le k hk i hi]
    exact (combine_eval hp hC u i hi').mpr hu
  apply (combine_eval hp hC u j ((mem_support d C j).mpr ⟨a,hj⟩)).mp
  simp [hz,gamma]

/-- A conductor element with fewer than nine active labels has
projected dimension at most two. -/
theorem short_planar (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (hC : C ∈ D d v)
    (size : (support d C).card < 9) :
    ∃ u : Vec 3 K, u ≠ 0 ∧ ∀ i ∈ support d C, u ⬝ᵥ point d v i = 0 := by
  by_contra! h
  let F := (combine (C := C)).codRestrict (full d v (support d C))
    (combine_mem hv hp hC (Subset.refl _))
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    by_contra hn
    obtain ⟨i,hi,hne⟩ := h u hn
    apply hne
    apply (combine_eval hp hC u i hi).mp
    have hz : combine (C := C) u = 0 := congrArg Subtype.val hu
    simp [hz,gamma]
  have three := LinearMap.finrank_le_finrank_of_injective inj
  simp [Vec,Module.finrank_fintype_fun_eq_card] at three
  have le := local_bound d v (support d C)
  omega

end
end
end MatrixAlgebras.R017773.Physical

