import MatrixAlgebras.R017773.Alternatives
/-!
The span of products of first-conductor words with arbitrary
evaluations of the first matrices maps onto three copies of the
test space. Its kernel measures the excess over this count.
-/
namespace MatrixAlgebras.R017773.Lifting
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def tests : Submodule K (Mat K) :=
  Submodule.span K {T | ∃ C ∈ D d v, ∃ a : Fin 3, T = C a}

def lifted : Submodule K (Fin r → K) :=
  Submodule.span K {f | ∃ C ∈ D d v, ∃ t : Fin r → K,
    (∀ i a, gamma d i (C a) = t i * point d v i a) ∧
    ∃ (a : Fin 3) (z : Vec 3 K), f = fun i => point d z i a * t i}

def eval : (Fin r → K) →ₗ[K] Triple K where
  toFun f b := of fun a e => ∑ i, point d v i a * V d i b e * f i
  map_add' f g := by funext b; ext a e; simp [mul_add,sum_add_distrib]
  map_smul' t f := by
    funext b
    ext a e
    simp only [of_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

abbrev residual := lifted d v ⊓ (eval d v).ker

variable {d v} {C : Triple K} {t : Fin r → K}

lemma test_mem (hc : C ∈ D d v) (a : Fin 3) : C a ∈ tests d v :=
  Submodule.subset_span ⟨C,hc,a,rfl⟩

lemma combine_test (hc : C ∈ D d v) (u : Vec 3 K) :
    combine (C := C) u ∈ tests d v :=
  by
  change (∑ a, u a • C a) ∈ tests d v
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (test_mem hc a)

lemma tests_le (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) : tests d v ≤ E d v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hc,a,rfl⟩
  exact conductor hv hp hc (subset_univ _) a

lemma lift_mem (hc : C ∈ D d v)
    (ht : ∀ i a, gamma d i (C a) = t i * point d v i a) (a : Fin 3) (z : Vec 3 K) :
    (fun i => point d z i a * t i) ∈ lifted d v :=
  Submodule.subset_span ⟨C,hc,t,ht,a,z,rfl⟩

lemma reconstruct (hv : v ≠ 0) (_hp : ∀ i, point d v i ≠ 0) (hc : C ∈ D d v)
    (ht : ∀ i a, gamma d i (C a) = t i * point d v i a) (a : Fin 3) (z : Vec 3 K) :
    eval d v (fun i => point d z i a * t i) = fun b => z b • C a := by
  funext b
  ext c e
  change (∑ i, point d v i c * V d i b e * (point d z i a * t i)) = z b * C a c e
  rw [reciprocity hv hc a c,← projected_identity d]
  exact sum_congr rfl fun i _ => by rw [ht]; unfold point; ring

lemma lift_combine (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (hc : C ∈ D d v)
    (ht : ∀ i a, gamma d i (C a) = t i * point d v i a) (u z : Vec 3 K) :
    (fun i => (u ⬝ᵥ point d z i) * t i) ∈ lifted d v ∧
    eval d v (fun i => (u ⬝ᵥ point d z i) * t i) = fun b => z b • combine (C := C) u := by
  have eq : (fun i => (u ⬝ᵥ point d z i) * t i) =
      ∑ a, u a • (fun i => point d z i a * t i) := by
    funext i
    simp [dotProduct,Finset.sum_apply,sum_mul,mul_assoc]
  rw [eq,map_sum]
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (lift_mem hc ht a z),?_⟩
  funext b
  simp only [map_smul,reconstruct hv hp hc ht,Finset.sum_apply,Pi.smul_apply]
  change _ = z b • (∑ a, u a • C a)
  rw [smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma images (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) {T : Mat K}
    (ht : T ∈ tests d v) (w : Vec 3 K) :
    (fun b => w b • T) ∈ (lifted d v).map (eval d v) := by
  induction ht using Submodule.span_induction with
  | mem T h =>
    obtain ⟨C,hc,a,rfl⟩ := h
    obtain ⟨t,ht⟩ := (first_iff d v hp C).mp hc
    exact ⟨_,lift_mem hc ht a w,reconstruct hv hp hc ht a w⟩
  | zero => simp only [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa only [smul_add,Pi.add_def] using Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h := Submodule.smul_mem ((lifted d v).map (eval d v)) c hx
    exact (show (fun b => w b • c • x) = c • (fun b => w b • x) from
      funext fun b => smul_comm (w b) c x).symm ▸ h

def layer (d : SquareAlgorithm K r) (v : Vec 3 K) :
    (Fin 3 → ↥(tests d v)) →ₗ[K] Triple K where
  toFun C a := (C a).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma layer_le (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) :
    (layer d v).range ≤ (lifted d v).map (eval d v) := by
  rintro _ ⟨f,rfl⟩
  have h : layer d v f = ∑ i, (fun b => (Pi.single i (1 : K) : Vec 3 K) b • (f i).val) := by
    funext b
    simp [layer,Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => images hv hp (f i).property _

lemma rank_map {M N : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] (S : Submodule K M) (F : M →ₗ[K] N) :
    Module.finrank K (S.map F) + Module.finrank K (S ⊓ F.ker : Submodule K M) ≤
      Module.finrank K S := by
  let L := F.comp S.subtype
  let I : ↥(S ⊓ F.ker : Submodule K M) →ₗ[K] ↥L.ker := {
    toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective I := fun _ _ e => Subtype.ext (congrArg (fun y : ↥L.ker => y.val.val) e)
  have eq : S.map F = L.range := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
  rw [eq]
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective inj) _).trans_eq
    L.finrank_range_add_finrank_ker

theorem lower (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) :
    3 * Module.finrank K (tests d v) + Module.finrank K (residual d v) ≤
      Module.finrank K (lifted d v) := by
  have h := Submodule.finrank_mono (layer_le hv hp)
  have inj : Function.Injective (layer d v) := fun x y e => funext fun a =>
    Subtype.ext (congrFun e a)
  rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi_fintype] at h
  refine le_trans (Nat.add_le_add_right ?_ _) (rank_map _ _)
  simpa using h

theorem eval_range : (eval d v).range = H d v univ := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact criterion f (fun i hi => (hi (mem_univ _)).elim) fun _ _ _ => rfl
  · rintro _ ⟨f,rfl⟩
    refine ⟨fun i => f ⟨i,mem_univ _⟩,?_⟩
    funext b
    ext a e
    exact (sum_attach univ (fun i => point d v i a * V d i b e * f ⟨i,mem_univ _⟩)).symm

theorem residual_le : Module.finrank K (residual d v) + Module.finrank K (H d v univ) ≤ r := by
  rw [← eval_range,add_comm]
  have h := (eval d v).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact (Nat.add_le_add_left (Submodule.finrank_mono inf_le_right) _).trans_eq h

lemma growth (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (pos : 1 ≤ Module.finrank K (D d v))
    (none : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C) :
    Module.finrank K (D d v) + 2 ≤ Module.finrank K (tests d v) := by
  let f := fun i => (External.gammaForm d i).comp (tests d v).subtype
  have inj (T : ↥(tests d v)) (ht : ∀ i ∈ univ, f i T = 0) : T = 0 := by
    apply Subtype.ext
    change T.val = 0
    by_contra hn
    obtain ⟨i,hi,_⟩ := visible_label d hn hv
    exact hi (ht i (mem_univ _))
  obtain ⟨S,_,hs,e,he⟩ := exists_eval_basis_in _ _ inj
  by_contra! small
  obtain ⟨I,sub,hi⟩ := exists_subset_card_eq (min_le_left S.card 2)
  obtain ⟨u,hu,zero⟩ := avoid_two (point d v) I (by omega)
  obtain ⟨C,hc,nc,supp⟩ := Near.pick d v hp (S \ I)
    (by rw [card_sdiff_of_subset sub]; omega)
  apply none C hc nc
  refine ⟨u,hu,fun i hi => (combine_eval hp hc _ i hi).mp ?_⟩
  have hz : (⟨combine (C := C) u,combine_test hc u⟩ : ↥(tests d v)) = 0 := by
    apply e.injective
    rw [map_zero]
    funext j
    rw [he]
    apply (Near.eval_zero d v hp hc u j.val).mpr
    intro hj
    exact zero _ (by_contra fun hn => supp _ (mem_sdiff.mpr ⟨j.property,hn⟩) hj)
  have eq : combine (C := C) u = 0 := congrArg Subtype.val hz
  simp [eq,gamma]

theorem tests_eq (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (pos : 1 ≤ Module.finrank K (D d v))
    (none : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C)
    (small : Module.finrank K (E d v) ≤ Module.finrank K (D d v) + 2) :
    tests d v = E d v :=
  Submodule.eq_of_le_of_finrank_le (tests_le hv hp) (small.trans (growth hv hp pos none))

end
end MatrixAlgebras.R017773.Lifting

