import MatrixAlgebras.R017773.JointEigen

/-!
The cubic argument for a first-conductor word with full support
in the projected plane. Any simultaneous symmetrizer family that
contains an invertible map becomes commutative in those coordinates.
-/
namespace MatrixAlgebras.R017773.Cubic
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.SecondRelation
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {F : Submodule K (Mat K)} {d : SquareAlgorithm K r} {v : Vec 3 K}

structure Test (F : Submodule K (Mat K)) where
  C : Vec 3 K → Mat K
  mem : ∀ u, C u ∈ F
  nonzero : ∀ u, u ≠ 0 → C u ≠ 0
  swap : ∀ u z w : Vec 3 K, u ⬝ᵥ (C z *ᵥ w) = z ⬝ᵥ (C u *ᵥ w)

lemma test (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) {C : Triple K}
    (hC : C ∈ D d v) (non : ¬ planar d v C) : Nonempty (Test (E d v)) := by
  refine ⟨⟨combine (C := C),combine_mem hv hp hC (subset_univ _),?_,?_⟩⟩
  · intro u hu hz
    apply non
    refine ⟨u,hu,fun i hi => (combine_eval hp hC u i hi).mp ?_⟩
    simp [hz,gamma]
  intro u z w
  change u ⬝ᵥ ((∑ a,z a • C a) *ᵥ w) = z ⬝ᵥ ((∑ a,u a • C a) *ᵥ w)
  simp only [mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun e _ => by rw [reciprocity hv hC a b e]; ring

namespace Test
variable (T : Test F)
include T

lemma separate {x y : Vec 3 K}
    (h : ∀ u w : Vec 3 K, u ⬝ᵥ (T.C w *ᵥ x) = u ⬝ᵥ (T.C w *ᵥ y))
    (A : Mat K) (ha : A ∈ P F) (inv : ¬ Singular A) : x = y := by
  obtain ⟨p,hp⟩ := surject inv x
  obtain ⟨q,hq⟩ := surject inv y
  change A *ᵥ p = x at hp
  change A *ᵥ q = y at hq
  suffices p - q = 0 from hp.symm.trans ((congrArg A.mulVec (sub_eq_zero.mp this)).trans hq)
  by_contra ne
  apply T.nonzero _ ne
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨w,hw⟩ := surject inv (Pi.single j 1)
  change A *ᵥ w = Pi.single j 1 at hw
  rw [zero_mulVec,← hw]
  funext i
  have he := h w (Pi.single i 1)
  rw [← hp,← hq,ha _ (T.mem _) w p,ha _ (T.mem _) w q] at he
  have eq := T.swap (Pi.single i 1) (p-q) (A *ᵥ w)
  rw [single_dotProduct,one_mul,sub_dotProduct,he,sub_self] at eq
  exact eq

lemma commute {A : Mat K} (ha : A ∈ P F) (inv : ¬ Singular A)
    (J : Vec 3 K ≃ₗ[K] Vec 3 K) (hj : ∀ x, A *ᵥ J x = x)
    (B : Mat K) (hb : B ∈ P F) (D : Mat K) (hd : D ∈ P F) (u : Vec 3 K) :
    B *ᵥ J (D *ᵥ u) = D *ᵥ J (B *ᵥ u) := by
  apply T.separate _ A ha inv
  intro x w
  calc
    _ = J (D *ᵥ u) ⬝ᵥ (T.C w *ᵥ (B *ᵥ x)) := hb _ (T.mem _) _ _
    _ = J (B *ᵥ x) ⬝ᵥ (T.C w *ᵥ (D *ᵥ u)) := by
      have eq := ha _ (T.mem w) (J (D *ᵥ u)) (J (B *ᵥ x))
      rwa [hj,hj] at eq
    _ = J (B *ᵥ x) ⬝ᵥ (T.C u *ᵥ (D *ᵥ w)) := by
      rw [T.swap,hd _ (T.mem _),T.swap]
    _ = J (D *ᵥ w) ⬝ᵥ (T.C u *ᵥ (B *ᵥ x)) := by
      have eq := ha _ (T.mem u) (J (B *ᵥ x)) (J (D *ᵥ w))
      rwa [hj,hj] at eq
    _ = J (D *ᵥ w) ⬝ᵥ (T.C x *ᵥ (B *ᵥ u)) := by
      rw [T.swap,hb _ (T.mem _),T.swap]
    _ = J (B *ᵥ u) ⬝ᵥ (T.C x *ᵥ (D *ᵥ w)) := by
      have eq := ha _ (T.mem x) (J (D *ᵥ w)) (J (B *ᵥ u))
      rwa [hj,hj] at eq
    _ = _ := by rw [T.swap,hd _ (T.mem _),T.swap,hd _ (T.mem _)]

end Test

theorem singular [IsAlgClosed K] (T : Test (E d v))
    (R : Relation d v) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (two : 2 ≤ Module.finrank K (Z d v))
    (A : Mat K) (ha : A ∈ P (E d v)) : Singular A := by
  by_contra inv
  have sur := surject inv
  let J := LinearEquiv.ofBijective A.mulVecLin ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  exact JointEigen.impossible d v R hv hp cov two J.symm
    (T.commute ha inv J.symm (fun x => J.apply_symm_apply x))

/-- A spanning family without common kernel contains a member
with two independent image vectors. -/
lemma two_images (span : Spans F) (det : Detects F) :
    ∃ A ∈ P F, ∃ u y, A *ᵥ u ≠ 0 ∧ A *ᵥ y ∉ K ∙ (A *ᵥ u) := by
  by_contra! line
  obtain ⟨A,ha,na⟩ := det (Pi.single 0 1) (by simp)
  let x := A *ᵥ Pi.single 0 1
  have nx : x ≠ 0 := na
  obtain ⟨s,ns,hs,_⟩ := common_kernel (Placement.row x) (Placement.row x)
  have sx : s ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hs
  have zero : s ᵥ* A = 0 := by
    funext i
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (line A ha _ (Pi.single i 1) na)
    have h := dotProduct_mulVec s A (Pi.single i 1)
    rw [dotProduct_single_one,← ht,dotProduct_smul,sx,smul_zero] at h
    exact h.symm
  obtain ⟨k,nk,ak⟩ := OneWord.kernel ⟨s,ns,zero⟩
  have key (B) (hb : B ∈ P F) (nz : B *ᵥ k ≠ 0) (u) : B *ᵥ u ∈ K ∙ x := by
    have h := line (B+A) ((P F).add_mem hb ha) k (Pi.single 0 1)
      (by rw [add_mulVec,ak,add_zero]; exact nz)
    rw [add_mulVec,add_mulVec,ak,add_zero] at h
    have h' : x ∈ K ∙ (B *ᵥ k) := by
      simpa [x] using (K ∙ (B *ᵥ k)).sub_mem h (line B hb _ (Pi.single 0 1) nz)
    exact Submodule.mem_span_singleton_trans (line B hb _ _ nz) (Extras.reverse_line nx h')
  obtain ⟨D,hd,nd⟩ := det k nk
  obtain ⟨B,hb,u,hu⟩ := span s ns
  have mem : B *ᵥ u ∈ K ∙ x := by
    by_cases hz : B *ᵥ k = 0
    · have h := key (B+D) ((P F).add_mem hb hd)
        (by rw [add_mulVec,hz,zero_add]; exact nd) u
      rw [add_mulVec] at h
      simpa using (K ∙ x).sub_mem h (key D hd nd u)
    · exact key B hb hz u
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
  exact hu (by rw [← ht,dotProduct_smul,sx,smul_zero])

/-- At a rank-two member A, the reciprocal test at the kernel
vector k is a rank-one matrix. Symmetry imposes one common
hyperplane on every member B that leaves the image plane of A. -/
lemma hyperplane (T : Test F) {A : Mat K} (ha : A ∈ P F)
    {u y : Vec 3 K} (hu : A *ᵥ u ≠ 0) (hy : A *ᵥ y ∉ K ∙ (A *ᵥ u))
    {k s : Vec 3 K} (nk : k ≠ 0) (ak : A *ᵥ k = 0) (ns : s ≠ 0) (sa : s ᵥ* A = 0) :
    ∃ l : Vec 3 K, l ≠ 0 ∧ ∀ B ∈ P F,
      (∀ w : Vec 3 K, l ⬝ᵥ w = 0 → s ⬝ᵥ (B *ᵥ w) = 0) ∧
      (∀ z, s ⬝ᵥ (B *ᵥ z) ≠ 0 → B *ᵥ k ≠ 0) ∧
      (s ⬝ᵥ (B *ᵥ k) = 0 → (∃ z, s ⬝ᵥ (B *ᵥ z) ≠ 0) → l ⬝ᵥ k = 0) := by
  obtain ⟨e,he⟩ := normalize ns
  have hit : s ⬝ᵥ e = 1 := (dotProduct_comm _ _).trans he
  have hn : s ⬝ᵥ e ≠ 0 := hit.symm ▸ one_ne_zero
  have kill (x) : s ⬝ᵥ (A *ᵥ x) = 0 := by rw [dotProduct_mulVec,sa,zero_dotProduct]
  have vanish (w) : T.C k *ᵥ (A *ᵥ w) = 0 := by
    funext i
    have hh := T.swap (Pi.single i 1) k (A *ᵥ w)
    rw [single_dotProduct,one_mul,ha _ (T.mem _) k w,ak,mulVec_zero,dotProduct_zero] at hh
    exact hh
  let l := T.C k *ᵥ e
  have nl : l ≠ 0 := fun hz => T.nonzero _ nk
    (matrix_zero hn (kill _) (kill _) hu hy hz (vanish u) (vanish y))
  have factor (q : Vec 3 K) : T.C k *ᵥ q = (s ⬝ᵥ q) • l := by
    obtain ⟨a,b,c,rfl⟩ := Internal.basis hn (kill _) (kill _) hu hy q
    simp [mulVec_add,mulVec_smul,vanish,dotProduct_add,dotProduct_smul,kill,hit,l]
  obtain ⟨t,ht⟩ := normalize nl
  refine ⟨l,nl,fun B hb => ?_⟩
  have row (p q) : (s ⬝ᵥ (B *ᵥ p)) * (q ⬝ᵥ l) = (s ⬝ᵥ (B *ᵥ q)) * (p ⬝ᵥ l) := by
    have h := hb _ (T.mem k) q p
    rwa [factor,factor,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  refine ⟨fun w hw => ?_,fun z hz hk => ?_,fun h ⟨z,hz⟩ => ?_⟩
  · have h := row w t
    rwa [ht,dotProduct_comm w l,hw,mul_zero,mul_one] at h
  · have h := T.swap t k (B *ᵥ z)
    rw [factor,dotProduct_smul,ht,smul_eq_mul,mul_one,hb _ (T.mem _) k z,hk,mulVec_zero,
      dotProduct_zero] at h
    exact hz h
  · have e := row z k
    rw [h,zero_mul,dotProduct_comm k l] at e
    exact (mul_eq_zero.mp e).resolve_left hz

end
end MatrixAlgebras.R017773.Cubic
