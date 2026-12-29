import MatrixAlgebras.R017773.Frontier
import MatrixAlgebras.R017773.CubicPlane

/-! Scalar tests on the two-dimensional first conductor. At a
rank-two joint symmetrizer its left kernel annihilates all joint
symmetrizers. At a rank-one member one nonzero conductor kills its
image identically. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}
variable (R : Ready d v) (hd : Module.finrank K (D d v) = 2)
variable (non : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C)

include R in
lemma mem (C : D d v) (u) : first_product d v u C ∈ E d v :=
  combine_mem R.generic.1 R.nonzero C.property (subset_univ _) _

include R non in
lemma active (C : D d v) (nc : C ≠ 0) (nu : u ≠ 0) : first_product d v u C ≠ 0 := by
  intro zero
  refine non _ C.property (fun e => nc (Subtype.ext e)) ⟨u,nu,?_⟩
  intro i hi
  apply (combine_eval R.nonzero C.property u i hi).mp
  change gamma d i (first_product d v u C) = 0
  simp [zero,gamma]

include R in
lemma exchange (C : D d v) (u z w : Vec 3 K) :
    u ⬝ᵥ (first_product d v z C *ᵥ w) = z ⬝ᵥ (first_product d v u C *ᵥ w) := by
  change u ⬝ᵥ ((∑ a,z a • C.val a) *ᵥ w) = z ⬝ᵥ ((∑ a,u a • C.val a) *ᵥ w)
  simp only [mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun e _ => by rw [reciprocity R.generic.1 C.property a b e]; ring

include hd in
lemma select (u t x : Vec 3 K) :
    ∃ C : D d v, C ≠ 0 ∧ u ⬝ᵥ (first_product d v t C *ᵥ x) = 0 := by
  let f : ↥(D d v) →ₗ[K] K := {
    toFun C := u ⬝ᵥ (first_product d v t C *ᵥ x)
    map_add' C T := by rw [map_add,add_mulVec,dotProduct_add]
    map_smul' a C := by rw [map_smul,smul_mulVec,dotProduct_smul]; rfl }
  have h : f.ker ≠ ⊥ := by
    intro e
    have h := Submodule.finrank_le f.range
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp e),hd,Module.finrank_self] at h
    omega
  obtain ⟨C,hC,nC⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨C,nC,hC⟩

lemma one_coordinate (ha : A ∈ P (E d v)) {T : Mat K} (ht : T ∈ E d v)
    (short : ∀ z, ∃ c : K, T *ᵥ (A *ᵥ z) = c • (T *ᵥ (A *ᵥ q)))
    (zero : q ⬝ᵥ (T *ᵥ (A *ᵥ q)) = 0) : T *ᵥ (A *ᵥ q) = 0 := by
  funext i
  obtain ⟨b,hb⟩ := short (Pi.single i 1)
  have e := ha T ht (Pi.single i 1) q
  rw [single_dotProduct,one_mul,hb,dotProduct_smul,zero,smul_zero] at e
  exact e

include R hd in
lemma collapse (ha : A ∈ P (E d v))
    (short : ∀ T ∈ E d v, ∀ z, ∃ c : K, T *ᵥ (A *ᵥ z) = c • (T *ᵥ (A *ᵥ q))) :
    ∃ C : D d v, C ≠ 0 ∧ ∀ u, first_product d v u C *ᵥ (A *ᵥ q) = 0 := by
  obtain ⟨C,nc,h⟩ := select hd q q (A *ᵥ q)
  have kill := one_coordinate ha (mem R C q) (short _ (mem R C q)) h
  refine ⟨C,nc,fun u => one_coordinate ha (mem R C u) (short _ (mem R C u)) ?_⟩
  rw [exchange R,kill,dotProduct_zero]

include R in
lemma left_null (ha : A ∈ P (E d v)) (hk : A *ᵥ k = 0) (C : D d v) (z) :
    first_product d v k C *ᵥ (A *ᵥ z) = 0 := by
  funext i
  have h := exchange R C (Pi.single i 1) k (A *ᵥ z)
  rw [single_dotProduct,one_mul,ha _ (mem R _ _),hk,mulVec_zero,dotProduct_zero] at h
  exact h

include R hd non in
lemma same_plane (ha : A ∈ P (E d v)) (hk : A *ᵥ k = 0) (nk : k ≠ 0) (sa : s ᵥ* A = 0)
    (hu : A *ᵥ u ≠ 0) (hq : A *ᵥ q ∉ K ∙ (A *ᵥ u))
    (hb : B ∈ P (E d v)) (z : Vec 3 K) : s ⬝ᵥ (B *ᵥ z) = 0 := by
  by_contra h
  obtain ⟨C,nc,hc⟩ := select hd z k (B *ᵥ z)
  have annih (p : Vec 3 K) : s ⬝ᵥ (A *ᵥ p) = 0 := by rw [dotProduct_mulVec,sa,zero_dotProduct]
  have killed (y) := left_null R ha hk C y
  have main : first_product d v k C *ᵥ (B *ᵥ z) = 0 := by
    refine one_coordinate hb (mem R C k) ?_ hc
    intro w
    obtain ⟨a,b,c,e⟩ := Internal.basis h (annih u) (annih q) hu hq (B *ᵥ w)
    refine ⟨a,?_⟩
    rw [e]
    simp [mulVec_add,mulVec_smul,killed]
  exact active R non C nc nk (Family.matrix_zero h (annih u) (annih q) hu hq main (killed u) (killed q))

include R non in
lemma absent (C : D d v) (nc : C ≠ 0) {x : Vec 3 K} (nx : x ≠ 0)
    (zero : ∀ u, first_product d v u C *ᵥ x = 0)
    (hb : B ∈ P (E d v)) (inv : ¬ Singular B) : False := by
  obtain ⟨z,hz⟩ := Family.surject inv x
  change B *ᵥ z = x at hz
  have nz : z ≠ 0 := fun he => nx (by rw [← hz,he,mulVec_zero])
  apply active R non C nc nz
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨w,hw⟩ := Family.surject inv (Pi.single i 1)
  change B *ᵥ w = _ at hw
  rw [zero_mulVec,← hw]
  funext j
  have eq := exchange R C (Pi.single j 1) z (B *ᵥ w)
  rw [single_dotProduct,one_mul,hb _ (mem R _ _),hz,zero,dotProduct_zero] at eq
  exact eq

include R hd non in
theorem invertible_case (hb : B ∈ P (E d v)) (inv : ¬ Singular B)
    (ha : A ∈ P (E d v)) (na : A ≠ 0) : ¬ Singular A := by
  intro sing
  obtain ⟨u,hu⟩ : ∃ u, A *ᵥ u ≠ 0 := by
    by_contra! h
    exact na (Matrix.ext_of_mulVec_single fun i => by rw [h,zero_mulVec])
  obtain ⟨k,nk,hk⟩ := OneWord.kernel sing
  obtain ⟨s,ns,sa⟩ := sing
  have line (z) : A *ᵥ z ∈ K ∙ (A *ᵥ u) := by
    by_contra ne
    apply ns
    funext i
    obtain ⟨w,hw⟩ := Family.surject inv (Pi.single i 1)
    change B *ᵥ w = _ at hw
    have h := same_plane R hd non ha hk nk sa hu ne hb w
    rwa [hw,dotProduct_single_one] at h
  obtain ⟨C,nc,h⟩ := collapse R hd ha (q:=u) (by
    intro T _ z
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line z)
    exact ⟨c,by rw [← hc,mulVec_smul]⟩)
  exact absent R non C nc hu h hb inv

end
end MatrixAlgebras.R017773.TwoImage
