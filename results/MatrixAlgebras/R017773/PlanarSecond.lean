import MatrixAlgebras.R017773.CubicPlane

/-!
Every first-conductor word has planar support when the second
conductor has dimension at least two. The last obstruction to a
nonplanar word is the compressed-plane alternative. At every point
of this plane, the second conductor would induce an isomorphism
onto the fixed two-dimensional row space v⊥, contrary to the
existence of an eigenvector.
-/
namespace MatrixAlgebras.R017773.Cubic
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.SecondRelation
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {v : Vec 3 K}

lemma pencil {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    [Module.Finite K V] [Module.Finite K W] [IsAlgClosed K]
    (A B : V →ₗ[K] W) (high : 2 ≤ Module.finrank K V) (small : Module.finrank K W ≤ 2)
    (inj : Function.Injective A) : ∃ u : V, u ≠ 0 ∧ ∃ t : K, B u = t • A u := by
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) (small.trans high)
  have pos : 0 < Module.finrank K V := by omega
  have := Module.finrank_pos_iff.mp pos
  let e := LinearEquiv.ofBijective A
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩
  let T := e.symm.toLinearMap.comp B
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u,hu⟩ := ht.exists_hasEigenvector
  have h : e.symm (B u) = t • u := hu.apply_eq_smul
  refine ⟨u,(Module.End.hasEigenvector_iff.mp hu).2,t,?_⟩
  have a := congrArg e h
  rw [LinearEquiv.apply_symm_apply,map_smul] at a
  exact a

lemma row_dim (hv : v ≠ 0) : Module.finrank K (Placement.row v).ker ≤ 2 := by
  have h := (Placement.row v).finrank_range_add_finrank_ker
  have sur : Function.Surjective (Placement.row v) := by
    obtain ⟨t,ht⟩ := normalize hv
    intro a
    refine ⟨a • t,?_⟩
    change v ⬝ᵥ (a • t) = a
    rw [dotProduct_smul,dotProduct_comm,ht,smul_eq_mul,mul_one]
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self,
    show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  omega

def sample (d : SquareAlgorithm K r) (v t u : Vec 3 K) :
    ↥(Z d v) →ₗ[K] ↥(Placement.row v).ker :=
  ((row_map v t).comp (second_product d v u)).codRestrict _ (by
    intro B
    change v ⬝ᵥ (t ᵥ* (second_product d v u B).val) = 0
    have h : (second_product d v u B).val *ᵥ v = 0 := (second_product d v u B).property
    rw [dotProduct_comm,← dotProduct_mulVec,h,dotProduct_zero])

lemma injective (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    {u x t : Vec 3 K} (hu : u ≠ 0) (ht : t ⬝ᵥ x = 1)
    (line : ∀ B w, X d v u B w ∈ K ∙ x) : Function.Injective (sample d v t u) := by
  suffices ∀ B, sample d v t u B = 0 → B = 0 from
    fun B C h => sub_eq_zero.mp (this (B-C) (by
      have he := (sample d v t u).map_add (B-C) C
      rw [sub_add_cancel B C,h] at he
      exact add_right_cancel (he.symm.trans (zero_add _).symm)))
  intro B hb
  have zero : (second_product d v u B).val = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (line B (Pi.single j 1))
    have h : t ᵥ* (second_product d v u B).val = 0 := congrArg Subtype.val hb
    have eq : t ⬝ᵥ X d v u B (Pi.single j 1) = 0 := by
      rw [X,dotProduct_mulVec,h,zero_dotProduct]
    rw [← ha,dotProduct_smul,ht,smul_eq_mul,mul_one] at eq
    change X d v u B (Pi.single j 1) = _
    rw [← ha,eq,zero_smul,zero_mulVec]
  apply second_zero d v cov hp hu
  intro i
  rw [← second_eval]
  change External.betaForm d i (second_product d v u B).val = 0
  rw [zero,map_zero]

lemma exclude [IsAlgClosed K] (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (high : 2 ≤ Module.finrank K (Z d v))
    {l x : Vec 3 K} (nx : x ≠ 0) (line : ∀ A ∈ P (E d v),
      ∀ u : Vec 3 K, l ⬝ᵥ u = 0 → A *ᵥ u ∈ K ∙ x) : False := by
  obtain ⟨t,ht⟩ := normalize nx
  have inj (w : Vec 3 K) (hw : w ≠ 0) (lw : l ⬝ᵥ w = 0) :
      Function.Injective (sample d v t w) := by
    apply injective hp cov hw ht
    intro B y
    rw [← Left.applied]
    exact line _ (Left.lift_mem d v B y) w lw
  obtain ⟨u,nu,lu,_⟩ := common_kernel (Placement.row l) (Placement.row l)
  change l ⬝ᵥ u = 0 at lu
  obtain ⟨y,ly,ny⟩ := Internal.perpendicular (a := l) nu
  obtain ⟨B,nb,c,hc⟩ := pencil (K := K) (V := ↥(Z d v)) (W := ↥(Placement.row v).ker)
    (sample d v t u) (sample d v t y) high (row_dim hv) (inj u nu lu)
  have hn : y - c • u ≠ 0 := fun he =>
    ny (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp he).symm⟩)
  have hl : l ⬝ᵥ (y - c • u) = 0 := by rw [dotProduct_sub,dotProduct_smul,ly,lu,smul_zero,sub_zero]
  apply nb
  apply inj _ hn hl
  rw [map_zero]
  have he : second_product d v (y-c • u) B = second_product d v y B - c • second_product d v u B := by
    rw [eq_sub_iff_add_eq]
    change (∑ a, (y-c • u) a • B.val.1 a) + c • (∑ a, u a • B.val.1 a) =
      ∑ a, y a • B.val.1 a
    rw [Finset.smul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← mul_smul,← add_smul,sub_add_cancel]
  apply Subtype.ext
  change row_map v t (second_product d v (y-c • u) B) = 0
  rw [he,map_sub,map_smul,sub_eq_zero]
  exact congrArg Subtype.val hc

variable {L : Type*} [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] [IsAlgClosed L]
variable {d : SquareAlgorithm L r} {v : Vec 3 L}

theorem planar_of_two (size : r ≤ 21) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (hs : Quadrics.Stable d v) (two : 2 ≤ Module.finrank L (Z d v))
    {C : Triple L} (hc : C ∈ D d v) : planar d v C := by
  by_contra non
  obtain ⟨T⟩ := test hv hp hc non
  obtain ⟨R⟩ := relation d v size hv hp cov hs (by omega)
  have all := singular T R hv hp cov two
  have span := Left.span d v (spanning d v hv hp cov hs two)
  have det := Left.detect d v hp cov two
  obtain ⟨l,x,_,nx,line⟩ := compression T all span det
  exact exclude hv hp cov two nx line

end
end MatrixAlgebras.R017773.Cubic
