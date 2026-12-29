import MatrixAlgebras.R017773.Simultaneous
import MatrixAlgebras.R017773.Alternatives

/-!
A first conductor on a plane. The joint symmetrizer condition forces a unique common
kernel direction on the tests. A singular member of the two-dimensional
pencil supplies two rows with vanishing mixed product.
-/
namespace MatrixAlgebras.R017773.PlaneFirst
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Joint
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

structure Setup (d : SquareAlgorithm K 21) (v : Vec 3 K) where
  C : Triple K
  G : Support 21
  l : Vec 3 K
  x : Vec 3 K
  hv : v ≠ 0
  hp : ∀ i, point d v i ≠ 0
  hc : C ∈ D d v
  group : G = support d C
  many : ¬ TwoDirections d v C
  hl : l ≠ 0
  sub : G ⊆ Frame.labels d l
  hx : x ≠ 0
  miss : ∀ M, Supported d G M → M *ᵥ x = 0
  span : Spanning d v ∨
    ∀ y : Vec 3 K, (∀ u, combine (C := C) u *ᵥ y = 0) → y ∈ K ∙ x

variable (P : Setup d v)

def T := combine (C := P.C)

lemma supp (u : Vec 3 K) : Supported d P.G (T P u) := by
  intro i hi
  change gammaForm d i (∑ a, u a • P.C a) = 0
  rw [map_sum]
  exact sum_eq_zero fun a _ => by
    rw [map_smul, show gammaForm d i (P.C a) = 0 from
      on_support d P.C a i (by rwa [← P.group]),smul_zero]

lemma symm (u : Vec 3 K) : Sym d v (T P u) :=
  sym d v (combine_mem P.hv P.hp P.hc (subset_univ _) _)

lemma exchange (u t : Vec 3 K) : u ᵥ* T P t = t ᵥ* T P u := by
  funext j
  simp only [T,combine,LinearMap.coe_mk,AddHom.coe_mk,vecMul,dotProduct,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [reciprocity P.hv P.hc a b j]; ring

lemma eval (u : Vec 3 K) {i} (hi : i ∈ P.G) :
    gamma d i (T P u) = 0 ↔ b d u i v = 0 :=
  combine_eval P.hp P.hc _ _ (P.group ▸ hi)

lemma plane {i} (hi : i ∈ P.G) (w : Vec 3 K) : P.l ⬝ᵥ (U d i *ᵥ w) = 0 :=
  Frame.mem_labels.mp (P.sub hi) w

lemma common {u : Vec 3 K} (hu : u ∉ K ∙ P.l) :
    ∃ a : Vec 3 K, a ≠ 0 ∧ ∀ w, P.l ⬝ᵥ w = 0 → u ⬝ᵥ w = 0 → w ∈ K ∙ a := by
  obtain ⟨a,ha,la,ua⟩ := common_kernel (Placement.row P.l) (Placement.row u)
  change P.l ⬝ᵥ a = 0 at la
  change u ⬝ᵥ a = 0 at ua
  obtain ⟨t,ht⟩ := normalize P.hl
  refine ⟨a,ha,fun w lw uw => ?_⟩
  by_contra nw
  apply hu
  apply Extras.vector_in_line P.hl
  intro z hz
  obtain ⟨i,j,h⟩ := OneWord.decompose
    (u := t) (by rw [dotProduct_comm,ht]; exact one_ne_zero)
    la lw ha nw (show P.l ⬝ᵥ z = 0 by rwa [dotProduct_comm])
  rw [h,add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm a,
    dotProduct_comm w,ua,uw,smul_zero,smul_zero,add_zero]

lemma off {u t : Vec 3 K} (hu : u ∉ K ∙ P.l) (ht : t ∉ K ∙ P.l) :
    ∃ i ∈ P.G, b d u i v ≠ 0 ∧ b d t i v ≠ 0 := by
  obtain ⟨a,_,ha⟩ := common P hu
  obtain ⟨c,_,hc⟩ := common P ht
  by_contra! no
  apply P.many
  refine ⟨a,c,fun i hi => ?_⟩
  rw [← P.group] at hi
  by_cases h : b d u i v = 0
  · exact Or.inl (ha _ (plane P hi v) h)
  exact Or.inr (hc _ (plane P hi v) (no i hi h))

lemma nonzero {u : Vec 3 K} (hu : u ∉ K ∙ P.l) : T P u ≠ 0 := by
  obtain ⟨i,hi,ne,_⟩ := off P hu hu
  intro h
  exact ne ((eval P u hi).mp (by simp [h,gamma]))

lemma detect {u z : Vec 3 K} (hu : u ∉ K ∙ P.l)
    (zero : ∀ i ∈ P.G, b d u i z = 0) : z = 0 := by
  by_contra nz
  obtain ⟨y,hy⟩ := normalize nz
  apply nonzero P hu
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [zero_mulVec]
  funext a
  let e : Vec 3 K := Pi.single a 1
  have eq := Internal.pair (supp P e) u z (vecMulVec (Pi.single j 1) y)
  rw [sum_eq_zero (fun i hi => by rw [zero i hi,zero_mul,zero_mul]),
    Frame.outer_mulVec,hy,one_smul,dotProduct_mulVec,exchange,← dotProduct_mulVec] at eq
  simpa [e,single_dotProduct] using eq.symm

lemma unique {y : Vec 3 K} (zero : ∀ u, T P u *ᵥ y = 0) : y ∈ K ∙ P.x := by
  by_contra ny
  have span : Spanning d v := P.span.resolve_right (fun uniq => ny (uniq y zero))
  obtain ⟨a,ha,ax,ay⟩ := common_kernel (Placement.row P.x) (Placement.row y)
  have ax' : a ⬝ᵥ P.x = 0 := (dotProduct_comm _ _).trans ax
  have ay' : a ⬝ᵥ y = 0 := (dotProduct_comm _ _).trans ay
  obtain ⟨z,B,w,hz⟩ := span a ha
  let t := X d v z B w
  have cost (u b : Vec 3 K) : ∃ c : K, T P u *ᵥ b = c • (T P u *ᵥ t) := by
    obtain ⟨i,j,k,rfl⟩ := Internal.basis hz ax' ay' P.hx ny b
    refine ⟨i,?_⟩
    rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,
      P.miss _ (supp P _),zero,smul_zero,smul_zero,add_zero,add_zero]
  obtain ⟨u,hu,nu⟩ := Internal.perpendicular (a := T P z *ᵥ t) P.hl
  apply nonzero P nu
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [zero_mulVec]
  obtain ⟨c,hc⟩ := cost u (Pi.single j 1)
  have eq : T P u *ᵥ t = 0 := by
    funext e
    let p : Vec 3 K := Pi.single e 1
    obtain ⟨b,hb⟩ := cost z (X d v p B w)
    have he : p ⬝ᵥ (T P u *ᵥ t) = 0 := by
      rw [show t = _ from rfl, symm P u B w p z,dotProduct_mulVec,exchange P,← dotProduct_mulVec,
        hb,dotProduct_smul,dotProduct_comm,hu,smul_zero]
    simpa [p,single_dotProduct] using he
  rw [hc,eq,smul_zero]


def sample (a t : Vec 3 K) :
    ↥(Placement.row a).ker →ₗ[K] ↥(Placement.row P.x).ker :=
  ((T P t).vecMulLinear.comp (Placement.row a).ker.subtype).codRestrict _ (by
    intro u
    change P.x ⬝ᵥ (u.val ᵥ* T P t) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,P.miss _ (supp P t),dotProduct_zero])

theorem mixed [IsAlgClosed K] :
    ∃ p q : Vec 3 K, p ∉ K ∙ P.l ∧ q ∉ K ∙ P.l ∧ p ᵥ* T P q = 0 := by
  obtain ⟨a,ha⟩ := normalize P.hl
  obtain ⟨t,ht,ta,_⟩ := common_kernel (Placement.row a) (Placement.row a)
  obtain ⟨z,za,nz⟩ := Internal.perpendicular (a := a) ht
  have many : 2 ≤ Module.finrank K (Placement.row a).ker := by
    have h := (Placement.row a).finrank_range_add_finrank_ker
    have bnd := Submodule.finrank_le (Placement.row a).range
    rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
    rw [Module.finrank_self] at bnd
    omega
  have miss {u : Vec 3 K} (nu : u ≠ 0) (au : a ⬝ᵥ u = 0) : u ∉ K ∙ P.l := by
    intro he
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp he
    rw [dotProduct_smul,ha,smul_eq_mul,mul_one] at au
    exact nu (by rw [au,zero_smul])
  by_cases inj : Function.Injective (sample P a t)
  · obtain ⟨u,nu,c,hc⟩ := Cubic.pencil (sample P a t) (sample P a z) many (Cubic.row_dim P.hx) inj
    have nz' : z - c • t ≠ 0 := fun hz =>
      nz (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp hz).symm⟩)
    have az : a ⬝ᵥ (z - c • t) = 0 := by
      rw [dotProduct_sub,dotProduct_smul,za,show a ⬝ᵥ t = 0 from ta,smul_zero,sub_zero]
    refine ⟨u.val,z - c • t,miss (fun h => nu (Subtype.ext h)) u.property,miss nz' az,?_⟩
    rw [map_sub,map_smul,vecMul_sub,vecMul_smul,sub_eq_zero]
    exact congrArg Subtype.val hc
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at inj
  push Not at inj
  obtain ⟨u,hu,nu⟩ := inj
  exact ⟨u.val,t,miss (fun h => nu (Subtype.ext h)) u.property,miss ht ta,congrArg Subtype.val hu⟩

end
end MatrixAlgebras.R017773.PlaneFirst

