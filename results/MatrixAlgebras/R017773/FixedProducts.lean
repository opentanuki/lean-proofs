import MatrixAlgebras.R017773.Conductor

/-! Independence of all eighteen projected products at a fixed atom.
Five independent tests vanishing on the high restrictions and four
independent row projections leave exactly fourteen dimensions in the
kernel of the projection through y. -/

namespace MatrixAlgebras.R017773.FixedProducts
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Incidence
open MatrixAlgebras.R017773.Sampling MatrixAlgebras.R017773.Response
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {B : Mat K} {X : Support 21}
variable {E : AtomData d B X}

section Kernel
variable (Q : Pair E)

/-- The projection via y of the eighteen product columns. -/
def project := Fintype.linearCombination K (fun i : ↥Xᶜ => product Q i.val)

lemma projection_rank (h : Regular Q) : 4 ≤ Module.finrank K (project Q).range := by
  obtain ⟨J,hj,hc,hli⟩ := h.rank
  let L := Fintype.linearCombination K (fun i : J => product Q i.val)
  have sub : L.range ≤ (project Q).range := by
    rw [project,show L = _ from rfl,Fintype.range_linearCombination,Fintype.range_linearCombination]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val,hj j.property⟩,rfl⟩
  have hi : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_coe,hc] at le
  exact le

variable {ι : Type*} [Fintype ι]
variable (M : (ι → K) →ₗ[K] Mat K) (t : Fin 21 → K)

def encode (d : SquareAlgorithm K 21) (X : Support 21)
    (M : (ι → K) →ₗ[K] Mat K) (t : Fin 21 → K) :
    (Mat K × (ι → K)) →ₗ[K] (↥Xᶜ → K) where
  toFun w i := mixed (d := d) t (w.1,M w.2) i.val
  map_add' w w' := by
    funext i
    change External.gammaForm d i.val (w.1 + w'.1) +
      t i.val * External.gammaForm d i.val (M (w.2 + w'.2)) = _
    rw [map_add,map_add,map_add]
    change gamma d i.val w.1 + gamma d i.val w'.1 +
      t i.val * (gamma d i.val (M w.2) + gamma d i.val (M w'.2)) = _
    simp only [Pi.add_apply,mixed]
    ring
  map_smul' c w := by
    funext i
    change External.gammaForm d i.val (c • w.1) +
      t i.val * External.gammaForm d i.val (M (c • w.2)) = _
    rw [map_smul,map_smul,map_smul]
    change c * gamma d i.val w.1 + t i.val * (c * gamma d i.val (M w.2)) = _
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mixed]
    ring

/-- The complete row product, before projecting via y. -/
def column (i : Fin 21) : Matrix (Fin 3) (Fin 3 × Fin 3) K :=
  Matrix.of fun a ce => (U d i *ᵥ Q.z 0) a * V d i ce.1 ce.2

def allProducts := Fintype.linearCombination K (fun i : ↥Xᶜ => column Q i.val)

theorem ker_sub : (allProducts Q).ker ≤ (project Q).ker := by
  intro f hf
  have hz : allProducts Q f = 0 := hf
  change project Q f = 0
  ext a e
  rw [project,Fintype.linearCombination_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,product,vecMulVec_apply,
    Matrix.zero_apply]
  calc
    _ = ∑ c, E.y c * (allProducts Q f) a (c,e) := by
      simp only [allProducts,Fintype.linearCombination_apply,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,column,Matrix.of_apply,Matrix.vecMul,dotProduct,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hz]

variable (ht : ∀ i ∉ X, i ∉ high Q → U d i *ᵥ Q.z 1 = t i • (U d i *ᵥ Q.z 0))
variable (hm : ∀ w, ∀ i ∈ high Q, gamma d i (M w) = 0)

include ht hm

omit [Fintype ι] in
lemma safe : (encode d X M t).range ≤ (project Q).ker := by
  rintro _ ⟨w,rfl⟩
  change project Q (encode d X M t w) = 0
  rw [project,Fintype.linearCombination_apply]
  exact (sum_coe_sort Xᶜ (fun i => mixed (d := d) t (w.1,M w.2) i • product Q i)).trans
    (relation Q t ht _ (hm w.2))

omit [Fintype ι] in
lemma encode_ker (h : Regular Q) (inj : Function.Injective M)
    (w : Mat K × (ι → K)) (hw : allProducts Q (encode d X M t w) = 0) : w = 0 := by
  have he (a c e : Fin 3) : Q.z 0 c * w.1 a e + Q.z 1 c * M w.2 a e = 0 := by
    rw [← recover Q t ht (w.1,M w.2) (hm w.2)]
    have hp := congrArg (fun N => N a (c,e)) hw
    simp only [allProducts,Fintype.linearCombination_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.zero_apply,column,Matrix.of_apply] at hp
    rw [← sum_coe_sort]
    exact Eq.trans (sum_congr rfl fun j _ => mul_comm _ _) hp
  have both (a e) := independent_z Q h _ _ (fun c => he a c e)
  apply Prod.ext
  · exact Matrix.ext fun a e => (both a e).1
  · change w.2 = 0
    apply inj
    rw [map_zero]
    exact Matrix.ext fun a e => (both a e).2

lemma fill (h : Regular Q) (inj : Function.Injective M) (hx : X ∈ parts d 1)
    (hc : Fintype.card ι = 5) : (encode d X M t).range = (project Q).ker := by
  have henc : Function.Injective (encode d X M t) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    exact encode_ker Q M t ht hm h inj w (by rw [hw,map_zero])
  apply Submodule.eq_of_le_of_finrank_le (safe Q M t ht hm)
  rw [LinearMap.finrank_range_of_inj henc]
  have he := (project Q).finrank_range_add_finrank_ker
  have hl := projection_rank Q h
  simp only [Mat,Module.finrank_prod,Module.finrank_matrix,Fintype.card_fin,
    Module.finrank_self,Module.finrank_pi,Fintype.card_coe,card_compl,
    parts_triple d 1 X hx,hc] at he hl ⊢
  omega

omit ht in
theorem independent (h : Regular Q) (inj : Function.Injective M) (hx : X ∈ parts d 1)
    (hc : Fintype.card ι = 5) : LinearIndependent K (fun i : ↥Xᶜ => column Q i.val) := by
  have hex (i : Fin 21) : ∃ c : K, i ∉ X → i ∉ high Q →
      U d i *ᵥ Q.z 1 = c • (U d i *ᵥ Q.z 0) := by
    by_cases hi : i ∈ X
    · exact ⟨0,fun h' => False.elim (h' hi)⟩
    by_cases hh : i ∈ high Q
    · exact ⟨0,fun _ h' => False.elim (h' hh)⟩
    obtain ⟨c,hc'⟩ := scalar Q h i hi hh
    exact ⟨c,fun _ _ => hc'⟩
  choose s hs using hex
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  change Function.Injective (allProducts Q)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  have hp := ker_sub Q (show f ∈ (allProducts Q).ker from hf)
  rw [← fill Q M s hs hm h inj hx hc] at hp
  obtain ⟨w,rfl⟩ := hp
  rw [encode_ker Q M s hs hm h inj w hf,map_zero]

end Kernel

section Group
variable (Q : Pair E) {G : Support 21} {a : Vec 3 K}

lemma independent_V (h : Regular Q) (li : LinearIndependent K (fun i : ↥Xᶜ => column Q i.val))
    (sub : G ⊆ Xᶜ) (line : ∀ i ∈ G, U d i *ᵥ Q.z 0 ∈ K ∙ a) :
    LinearIndependent K (fun i : G => V d i.val) := by
  have coeff (i : G) := Submodule.mem_span_singleton.mp (line _ i.property)
  choose b hb using coeff
  have nz (i : G) : b i ≠ 0 := by
    intro hi
    apply h.generic i.val (mem_compl.mp (sub i.property))
    rw [← hb,hi,zero_smul]
  let f : G → ↥Xᶜ := fun i => ⟨i.val,sub i.property⟩
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun j : ↥Xᶜ => j.val) he)
  have hh : LinearIndependent K (fun i : G => column Q i.val) := li.comp f inj
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he : (∑ j : G, (c j / b j) • column Q j.val) = 0 := by
    ext u ce
    have hz := congrArg (fun M : Mat K => M ce.1 ce.2) hc
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul] at hz ⊢
    calc
      _ = a u * ∑ j : G, c j * V d j.val ce.1 ce.2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [column,Matrix.of_apply,← hb,Pi.smul_apply,smul_eq_mul]
        calc
          _ = ((c j / b j) * b j) * (a u * V d j.val ce.1 ce.2) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (nz j)]; ring
      _ = 0 := by rw [hz,mul_zero]
  exact (div_eq_zero_iff.mp (Fintype.linearIndependent_iff.mp hh _ he i)).resolve_right (nz i)

end Group

section Tests

/-- A shortened stationary group before proving V independence. -/
structure Group (E : AtomData d B X) (G : Support 21) where
  a : Vec 3 K
  s : Vec 3 K
  live : G.Nonempty
  sub : G ⊆ Xᶜ
  active : ∀ i ∈ G, gamma d i (vecMulVec a s) ≠ 0
  support : ∀ i, gamma d i (vecMulVec a s) ≠ 0 → i ∈ G ∨ i ∈ X
  fixed : ∀ i ∈ G, ∀ z, E.y ⬝ᵥ z = 0 → U d i *ᵥ z ∈ K ∙ a

structure Tests (E : AtomData d B X) where
  groups : AtomGraph.Part (Fin 21)
  disjoint : (groups : Set (Support 21)).PairwiseDisjoint id
  five : groups.card = 5
  total : ∑ g ∈ groups, g.card = 13
  data : ∀ g : groups, Group E g.val

variable (P : Tests E)

def matrix (g : P.groups) : Mat K := vecMulVec (P.data g).a (P.data g).s

def combine := Fintype.linearCombination K (matrix P)

lemma evaluate (c : P.groups → K) (i : Fin 21) :
    gamma d i (combine P c) = ∑ g : P.groups, c g * gamma d i (matrix P g) := by
  change External.gammaForm d i (combine P c) = _
  rw [combine,Fintype.linearCombination_apply,map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

lemma injective : Function.Injective (combine P) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro c hc
  funext g
  obtain ⟨i,hi⟩ := (P.data g).live
  have hm := evaluate P c i
  rw [hc,sum_eq_single g] at hm
  · have he : c g * gamma d i (matrix P g) = 0 := hm.symm.trans (by simp [gamma])
    exact (mul_eq_zero.mp he).resolve_right ((P.data g).active i hi)
  · intro f _ hfg
    have hn : gamma d i (matrix P f) = 0 := by
      by_contra hn
      have hif := ((P.data f).support i hn).resolve_right
        (mem_compl.mp ((P.data g).sub hi))
      exact disjoint_left.mp (P.disjoint f.property g.property (fun hh => hfg (Subtype.ext hh)))
        hif hi
    rw [hn,mul_zero]
  · simp

variable (Q : Pair E)

lemma high_zero (c : P.groups → K) (i : Fin 21) (hi : i ∈ high Q) :
    gamma d i (combine P c) = 0 := by
  rw [evaluate]
  apply sum_eq_zero
  intro g _
  have hz : gamma d i (matrix P g) = 0 := by
    by_contra hn
    have hig := ((P.data g).support i hn).resolve_right (mem_compl.mp (mem_filter.mp hi).1)
    exact Shortening.low ((P.data g).fixed _ hig) hi
  rw [hz,mul_zero]

lemma product_independent (h : Regular Q) (hx : X ∈ parts d 1) (P : Tests E) :
    LinearIndependent K (fun i : ↥Xᶜ => column Q i.val) :=
  independent Q (combine P) (high_zero P Q) h (injective P) hx (by rw [Fintype.card_coe,P.five])

theorem input (h : Conductor.Witness E) (cap : Shortening.ProjectedCapacity E)
    (hx : X ∈ parts d 1) (P : Tests E) : Nonempty (Shortening.Input E) := by
  obtain ⟨Q,hq⟩ := Conductor.regular h
  have li := product_independent Q hq hx P
  refine ⟨⟨P.groups,P.disjoint,P.five,P.total,fun g hg => (P.data ⟨g,hg⟩).live,?_,Q,hq,cap⟩⟩
  intro g hg
  let H := P.data ⟨g,hg⟩
  refine ⟨H.a,H.s,disjoint_left.mpr (fun i hi => mem_compl.mp (H.sub hi)),H.active,H.support,?_⟩
  exact independent_V Q hq li H.sub (fun i hi => H.fixed i hi _ Q.left.inPlane)

end Tests

section Reduction

def Oriented (D : SquareAlgorithm K 21) : Prop :=
  Shortening.Capacity D ∧
  ((parts D 2).card = 4 → External.Two (Few.flip D) ∧ FrameMap.Planes D) ∧
  ∀ {X B}, X ∈ parts D 1 → IsSupport D B X → ∀ A : AtomData D B X,
    Shortening.ProjectedCapacity A ∧ Nonempty (Tests A) ∧ Nonempty (Conductor.Witness A)

def Data (D : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart D a) ∧ Oriented (Few.flip (atPart D a))

theorem oriented (h : Oriented d) : Shortening.Oriented d := by
  refine ⟨h.1,h.2.1,?_⟩
  intro X B hx hs A
  obtain ⟨cap,⟨P⟩,⟨H⟩⟩ := h.2.2 hx hs A
  exact input H cap hx P

theorem data (h : Data d) : StationaryRows.Data d :=
  Shortening.data fun a => ⟨oriented (h a).1,oriented (h a).2⟩

end Reduction

end
end MatrixAlgebras.R017773.FixedProducts
