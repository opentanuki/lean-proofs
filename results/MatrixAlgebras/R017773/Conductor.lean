import MatrixAlgebras.R017773.Shortening
import MatrixAlgebras.R017773.Internal

/-! From the second conductor in the eighteen shortened coordinates to
the two sampled equations. A nonzero class modulo Y is enough. -/

namespace MatrixAlgebras.R017773.Conductor
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Incidence
noncomputable section
variable {K : Type*} [Field K]
variable {d : SquareAlgorithm K 21} {B : Mat K} {X : Support 21}
variable (E : AtomData d B X)

/-- At direction v, the product with each of the three generators of
M lifts to a test killing v. Some product lies outside Y. -/
def Second (E : AtomData d B X) (v : Vec 3 K) : Prop :=
  ∃ c : Fin 21 → K,
    (∀ a : Fin 3, ∃ L : Mat K, L *ᵥ v = 0 ∧
      ∀ i ∉ X, beta d L i = c i * (U d i *ᵥ v) a) ∧
    (∃ a : Fin 3, ¬ ∃ t : Vec 3 K, ∀ i ∉ X,
      beta d (vecMulVec t E.y) i = c i * (U d i *ᵥ v) a)

section Plane
variable {v z y : Vec 3 K}

lemma dual (hv : v ≠ 0) (hz : z ∉ K ∙ v) :
    ∃ u : Vec 3 K, u ⬝ᵥ v = 0 ∧ u ⬝ᵥ z = 1 := by
  obtain ⟨w,hw,hn⟩ : ∃ w : Vec 3 K, w ⬝ᵥ v = 0 ∧ w ⬝ᵥ z ≠ 0 := by
    by_contra! h
    exact hz (Extras.vector_in_line hv h)
  refine ⟨(w ⬝ᵥ z)⁻¹ • w,?_,?_⟩
  · rw [smul_dotProduct,hw,smul_zero]
  · rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hn]

lemma lift_shape (hy : y ≠ 0) (hv : v ≠ 0) (hz : z ∉ K ∙ v)
    (yv : y ⬝ᵥ v = 0) (yz : y ⬝ᵥ z = 0) {u : Vec 3 K}
    (uv : u ⬝ᵥ v = 0) (uz : u ⬝ᵥ z = 1) (L : Mat K) (hl : L *ᵥ v = 0) :
    ∃ t : Vec 3 K, L = vecMulVec (L *ᵥ z) u + vecMulVec t y := by
  obtain ⟨j,hj⟩ := nonzero_coord hy
  let w : Vec 3 K := (y j)⁻¹ • Pi.single j 1
  have yw : y ⬝ᵥ w = 1 := by
    rw [show w = _ from rfl,dotProduct_smul,dotProduct_single,smul_eq_mul,mul_one,
      inv_mul_cancel₀ hj]
  let t := (L *ᵥ w) - (u ⬝ᵥ w) • (L *ᵥ z)
  let M := vecMulVec (L *ᵥ z) u + vecMulVec t y
  have hw : M *ᵥ w = L *ᵥ w := by
    unfold M t
    rw [add_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,yw,one_smul,add_sub_cancel]
  have hv' : M *ᵥ v = L *ᵥ v := by
    unfold M
    rw [add_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,uv,yv,zero_smul,zero_smul,hl,add_zero]
  have hz' : M *ᵥ z = L *ᵥ z := by
    unfold M
    rw [add_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,uz,yz,one_smul,zero_smul,add_zero]
  refine ⟨t, show L = M from ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro k
  obtain ⟨a,b,c,he⟩ := Internal.basis (show y ⬝ᵥ w ≠ 0 by rw [yw]; exact one_ne_zero)
    yv yz hv hz (Pi.single k 1)
  rw [he]
  simp only [mulVec_add,mulVec_smul,hw,hv',hz']

lemma eval_outer (d : SquareAlgorithm K 21) (i : Fin 21) (t u : Vec 3 K) :
    beta d (vecMulVec t u) i = (u ᵥ* V d i) ⬝ᵥ t := Frame.eval_row t u i

end Plane

section Samples
variable {v z : Vec 3 K}

/-- A single conductor witness produces a sampled identity with a
nonzero matrix and a row dual to the chosen complementary direction. -/
theorem sample (hv : v ≠ 0) (hz : z ∉ K ∙ v) (yv : E.y ⬝ᵥ v = 0) (yz : E.y ⬝ᵥ z = 0)
    (h : Second E v) : ∃ H : Sampling.Sample E z v, H.u ⬝ᵥ v = 0 := by
  obtain ⟨u,uv,uz⟩ := dual hv hz
  obtain ⟨c,hc,a₀,hn⟩ := h
  choose T ht he using hc
  have hs (a) := lift_shape E.y_ne hv hz yv yz uv uz (T a) (ht a)
  choose t ht' using hs
  let L : Mat K := Matrix.of fun j a => (T a *ᵥ z) j
  let D : Mat K := Matrix.of fun j a => t a j
  have nz : L ≠ 0 := by
    intro zero
    apply hn
    refine ⟨t a₀,?_⟩
    have hh : T a₀ *ᵥ z = 0 := by
      funext j
      exact congrArg (fun M : Mat K => M j a₀) zero
    have hp : T a₀ = vecMulVec (t a₀) E.y := by
      refine (ht' a₀).trans ?_
      rw [hh]
      ext; simp [vecMulVec_apply]
    intro i hi
    rw [← hp]
    exact he a₀ i hi
  refine ⟨⟨u,yz,uz,L,nz,D,?_⟩,uv⟩
  intro i hi
  refine Submodule.mem_span_singleton.mpr ⟨c i,?_⟩
  funext a
  change c i * (U d i *ᵥ v) a = (u ᵥ* V d i) ⬝ᵥ (T a *ᵥ z) +
    (E.y ᵥ* V d i) ⬝ᵥ t a
  rw [← he a i hi,← eval_outer,← eval_outer]
  change External.betaForm d i (T a) =
    External.betaForm d i (vecMulVec (T a *ᵥ z) u) + External.betaForm d i (vecMulVec (t a) E.y)
  exact (congrArg (External.betaForm d i) (ht' a)).trans (map_add _ _ _)

structure Witness (E : AtomData d B X) where
  v : Vec 3 K
  z : Vec 3 K
  nonzero : v ≠ 0
  independent : z ∉ K ∙ v
  first : E.y ⬝ᵥ v = 0
  second : E.y ⬝ᵥ z = 0
  left : Second E v
  right : Second E z
  generic : ∀ i ∉ X, U d i *ᵥ v ≠ 0
  rank : ∃ J ⊆ Xᶜ, J.card = 4 ∧ LinearIndependent K
    (fun i : J => vecMulVec (U d i.val *ᵥ v) (E.y ᵥ* V d i.val))

variable {E}

theorem regular (H : Witness E) : ∃ Q : Sampling.Pair E, Response.Regular Q := by
  have nz : H.z ≠ 0 := by
    intro hz
    exact H.independent (by rw [hz]; exact Submodule.zero_mem _)
  have hv : H.v ∉ K ∙ H.z := fun h => H.independent (Extras.reverse_line H.nonzero h)
  obtain ⟨L,hl⟩ := sample E nz hv H.second H.first H.right
  obtain ⟨R,hr⟩ := sample E H.nonzero H.independent H.first H.second H.left
  exact ⟨⟨![H.v,H.z],L,R⟩,hl,H.generic,H.rank⟩

end Samples

end
end MatrixAlgebras.R017773.Conductor
