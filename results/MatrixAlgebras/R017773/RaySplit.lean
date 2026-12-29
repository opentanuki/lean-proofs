import MatrixAlgebras.R017773.RayFactor

/-! Equality yields a reducible conic and a second conductor supported
on labels whose entire projected images lie on one of the two planes. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s)

lemma nonparallel {l p q : Vec 3 K} (hn : ¬ Align l p q) : q ∉ K ∙ p := by
  intro h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  apply hn
  intro i
  rw [dotProduct_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

def InPlane (l p q : Vec 3 K) : Prop := l ⬝ᵥ p = 0 ∧ l ⬝ᵥ q = 0

def SplitPlanes (l r p q : Vec 3 K) : Prop := InPlane l p q ∨ InPlane r p q

lemma either [CharZero K] {F : Mat K} {p q l r : Vec 3 K}
    (hf : ∀ x, quad F x = (l ⬝ᵥ x) * (r ⬝ᵥ x)) (h : Entire F p q) :
    SplitPlanes l r p q := by
  have h' (t : K) := (hf (p + t • q)).symm.trans (h t)
  have hp : (l ⬝ᵥ p) * (r ⬝ᵥ p) = 0 := by simpa using h' 0
  have h1 := h' 1
  have h2 := h' (-1)
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at h1 h2
  have hq : (l ⬝ᵥ q) * (r ⬝ᵥ q) = 0 := by
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination h1 + h2 - 2*hp
  rcases mul_eq_zero.mp hp with a | b <;> rcases mul_eq_zero.mp hq with c | e
  · exact Or.inl ⟨a,c⟩
  · simpa [InPlane,SplitPlanes,a,e,or_comm] using mul_eq_zero.mp
      (show (l ⬝ᵥ q) * (r ⬝ᵥ p) = 0 by simpa [a,e] using h1)
  · simpa [InPlane,SplitPlanes,b,c] using mul_eq_zero.mp
      (show (l ⬝ᵥ p) * (r ⬝ᵥ q) = 0 by simpa [b,c] using h1)
  exact Or.inr ⟨b,e⟩

lemma polynomial (hr : (rays P).card ≤ 5) :
    ∃ F : Mat K, F ≠ 0 ∧ Fᵀ = F ∧ Through P F := by
  classical
  have le : Fintype.card ↥(rays P) ≤ Fintype.card (Fin 5) := by simpa
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let p : Fin 5 → Vec 3 K := Function.extend f (fun a => a.val) (fun _ => 0)
  obtain ⟨F,nF,sym,hf⟩ := Conic.symmetric_conic p
  refine ⟨F,nF,sym,fun a ha => ?_⟩
  have eq : p (f ⟨a,ha⟩) = a := f.injective.extend_apply _ _ _
  rw [← eq]
  exact hf _

def Avoid (l : Vec 3 K) (t : K) : Prop :=
  ∀ i : P.J, l ⬝ᵥ point d (path P Q t) i.val = 0 → l ⬝ᵥ point d Q.v i.val = 0

lemma avoid_near (l : Vec 3 K) : ∀ᶠ t in 𝓝[≠] (0 : K), Avoid P Q l t := by
  apply eventually_all.mpr
  intro i
  by_cases hz : l ⬝ᵥ point d P.v i.val = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    rw [eq_path,dotProduct_add,dotProduct_smul,hz,zero_add,smul_eq_mul]
    exact fun h => (mul_eq_zero.mp h).resolve_left ht
  have hc : Continuous (fun t => l ⬝ᵥ point d (path P Q t) i.val) := by
    have := point_continuous P Q i.val
    fun_prop
  have hn := hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using hz)
  exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ h he => (h he).elim

structure Fork (P Q : Setup d s) where
  l : Vec 3 K
  r : Vec 3 K
  left : l ≠ 0
  right : r ≠ 0
  zero : ∀ a ∈ rays P, l ⬝ᵥ a = 0 ∨ r ⬝ᵥ a = 0
  t : K
  valid : Valid P Q t
  avoid_l : Avoid P Q l t
  avoid_r : Avoid P Q r t
  z : ↥(move P Q t valid).Z
  escapes : ∃ a : Fin 3, (z.val.1 a).val ∉ P.Y
  active : ∀ i : P.J, z.val.2 i ≠ 0 →
    SplitPlanes l r (point d P.v i.val) (point d Q.v i.val)

variable [CompleteSpace K] [CharZero K] {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

theorem fork (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (hq : Rich A Q) (hn : Q.v ∉ K ∙ P.v) (full : Full P)
    (big : 14 ≤ (live P).card) : Nonempty (Fork P Q) := by
  have hr : (rays P).card ≤ 5 := by
    have h := (card_le_card (ShortTotal.paired A P hx full)).trans card_image_le
    have hb := ShortTotal.budget A P hx full
    have h₃ := FiveDirections.atMostThree (b := 2) (by decide) hx
    have ht := fourteen A P Q hx hs hp hq hn full
    omega
  obtain ⟨F,nF,sym,hf⟩ := polynomial P hr
  obtain ⟨j,hj,nj⟩ := obstruction A P Q hx hs hp hq hn full big hf A.y A.y_ne
  obtain ⟨l,r,nl,nr,eq,_,_⟩ := factor nF sym hj (P.active j.val j.property) (nonparallel nj)
  have hi := tight A P Q hx hs hp hq hn full big
  have near := (valid_near P Q).and (rich_near A P Q hp)
  obtain ⟨t,⟨hv,hr⟩,hq',al,ar⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    ((quad_generic P Q F).and ((avoid_near P Q l).and (avoid_near P Q r)))).exists
  let R := move P Q t hv
  have hr' : Rich A R := hr hv
  have hj : R.J.card = 18 := full.labels
  obtain ⟨z,hz⟩ := z_nonzero R hj hr'.1
  have hy := ysmall A R hs (complement A R hx)
  refine ⟨⟨l,r,nl,nr,fun a ha => mul_eq_zero.mp ((eq a).symm.trans (hf a ha)),
    t,hv,al,ar,z,escapes R z hy hr'.1 hr'.2 hz,?_⟩⟩
  exact fun i hi' => either eq (hq' i (moving P Q full hf hi t hv z i hi'))

end
end MatrixAlgebras.R017773.RayDimension
