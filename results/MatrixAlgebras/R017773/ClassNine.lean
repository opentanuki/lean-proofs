import MatrixAlgebras.R017773.ClassFlat

/-! A five-label class on the other plane also suffices for the
nine-label bound. The exceptional vector for the exterior pencil would
give a common kernel on all stationary members of the class, hence on
the whole class by independence of the four remaining factors. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x : Vec 3 K}
variable (Q : Setup d A.y) {l r : Vec 3 K}

lemma nine_sharp (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (sep : Separated P) (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0) (full : Full P)
    (ind : LinearIndependent K (fun i : rest P => W d i.val))
    (t : PlaneRow P Q r l) : (inLabels P Q l).card ≤ 9 := by
  classical
  by_cases large : 6 ≤ (classLabels P t.v).card
  · exact nine P Q l hn hl full t large
  have five : (classLabels P t.v).card = 5 := by
    have le := lower_five t.v A P hs hx sep t.nz
    omega
  by_contra! many
  have sub := class_exterior P Q l t
  have ho : inLabels P Q l ⊆ P.J := filter_subset _ _
  have small : (outer P Q l).card ≤ 8 := by
    rw [outer,card_sdiff_of_subset ho,full.labels]
    omega
  obtain ⟨i,hi⟩ := Function.ne_iff.mp t.nz
  have hc := (class_iff _ i).mpr hi
  rw [P.row_apply] at hi
  have big := seven_observed P Q l hn hl (x := t.v) ⟨i.val,sub hc,hi⟩
  obtain ⟨I,_,_,hz,z,nz,hy,off⟩ := outer_triple_with_vector P Q l hn hl big small
  apply five_kernel A P hs hx sep t.nz five nz hy
  intro i hi
  funext a
  let u : Vec 3 K := Pi.single a 1
  let f : P.X := fun j => (u ⬝ᵥ point d z j.val) * P.rows t.v j
  have hv (j) (hj : j ∈ live P) : f j = 0 := by
    by_cases h : P.rows t.v j = 0
    · simp [f,h]
    have outside : j.val ∉ I := by
      intro h'
      apply h
      change (A.y ᵥ* V d j.val) ⬝ᵥ t.v = 0
      rw [hz _ h',zero_dotProduct]
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed_live P full j hj z hy)
    have zero := off j.val outside
    rw [← hc,dotProduct_smul,smul_eq_mul] at zero
    rw [show f j = _ from rfl]
    unfold f
    rw [← hc,(mul_eq_zero.mp zero).resolve_right (forbidden t full hj h).2,
      zero_smul,dotProduct_zero,zero_mul]
  have he := (mul_eq_zero.mp (vanish_outside P ind f hv (cancel P t.v u z hy) i)).resolve_right hi
  simpa only [u,single_dotProduct,one_mul,Pi.zero_apply] using he

lemma paired_five (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (sep : Separated P) (hn : Q.v ∉ K ∙ P.v) (full : Full P)
    (ind : LinearIndependent K (fun i : rest P => W d i.val))
    (T : Two P Q) {a : Vec 3 K} (ha : a ∈ rays P) (size : (cell P a).card = 2)
    (hz : T.l ⬝ᵥ a = 0) : (classLabels P T.left.v).card = 5 := by
  have le := lower_five T.left.v A P hs hx sep T.left.nz
  by_contra ne
  have large := not_six A P Q hx hs hn full sep T (by omega)
  have h := nine_sharp A P Q hs hx sep hn T.nl full ind T.right
  exact impossible_class A P Q hx hs full sep ind T.left large h ha size hz

end
end MatrixAlgebras.R017773.RayDimension
