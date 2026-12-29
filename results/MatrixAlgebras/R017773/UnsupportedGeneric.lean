import MatrixAlgebras.R017773.UnsupportedRays

/-! Avoiding finitely many directions in the projection plane.
The same deletion and repeated labels can be sampled at three
distinct projective points. -/
namespace MatrixAlgebras.R017773.Unsupported
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {ι : Type*} [Finite ι]

private lemma choose_u [Infinite K] (J : Support 21) (p : Fin 21 → Vec 3 K)
    (hp : ∀ i ∈ J, p i ≠ 0) :
    ∃ u : Vec 3 K, u 0 ≠ 0 ∧ ∀ i ∈ J, u ⬝ᵥ p i ≠ 0 := by
  let q : Option ↥J → Vec 3 K
    | none => Pi.single 0 1
    | some i => p i.val
  have h (i) : q i ≠ 0 := by
    cases i with
    | none => simp [q]
    | some i => exact hp _ i.property
  have hne (i) : (Placement.row (q i)).ker ≠ ⊤ := by
    obtain ⟨j,hj⟩ := nonzero_coord (h i)
    intro he
    have hz : q i ⬝ᵥ Pi.single j 1 = 0 :=
      show Pi.single j 1 ∈ (Placement.row (q i)).ker by rw [he]; exact Submodule.mem_top
    exact hj (by simpa [dotProduct_single] using hz)
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => (Placement.row (q i)).ker) hne
  have h0 : q none ⬝ᵥ u ≠ 0 := hu none
  refine ⟨u,by simpa [q,single_dotProduct] using h0,fun i hi => ?_⟩
  rw [dotProduct_comm]
  exact hu (some ⟨i,hi⟩)


lemma avoid [Infinite K] (d : SquareAlgorithm K 21) (hs : s ≠ 0)
    (u : ι → Vec 3 K) : ∃ P : Setup d s, P.Strong ∧ ∀ j, P.v ∉ K ∙ u j := by
  classical
  let L := (Placement.row s).ker
  let q : Option (ι ⊕ Fin 21 ⊕ Support 21) → Submodule K (Vec 3 K)
    | none => ⊥
    | some (.inl j) => K ∙ u j
    | some (.inr (.inl i)) => (U d i).mulVecLin.ker
    | some (.inr (.inr I)) => obstruction d I
  let A := {i // ¬ L ≤ q i}
  have h (i : A) : (q i.val).comap L.subtype ≠ ⊤ := by
    intro e
    apply i.property
    intro z hz
    exact show (⟨z,hz⟩ : ↥L) ∈ (q i.val).comap L.subtype by rw [e]; exact Submodule.mem_top
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : A => (q i.val).comap L.subtype) h
  have gen (i) (h : v.val ∈ q i) : L ≤ q i :=
    by_contra fun hn => hv ⟨i,hn⟩ h
  have nz : v.val ≠ 0 := by
    obtain ⟨z,hz,sz,_⟩ := common_kernel (Placement.row s) (Placement.row s)
    exact fun he => hz (gen none (by rw [he]; exact Submodule.zero_mem _) (show z ∈ L from sz))
  have av (j : ι) : v.val ∉ K ∙ u j := by
    by_cases j0 : u j = 0
    · simpa [j0] using nz
    obtain ⟨w,hw,hn⟩ := Internal.perpendicular (a := s) j0
    exact fun h' => hn (gen (some (.inl j)) h' (show w ∈ L from hw))
  have active (i) (hi : i ∈ retained d s) : point d v.val i ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := retained_iff i |>.mp hi
    exact fun e => hn (gen (some (.inr (.inl i))) e (show z ∈ L from hz))
  obtain ⟨t,t0,ht⟩ := choose_u _ _ active
  have zero (i) (hi : i ∉ retained d s) (z) (hz : s ⬝ᵥ z = 0) : point d z i = 0 :=
    not_ne_iff.mp fun hn => hi ((retained_iff i).mpr ⟨_,hz,hn⟩)
  let P : Setup d s := ⟨hs,v.val,nz,v.property,_,active,zero,t,t0,ht⟩
  exact ⟨P,P.strong fun I => gen (some (.inr (.inr I))),av⟩

lemma many [Infinite K] (hs : s ≠ 0) (condition : Setup d s → ι → Prop)
    (all : ∀ P, P.Strong → ∃ j, condition P j) :
    ∃ j, ∃ P Q R : Setup d s,
      condition P j ∧ condition Q j ∧ condition R j ∧
      Q.v ∉ K ∙ P.v ∧ R.v ∉ K ∙ P.v ∧ R.v ∉ K ∙ Q.v := by
  classical
  obtain ⟨D,_⟩ := Line.generic d hs hs
  have one (j : ι) : ∃ P : Setup d s, (∃ Q, condition Q j) → condition P j := by
    by_cases h : ∃ Q, condition Q j
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨D,fun e => (h e).elim⟩
  choose P hp using one
  have two (j : ι) : ∃ Q : Setup d s, (∃ R, condition R j ∧ R.v ∉ K ∙ (P j).v) →
      condition Q j ∧ Q.v ∉ K ∙ (P j).v := by
    by_cases h : ∃ R, condition R j ∧ R.v ∉ K ∙ (P j).v
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨D,fun e => (h e).elim⟩
  choose Q hq using two
  obtain ⟨R,hR,hr⟩ := avoid d hs (Sum.elim (fun j => (P j).v) (fun j => (Q j).v))
  obtain ⟨j,hj⟩ := all R hR
  have out : R.v ∉ K ∙ (P j).v := hr (.inl j)
  obtain ⟨qj,ne⟩ := hq j ⟨R,hj,out⟩
  exact ⟨j,P j,Q j,R,hp j ⟨R,hj⟩,qj,hj,ne,out,hr (.inr j)⟩

lemma samples [Infinite K] (hs : s ≠ 0) (size : (retained d s).card = 18)
    (none : (retained d s)ᶜ ∉ parts d 1) :
    ∃ I G, ∃ P Q R : Setup d s, Repeat P I G ∧ Repeat Q I G ∧ Repeat R I G ∧
      Q.v ∉ K ∙ P.v ∧ R.v ∉ K ∙ P.v ∧ R.v ∉ K ∙ Q.v := by
  obtain ⟨⟨I,G⟩,h⟩ := many (ι := Support 21 × Support 21) hs
    (fun P : Setup d s => fun j => Repeat P j.1 j.2)
    (by
      intro P h
      obtain ⟨I,G,hr⟩ := repeated P ⟨by rw [P.retained_eq,size],h,by rwa [P.retained_eq]⟩
      exact ⟨(I,G),hr⟩)
  exact ⟨I,G,h⟩

end
end MatrixAlgebras.R017773.Unsupported
