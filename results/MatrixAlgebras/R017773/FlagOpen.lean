import MatrixAlgebras.R017773.Frontier
/-! Every nonempty open set contains a neighborhood of ready projections. -/
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Exterior MatrixAlgebras.R017773.Frontier Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
variable {r : ℕ} (d : SquareAlgorithm K r)

omit [CompleteSpace K] [CharZero K] in
lemma avoid_dense (P : Submodule K (Vec 3 K)) (hp : P ≠ ⊤) :
    Dense (↑P : Set (Vec 3 K))ᶜ := by
  rw [dense_iff_inter_open]
  rintro O op ⟨z,hz⟩
  by_contra hn
  have sub (x) (hx : x ∈ O) : x ∈ P := by_contra fun h => hn ⟨x,hx,h⟩
  apply hp
  apply eq_top_iff.mpr
  intro x _
  have path : Continuous fun t : K => z + t • x := by fun_prop
  have ev : ∀ᶠ t in 𝓝 (0 : K), z + t • x ∈ O :=
    (path.tendsto 0).eventually (op.mem_nhds (by simpa using hz))
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,nt⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and nz).exists
  simpa [nt] using P.smul_mem t⁻¹ (P.sub_mem (sub _ ht) (sub _ hz))

omit [CharZero K] in
lemma stable_open (v : Vec 3 K) (h : Quadrics.Stable d v) :
    ∀ᶠ w in 𝓝 v, Quadrics.Stable d w := by
  unfold Quadrics.Stable
  apply eventually_all.mpr
  intro i
  filter_upwards [(h i).eventually_nhds,LocalRank.lower _ (Quadrics.continuous_values d i) v] with w hw le
  exact hw.mono fun _ h' => h'.trans le

lemma choose_near {ι : Type*} [Finite ι] (p : ι → Submodule K (Vec 3 K))
    (O : Set (Vec 3 K)) (op : IsOpen O) (ne : O.Nonempty) :
    ∃ v ∈ O, ∀ᶠ w in 𝓝 v, Quadrics.Stable d w ∧ Good d w ∧ ∀ i, w ∈ p i → p i = ⊤ := by
  classical
  let J := {i // p i ≠ ⊤}
  let X : J ⊕ Fin r × Fin r × Fin r → Set (Vec 3 K) :=
    Sum.elim (fun i => (↑(p i.val) : Set (Vec 3 K))ᶜ)
      (fun a => holds (wedge d a.1) (wedge d a.2.1) (wedge d a.2.2))
  have openX : ∀ i, IsOpen (X i) := by
    rintro (i|i)
    · exact (p i.val).closed_of_finiteDimensional.isOpen_compl
    · exact triple_open _ _ _
  have denseX : ∀ i, Dense (X i) := by
    rintro (i|i)
    · exact avoid_dense _ i.property
    · exact triple_dense _ _ _
  have dens (I : Finset (J ⊕ Fin r × Fin r × Fin r)) : Dense (⋂ i ∈ I, X i) := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I _ ih =>
      rw [Finset.set_biInter_insert]
      exact (denseX i).inter_of_isOpen_left ih (openX i)
  let := Fintype.ofFinite J
  have dense : Dense (⋂ i, X i) := by simpa using dens univ
  have hne := dense_iff_inter_open.mp dense O op ne
  have ox := isOpen_iInter_of_finite openX
  obtain ⟨v,⟨hv,hx⟩,hs⟩ := LocalRank.stable (Quadrics.values d) (Quadrics.continuous_values d)
    _ (op.inter ox) hne
  refine ⟨v,hv,?_⟩
  filter_upwards [stable_open d v hs,ox.mem_nhds hx] with w hw hy
  exact ⟨hw,fun i j k => Set.mem_iInter.mp hy (.inr (i,j,k)),
    fun i hi => by_contra fun hn => Set.mem_iInter.mp hy (.inl ⟨i,hn⟩) hi⟩



theorem choose_open [IsAlgClosed K] (d : SquareAlgorithm K 21)
    (O : Set (Vec 3 K)) (op : IsOpen O) (ne : O.Nonempty) :
    ∃ v ∈ O, ∀ᶠ w in 𝓝 v, Ready d w := by
  let p : Option (Fin 21 ⊕ Support 21 × Fin 21) → Submodule K (Vec 3 K)
    | none => ⊥
    | some (.inl i) => (U d i).mulVecLin.ker
    | some (.inr (I,i)) => (columnSpace d I).comap (U d i).mulVecLin
  obtain ⟨v,hv,ev⟩ := choose_near d (Sum.elim p (Sum.elim (bad d) (Sum.elim (fun i => (V d i).mulVecLin.range) (images d)))) O op ne
  refine ⟨v,hv,?_⟩
  filter_upwards [ev] with w h
  obtain ⟨hs,hg,ha⟩ := h
  have hw : ∀ i, w ∈ p i → p i = ⊤ := fun i => ha (.inl i)
  have gen : Generic d w := by
    refine ⟨?_,?_,?_⟩
    · intro e
      have zero : (⊥ : Submodule K (Vec 3 K)) = ⊤ := hw none (by rw [e]; exact Submodule.zero_mem _)
      exact bot_ne_top zero
    · intro i hi
      have he : (U d i).mulVecLin.ker = ⊤ := hw (some (.inl i)) hi
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [zero_mulVec]
      exact (show Pi.single j 1 ∈ (U d i).mulVecLin.ker by rw [he]; exact Submodule.mem_top)
    · intro I i hi z
      have he : (columnSpace d I).comap (U d i).mulVecLin = ⊤ := hw (some (.inr (I,i))) hi
      exact (show z ∈ (columnSpace d I).comap (U d i).mulVecLin by rw [he]; exact Submodule.mem_top)
  refine ⟨gen,Nineteen.nonzero d w (le_antisymm (tensorRank_le d) (TwentyOne.lower_bound K)) gen,covers d w (fun J => ha (.inr (.inl J))),
    fun i hi => LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp (ha (.inr (.inr (.inl i))) hi)),hs,hg,
    fun I => ha (.inr (.inr (.inr I)))⟩

end
end MatrixAlgebras.R017773.Flags
