import MatrixAlgebras.R017773.OneWord
import Mathlib.LinearAlgebra.CrossProduct

/-!
Choose the projection direction so that the full rank of any
three fixed linear images, if attainable, holds simultaneously.
A third finite difference suffices for the density argument. -/

namespace MatrixAlgebras.R017773.Exterior
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
variable {r : ℕ} (d : SquareAlgorithm K r) (v : Vec 3 K)

def triple (a b c : Mat K) (v : Vec 3 K) :=
  (a *ᵥ v) ⬝ᵥ ((b *ᵥ v) ⨯₃ (c *ᵥ v))

omit [CompleteSpace K] [CharZero K] in
lemma difference (a b c : Mat K) (v x : Vec 3 K) (t : K) :
    triple a b c (v + (3 * t) • x) - 3 * triple a b c (v + (2 * t) • x) +
      3 * triple a b c (v + t • x) - triple a b c v = 6 * t^3 * triple a b c x := by
  simp only [triple,mulVec_add,mulVec_smul,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul]
  ring

def holds (a b c : Mat K) :=
  {v : Vec 3 K | triple a b c v = 0 → ∀ x, triple a b c x = 0}

omit [CompleteSpace K] [CharZero K] in
lemma triple_open (a b c : Mat K) : IsOpen (holds a b c) := by
  by_cases all : ∀ x, triple a b c x = 0
  · have h : holds a b c = Set.univ := Set.eq_univ_iff_forall.mpr fun _ _ => all
    rw [h]; exact isOpen_univ
  have h : holds a b c = {v | triple a b c v ≠ 0} := by ext; simp [holds,all]
  rw [h]
  apply isOpen_ne_fun _ continuous_const
  unfold triple
  simp only [cross_apply,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val]
  fun_prop

omit [CompleteSpace K] in
lemma triple_dense (a b c : Mat K) : Dense (holds a b c) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨z,hz⟩
  by_contra none
  have vanish (p) (hp : p ∈ U) : triple a b c p = 0 := by
    by_contra h
    exact none ⟨p,hp,fun e => (h e).elim⟩
  apply none
  refine ⟨z,hz,fun _ x => ?_⟩
  have path (k : K) : ∀ᶠ t in 𝓝 (0 : K), z + (k * t) • x ∈ U := by
    have h : Continuous fun t : K => z + (k * t) • x := by fun_prop
    apply (h.tendsto 0).eventually
    apply hU.mem_nhds
    simpa using hz
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨⟨h₁,h₂⟩,h₃⟩,nt⟩ :=
    (((((path 1).and (path 2)).and (path 3)).filter_mono nhdsWithin_le_nhds).and nz).exists
  rw [one_mul] at h₁
  have hh := difference a b c z x t
  rw [vanish _ h₁,vanish _ h₂,vanish _ h₃,vanish _ hz] at hh
  have eq : 6 * t ^ 3 * triple a b c x = 0 := by simpa using hh.symm
  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ nt))

def wedge (d : SquareAlgorithm K r) (i : Fin r) := (V d i).adjugate

def Good : Prop := ∀ i j k, v ∈ holds (wedge d i) (wedge d j) (wedge d k)

def images (I : Support r) : Submodule K (Vec 3 K) :=
  Submodule.span K {x | ∃ i ∈ I, ∃ u, V d i *ᵥ u = x}

def Outside : Prop := ∀ I, v ∈ images d I → images d I = ⊤

theorem choose {ι : Type*} [Finite ι] (p : ι → Submodule K (Vec 3 K)) :
    ∃ v, Quadrics.Stable d v ∧ Good d v ∧ ∀ i, v ∈ p i → p i = ⊤ := by
  classical
  let J := {i // p i ≠ ⊤}
  let U : Set (Vec 3 K) := ⋂ i : J, (↑(p i.val) : Set (Vec 3 K))ᶜ
  have op : IsOpen U := isOpen_iInter_of_finite fun i => (p i.val).closed_of_finiteDimensional.isOpen_compl
  have ne : U.Nonempty := by
    obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun i : J => p i.val) (fun i => i.property)
    exact ⟨v,Set.mem_iInter.mpr hv⟩
  let X (p : Fin r × Fin r × Fin r) :=
    holds (wedge d p.1) (wedge d p.2.1) (wedge d p.2.2)
  have openX : ∀ p, IsOpen (X p) := fun _ => triple_open _ _ _
  have dens (I : Finset (Fin r × Fin r × Fin r)) : Dense (⋂ p ∈ I, X p) := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert p I _ ih =>
      rw [Finset.set_biInter_insert]
      exact (triple_dense _ _ _).inter_of_isOpen_left ih (openX p)
  have dense : Dense (⋂ p, X p) := by simpa using dens univ
  have hne := dense_iff_inter_open.mp dense U op ne
  obtain ⟨v,⟨hv,hx⟩,hs⟩ := LocalRank.stable (Quadrics.values d) (Quadrics.continuous_values d)
    _ (op.inter (isOpen_iInter_of_finite openX)) hne
  exact ⟨v,hs,fun i j k => Set.mem_iInter.mp hx (i,j,k),
    fun i hi => by_contra fun hn => Set.mem_iInter.mp hv ⟨i,hn⟩ hi⟩

theorem exists_generic (d : SquareAlgorithm K r) : ∃ v, Generic d v ∧ Covers d v ∧ Regular d v ∧ Quadrics.Stable d v ∧ Good d v ∧ Outside d v := by
  let p : Option (Fin r ⊕ Support r × Fin r) → Submodule K (Vec 3 K)
    | none => ⊥
    | some (.inl i) => (U d i).mulVecLin.ker
    | some (.inr (I,i)) => (columnSpace d I).comap (U d i).mulVecLin
  obtain ⟨w,hs,hg,ha⟩ := choose d (Sum.elim p (Sum.elim (bad d) (Sum.elim (fun i => (V d i).mulVecLin.range) (images d))))
  have hw : ∀ i, w ∈ p i → p i = ⊤ := fun i => ha (.inl i)
  refine ⟨w,⟨?_,?_,?_⟩,covers d w (fun J => ha (.inr (.inl J))),
    fun i hi => LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp (ha (.inr (.inr (.inl i))) hi)),hs,hg,
    fun I => ha (.inr (.inr (.inr I)))⟩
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


end
end MatrixAlgebras.R017773.Exterior

