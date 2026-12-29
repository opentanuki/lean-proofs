import MatrixAlgebras.R017773.Split
import OpenTanuki.Bilinear.Substitution

/-!
The contraction identity and the last label count of the incidence argument at atoms.
The matrices U, V, W use the cyclic convention of MatrixAlgebras.R017773.Split.
-/

namespace MatrixAlgebras.R017773.Incidence

open OpenTanuki MatrixAlgebras.R017773.Split Matrix

noncomputable section

variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K

/-- Two scalar tests cannot separate the vectors of a three-space. -/
theorem common_kernel (f g : Vec 3 K →ₗ[K] K) :
    ∃ z : Vec 3 K, z ≠ 0 ∧ f z = 0 ∧ g z = 0 := by
  classical
  by_contra h
  let forms : Bool → Vec 3 K →ₗ[K] K := fun i => if i then g else f
  have hker : ∀ z, (∀ i ∈ Finset.univ, forms i z = 0) → z = 0 := by
    intro z hz
    by_contra hn
    exact h ⟨z, hn, hz false (Finset.mem_univ _), hz true (Finset.mem_univ _)⟩
  obtain ⟨s, hs, hcard, _⟩ := OpenTanuki.exists_eval_basis_in Finset.univ forms hker
  have hle := Finset.card_le_card hs
  rw [hcard] at hle
  simp [Vec, Module.finrank_fintype_fun_eq_card] at hle

/-- A full triple F, a shortened triple H and a disjoint single label
exhaust a set of at most seven labels containing them. -/
theorem seven_labels [DecidableEq ι] {E F H : Finset ι} {s : ι}
    (cap : E.card ≤ 7) (sizeF : F.card = 3) (sizeH : H.card = 3)
    (inF : F ⊆ E) (inH : H ⊆ E) (ins : s ∈ E)
    (sep : Disjoint F H) (sf : s ∉ F) (sh : s ∉ H) :
    ∀ i ∈ E, i ∉ F → i ≠ s → i ∈ H := by
  have sub : insert s (F ∪ H) ⊆ E :=
    Finset.insert_subset ins (Finset.union_subset inF inH)
  have miss : s ∉ F ∪ H := by simp [sf, sh]
  have eq : insert s (F ∪ H) = E := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_insert_of_notMem miss, Finset.card_union_of_disjoint sep, sizeF, sizeH]
    exact cap
  intro i hi hif his
  rw [← eq] at hi
  simpa [his, hif] using hi

variable (d : Decomposition (Tensor.matMul (R := K) 3 3 3) r)

/-- The third test evaluated at an output label. -/
def gamma (i : Fin r) (C : Mat K) : K :=
  ∑ g, ∑ f, W d i g f * C f g

/-- Contraction in the first index shared with the second factor. -/
theorem projected_entry (z : Vec 3 K) (a c e g f : Fin 3) :
    (∑ i, (U d i *ᵥ z) a * V d i c e * W d i g f) =
      if a = f ∧ e = g then z c else 0 := by
  calc
    _ = ∑ b, z b * (∑ i, U d i a b * V d i c e * W d i g f) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = ∑ b, z b * (if a = f ∧ b = c ∧ e = g then 1 else 0) := by
      refine Finset.sum_congr rfl fun b _ => congrArg (z b * ·) ?_
      have h := d.coefficients (finProdFinEquiv (a,b)) (finProdFinEquiv (c,e))
        (finProdFinEquiv (f,g))
      rw [Tensor.matMul_apply] at h
      exact h.symm
    _ = _ := by
      by_cases h : a = f <;> by_cases h' : e = g <;> simp [h, h', mul_ite]

/-- The projected physical identity. For every third test C this recovers
the entire copy z ⊗ C in the span of the projected products. -/
theorem projected_identity (z : Vec 3 K) (C : Mat K) (a c e : Fin 3) :
    (∑ i, (U d i *ᵥ z) a * V d i c e * gamma d i C) = z c * C a e := by
  calc
    _ = ∑ g, ∑ f, (∑ i, (U d i *ᵥ z) a * V d i c e * W d i g f) * C f g := by
      simp only [gamma, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = _ := by
      simp_rw [projected_entry]
      simp [ite_mul, ite_and]

/-- A nonzero test cannot be supported on labels whose first projections
all vanish in a given nonzero direction. -/
theorem visible_label {C : Mat K} (hC : C ≠ 0) {z : Vec 3 K} (hz : z ≠ 0) :
    ∃ i, gamma d i C ≠ 0 ∧ U d i *ᵥ z ≠ 0 := by
  classical
  by_contra h
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hz
  apply hC
  ext a e
  have he : z c * C a e = 0 := by
    rw [← projected_identity d]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : gamma d i C = 0
    · simp [hi]
    have hh : U d i *ᵥ z = 0 := by
      by_contra hn
      exact h ⟨i, hi, hn⟩
    simp [hh]
  exact (mul_eq_zero.mp he).resolve_left hc

/-- Two projected groups at different atoms force an eighth label in a
common column plane. E consists of all labels on that plane, F is the
full third-factor atom, s is the other atom's single label, and H is the
opposite projected group.

For a test C, the labels off its first atom must belong to E outside F
and project into L. The single label is killed by the other kernel, and
H projects into L'. Only disjointness of L and L' is needed. -/
theorem eight_labels {C : Mat K} (hC : C ≠ 0)
    (f g : Vec 3 K →ₗ[K] K) (L L' : Submodule K (Vec 3 K)) (apart : Disjoint L L')
    {E F H : Finset (Fin r)} {s : Fin r} (sizeF : F.card = 3) (sizeH : H.card = 3)
    (inF : F ⊆ E) (inH : H ⊆ E) (ins : s ∈ E)
    (sep : Disjoint F H) (sf : s ∉ F) (sh : s ∉ H)
    (left : ∀ z, f z = 0 → ∀ i, gamma d i C ≠ 0 → U d i *ᵥ z ≠ 0 →
      i ∈ E ∧ i ∉ F ∧ U d i *ᵥ z ∈ L)
    (right : ∀ z, g z = 0 → ∀ i ∈ H, U d i *ᵥ z ∈ L')
    (single : ∀ z, g z = 0 → U d s *ᵥ z = 0) :
    8 ≤ E.card := by
  obtain ⟨z, hz, hf, hg⟩ := common_kernel f g
  obtain ⟨i, hi, hproj⟩ := visible_label d hC hz
  obtain ⟨hiE, hiF, hiL⟩ := left z hf i hi hproj
  have his : i ≠ s := by
    intro h
    subst i
    exact hproj (single z hg)
  by_contra h
  have hiH := seven_labels (by omega : E.card ≤ 7) sizeF sizeH inF inH ins sep sf sh
    i hiE hiF his
  exact hproj (Submodule.disjoint_def.mp apart _ hiL (right z hg i hiH))

/-- After restricting all Uᵢ of a group to the kernel of f, any one
nonzero image spans all the other images. -/
def OneDirection (G : Finset (Fin r)) (f : Vec 3 K →ₗ[K] K) : Prop :=
  ∀ i ∈ G, ∀ x, f x = 0 → U d i *ᵥ x ≠ 0 →
    ∀ j ∈ G, ∀ z, f z = 0 → U d j *ᵥ z ∈ K ∙ (U d i *ᵥ x)

/-- A singleton in a projected group determines its direction. -/
theorem direction_of_single {G : Finset (Fin r)} {s : Fin r}
    {f g : Vec 3 K →ₗ[K] K} {p : Vec 3 K}
    (one : OneDirection d G f) (hs : s ∈ G)
    (fac : ∀ x, U d s *ᵥ x = g x • p) (hp : p ≠ 0)
    (cross : ∃ x, f x = 0 ∧ g x ≠ 0) :
    ∀ j ∈ G, ∀ z, f z = 0 → U d j *ᵥ z ∈ K ∙ p := by
  obtain ⟨x, hx, gx⟩ := cross
  have hn : U d s *ᵥ x ≠ 0 := by
    rw [fac]
    exact smul_ne_zero gx hp
  intro j hj z hz
  apply Submodule.mem_span_singleton_trans (one s hs x hx hn j hj z hz)
  exact Submodule.mem_span_singleton.mpr ⟨g x, (fac x).symm⟩

/-- The final two-group configuration from the incidence argument.
F is the full C atom. G and H are the shortened groups for two B atoms
with row forms f and g. The single labels s and t have different columns.
No incidence of s with G or t with H is assumed. -/
theorem no_paired_groups {C : Mat K} (hC : C ≠ 0)
    {f g : Vec 3 K →ₗ[K] K} {p q : Vec 3 K}
    (fg : ∃ z, f z = 0 ∧ g z ≠ 0) (gf : ∃ z, g z = 0 ∧ f z ≠ 0)
    (hp : p ≠ 0) (hq : q ∉ K ∙ p)
    {E F G H : Finset (Fin r)} {s t : Fin r}
    (cap : E.card ≤ 7) (sizeF : F.card = 3) (sizeG : G.card = 3) (sizeH : H.card = 3)
    (inF : F ⊆ E) (inG : G ⊆ E) (inH : H ⊆ E) (ins : s ∈ E) (int : t ∈ E)
    (sepG : Disjoint F G) (sepH : Disjoint F H)
    (sf : s ∉ F) (tf : t ∉ F) (sh : s ∉ H) (tg : t ∉ G) (st : s ≠ t)
    (sfac : ∀ z, U d s *ᵥ z = g z • p) (tfac : ∀ z, U d t *ᵥ z = f z • q)
    (left : OneDirection d G f) (right : OneDirection d H g)
    (support : ∀ i, gamma d i C ≠ 0 → i ∈ G ∨ ∀ z, f z = 0 → U d i *ᵥ z = 0) :
    False := by
  have hsG := seven_labels cap sizeF sizeG inF inG int sepG tf tg s ins sf st
  have htH := seven_labels cap sizeF sizeH inF inH ins sepH sf sh t int tf st.symm
  have hn : q ≠ 0 := by
    intro he
    exact hq (he.symm ▸ (K ∙ p).zero_mem)
  have left' := direction_of_single d left hsG sfac hp fg
  have right' := direction_of_single d right htH tfac hn gf
  apply Nat.not_succ_le_self 7
  refine le_trans (eight_labels d hC f g (K ∙ p) (K ∙ q)
    (Submodule.disjoint_span_singleton_of_notMem hq) sizeF sizeH inF inH ins
    sepH sf sh ?_ ?_ ?_) cap
  · intro z hz i hi hproj
    have hiG := (support i hi).resolve_right fun h => hproj (h z hz)
    exact ⟨inG hiG, Finset.disjoint_left.mp sepG.symm hiG, left' i hiG z hz⟩
  · exact fun z hz i hi => right' i hi z hz
  · intro z hz
    rw [sfac, hz, zero_smul]

end
end MatrixAlgebras.R017773.Incidence
