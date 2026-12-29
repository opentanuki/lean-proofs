import MatrixAlgebras.R017773.Alignment

/-! Linearization of the second conductor correction at three active groups.
The correction may initially depend arbitrarily on a direction in the plane.
Its action on the shortened rows is already determined by the two axis values. -/
namespace MatrixAlgebras.R017773.Linearize

open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few
open MatrixAlgebras.R017773.Alignment
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}


/-- Three ordinary projective samples. They may be chosen in the generic
locus before fixing coordinates on the plane. -/
def Sample (s t : K) : Prop :=
  (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 1)

theorem three_samples {R : Restriction K} {T : Lift K}
    (h : ∀ s t, Sample s t → Parallel (fun a => s * R a 0 + t * R a 1)
      (fun a => s * T 1 a - t * T 0 a)) : Aligned R T := by
  intro s t i j
  let Δ (u v : K) :=
    (u * R i 0 + v * R i 1) * (u * T 1 j - v * T 0 j) -
    (u * R j 0 + v * R j 1) * (u * T 1 i - v * T 0 i)
  have hh (u v) (hu : Sample u v) : Δ u v = 0 := sub_eq_zero.mpr (h u v hu i j)
  apply sub_eq_zero.mp
  change Δ s t = 0
  calc
    _ = s*s * Δ 1 0 + t*t * Δ 0 1 + s*t * (Δ 1 1 - Δ 1 0 - Δ 0 1) := by unfold Δ; ring
    _ = 0 := by rw [hh 1 0 (by simp [Sample]),hh 0 1 (by simp [Sample]),
        hh 1 1 (by simp [Sample])]; ring

section Active
variable {d : SquareAlgorithm K r} {X : Support r} {B : Mat K}
variable {E : AtomData d B X}

def row (E : AtomData d B X) (i : Fin r) := E.y ᵥ* V d i

/-- Three active rows span a two-dimensional space with distinct directions.
The three associated column directions are independent. -/
structure Active (E : AtomData d B X) where
  label : Fin 3 → Fin r
  col : Fin 3 → Vec 3 K
  basis : LinearIndependent K col
  distinct : ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧
    row E (label 2) = p • row E (label 0) + q • row E (label 1)
  span : ∀ i ∉ X, ∃ p q : K, row E i = p • row E (label 0) + q • row E (label 1)

variable (A : Active E)

lemma Active.independent (a b c : K) (he : a • A.col 0 + b • A.col 1 = c • A.col 2) :
    a = 0 ∧ b = 0 := by
  have hh := Fintype.linearIndependent_iff.mp A.basis ![a,b,-c]
    (by simpa [Fin.sum_univ_three,neg_smul,add_neg_eq_zero] using he)
  exact ⟨hh 0,hh 1⟩

lemma spanning {p : Fin 5 → Vec 3 K} (h : ∀ j, A.col j ∈ Set.range p) : Conic.Spanning p := by
  intro v hv
  have ht := A.basis.span_eq_top_of_card_eq_finrank
    (by simp [Vec, Module.finrank_fintype_fun_eq_card])
  have hz (w : Vec 3 K) : w ⬝ᵥ v = 0 := by
    have hw : w ∈ Submodule.span K (Set.range A.col) := by rw [ht]; exact Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j,rfl⟩ := hu
      obtain ⟨i,he⟩ := h j
      rw [← he, hv]
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct,hx,smul_zero]
  funext i
  simpa [single_dotProduct] using hz (Pi.single i 1)

/-- A correction mapping each active row onto its corresponding column line
annihilates the entire shortened row space. -/
theorem zero_action (M : Mat K)
    (h : ∀ j, row E (A.label j) ᵥ* M ∈ K ∙ A.col j) :
    ∀ i ∉ X, row E i ᵥ* M = 0 := by
  obtain ⟨p,q,hp,hq,hr⟩ := A.distinct
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h 0)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (h 1)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h 2)
  rw [hr,add_vecMul,smul_vecMul,smul_vecMul,← ha,← hb,smul_smul,smul_smul] at hc
  obtain ⟨ha',hb'⟩ := A.independent _ _ _ hc.symm
  have az := (mul_eq_zero.mp ha').resolve_left hp
  have bz := (mul_eq_zero.mp hb').resolve_left hq
  intro i hi
  obtain ⟨u,v,hv⟩ := A.span i hi
  rw [hv,add_vecMul,smul_vecMul,smul_vecMul,← ha,← hb,az,bz]
  simp

/-- Before interpolation, each corrected row is given only pointwise. -/
def out (P : Conic.Plane d E) (D : K → K → Mat K) (i : Fin r) (s t : K) : Vec 3 K :=
  (s • ((P.u 1 ᵥ* V d i) ᵥ* P.L) - t • ((P.u 0 ᵥ* V d i) ᵥ* P.L)) +
    row E i ᵥ* D s t

variable (P : Conic.Plane d E) (D : K → K → Mat K)

/-- Alignment along three active directions forces the observed part of the
correction to be linear. This statement uses no regularity of D. -/
theorem action
    (h : ∀ j s t, Sample s t → out P D (A.label j) s t ∈ K ∙ A.col j) (s t : K) (hst : Sample s t) (i : Fin r) (hi : i ∉ X) :
    row E i ᵥ* D s t = s • (row E i ᵥ* D 1 0) + t • (row E i ᵥ* D 0 1) := by
  let M := D s t - (s • D 1 0 + t • D 0 1)
  have hm (j : Fin 3) : row E (A.label j) ᵥ* M ∈ K ∙ A.col j := by
    have hh := Submodule.sub_mem _ (h j s t hst)
      (Submodule.add_mem _ (Submodule.smul_mem _ s (h j 1 0 (by simp [Sample]))) (Submodule.smul_mem _ t (h j 0 1 (by simp [Sample]))))
    unfold out at hh
    simp only [one_smul, zero_smul, sub_zero, zero_sub, smul_add, smul_neg] at hh
    rw [add_add_add_comm (s • _) _ (-(t • _)), ← sub_eq_add_neg, add_sub_add_left_eq_sub] at hh
    unfold M
    rw [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul]
    exact hh
  have hz := zero_action A M hm i hi
  unfold M at hz
  rw [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul] at hz
  exact sub_eq_zero.mp hz

def corrected : Conic.Plane d E :=
  { P with correction := ![-D 0 1,D 1 0] }

/-- Only the two axis corrections are needed in all projected lifts. -/
theorem interpolate
    (h : ∀ j s t, Sample s t → out P D (A.label j) s t ∈ K ∙ A.col j) (i : Fin r) (hi : i ∉ X)
    (s t : K) (hst : Sample s t) :
    out P D i s t = fun a => s * (corrected P D).lift i 1 a -
      t * (corrected P D).lift i 0 a := by
  unfold out
  rw [action A P D h s t hst i hi]
  funext a
  simp only [Conic.Plane.lift, corrected, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.vecMul_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul, row]
  ring

theorem aligned (h : ∀ j s t, Sample s t → out P D (A.label j) s t ∈ K ∙ A.col j)
    (hgen : ∀ i ∉ X, ∀ s t, Sample s t → Parallel (fun a => s * P.restrict i a 0 + t * P.restrict i a 1)
      (out P D i s t)) (i : Fin r) (hi : i ∉ X) :
    Aligned ((corrected P D).restrict i) ((corrected P D).lift i) := by
  apply three_samples
  intro s t hst
  rw [← interpolate A P D h i hi s t hst]
  exact hgen i hi s t hst

/-- A sampled conductor identity. The scalars may depend on the label and
the direction. The same L is used at the three chosen directions. -/
def Samples : Prop :=
  ∀ i ∉ X, ∀ s t, Sample s t →
    out P D i s t ∈ K ∙ (fun a => s * P.restrict i a 0 + t * P.restrict i a 1)

theorem of_samples (h : Samples P D)
    (hactive : ∀ j, A.label j ∉ X ∧ ∃ b : Vec 2 K, P.restrict (A.label j) = vecMulVec (A.col j) b)
    (i : Fin r) (hi : i ∉ X) :
    Aligned ((corrected P D).restrict i) ((corrected P D).lift i) := by
  refine aligned A P D ?_ ?_ i hi
  · intro j s t hst
    obtain ⟨hj,b,hb⟩ := hactive j
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h _ hj s t hst)
    refine Submodule.mem_span_singleton.mpr ⟨c * (s * b 0 + t * b 1),?_⟩
    rw [← hc, hb]
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, vecMulVec_apply]
    ring
  · intro k hk s t hst u v
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h k hk s t hst)
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Active

section Bridge
variable {d : SquareAlgorithm K 21} {X : Support 21} {B : Mat K} {E : AtomData d B X}

/-- A stationary profile together with sampled conductor identities and
three independent active groups. The initial plane correction is ignored. -/
structure Setup (E : AtomData d B X) where
  profile : Stationary X (parts d 2)
  geom : Extras.Geometry E profile
  plane : Conic.Plane d E
  points : Fin 5 → Vec 3 K
  direction : ∀ g ∈ profile.groups, ∃ j, ∀ i ∈ g, ∃ b : Vec 2 K,
    plane.restrict i = vecMulVec (points j) b
  nonzero : ∀ i ∉ X, plane.restrict i ≠ 0
  high : 4 ≤ ((Alignment.outside X profile.groups).filter fun i => 2 ≤ (plane.restrict i).rank).card
  active : Active E
  among : ∀ j, active.col j ∈ Set.range points
  place : ∀ j, active.label j ∉ X ∧ ∃ b : Vec 2 K,
    plane.restrict (active.label j) = vecMulVec (active.col j) b
  D : K → K → Mat K
  sample : Samples plane D

def projection (S : Setup E) : Alignment.Projection E where
  profile := S.profile
  geom := S.geom
  plane := corrected S.plane S.D
  points := S.points
  span := spanning S.active S.among
  direction := S.direction
  nonzero := S.nonzero
  align := of_samples S.active S.plane S.D S.sample S.place
  high := S.high

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  (parts d 2).card = 4 → LineCap d ∧
    ∀ X ∈ Few.two d, ∀ S : Few.Single d X, Nonempty (Setup S.E)

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

theorem oriented (h : Oriented d) : Alignment.Oriented d := by
  intro hc
  obtain ⟨cap,geom⟩ := h hc
  refine ⟨cap,?_⟩
  intro X hx S
  obtain ⟨P⟩ := geom X hx S
  exact ⟨projection P⟩

theorem data (h : Data d) : Alignment.Data d :=
  fun a => ⟨oriented (h a).1, oriented (h a).2⟩

end Bridge
end
end MatrixAlgebras.R017773.Linearize
