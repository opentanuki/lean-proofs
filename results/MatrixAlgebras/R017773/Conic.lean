import MatrixAlgebras.R017773.Few

/-! Conics through five directions and diagonal reconstruction on a projected plane. -/

namespace MatrixAlgebras.R017773.Conic

open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

/-- The five directions span the plane in projective space. -/
def Spanning (p : Fin 5 → Vec 3 K) : Prop :=
  ∀ v : Vec 3 K, (∀ i, p i ⬝ᵥ v = 0) → v = 0

private def slot : Fin 3 → Fin 3 → Fin 6 := ![![0,3,4],![3,1,5],![4,5,2]]

private theorem slots_symm : ∀ i j, slot i j = slot j i := by decide
private theorem slots_full : ∀ k, ∃ i j, slot i j = k := by decide

private def form (v : Vec 6 K) : Mat K := Matrix.of fun i j => v (slot i j)

private def value (p : Vec 3 K) : Vec 6 K →ₗ[K] K where
  toFun v := p ⬝ᵥ (form v *ᵥ p)
  map_add' v w := by
    have he : form (v + w) = form v + form w := rfl
    rw [he, Matrix.add_mulVec, dotProduct_add]
  map_smul' c v := by
    have he : form (c • v) = c • form v := rfl
    rw [he, Matrix.smul_mulVec, dotProduct_smul]
    rfl

/-- A nonzero symmetric matrix vanishing on five prescribed directions exists. -/
theorem symmetric_conic (p : Fin 5 → Vec 3 K) :
    ∃ F : Mat K, F ≠ 0 ∧ Fᵀ = F ∧ ∀ i, p i ⬝ᵥ (F *ᵥ p i) = 0 := by
  have hv : ∃ v : Vec 6 K, v ≠ 0 ∧ ∀ i, value (p i) v = 0 := by
    by_contra h
    have hker : ∀ v, (∀ i ∈ (univ : Finset (Fin 5)), value (p i) v = 0) → v = 0 := by
      intro v hh
      by_contra hn
      exact h ⟨v,hn,fun i => hh i (mem_univ _)⟩
    obtain ⟨s,hs,hcard,_⟩ := OpenTanuki.exists_eval_basis_in univ (fun i => value (p i)) hker
    have hle := Finset.card_le_card hs
    rw [hcard] at hle
    simp [Vec, Module.finrank_fintype_fun_eq_card] at hle
  obtain ⟨v,hn,hp⟩ := hv
  refine ⟨form v,?_,?_,hp⟩
  · intro hz
    apply hn
    funext k
    obtain ⟨i,j,rfl⟩ := slots_full k
    exact congrArg (fun M => M i j) hz
  · ext i j
    exact congrArg v (slots_symm j i)

/-- Spanning rules out a doubled line. -/
theorem conic_rank {p : Fin 5 → Vec 3 K} (hp : Spanning p)
    {F : Mat K} (hn : F ≠ 0) (hs : Fᵀ = F) (hz : ∀ i, p i ⬝ᵥ (F *ᵥ p i) = 0) :
    2 ≤ F.rank := by
  by_contra! h
  have hr : F.rank = 1 := by
    have h0 : F.rank ≠ 0 := fun e => hn (eq_zero_of_rank_zero F e)
    omega
  have fac := exists_matrix_rank_factorization F
  rw [hr] at fac
  obtain ⟨L,R,hf⟩ := fac
  let x : Vec 3 K := fun j => L j 0
  let y : Vec 3 K := fun j => R 0 j
  have he : F = vecMulVec x y := by
    rw [← hf]
    ext i j
    simp [Matrix.mul_apply, x, y, Matrix.vecMulVec_apply]
  have hx : x ≠ 0 := by
    intro h0
    apply hn
    rw [he,h0]
    ext; simp [Matrix.vecMulVec_apply]
  have hy : y ≠ 0 := by
    intro h0
    apply hn
    rw [he,h0]
    ext; simp [Matrix.vecMulVec_apply]
  have hv : (1 : K) • vecMulVec x y = vecMulVec y x := by
    rw [one_smul, ← he, ← hs, he]
    ext; simp [Matrix.vecMulVec_apply, mul_comm]
  obtain ⟨c,hc,hxy⟩ := left_factor hx hy one_ne_zero hv
  apply hx
  apply hp
  intro i
  have hi := hz i
  rw [he, Matrix.dotProduct_mulVec, vecMul_vecMulVec, hxy, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul] at hi
  rw [dotProduct_comm x] at hi
  exact (mul_eq_zero.mp hi).elim id fun h' => (mul_eq_zero.mp h').resolve_left hc

/-- A usable conic through five spanning directions. -/
theorem conic {p : Fin 5 → Vec 3 K} (hp : Spanning p) :
    ∃ F : Mat K, 2 ≤ F.rank ∧ Fᵀ = F ∧ ∀ i, p i ⬝ᵥ (F *ᵥ p i) = 0 := by
  obtain ⟨F,hn,hs,hz⟩ := symmetric_conic p
  exact ⟨F,conic_rank hp hn hs hz,hs,hz⟩

section Reconstruction
variable (d : SquareAlgorithm K r)

/-- Evaluation of a matrix coefficient between a projected row and column. -/
theorem contract (z u : Vec 3 K) (M : Mat K) :
    (∑ i, (((u ᵥ* V d i) ᵥ* M) ⬝ᵥ (U d i *ᵥ z)) • W d i) = (u ⬝ᵥ z) • M := by
  ext g f
  calc
    _ = ∑ a, ∑ b, ∑ c, (u c * M b a) *
          (∑ i, (U d i *ᵥ z) a * V d i c b * W d i g f) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      simp_rw [projected_entry d]
      simp [mul_ite, ite_and, dotProduct, Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring

/-- The restriction and the row correction used to linearize the projected
two-dimensional formula. Both rows of each lift are specified independently. -/
structure Plane (d : SquareAlgorithm K r) {X : Support r} {B : Mat K} (E : AtomData d B X) where
  z : Fin 2 → Vec 3 K
  u : Fin 2 → Vec 3 K
  coord : ∀ j, u j ⬝ᵥ z j = 1
  inPlane : ∀ j, E.y ⬝ᵥ z j = 0
  L : Mat K
  full : L.rank = 3
  correction : Fin 2 → Mat K

variable {d} {X : Support r} {B : Mat K} {E : AtomData d B X}
variable (P : Plane d E)

def Plane.restrict (i : Fin r) : Restriction K :=
  Matrix.of fun a j => (U d i *ᵥ P.z j) a

def Plane.lift (i : Fin r) : Lift K :=
  Matrix.of fun j a => (((P.u j ᵥ* V d i) ᵥ* P.L) +
    ((E.y ᵥ* V d i) ᵥ* P.correction j)) a

theorem Plane.entry (i : Fin r) (F : Mat K) (j : Fin 2) :
    (P.lift i * F * P.restrict i) j j =
      (((P.u j ᵥ* V d i) ᵥ* (P.L * F)) ⬝ᵥ (U d i *ᵥ P.z j)) +
      (((E.y ᵥ* V d i) ᵥ* (P.correction j * F)) ⬝ᵥ (U d i *ᵥ P.z j)) := by
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul (E.y ᵥ* V d i), ← add_dotProduct,
    ← Matrix.add_vecMul]
  rfl

/-- The reconstructed diagonal follows from the original decomposition. The
correction disappears because the row of the test kills the projected plane. -/
theorem Plane.diagonal (F : Mat K) (j : Fin 2) :
    ∑ i ∈ Xᶜ, (P.lift i * F * P.restrict i) j j • W d i = P.L * F := by
  rw [sum_subset (subset_univ Xᶜ) (fun i _ hi => ?_)]
  · simp_rw [P.entry, add_smul, sum_add_distrib]
    rw [contract, contract, P.coord, P.inPlane, one_smul, zero_smul, add_zero]
  · have hx := not_not.mp (mt mem_compl.mpr hi)
    have hu : U d i *ᵥ P.z j = 0 := by
      rw [E.first ⟨i,hx⟩, vecMulVec_mulVec, P.inPlane, MulOpposite.op_zero, zero_smul]
    rw [P.entry, hu, dotProduct_zero, dotProduct_zero, add_zero, zero_smul]

/-- Residual geometric properties of the linearized lifts. The shortened groups
use five spanning directions. Among the remaining restrictions at most one
fails to have rank two. -/
structure Profile (P : Plane d E) (G : Support r) where
  points : Fin 5 → Vec 3 K
  span : Spanning points
  outside : Finset (Fin r)
  count : outside.card = 5
  cover : ∀ i ∉ X, i ∉ labels d 2 → i ∉ G → i ∈ outside
  inside : ∀ i ∉ X, i ∉ outside → ∃ (j : Fin 5) (b u : Vec 2 K),
    P.restrict i = vecMulVec (points j) b ∧ P.lift i = vecMulVec u (points j)
  high : 4 ≤ (outside.filter fun i => 2 ≤ (P.restrict i).rank).card
  alternating : ∀ i ∈ outside, 2 ≤ (P.restrict i).rank →
    AlternatingLift (P.restrict i) (P.lift i)

/-- The strengthened inputs supply all of the reconstruction used by the
four-vertex estimate. -/
theorem reconstruct {G : Support r} (h : Profile P G) :
    Nonempty (Few.Reconstruction d X G) := by
  obtain ⟨F,hr,hs,hv⟩ := conic h.span
  let high := h.outside.filter fun i => 2 ≤ (P.restrict i).rank
  refine ⟨⟨P.restrict, P.lift, P.L, F, P.full, hs, hr, P.diagonal F, h.outside \ high,
    ?_, ?_, ?_⟩⟩
  · rw [card_sdiff_of_subset (filter_subset _ _), h.count]
    have hh := h.high
    omega
  · intro i hi he
    by_cases ho : i ∈ h.outside
    · have hh : i ∈ high := by
        by_contra hn
        exact he (mem_sdiff.mpr ⟨ho,hn⟩)
      exact Or.inr (h.alternating i ho (mem_filter.mp hh).2)
    · obtain ⟨j,b,u,hb,hu⟩ := h.inside i hi ho
      exact Or.inl ⟨h.points j,b,u,hb,hu,hv j⟩
  · intro i hi hc hg hu
    refine mem_sdiff.mpr ⟨h.cover i hi hc hg, fun hhi => ?_⟩
    have hb := (mem_filter.mp hhi).2
    let R : Restriction K := Matrix.of fun b j => P.z j b
    have he : P.restrict i = U d i * R := rfl
    have hm := Matrix.rank_mul_le_left (U d i) R
    rw [← he] at hm
    omega

end Reconstruction

section Bridge
variable {d : SquareAlgorithm K r} {X : Support r} {B : Mat K}

/-- The group placement and linearized projection assumptions at one atom. -/
structure Local (E : AtomData d B X) where
  G : Support r
  a : Vec 3 K
  s : Vec 3 K
  slice : Placement.Slice (d := d) X G a s
  miss : ∀ k : X, k.val ∉ labels d 2 → E.z k ∉ K ∙ a
  nonzero : ∀ j ∈ G, ∃ z, E.y ⬝ᵥ z = 0 ∧ U d j *ᵥ z ≠ 0
  plane : Plane d E
  profile : Profile plane G

def Oriented (d : SquareAlgorithm K r) : Prop :=
  (parts d 2).card = 4 → ∀ X ∈ Few.two d, ∀ S : Few.Single d X, Nonempty (Local S.E)

def Data (d : SquareAlgorithm K r) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

theorem oriented (h : Oriented d) : Few.Oriented d := by
  intro hc X hx S
  obtain ⟨L⟩ := h hc X hx S
  obtain ⟨H⟩ := reconstruct L.plane L.profile
  exact ⟨⟨L.G,L.a,L.s,L.slice,L.miss,L.nonzero,H⟩⟩

theorem data (h : Data d) : Few.Data d :=
  fun a => ⟨oriented (h a).1, oriented (h a).2⟩

end Bridge
end
end MatrixAlgebras.R017773.Conic

