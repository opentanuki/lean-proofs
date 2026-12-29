import MatrixAlgebras.R017773.RayConic

/-! The alternating contraction forces more than one projected plane.
A quadratic through the stationary directions which meets all rank-two
restrictions at the sample in at most one plane excludes fourteen labels. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s) (z : ↥P.Z)

def Align (l p q : Vec 3 K) : Prop := ∀ b, (l ⬝ᵥ q) * p b = (l ⬝ᵥ p) * q b

lemma match_coordinates (T : Fin 3 → Mat K)
    (ht : ∀ b (i : P.J), betaForm d i.val (T b) = z.val.2 i * point d P.v i.val b)
    (l : Vec 3 K) (h : ∀ i : P.J, z.val.2 i ≠ 0 → Align l (point d P.v i.val) (point d Q.v i.val))
    (C : Mat K) (b : Fin 3) :
    l ⬝ᵥ (C *ᵥ (T b *ᵥ Q.v)) = ∑ a, l a * (C *ᵥ (T a *ᵥ Q.v)) b := by
  unfold dotProduct
  simp_rw [← P.eval Q.v Q.sv,ht,mul_sum]
  rw [sum_comm,sum_comm (f := fun a (i : P.J) => l a *
    (point d Q.v i.val b * (z.val.2 i * point d P.v i.val a) * gammaForm d i.val C))]
  apply sum_congr rfl
  intro i _
  by_cases hi : z.val.2 i = 0
  · simp [hi]
  calc
    _ = (l ⬝ᵥ point d Q.v i.val) * point d P.v i.val b *
        (z.val.2 i * gammaForm d i.val C) := by
      simp only [dotProduct,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [h i hi b]
      simp only [dotProduct,sum_mul]
      exact sum_congr rfl fun _ _ => by ring

lemma no_plane (hn : Q.v ∉ K ∙ P.v)
    (esc : ∃ a : Fin 3, (z.val.1 a).val ∉ P.Y)
    (l : Vec 3 K) (hl : l ≠ 0) :
    ¬ ∀ i : P.J, z.val.2 i ≠ 0 → Align l (point d P.v i.val) (point d Q.v i.val) := by
  intro h
  obtain ⟨b,hb⟩ := esc
  choose L hL using fun a => (z.val.1 a).property
  let T : Fin 3 → Mat K := fun a => (L a).val
  have ht (a) (i : P.J) : betaForm d i.val (T a) = z.val.2 i * point d P.v i.val a :=
    (congrFun (hL a) i).trans (P.z_apply z a i)
  obtain ⟨j,hj⟩ := nonzero_coord hl
  obtain ⟨k,hk⟩ := exists_ne j
  have coord (a i e : Fin 3) :
      (T a *ᵥ Q.v) e * l i = (∑ m, l m * (T m *ᵥ Q.v) e) * (Pi.single i 1 : Vec 3 K) a := by
    have he := match_coordinates P Q z T ht l h
      (vecMulVec (Pi.single i 1) (Pi.single e 1)) a
    simpa only [Frame.outer_mulVec,single_dotProduct,one_mul,dotProduct_smul,dotProduct_single,
      mul_one,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc] using he
  have hz : T b *ᵥ Q.v = 0 := by
    funext e
    have zero : (T k *ᵥ Q.v) e = 0 := by
      have hc := coord k j e
      rw [Pi.single_eq_of_ne hk,mul_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_right hj
    have z0 := coord k k e
    rw [zero,zero_mul,Pi.single_eq_same,mul_one] at z0
    have hb' := coord b j e
    rw [← z0,zero_mul] at hb'
    exact (mul_eq_zero.mp hb').resolve_right hj
  obtain ⟨u,hu,hu'⟩ := Conductor.dual P.nv hn
  obtain ⟨t,he⟩ := Conductor.lift_shape P.ns P.nv hn P.sv Q.sv hu hu' (T b) (L b).property
  rw [hz,zero_vecMulVec,zero_add] at he
  apply hb
  refine ⟨t,?_⟩
  funext i
  rw [P.row_apply,← he,← hL]
  rfl

def Cover : Prop :=
  ∃ (F : Mat K) (l : Vec 3 K), Through P F ∧ l ≠ 0 ∧
    ∀ i : P.J, quad F (point d P.v i.val) = 0 →
      Align l (point d P.v i.val) (point d Q.v i.val)

variable [Infinite K] {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

lemma thirteen (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (hq : Rich A Q) (hn : Q.v ∉ K ∙ P.v) (full : Full P)
    (cover : Cover P Q) : (live P).card ≤ 13 := by
  by_contra! many
  have hi := tight A P Q hx hs hp hq hn full many
  obtain ⟨z,hz⟩ := z_nonzero P full.labels hp.1
  have hy := ysmall A P hs (complement A P hx)
  obtain ⟨F,l,hf,hl,h⟩ := cover
  exact no_plane P Q z hn (escapes P z hy hp.1 hp.2 hz) l hl
    (fun i hn' => h i (conic P z hi hf i hn'))

lemma five_high (hx : X ∈ parts d 1) (full : Full P) (L : Sampling.Pair A)
    (hh : 5 ≤ (Response.high L).card) : (live P).card ≤ 13 := by
  have he := (sum_card P).trans full.labels
  have le := card_le_card (reserve A P hx full L)
  omega

end
end MatrixAlgebras.R017773.RayDimension
