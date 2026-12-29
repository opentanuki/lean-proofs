import MatrixAlgebras.R017773.External

/-!
Internal plane bound. Three independent tests whose images are in a
fixed plane require at least nine labels. The proof substitutes the
three coordinates corresponding to a nonzero row of the tests.
-/

namespace MatrixAlgebras.R017773.Internal

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups
open MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Placement

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {I J : Support r}

def Supported (d : SquareAlgorithm K r) (I : Support r) (C : Mat K) : Prop :=
  ∀ i ∉ I, gamma d i C = 0

/-- The contraction formula with all unused terms omitted. -/
theorem pair {C : Mat K} (hc : Supported d I C) (p z : Vec 3 K) (B : Mat K) :
    (∑ i ∈ I, b d p i z * beta d B i * gamma d i C) = p ⬝ᵥ (C *ᵥ (B *ᵥ z)) := by
  rw [sum_subset (subset_univ I) (fun i _ hi => by rw [hc i hi, mul_zero]),
      ← sum_subset (subset_univ (outside d p)) (fun i _ hi => by
        have hz := not_ne_iff.mp fun hn => hi ((mem_outside d).mpr ⟨z,hn⟩)
        rw [hz, zero_mul, zero_mul]), evaluated, dotProduct_mulVec]
  rfl

/-- The column-plane constraint follows from the support. -/
theorem image {l : Vec 3 K} {C : Mat K} (hc : Supported d I C) (sub : I ⊆ labels d l)
    (v : Vec 3 K) : l ⬝ᵥ (C *ᵥ v) = 0 := by
  have key := pair hc l v 1
  rw [one_mulVec, sum_eq_zero (fun i hi => by
    have hz : b d l i v = 0 := mem_labels.mp (sub hi) v
    rw [hz, zero_mul, zero_mul])] at key
  exact key.symm

private theorem right_zero {B C : Mat K} (hc : Supported d I C)
    (zero : ∀ i ∈ I, beta d B i = 0) (z : Vec 3 K) : C *ᵥ (B *ᵥ z) = 0 := by
  funext i
  have key := pair hc (Pi.single i 1) z B
  rw [sum_eq_zero (fun j hj => by rw [zero j hj, mul_zero, zero_mul]),
    single_dotProduct, one_mul] at key
  exact key.symm

theorem missing_column (size : I.card ≤ 8) (d : SquareAlgorithm K r) :
    ∃ x : Vec 3 K, x ≠ 0 ∧ ∀ C, Supported d I C → C *ᵥ x = 0 := by
  have find : ∃ B : Mat K, B ≠ 0 ∧ ∀ i ∈ I, beta d B i = 0 := by
    by_contra! none
    obtain ⟨_, sub, count, _⟩ := exists_eval_basis_in I (betaForm d)
      (fun B zero => by
        by_contra hn
        obtain ⟨i, hi, nonzero⟩ := none B hn
        exact nonzero (zero i hi))
    have bound := card_le_card sub
    rw [count] at bound
    simp [Mat, Module.finrank_matrix] at bound
    omega
  obtain ⟨B, hb, zero⟩ := find
  obtain ⟨i, hi⟩ : ∃ i, B.col i ≠ 0 := by
    by_contra! hz
    exact hb (Matrix.ext fun j i => congrFun (hz i) j)
  refine ⟨B.col i, hi, fun C hc => ?_⟩
  simpa using right_zero hc zero (Pi.single i 1)

/-- A possibly shortened formula, required to work only on the specified tests. -/
structure Model (d : SquareAlgorithm K r) (I : Support r) where
  Q : Support r
  small : Q.card ≤ 8
  coeff : Fin r → Mat K →ₗ[K] K
  identity : ∀ C, Supported d I C → ∀ (p z : Vec 3 K) (B : Mat K),
    (∑ i ∈ Q, b d p i z * coeff i B * gamma d i C) = p ⬝ᵥ (C *ᵥ (B *ᵥ z))

private theorem avoid (f' : Fin r → Mat K →ₗ[K] K) (l : Vec 3 K) (size : J.card ≤ 5) :
    ∃ B : Mat K, B ≠ 0 ∧ l ᵥ* B = 0 ∧ ∀ i ∈ J, f' i B = 0 := by
  by_contra h
  let f : Fin 3 ⊕ Fin r → Mat K →ₗ[K] K := Sum.elim (imageForm l) f'
  have hs : ∀ B, (∀ i ∈ univ.disjSum J, f i B = 0) → B = 0 := by
    intro B hb
    by_contra hn
    exact h ⟨B, hn, funext (fun j => hb (.inl j) (inl_mem_disjSum.mpr (mem_univ _))),
      fun j hj => hb (.inr j) (inr_mem_disjSum.mpr hj)⟩
  obtain ⟨_, sub, n, _⟩ := exists_eval_basis_in _ f hs
  have bound := card_le_card sub
  rw [n, card_disjSum] at bound
  simp [Mat, Module.finrank_matrix] at bound
  omega

private theorem eval_detect (P : Model d I) {C : Mat K} {p u : Vec 3 K}
    (hc : Supported d I C) (hu : p ⬝ᵥ (C *ᵥ u) ≠ 0) (z : Vec 3 K)
    (zero : ∀ i ∈ P.Q, b d p i z = 0) : z = 0 := by
  by_contra hn
  obtain ⟨j, hj⟩ := nonzero_coord hn
  let v : Vec 3 K := Pi.single j 1
  have key := P.identity _ hc p z (vecMulVec u v)
  rw [sum_eq_zero (fun i hi => by rw [zero i hi,zero_mul,zero_mul]),
    outer_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul] at key
  exact mul_ne_zero (show v ⬝ᵥ z ≠ 0 by simpa [v, single_dotProduct] using hj) hu key.symm

/-- Substitution of three U forms. Restricted to the surviving B
columns, detecting the single row p detects each whole test. -/
theorem substitution (P : Model d I) (l : Vec 3 K) {p u : Vec 3 K} {C : Mat K}
    (hc : Supported d I C) (hu : p ⬝ᵥ (C *ᵥ u) ≠ 0) :
    ∃ B : Mat K, B ≠ 0 ∧ l ᵥ* B = 0 ∧ ∀ M, Supported d I M →
      (∀ v, p ⬝ᵥ (M *ᵥ (B *ᵥ v)) = 0) → ∀ v, M *ᵥ (B *ᵥ v) = 0 := by
  obtain ⟨J, sub, n, e, he⟩ := exists_eval_basis_in P.Q
    (fun i => row (p ᵥ* U d i)) (fun z zero => eval_detect P hc hu z fun i hi => by
      rw [b, dotProduct_mulVec]
      exact zero i hi)
  simp [Vec,Module.finrank_fintype_fun_eq_card] at n
  obtain ⟨B, hb, left, away⟩ := avoid (J := P.Q \ J) P.coeff l
    (by have := P.small; rw [card_sdiff_of_subset sub, n]; omega)
  refine ⟨B,hb,left,fun M hm zero z => ?_⟩
  funext j
  let q : Vec 3 K := Pi.single j 1
  obtain ⟨w, hw⟩ := e.surjective fun i : J => b d q i.val z
  have eq : q ⬝ᵥ (M *ᵥ (B *ᵥ z)) = p ⬝ᵥ (M *ᵥ (B *ᵥ w)) := by
    rw [← P.identity _ hm, ← P.identity _ hm]
    refine sum_congr rfl fun i hi => ?_
    by_cases hj : i ∈ J
    · have same : b d p i w = b d q i z := by
        rw [b, dotProduct_mulVec]
        exact (he w ⟨i,hj⟩).symm.trans (congrFun hw ⟨i,hj⟩)
      rw [same]
    rw [away i (mem_sdiff.mpr ⟨hi,hj⟩),mul_zero,mul_zero,zero_mul]
  simpa [q, single_dotProduct] using eq.trans (zero w)

/-- Three or more independent supported tests cannot be detected by two
single entries, even after changes of basis. -/
def Large (d : SquareAlgorithm K r) (I : Support r) : Prop :=
  ∀ p q x y : Vec 3 K, ∃ C : Mat K, C ≠ 0 ∧ Supported d I C ∧
    p ⬝ᵥ (C *ᵥ x) = 0 ∧ q ⬝ᵥ (C *ᵥ y) = 0

theorem basis {a u v w : Vec 3 K} (au : a ⬝ᵥ u ≠ 0)
    (av : a ⬝ᵥ v = 0) (aw : a ⬝ᵥ w = 0) (hv : v ≠ 0) (hw : w ∉ K ∙ v) (x : Vec 3 K) :
    ∃ i j k : K, x = i • u + j • v + k • w := by
  let f : Vec 3 K →ₗ[K] Vec 3 K := {
    toFun := fun z => z 0 • u + z 1 • v + z 2 • w
    map_add' := fun z z' => by simp only [Pi.add_apply,add_smul]; abel
    map_smul' := fun c z => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    change z 0 • u + z 1 • v + z 2 • w = 0 at hz
    have z0 : z 0 = 0 := by
      have h := congrArg (fun b : Vec 3 K => a ⬝ᵥ b) hz
      simpa [dotProduct_add, dotProduct_smul,av,aw,au] using h
    rw [z0, zero_smul, zero_add] at hz
    have z2 : z 2 = 0 := by
      by_contra hn
      apply hw
      refine Submodule.mem_span_singleton.mpr ⟨(z 2)⁻¹ * (-z 1), ?_⟩
      rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_right hz, inv_smul_smul₀ hn]
    rw [z2, zero_smul, add_zero] at hz
    have z1 := (smul_eq_zero.mp hz).resolve_right hv
    funext j
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact z0
    · exact z1
    · exact z2
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective inj x
  exact ⟨z 0,z 1,z 2,hz.symm⟩

private theorem matrix_zero {a u v w : Vec 3 K} (au : a ⬝ᵥ u ≠ 0)
    (av : a ⬝ᵥ v = 0) (aw : a ⬝ᵥ w = 0) (hv : v ≠ 0) (hw : w ∉ K ∙ v)
    {M : Mat K} (mu : M *ᵥ u = 0) (mv : M *ᵥ v = 0) (mw : M *ᵥ w = 0) : M = 0 := by
  have all (x : Vec 3 K) : M *ᵥ x = 0 := by
    obtain ⟨i, j, k, he⟩ := basis au av aw hv hw x
    rw [he]
    simp [mulVec_add, mulVec_smul, mu, mv, mw]
  ext i j
  simpa using congrFun (all (Pi.single j 1)) i

private theorem vec_zero {a u v w : Vec 3 K} (au : a ⬝ᵥ u ≠ 0)
    (av : a ⬝ᵥ v = 0) (aw : a ⬝ᵥ w = 0) (hv : v ≠ 0) (hw : w ∉ K ∙ v)
    {z : Vec 3 K} (zu : z ⬝ᵥ u = 0) (zv : z ⬝ᵥ v = 0) (zw : z ⬝ᵥ w = 0) : z = 0 := by
  have all (x : Vec 3 K) : z ⬝ᵥ x = 0 := by
    obtain ⟨i, j, k, he⟩ := basis au av aw hv hw x
    rw [he]
    simp [dotProduct_add,dotProduct_smul,zu,zv,zw]
  funext i
  simpa using all (Pi.single i 1)

/-- For any active row p, there is a vector v in the chosen complement
of the common kernel vector u such that on v the row p detects every
output. -/
private theorem collapse (P : Model d I) (large : Large d I)
    {a u : Vec 3 K} (au : a ⬝ᵥ u ≠ 0) (miss : ∀ C, Supported d I C → C *ᵥ u = 0)
    {p z : Vec 3 K} {C : Mat K} (hc : Supported d I C) (hit : p ⬝ᵥ (C *ᵥ z) ≠ 0) :
    ∃ v : Vec 3 K, v ≠ 0 ∧ a ⬝ᵥ v = 0 ∧ ∀ M, Supported d I M →
      p ⬝ᵥ (M *ᵥ v) = 0 → M *ᵥ v = 0 := by
  obtain ⟨B, hb, ab, det⟩ := substitution P a hc hit
  obtain ⟨i, hi⟩ : ∃ i, B.col i ≠ 0 := by
    by_contra! hz
    exact hb (Matrix.ext fun j i => congrFun (hz i) j)
  let v := B.col i
  have av : a ⬝ᵥ v = 0 := congrFun ab i
  have inLine (w : Vec 3 K) : B *ᵥ w ∈ K ∙ v := by
    by_contra hn
    have aw : a ⬝ᵥ (B *ᵥ w) = 0 := by rw [dotProduct_mulVec,ab,zero_dotProduct]
    obtain ⟨M, hm, hM, h₁, h₂⟩ := large p p v (B *ᵥ w)
    have rowzero : p ᵥ* M = 0 := by
      refine vec_zero au av aw hi hn ?_ ?_ ?_
      · rw [← dotProduct_mulVec, miss M hM, dotProduct_zero]
      · rw [← dotProduct_mulVec]
        exact h₁
      · rw [← dotProduct_mulVec]
        exact h₂
    have zero := det M hM (fun y => by rw [dotProduct_mulVec, rowzero, zero_dotProduct])
    exact hm (matrix_zero au av aw hi hn (miss M hM)
      (by simpa using zero (Pi.single i 1)) (zero w))
  refine ⟨v,hi,av,fun M hM hz => ?_⟩
  have zero := det M hM fun w => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (inLine w)
    rw [← hc, mulVec_smul, dotProduct_smul, hz, smul_zero]
  simpa using zero (Pi.single i 1)

theorem perpendicular {a v : Vec 3 K} (hv : v ≠ 0) :
    ∃ w : Vec 3 K, a ⬝ᵥ w = 0 ∧ w ∉ K ∙ v := by
  obtain ⟨i, hi⟩ := nonzero_coord hv
  obtain ⟨w, hw, aw, wi⟩ := common_kernel (row a) (row (Pi.single i 1))
  refine ⟨w,aw,fun h => ?_⟩
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [Placement.row_apply, single_dotProduct, one_mul, Pi.smul_apply, smul_eq_mul] at wi
  exact hw (by rw [(mul_eq_zero.mp wi).resolve_right hi, zero_smul])

private theorem right_active (large : Large d I) {l a u v : Vec 3 K}
    (sub : I ⊆ labels d l) (hl : l ≠ 0) (au : a ⬝ᵥ u ≠ 0)
    (miss : ∀ C, Supported d I C → C *ᵥ u = 0)
    (hv : v ≠ 0) (av : a ⬝ᵥ v = 0) :
    ∃ C : Mat K, Supported d I C ∧ C *ᵥ v ≠ 0 := by
  obtain ⟨w,aw,hw⟩ := perpendicular (a := a) hv
  obtain ⟨i,hi⟩ := nonzero_coord hl
  let p : Vec 3 K := Pi.single i 1
  have pl : p ⬝ᵥ l ≠ 0 := by simpa [p,single_dotProduct] using hi
  obtain ⟨q, hq, pq, _⟩ := common_kernel (row p) (row l)
  obtain ⟨t, pt, ht⟩ := perpendicular (a := p) hq
  obtain ⟨C,hc,supp,qw,tw⟩ := large q t w w
  have zero : C *ᵥ w = 0 := by
    refine vec_zero pl pq pt hq ht ?_ ?_ ?_
    · rw [dotProduct_comm]
      exact image supp sub w
    · rw [dotProduct_comm]
      exact qw
    · rw [dotProduct_comm]
      exact tw
  exact ⟨C,supp,fun h => hc (matrix_zero au av aw hv hw (miss C supp) h zero)⟩

/-- No eight labels within a column plane can support three independent
tests. In fact two functionals of the form p C x suffice to detect
all supported tests. -/
theorem not_large_of_model (P : Model d I) {l u : Vec 3 K} (hu : u ≠ 0)
    (miss : ∀ C, Supported d I C → C *ᵥ u = 0)
    (sub : I ⊆ labels d l) (hl : l ≠ 0) : ¬ Large d I := by
  intro large
  obtain ⟨i, hi⟩ := nonzero_coord hu
  let a : Vec 3 K := Pi.single i 1
  have au : a ⬝ᵥ u ≠ 0 := by simpa [a,single_dotProduct] using hi
  obtain ⟨C,hc,cs,_⟩ := large 0 0 0 0
  obtain ⟨j,k,hjk⟩ : ∃ j k, C j k ≠ 0 := by
    by_contra! all
    exact hc (Matrix.ext all)
  let p : Vec 3 K := Pi.single j 1
  have hit : p ⬝ᵥ (C *ᵥ Pi.single k 1) ≠ 0 := by simpa [p,single_dotProduct] using hjk
  obtain ⟨v,hv,av,det⟩ := collapse P large au miss cs hit
  obtain ⟨D,ds,dh⟩ := right_active large sub hl au miss hv av
  let t := D *ᵥ v
  have pt : p ⬝ᵥ t ≠ 0 := fun h => dh (det D ds h)
  have tp : t ⬝ᵥ p ≠ 0 := by rw [dotProduct_comm]; exact pt
  have tl : t ⬝ᵥ l = 0 := by rw [dotProduct_comm]; exact image ds sub _
  obtain ⟨q,tq,ql⟩ := perpendicular (a := t) hl
  obtain ⟨w,aw,hw⟩ := perpendicular (a := a) hv
  obtain ⟨M,hm,ms,pv,pw⟩ := large p p v w
  have qw : q ⬝ᵥ (M *ᵥ w) ≠ 0 := by
    intro zero
    refine hm (matrix_zero au av aw hv hw (miss M ms) (det M ms pv) ?_)
    refine vec_zero tp tl tq hl ql ?_ ?_ ?_
    · rw [dotProduct_comm]; exact pw
    · rw [dotProduct_comm]; exact image ms sub _
    · rw [dotProduct_comm]; exact zero
  obtain ⟨x,hx,ax,det'⟩ := collapse P large au miss ms qw
  have xv : x ∉ K ∙ v := by
    intro same
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp same
    have qx : q ⬝ᵥ (D *ᵥ x) = 0 := by
      rw [← hc, mulVec_smul, dotProduct_smul, dotProduct_comm, tq, smul_zero]
    have zx := det' D ds qx
    rw [← hc, mulVec_smul] at zx
    exact hx (by rw [← hc,(smul_eq_zero.mp zx).resolve_right dh,zero_smul])
  obtain ⟨N,hn,ns,np,nq⟩ := large p q v x
  exact hn (matrix_zero au av ax hv xv (miss N ns) (det N ns np) (det' N ns nq))

theorem not_large (size : I.card ≤ 8) {l : Vec 3 K}
    (sub : I ⊆ labels d l) (hl : l ≠ 0) : ¬ Large d I := by
  obtain ⟨u, hu, miss⟩ := missing_column size d
  exact not_large_of_model ⟨I, size, betaForm d, fun _ hc => pair hc⟩ hu miss sub hl

def tests (d : SquareAlgorithm K r) (I : Support r) : Submodule K (Mat K) where
  carrier := {C | Supported d I C}
  zero_mem' _ _ := by simp [gamma]
  add_mem' {C D} hc hd i hi := by
    change gammaForm d i (C + D) = 0
    rw [map_add]
    exact (congrArg₂ (· + ·) (hc i hi) (hd i hi)).trans (zero_add _)
  smul_mem' t C hc i hi := by
    change gammaForm d i (t • C) = 0
    rw [map_smul]
    exact (congrArg (t • ·) (hc i hi)).trans (smul_zero _)

def entry (p x : Vec 3 K) : Mat K →ₗ[K] K where
  toFun C := p ⬝ᵥ (C *ᵥ x)
  map_add' _ _ := by rw [add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [smul_mulVec, dotProduct_smul]; rfl

theorem small_dim (size : I.card ≤ 8) {l : Vec 3 K}
    (sub : I ⊆ labels d l) (hl : l ≠ 0) :
    Module.finrank K (tests d I) ≤ 2 := by
  have bound := not_large size sub hl
  unfold Large at bound
  push Not at bound
  obtain ⟨p,q,x,y,zero⟩ := bound
  let f : Bool → tests d I →ₗ[K] K := fun i =>
    (if i then entry p x else entry q y).comp (tests d I).subtype
  have detect (C : tests d I) (h : ∀ i ∈ univ, f i C = 0) : C = 0 := by
    apply Subtype.ext
    by_contra hn
    exact zero C.val hn C.property (h true (mem_univ _)) (h false (mem_univ _))
  obtain ⟨_, incl, n, _⟩ := exists_eval_basis_in univ f detect
  have ge := card_le_card incl
  rw [n] at ge
  simpa using ge

/-- An evaluation basis within the designated labels. -/
theorem test_coordinates (d : SquareAlgorithm K r) (I : Support r) :
    ∃ S ⊆ I, S.card = Module.finrank K (tests d I) ∧
      ∀ C, Supported d I C → (∀ i ∈ S, gamma d i C = 0) → C = 0 := by
  let f : Fin r → tests d I →ₗ[K] K := fun i => (gammaForm d i).comp (tests d I).subtype
  have detect (C : tests d I) (h : ∀ i ∈ I, f i C = 0) : C = 0 := by
    apply Subtype.ext
    by_contra hn
    obtain ⟨i,hi,_⟩ := visible_label d hn (z := Pi.single 0 1) (by simp)
    by_cases mem : i ∈ I
    · exact hi (h i mem)
    · exact hi (C.property i mem)
  obtain ⟨S, incl, n, e, he⟩ := exists_eval_basis_in I f detect
  refine ⟨S,incl,n,fun C hc hz => ?_⟩
  have zero : (⟨C,hc⟩ : tests d I) = 0 := by
    apply e.injective
    funext i
    rw [he, map_zero]
    exact hz i.val i.property
  exact congrArg Subtype.val zero

/-- The plane label bound implies the plane test bound. -/
theorem two (h : ∀ l : Vec 3 K, l ≠ 0 → (labels d l).card ≤ 8) : Two d := by
  intro l hl
  obtain ⟨S, _, size, detect⟩ := test_coordinates d (labels d l)
  refine ⟨S, size.le.trans (small_dim (h l hl) (Subset.refl _) hl), fun C hc => ?_⟩
  exact detect C (fun i hi => hc i (mem_compl.mpr hi))

/-- Eight retained coordinates need at most two tests for detection.
Restoring the deleted plane coordinates now gives the precise count
required by external splitting. -/
theorem budget (size : r ≤ 21) {l : Vec 3 K} (hl : l ≠ 0)
    (few : (outside d l).card ≤ 13) : Budget d l := by
  by_cases hr : 8 ≤ (labels d l).card
  · obtain ⟨I, sub, n⟩ := exists_subset_card_eq hr
    obtain ⟨S, _, count, det⟩ := test_coordinates d I
    have cap := small_dim n.le sub hl
    refine ⟨((labels d l) \ I) ∪ S, ?_, fun C zero hz => ?_⟩
    · have le := card_union_le ((labels d l) \ I) S
      rw [card_sdiff_of_subset sub, n] at le
      rw [outside, card_compl, Fintype.card_fin]
      have up : (labels d l).card ≤ r := by simpa using card_le_univ (labels d l)
      omega
    · refine det C (fun i hi => ?_) (fun i hi => hz i (mem_union_right _ hi))
      by_cases il : i ∈ labels d l
      · exact hz i (mem_union_left _ (mem_sdiff.mpr ⟨il,hi⟩))
      exact zero i (mem_compl.mpr il)
  obtain ⟨S, _, count, det⟩ := test_coordinates d (labels d l)
  have cap := small_dim (by omega) (Subset.refl (labels d l)) hl
  refine ⟨S, by omega, fun C zero => det C fun i hi => zero i (mem_compl.mpr hi)⟩

end
end MatrixAlgebras.R017773.Internal
