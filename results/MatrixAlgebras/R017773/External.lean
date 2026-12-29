import MatrixAlgebras.R017773.Frame

/-! The external splitting argument for plane capacity. If at least
eight labels lie in a column plane and the tests supported there have
dimension at most two, evaluation of the V factors on the complement is
closed under restriction to the labels where a given projected row
evaluation is nonzero. -/

namespace MatrixAlgebras.R017773.External

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups MatrixAlgebras.R017773.Frame

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r)

def b (l : Vec 3 K) (i : Fin r) (z : Vec 3 K) : K := l ⬝ᵥ (U d i *ᵥ z)

def outside (l : Vec 3 K) : Support r := (labels d l)ᶜ

theorem mem_outside {l : Vec 3 K} {i : Fin r} :
    i ∈ outside d l ↔ ∃ z, b d l i z ≠ 0 := by
  simp [outside, b]

/-- Two coordinates suffice to distinguish all the tests supported in
the indicated plane. This is a dimension bound on that space of tests. -/
def Two : Prop :=
  ∀ l : Vec 3 K, l ≠ 0 → ∃ I : Support r, I.card ≤ 2 ∧
    ∀ C : Mat K, (∀ i ∈ outside d l, gamma d i C = 0) → (∀ i ∈ I, gamma d i C = 0) → C = 0

/-- The total number of outside coordinates and the coordinates needed
to detect supported tests is at most fifteen. -/
def Budget (l : Vec 3 K) : Prop :=
  ∃ I : Support r, I.card + (outside d l).card ≤ 15 ∧
    ∀ C : Mat K, (∀ i ∈ outside d l, gamma d i C = 0) → (∀ i ∈ I, gamma d i C = 0) → C = 0

def betaForm (i : Fin r) : Mat K →ₗ[K] K where
  toFun B := beta d B i
  map_add' B B' := by simp [beta, mul_add, sum_add_distrib]
  map_smul' t B := by
    simp only [beta, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def gammaForm (i : Fin r) : Mat K →ₗ[K] K where
  toFun C := gamma d i C
  map_add' C C' := by simp [gamma, mul_add, sum_add_distrib]
  map_smul' t C := by
    simp only [gamma, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def imageForm (l : Vec 3 K) (j : Fin 3) : Mat K →ₗ[K] K where
  toFun C := (l ᵥ* C) j
  map_add' C C' := by rw [vecMul_add, Pi.add_apply]
  map_smul' t C := by rw [vecMul_smul, Pi.smul_apply]; rfl

theorem exists_test (l : Vec 3 K) (I : Support r) (hi : I.card ≤ 5) :
    ∃ C : Mat K, C ≠ 0 ∧ l ᵥ* C = 0 ∧ ∀ i ∈ I, gamma d i C = 0 := by
  by_contra h
  let f : Fin 3 ⊕ Fin r → Mat K →ₗ[K] K := Sum.elim (imageForm l) (gammaForm d)
  have hs : ∀ C, (∀ i ∈ univ.disjSum I, f i C = 0) → C = 0 := by
    intro C hc
    by_contra hn
    exact h ⟨C, hn, funext (fun j => hc (.inl j) (inl_mem_disjSum.mpr (mem_univ _))),
      fun j hj => hc (.inr j) (inr_mem_disjSum.mpr hj)⟩
  obtain ⟨_, sub, size, _⟩ := OpenTanuki.exists_eval_basis_in _ f hs
  have bound := card_le_card sub
  rw [size, card_disjSum] at bound
  simp [Mat, Module.finrank_matrix] at bound
  omega

theorem evaluated (l z : Vec 3 K) (B C : Mat K) :
    (∑ i ∈ outside d l, b d l i z * beta d B i * gamma d i C) =
      ∑ e, (l ᵥ* C) e * (B *ᵥ z) e := by
  rw [sum_subset (subset_univ (outside d l)) (fun i _ hi => by
    have hz := not_ne_iff.mp fun hne => hi ((mem_outside d).mpr ⟨z,hne⟩)
    simp [hz])]
  have key (c e : Fin 3) :
      (∑ i, b d l i z * V d i c e * gamma d i C) = z c * (l ᵥ* C) e := by
    calc
      _ = ∑ a, l a * (∑ i, (U d i *ᵥ z) a * V d i c e * gamma d i C) := by
        simp only [b, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [projected_identity]
        simp only [vecMul_apply, Matrix.col_apply, dotProduct, Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ c, ∑ e, B e c * (∑ i, b d l i z * V d i c e * gamma d i C) := by
      simp only [beta, Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [key]
      rw [sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem beta_detect {l : Vec 3 K} (hl : l ≠ 0) (B : Mat K)
    (zero : ∀ i ∈ outside d l, beta d B i = 0) : B = 0 := by
  obtain ⟨j, hj⟩ := nonzero_coord hl
  ext e c
  have key := evaluated d l (Pi.single c 1) B (vecMulVec (Pi.single j 1) (Pi.single e 1))
  rw [sum_eq_zero (fun i hi => by rw [zero i hi, mul_zero, zero_mul]),
    mulVec_single_one, vecMul_vecMulVec, dotProduct_single_one] at key
  have eq : l j * B e c = 0 := by simpa [Pi.single_apply] using key.symm
  exact (mul_eq_zero.mp eq).resolve_left hj

structure Evaluations (l : Vec 3 K) where
  Z : Support r
  sub : Z ⊆ outside d l
  size : Z.card = 9
  map : Mat K ≃ₗ[K] (Z → K)
  apply : ∀ B (j : Z), map B j = beta d B j.val

theorem evaluations {l : Vec 3 K} (hl : l ≠ 0) : Nonempty (Evaluations d l) := by
  obtain ⟨Z,sub,size,e,he⟩ :=
    OpenTanuki.exists_eval_basis_in _ (betaForm d) (beta_detect d hl)
  exact ⟨⟨Z,sub,by simpa [Mat, Module.finrank_matrix] using size,e,he⟩⟩

variable {d} {l : Vec 3 K} (E : Evaluations d l)

section Crossing
variable {j : Fin r} {C : Mat K}

/-- A test providing a relation among the nine basis products and the
single additional product at j. -/
structure Circuit (E : Evaluations d l) (j : Fin r) (C : Mat K) : Prop where
  added : j ∈ outside d l \ E.Z
  nonzero : ∃ k ∈ outside d l, gamma d k C ≠ 0
  support : ∀ k ∈ outside d l \ E.Z, k ≠ j → gamma d k C = 0
  plane : l ᵥ* C = 0

theorem circuit (budget : Budget d l)
    (hj : j ∈ outside d l \ E.Z) : ∃ C, Circuit E j C := by
  obtain ⟨I, hi, detects⟩ := budget
  have bound := card_union_le I ((outside d l \ E.Z).erase j)
  rw [card_erase_of_mem hj, card_sdiff_of_subset E.sub, E.size] at bound
  have extra := card_pos.mpr (show (outside d l \ E.Z).Nonempty from ⟨_,hj⟩)
  rw [card_sdiff_of_subset E.sub, E.size] at extra
  obtain ⟨C, hc, zero, sup⟩ :=
    exists_test d l (I ∪ (outside d l \ E.Z).erase j) (by omega)
  refine ⟨C, hj, ?_, fun k hk kj => sup k (mem_union_right _ (mem_erase.mpr ⟨kj, hk⟩)), zero⟩
  by_contra! hn
  exact hc (detects C hn fun k hk => sup k (mem_union_left _ hk))

theorem circuit_equation (hc : Circuit E j C) (B : Mat K) (z : Vec 3 K) :
    b d l j z * beta d B j * gamma d j C +
      (∑ k ∈ E.Z, b d l k z * beta d B k * gamma d k C) = 0 := by
  have eq := evaluated d l z B C
  rw [← sum_sdiff E.sub, sum_eq_single_of_mem j hc.added
    (fun k hk kj => by rw [hc.support k hk kj, mul_zero]), hc.plane] at eq
  simpa using eq

theorem dual (k : Fin r) (hk : k ∈ E.Z) :
    ∃ B, beta d B k = 1 ∧ ∀ i ∈ E.Z, i ≠ k → beta d B i = 0 := by
  let v : E.Z → K := fun i => if i.val = k then 1 else 0
  obtain ⟨B, hb⟩ := E.map.surjective v
  refine ⟨B, ?_, fun i hi hik => ?_⟩
  · rw [← E.apply B ⟨k,hk⟩, hb]
    simp [v]
  · rw [← E.apply B ⟨i,hi⟩, hb]
    simp [v, hik]

theorem exchange (hc : Circuit E j C) {k : Fin r} (hk : k ∈ E.Z)
    (active : gamma d k C ≠ 0) :
    gamma d j C ≠ 0 ∧ ∀ z, b d l k z = 0 ↔ b d l j z = 0 := by
  obtain ⟨B, here, away⟩ := dual E k hk
  have eq (z) : b d l j z * (beta d B j * gamma d j C) + b d l k z * gamma d k C = 0 := by
    have key := circuit_equation E hc B z
    rw [sum_eq_single_of_mem k hk (fun i hi ik => by
      rw [away i hi ik, mul_zero, zero_mul]), here, mul_one, mul_assoc] at key
    exact key
  obtain ⟨u, hu⟩ := (mem_outside d).mp (E.sub hk)
  have coeff : beta d B j * gamma d j C ≠ 0 := by
    intro hz
    have q := eq u
    rw [hz, mul_zero, zero_add] at q
    exact mul_ne_zero hu active q
  refine ⟨right_ne_zero_of_mul coeff, fun z => ?_⟩
  have q := eq z
  constructor
  · intro hz
    rw [hz, zero_mul, add_zero] at q
    exact (mul_eq_zero.mp q).resolve_right coeff
  · intro hz
    rw [hz, zero_mul, zero_add] at q
    exact (mul_eq_zero.mp q).resolve_right active

theorem added_ne_zero (hc : Circuit E j C) : gamma d j C ≠ 0 := by
  obtain ⟨k, hk, hn⟩ := hc.nonzero
  by_cases inZ : k ∈ E.Z
  · exact (exchange E hc inZ hn).1
  by_cases eq : k = j
  · exact eq ▸ hn
  exact (hn (hc.support k (mem_sdiff.mpr ⟨hk, inZ⟩) eq)).elim

theorem extend (hc : Circuit E j C) {B : Mat K}
    (zero : ∀ k ∈ E.Z, gamma d k C ≠ 0 → beta d B k = 0) :
    beta d B j = 0 := by
  obtain ⟨z, hz⟩ := (mem_outside d).mp (mem_sdiff.mp hc.added).1
  have q := circuit_equation E hc B z
  rw [sum_eq_zero (fun i hi => by
    by_cases hn : gamma d i C = 0
    · rw [hn, mul_zero]
    rw [zero i hi hn, mul_zero, zero_mul]), add_zero] at q
  exact (mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (added_ne_zero E hc))).resolve_left hz

end Crossing

open scoped Classical in
/-- Restrict the evaluations of any matrix B to the indices where
the projected first factor is nonzero at t. -/
theorem split (hl : l ≠ 0) (budget : Budget d l)
    (B : Mat K) (t : Vec 3 K) :
    ∃ D, ∀ i ∈ outside d l, beta d D i = if b d l i t = 0 then 0 else beta d B i := by
  obtain ⟨E⟩ := evaluations d hl
  obtain ⟨D, hd⟩ := E.map.surjective fun k => if b d l k.val t = 0 then 0 else beta d B k.val
  have basis (i : Fin r) (hi : i ∈ E.Z) :
      beta d D i = if b d l i t = 0 then 0 else beta d B i := by
    rw [← E.apply D ⟨i,hi⟩, hd]
  refine ⟨D, fun j hj => ?_⟩
  by_cases hz : j ∈ E.Z
  · exact basis j hz
  obtain ⟨C, hc⟩ := circuit E budget (mem_sdiff.mpr ⟨hj,hz⟩)
  by_cases hzero : b d l j t = 0
  · rw [ite_eq_left hzero]
    refine extend E hc fun k hk active => ?_
    rw [basis k hk, (exchange E hc hk active).2 t, ite_eq_left hzero]
  rw [ite_eq_right hzero]
  have he : beta d (D - B) j = 0 := by
    refine extend E hc fun k hk active => ?_
    change betaForm d k (D - B) = 0
    rw [map_sub]
    change beta d D k - beta d B k = 0
    rw [basis k hk, (exchange E hc hk active).2 t, ite_eq_right hzero, sub_self]
  change betaForm d j (D - B) = 0 at he
  rw [map_sub, sub_eq_zero] at he
  exact he

/-- The kernel equality of triple rigidity at each A atom. A relation
of the V factors against W restricted to the indicated plane comes from
a first-slot test with given row. Values on the atom itself do not
matter since those restricted outputs vanish. -/
def Kernel (d : SquareAlgorithm K r) : Prop :=
  ∀ R ∈ parts d 0, ∀ A, IsSupport (cycle (cycle d)) A R →
    ∀ L : AtomData (cycle (cycle d)) A R, ∀ w : Fin r → K,
    (∀ B C : Mat K, L.y ᵥ* C = 0 → ∑ i, w i * beta d B i * gamma d i C = 0) →
    ∃ z, ∀ i ∉ R, w i = b d L.y i z

open scoped Classical in
/-- The projected row code is closed under restriction to the support
of any one of its other codewords. -/
theorem restrict (ker : Kernel d)
    {R : Support r} {A : Mat K} (hr : R ∈ parts d 0) (ha : IsSupport (cycle (cycle d)) A R)
    (L : AtomData (cycle (cycle d)) A R) (budget : Budget d L.y)
    (t u : Vec 3 K) :
    ∃ z, ∀ i ∉ R, (if b d L.y i t = 0 then 0 else b d L.y i u) = b d L.y i z := by
  refine ker R hr A ha L (fun i => if b d L.y i t = 0 then 0 else b d L.y i u) ?_
  intro B C hc
  obtain ⟨D, hd⟩ := split L.y_ne budget B t
  rw [← sum_subset (subset_univ (outside d L.y)) (fun i _ hi => by
    have hz : b d L.y i t = 0 := not_ne_iff.mp fun hne => hi ((mem_outside d).mpr ⟨t,hne⟩)
    simp [hz])]
  convert evaluated d L.y u D C using 1
  · exact sum_congr rfl fun i hi => by rw [hd i hi]; split_ifs <;> simp
  · simp [hc]

end
end MatrixAlgebras.R017773.External
