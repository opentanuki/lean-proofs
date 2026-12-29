import MatrixAlgebras.R017773.LinePhysical

/-! Projection choices on a fixed plane, with support-sensitive avoidance. -/
namespace MatrixAlgebras.R017773.Line
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section
variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {s : Vec 3 K}

def retained (d : SquareAlgorithm K r) (s : Vec 3 K) : Support r := by
  classical
  exact univ.filter fun i => ∃ z, s ⬝ᵥ z = 0 ∧ point d z i ≠ 0

lemma retained_iff (i : Fin r) :
    i ∈ retained d s ↔ ∃ z, s ⬝ᵥ z = 0 ∧ point d z i ≠ 0 := by
  classical
  simp [retained]

def obstruction (d : SquareAlgorithm K r) (I : Support r) : Submodule K (Vec 3 K) where
  carrier := {x | ∀ B, (∀ i ∈ I, beta d B i = 0) → B *ᵥ x = 0}
  add_mem' hx hy B hb := by rw [mulVec_add,hx B hb,hy B hb,add_zero]
  zero_mem' B _ := mulVec_zero _
  smul_mem' c _ hx B hb := by rw [mulVec_smul,hx B hb,smul_zero]

def Setup.Strong (P : Setup d s) : Prop :=
  ∀ l : Vec 3 K, l ≠ 0 → ∀ B,
    (∀ i ∈ P.J, l ⬝ᵥ point d P.v i ≠ 0 → beta d B i = 0) → ∃ x, B = vecMulVec x s

lemma Setup.retained_eq (P : Setup d s) : P.J = retained d s := by
  ext i
  rw [retained_iff]
  exact ⟨fun h => ⟨_,P.sv,P.active _ h⟩,
    fun ⟨z,hz,hn⟩ => by_contra fun h => hn (P.zero _ h z hz)⟩

lemma Setup.strong (P : Setup d s)
    (gen : ∀ I, P.v ∈ obstruction d I → (Placement.row s).ker ≤ obstruction d I) :
    P.Strong := by
  classical
  intro l hl B hb
  let I := P.J.filter fun i => l ⬝ᵥ point d P.v i ≠ 0
  have hv : P.v ∈ obstruction d I := by
    intro L hz
    obtain ⟨j,hj⟩ := nonzero_coord hl
    funext e
    let C := vecMulVec (Pi.single j (1 : K)) (Pi.single e 1)
    have h := Internal.pair (d := d) (I := univ) (C := C)
      (fun i hi => (hi (mem_univ _)).elim) l P.v L
    have zero (i : Fin r) (_ : i ∈ univ) :
        b d l i P.v * beta d L i * gamma d i C = 0 := by
      by_cases ha : b d l i P.v = 0
      · rw [ha,zero_mul,zero_mul]
      have hi : i ∈ P.J := by
        by_contra h
        exact ha (by change l ⬝ᵥ point d P.v i = 0; rw [P.zero i h _ P.sv,dotProduct_zero])
      rw [hz i (mem_filter.mpr ⟨hi,ha⟩),mul_zero,zero_mul]
    rw [sum_eq_zero zero] at h
    unfold C at h
    rw [Frame.outer_mulVec,single_dotProduct,one_mul,dotProduct_smul,dotProduct_single,
      mul_one,smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hj
  have kill (z) (hz : s ⬝ᵥ z = 0) : B *ᵥ z = 0 :=
    gen I hv (show z ∈ (Placement.row s).ker from hz) B
      (fun i hi => hb i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  obtain ⟨j,hj⟩ := nonzero_coord P.ns
  let w : Vec 3 K := (s j)⁻¹ • Pi.single j 1
  have hw : s ⬝ᵥ w = 1 := by simp [w,dotProduct_smul,dotProduct_single,hj]
  refine ⟨B *ᵥ w,Matrix.ext_of_mulVec_single (fun k => ?_)⟩
  let e : Vec 3 K := Pi.single k 1
  have hz : s ⬝ᵥ (e - (s ⬝ᵥ e) • w) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,hw,smul_eq_mul,mul_one,sub_self]
  have h := kill _ hz
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at h
  rw [Frame.outer_mulVec]
  exact h


private lemma choose_u [Infinite K] (J : Support r) (p : Fin r → Vec 3 K)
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

theorem generic [Infinite K] (d : SquareAlgorithm K r) (hs : s ≠ 0) {a : Vec 3 K}
    (ha : a ≠ 0) : ∃ P : Setup d s, P.Strong ∧ P.v ∉ K ∙ a := by
  classical
  let L := (Placement.row s).ker
  let q : Option (Fin r ⊕ Support r) → Submodule K (Vec 3 K)
    | none => K ∙ a
    | some (.inl i) => (U d i).mulVecLin.ker
    | some (.inr I) => obstruction d I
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
  have av : v.val ∉ K ∙ a := by
    obtain ⟨w,hw,hn⟩ := Internal.perpendicular (a := s) ha
    exact fun h' => hn (gen none h' (show w ∈ L from hw))
  have nz : v.val ≠ 0 := fun e => av (e.symm ▸ Submodule.zero_mem _)
  have active (i) (hi : i ∈ retained d s) : point d v.val i ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := retained_iff i |>.mp hi
    exact fun e => hn (gen (some (.inl i)) e (show z ∈ L from hz))
  obtain ⟨u,u0,hu⟩ := choose_u _ _ active
  have zero (i) (hi : i ∉ retained d s) (z) (hz : s ⬝ᵥ z = 0) : point d z i = 0 :=
    not_ne_iff.mp fun hn => hi ((retained_iff i).mpr ⟨_,hz,hn⟩)
  let P : Setup d s := ⟨hs,v.val,nz,v.property,_,active,zero,u,u0,hu⟩
  exact ⟨P,P.strong fun I => gen (some (.inr I)),av⟩

lemma removed {I : Support r} (P : Setup d s)
    (h : ∀ i ∈ I, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = 0) : I ⊆ P.Jᶜ :=
  fun i hi => mem_compl.mpr fun hj => P.active i hj (h i hi _ P.sv)

theorem rows_four [Infinite K] (d : SquareAlgorithm K r) (size : r ≤ 21) (hs : s ≠ 0)
    (I : Support r) (h : ∀ i ∈ I, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = 0) :
    I.card ≤ 4 := by
  obtain ⟨P,_⟩ := generic d hs hs
  exact (card_le_card (removed P h)).trans (P.four size)

end
end MatrixAlgebras.R017773.Line

