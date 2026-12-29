import MatrixAlgebras.R017773.CircuitGroup

/-! The internal test basis when the rows span the full three-space. -/

namespace MatrixAlgebras.R017773.Pivots

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups
open MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (I : Support r)

structure Coordinates where
  S : Support r
  sub : S ⊆ I
  free : (I \ S).card ≤ 6
  C : S → Mat K
  supp : ∀ i, Supported d I (C i)
  delta : ∀ i j : S, gamma d i.val (C j) = if i = j then 1 else 0
  detect : ∀ x : Vec 3 K, x ≠ 0 → ∃ i, C i *ᵥ x ≠ 0

variable {d I} {l : Vec 3 K}

theorem coordinates (size : r ≤ 21) (hl : l ≠ 0) (large : 9 ≤ (labels d l).card) :
    Nonempty (Coordinates d (labels d l)) := by
  classical
  let I := labels d l
  let f : Fin r → tests d I →ₗ[K] K := fun i => (gammaForm d i).comp (tests d I).subtype
  have det (C : tests d I) (h : ∀ i ∈ I, f i C = 0) : C = 0 := by
    apply Subtype.ext
    by_contra hn
    obtain ⟨i,hi,_⟩ := visible_label d hn (z := Pi.single 0 1) (by simp)
    by_cases mem : i ∈ I
    · exact hi (h i mem)
    · exact hi (C.property i mem)
  obtain ⟨S, sub, _, e, he⟩ := exists_eval_basis_in I f det
  let C (i : S) := e.symm (Pi.single i 1)
  refine ⟨⟨S,sub,?_,fun i => (C i).val,fun i => (C i).property,?_,?_⟩⟩
  · obtain ⟨Z⟩ := evaluations d hl
    by_contra! bad
    have count := card_union_le S (outside d l \ Z.Z)
    have outside_size : (outside d l).card + I.card = r := by simp [I,outside]
    have nine := card_le_card Z.sub
    rw [Z.size] at nine
    rw [card_sdiff_of_subset Z.sub, Z.size] at count
    change 6 < (I \ S).card at bad
    rw [card_sdiff_of_subset sub] at bad
    obtain ⟨M,hm,lp,zero⟩ := exists_test d l (S ∪ (outside d l \ Z.Z)) (by omega)
    have ms : Supported d I M := fun i hi =>
      Ninth.outside_zero Z lp (fun k hk => zero k (mem_union_right _ hk)) i (mem_compl.mpr hi)
    have z : (⟨M,ms⟩ : tests d I) = 0 := by
      apply e.injective
      funext i
      rw [he,map_zero]
      exact zero i.val (mem_union_left _ i.property)
    exact hm (congrArg Subtype.val z)
  · intro i j
    change f i.val (C j) = _
    rw [← he, show C j = _ from rfl, e.apply_symm_apply]
    simp [Pi.single_apply]
  · intro x hx
    by_contra! hz
    apply CircuitGroup.no_common_kernel size hl large hx
    intro M hm
    let D : tests d I := ⟨M,hm⟩
    have eq : D = ∑ j, e D j • C j := by
      apply e.injective
      rw [map_sum]
      funext i
      simp [C,Pi.single_apply]
    have eq' : M = ∑ j, e D j • (C j).val := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using congrArg (tests d I).subtype eq
    rw [eq',sum_mulVec]
    exact sum_eq_zero fun j _ => by rw [smul_mulVec,hz,smul_zero]

namespace Coordinates

variable (P : Coordinates d I)

theorem local_support (i : P.S) : Supported d (insert i.val (I \ P.S)) (P.C i) := by
  intro t ht
  by_cases ti : t ∈ P.S
  · have ne : (⟨t,ti⟩ : P.S) ≠ i := fun e => ht
      (mem_insert.mpr (.inl (congrArg Subtype.val e)))
    exact (P.delta ⟨t,ti⟩ i).trans (ite_eq_right ne)
  exact P.supp i t fun hi => ht (mem_insert_of_mem (mem_sdiff.mpr ⟨hi,ti⟩))

theorem pair_miss (i j : P.S) : ∃ x : Vec 3 K, x ≠ 0 ∧ P.C i *ᵥ x = 0 ∧ P.C j *ᵥ x = 0 := by
  let Q := insert i.val (insert j.val (I \ P.S))
  have size : Q.card ≤ 8 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ P.free)))
  obtain ⟨x,hx,miss⟩ := missing_column size d
  refine ⟨x,hx,miss _ ?_,miss _ ?_⟩
  · intro k hk
    exact P.local_support i k fun h => hk <|
      (mem_insert.mp h).elim (fun he => mem_insert.mpr (.inl he))
        (fun h' => mem_insert_of_mem (mem_insert_of_mem h'))
  · exact fun k hk => P.local_support j k fun h => hk (mem_insert_of_mem h)

theorem column (i : P.S) : ∃ y : Vec 3 K, P.C i *ᵥ y ≠ 0 := by
  by_contra! zero
  have eq : P.C i = 0 := by
    ext a c
    simpa using congrFun (zero (Pi.single c 1)) a
  have he := P.delta i i
  simp [eq,gamma] at he

/-- Any one pivot is part of a triple whose stacked rows span the
whole row space. The first pivot vanishes on two independent vectors. -/
theorem triple (i : P.S) :
    ∃ j k : P.S, ∃ u v : Vec 3 K,
      u ≠ 0 ∧ v ∉ K ∙ u ∧ P.C i *ᵥ u = 0 ∧ P.C i *ᵥ v = 0 ∧
      ∀ z, P.C i *ᵥ z = 0 → P.C j *ᵥ z = 0 → P.C k *ᵥ z = 0 → z = 0 := by
  obtain ⟨u,hu,iu,_⟩ := P.pair_miss i i
  obtain ⟨j,ju⟩ := P.detect u hu
  obtain ⟨v,hv,iv,jv⟩ := P.pair_miss i j
  obtain ⟨k,kv⟩ := P.detect v hv
  have vu : v ∉ K ∙ u := by
    intro h
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [mulVec_smul] at jv
    exact hv (by rw [(smul_eq_zero.mp jv).resolve_right ju, zero_smul])
  refine ⟨j,k,u,v,hu,vu,iu,iv,fun z iz jz kz => ?_⟩
  obtain ⟨y,iy⟩ := P.column i
  obtain ⟨a,ha⟩ := nonzero_coord iy
  have ay : (P.C i).row a ⬝ᵥ y ≠ 0 := ha
  have au : (P.C i).row a ⬝ᵥ u = 0 := congrFun iu a
  have av : (P.C i).row a ⬝ᵥ v = 0 := congrFun iv a
  obtain ⟨b,c,e,rfl⟩ := Internal.basis ay au av hu vu z
  simp only [mulVec_add,mulVec_smul,iu,iv,smul_zero,add_zero] at iz
  have bz := (smul_eq_zero.mp iz).resolve_right iy
  simp only [bz,zero_smul,zero_add,mulVec_add,mulVec_smul,jv,smul_zero,add_zero] at jz
  have cz := (smul_eq_zero.mp jz).resolve_right ju
  simp only [bz,cz,zero_smul,zero_add,mulVec_smul] at kz
  rw [bz,cz,(smul_eq_zero.mp kz).resolve_right kv]
  simp

end Coordinates

theorem beta_surjective (d : SquareAlgorithm K r) (h : I.card ≤ 9)
    (det : ∀ B, (∀ i ∈ I, beta d B i = 0) → B = 0) (f : Fin r → K) :
    ∃ B, ∀ i ∈ I, beta d B i = f i := by
  obtain ⟨S,sub,card,e,he⟩ := exists_eval_basis_in I (betaForm d) det
  simp [Mat,Module.finrank_matrix] at card
  have eq := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨B,hb⟩ := e.surjective fun i => f i.val
  exact ⟨B,fun i hi => (he B ⟨i,eq.symm ▸ hi⟩).symm.trans
    (congrFun hb ⟨i,eq.symm ▸ hi⟩)⟩

namespace Coordinates

variable (P : Coordinates d I)

include P in
theorem all_beta (B : Mat K) (zero : ∀ i ∈ I, beta d B i = 0) : B = 0 := by
  have miss (z : Vec 3 K) : B *ᵥ z = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := P.detect _ hn
    apply hi
    funext j
    have eq := pair (P.supp i) (Pi.single j 1) z B
    rw [sum_eq_zero (fun k hk => by rw [zero k hk,mul_zero,zero_mul]),
      single_dotProduct,one_mul] at eq
    exact eq.symm
  ext i j
  simpa using congrFun (miss (Pi.single j 1)) i

theorem dual_at (i j k : P.S)
    (all : ∀ z, P.C i *ᵥ z = 0 → P.C j *ᵥ z = 0 → P.C k *ᵥ z = 0 → z = 0)
    (t : Fin r) :
    ∃ B : Mat K, ∀ p z, p ⬝ᵥ (P.C i *ᵥ (B *ᵥ z)) =
      b d p t z * gamma d t (P.C i) := by
  let Q := insert i.val (insert j.val (insert k.val (I \ P.S)))
  have size : Q.card ≤ 9 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ P.free)))))
  have support (a : P.S) (ha : a.val ∈ Q) : Supported d Q (P.C a) := by
    intro n hn
    apply P.local_support a n
    intro bad
    exact (mem_insert.mp bad).elim (fun e => hn (e.symm ▸ ha)) fun h =>
      hn (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
  have det (B : Mat K) (zero : ∀ n ∈ Q, beta d B n = 0) : B = 0 := by
    have miss (a : P.S) (ha : a.val ∈ Q) (z : Vec 3 K) : P.C a *ᵥ (B *ᵥ z) = 0 := by
      funext b
      have eq := pair (support a ha) (Pi.single b 1) z B
      rw [sum_eq_zero (fun n hn => by rw [zero n hn,mul_zero,zero_mul]),
        single_dotProduct,one_mul] at eq
      exact eq.symm
    ext c e
    have eq := all (B *ᵥ Pi.single e 1) (miss i (by simp [Q]) _)
      (miss j (by simp [Q]) _) (miss k (by simp [Q]) _)
    simpa using congrFun eq c
  obtain ⟨B,hb⟩ := beta_surjective d size det (Pi.single t 1)
  refine ⟨B, fun p z => ?_⟩
  have supp := support i (by simp [Q])
  rw [← pair supp, sum_eq_single t]
  · by_cases ht : t ∈ Q
    · simp [hb t ht]
    · simp [supp t ht]
  · intro n hn ne
    simp [hb n hn,ne]
  · intro ht
    rw [supp t ht,mul_zero]

/-- The first column detected by any row of a pivot test determines
the image of that test. -/
theorem col_line (i : P.S) {y : Vec 3 K} (hy : P.C i *ᵥ y ≠ 0) (z : Vec 3 K) :
    P.C i *ᵥ z ∈ K ∙ (P.C i *ᵥ y) := by
  obtain ⟨_,_,u,v,hu,vu,iu,iv,_⟩ := P.triple i
  obtain ⟨a,ha⟩ := nonzero_coord hy
  have ay : (P.C i).row a ⬝ᵥ y ≠ 0 := ha
  have au : (P.C i).row a ⬝ᵥ u = 0 := congrFun iu a
  have av : (P.C i).row a ⬝ᵥ v = 0 := congrFun iv a
  obtain ⟨b,c,e,rfl⟩ := Internal.basis ay au av hu vu z
  exact Submodule.mem_span_singleton.mpr
    ⟨b, by simp [mulVec_add,mulVec_smul,iu,iv]⟩

/-- Every active U factor on a pivot has image on the same line as
the test. -/
theorem u_line (i : P.S) {y : Vec 3 K} (hy : P.C i *ᵥ y ≠ 0) {t : Fin r}
    (ht : gamma d t (P.C i) ≠ 0) (z : Vec 3 K) : U d t *ᵥ z ∈ K ∙ (P.C i *ᵥ y) := by
  obtain ⟨j,k,_,_,_,_,_,_,all⟩ := P.triple i
  obtain ⟨B, hb⟩ := P.dual_at i j k all t
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (P.col_line i hy (B *ᵥ z))
  refine Submodule.mem_span_singleton.mpr ⟨c / gamma d t (P.C i), ?_⟩
  funext a
  have eq := hb (Pi.single a 1) z
  rw [← hc,b,single_dotProduct,one_mul,single_dotProduct,one_mul,Pi.smul_apply,smul_eq_mul] at eq
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff ht]
  exact eq

/-- A single row measurement detects the U image at each active
label. The row may depend on the label. -/
theorem row_test (t : Fin r) :
    ∃ p : Vec 3 K, ∀ i : P.S, gamma d t (P.C i) ≠ 0 →
      ∀ z, b d p t z = 0 → U d t *ᵥ z = 0 := by
  by_cases exists_test : ∃ i, gamma d t (P.C i) ≠ 0
  · obtain ⟨i,hi⟩ := exists_test
    obtain ⟨y,hy⟩ := P.column i
    obtain ⟨a,ha⟩ := nonzero_coord hy
    refine ⟨Pi.single a 1, fun _ _ z hz => ?_⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (P.u_line i hy hi z)
    rw [b,← hc,single_dotProduct,one_mul,Pi.smul_apply,smul_eq_mul] at hz
    rw [← hc,(mul_eq_zero.mp hz).resolve_right ha,zero_smul]
  exact ⟨0,fun i hi => (exists_test ⟨i,hi⟩).elim⟩

private def probe (p : Vec 3 K) (t : Fin r) : (P.S → Vec 3 K) →ₗ[K] K where
  toFun z := ∑ i, b d p t (z i) * gamma d t (P.C i)
  map_add' _ _ := by simp [b,mulVec_add,dotProduct_add,add_mul,sum_add_distrib]
  map_smul' c z := by
    simp only [b,Pi.smul_apply,mulVec_smul,dotProduct_smul,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum,mul_assoc]

private theorem probe_zero {t : Fin r} {p : Vec 3 K}
    (hp : ∀ i : P.S, gamma d t (P.C i) ≠ 0 → ∀ z, b d p t z = 0 → U d t *ᵥ z = 0)
    (z : P.S → Vec 3 K) (zero : P.probe p t z = 0) (q : Vec 3 K) :
    ∑ i, b d q t (z i) * gamma d t (P.C i) = 0 := by
  by_cases act : ∃ i, gamma d t (P.C i) ≠ 0
  · obtain ⟨i,hi⟩ := act
    let v := ∑ j, gamma d t (P.C j) • z j
    have eq (r : Vec 3 K) :
        b d r t v = ∑ j, b d r t (z j) * gamma d t (P.C j) := by
      simp only [b,v,mulVec_sum,mulVec_smul,dotProduct_sum,dotProduct_smul,smul_eq_mul]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    have hz : b d p t v = 0 := (eq p).trans zero
    rw [← eq q,b,hp i hi v hz,dotProduct_zero]
  push Not at act
  simp [act]

/-- Three measurements per pivot are required, one per label is
available. This rules out any fourth pivot. -/
theorem budget : P.S.card * 3 ≤ I.card := by
  choose p hp using P.row_test
  let f (t : Fin r) := P.probe (p t) t
  have detects (z : P.S → Vec 3 K) (zero : ∀ i ∈ I, f i z = 0) : z = 0 := by
    have eq (q : Vec 3 K) (B : Mat K) : ∑ i, q ⬝ᵥ (P.C i *ᵥ (B *ᵥ z i)) = 0 := by
      simp_rw [← pair (P.supp _) q _ B]
      rw [sum_comm]
      refine sum_eq_zero fun t ht => ?_
      have hz := P.probe_zero (hp t) z (zero t ht) q
      rw [← mul_zero (beta d B t), ← hz, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    funext i a
    let M := ∑ j, z j a • P.C j
    have mz : M = 0 := by
      ext u v
      have key := eq (Pi.single u 1) (vecMulVec (Pi.single v 1) (Pi.single a 1))
      simpa only [M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        outer_mulVec,single_dotProduct,one_mul,mulVec_smul,mulVec_single_one,
        Matrix.col_apply,Pi.smul_apply,Matrix.zero_apply] using key
    have gz : gammaForm d i.val M = 0 := by rw [mz,map_zero]
    unfold M at gz
    rw [map_sum] at gz
    simp only [map_smul,smul_eq_mul] at gz
    change ∑ j, z j a * gamma d i.val (P.C j) = 0 at gz
    simp_rw [P.delta] at gz
    simpa [mul_ite] using gz
  obtain ⟨_,sub,n,_⟩ := exists_eval_basis_in I f detects
  have le := card_le_card sub
  rw [n] at le
  simpa [Vec,Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card] using le

theorem sizes (hi : 9 ≤ I.card) : I.card = 9 ∧ P.S.card = 3 := by
  have le := P.budget
  have free := P.free
  rw [card_sdiff_of_subset P.sub] at free
  omega

end Coordinates
end
end MatrixAlgebras.R017773.Pivots
