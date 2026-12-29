import MatrixAlgebras.R017773.Pivots

/-! Separate the three pivot rows by using a dual frame of columns.
The external splitting then forces all external circuits to have their
active basis entries in one common three-element class. -/

namespace MatrixAlgebras.R017773.Sections

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups
open MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal MatrixAlgebras.R017773.Pivots MatrixAlgebras.R017773.CircuitGroup

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {l : Vec 3 K}

structure Axes (P : Coordinates d (labels d l)) where
  r : P.S → Vec 3 K
  x : P.S → Vec 3 K
  a : P.S → Vec 3 K
  ne : ∀ i, a i ≠ 0
  dual : ∀ i j, r i ⬝ᵥ x j = if i = j then 1 else 0
  pair : ∀ i j, P.C i *ᵥ x j = if i = j then a i else 0
  spanning : ∀ B : Mat K, (∀ i, B *ᵥ x i = 0) → B = 0

variable (P : Coordinates d (labels d l))

theorem axes (size : P.S.card = 3) : Nonempty (Axes P) := by
  classical
  choose y hy using P.column
  choose j hj using fun i => nonzero_coord (hy i)
  let r (i : P.S) : Vec 3 K := (P.C i).row (j i)
  let e : Vec 3 K →ₗ[K] (P.S → K) := LinearMap.pi fun i => Placement.row (r i)
  have kill (i : P.S) (z : Vec 3 K) (zero : e z i = 0) : P.C i *ᵥ z = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (P.col_line i (hy i) z)
    change (P.C i *ᵥ z) (j i) = 0 at zero
    rw [← hc,Pi.smul_apply,smul_eq_mul] at zero
    rw [← hc,(mul_eq_zero.mp zero).resolve_right (hj i),zero_smul]
  have inj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    by_contra hn
    obtain ⟨i,hi⟩ := P.detect z hn
    exact hi (kill i z (congrFun hz i))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e) (by simp [Vec,Module.finrank_fintype_fun_eq_card,size])).mp inj
  choose x hx using fun i : P.S => sur (Pi.single i 1)
  let a := fun i => P.C i *ᵥ x i
  refine ⟨⟨r,x,a,?_,?_,?_,?_⟩⟩
  · intro i zero
    have eq : e (x i) i = 0 := congrFun zero (j i)
    simp [hx] at eq
  · intro i k
    change e (x k) i = _
    simp [hx,Pi.single_apply]
  · intro i k
    by_cases eq : i = k
    · subst k; simp [a]
    · rw [ite_eq_right eq]
      exact kill _ _ (by simp [hx,eq])
  · intro B zero
    have all (z : Vec 3 K) : B *ᵥ z = 0 := by
      have eq : z = ∑ i, e z i • x i := by
        apply inj
        rw [map_sum]
        funext t
        simp [hx,Pi.single_apply]
      rw [eq,mulVec_sum]
      exact sum_eq_zero fun i _ => by rw [mulVec_smul,zero i,smul_zero]
    ext a c
    simpa using congrFun (all (Pi.single c 1)) a

namespace Axes
variable {P} (D : Axes P)

theorem hit (i : P.S) : P.C i *ᵥ D.x i = D.a i := by rw [D.pair,ite_eq_left rfl]

theorem image (i : P.S) (z : Vec 3 K) : P.C i *ᵥ z ∈ K ∙ D.a i := by
  rw [← D.hit]
  exact P.col_line _ (by rw [D.hit]; exact D.ne i) z

theorem inside (i : P.S) : l ⬝ᵥ D.a i = 0 := by
  rw [← D.hit]
  exact Internal.image (P.supp i) (Subset.refl _) _

theorem image_U (i : P.S) {t : Fin r} (ht : gamma d t (P.C i) ≠ 0) (z : Vec 3 K) :
    U d t *ᵥ z ∈ K ∙ D.a i := by
  rw [← D.hit]
  exact P.u_line _ (by rw [D.hit]; exact D.ne i) ht z

/-- For p killing aᵢ and B = xᵢ y, the contribution on each internal
label vanishes. We project onto the labels where pU does not vanish
and use detection by all three pivots. -/
theorem internal_zero (many : 9 ≤ (labels d l).card) (i : P.S)
    {p : Vec 3 K} (zero : p ⬝ᵥ D.a i = 0) :
    ∀ t ∈ labels d l, ∀ z y, b d p t z * beta d (vecMulVec (D.x i) y) t = 0 := by
  intro t ht z y
  classical
  let active (u : Fin r) := ∃ v, b d p u v ≠ 0
  let B := vecMulVec (D.x i) y
  obtain ⟨M, hm⟩ := beta_surjective d (P.sizes many).1.le P.all_beta
    fun u => if active u then beta d B u else 0
  have vanish (j : P.S) (w : Vec 3 K) : P.C j *ᵥ (M *ᵥ w) = 0 := by
    funext a
    let q : Vec 3 K := Pi.single a 1
    have eq : q ⬝ᵥ (P.C j *ᵥ (M *ᵥ w)) = 0 := by
      by_cases pj : p ⬝ᵥ D.a j = 0
      · rw [← Internal.pair (P.supp j)]
        apply sum_eq_zero
        intro u hu
        rw [hm u hu]
        by_cases gu : gamma d u (P.C j) = 0
        · rw [gu,mul_zero]
        have no : ¬active u := by
          rintro ⟨v,hv⟩
          obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (D.image_U j gu v)
          exact hv (by rw [b,← hc,dotProduct_smul,pj,smul_zero])
        rw [ite_eq_right no,mul_zero,zero_mul]
      have ji : j ≠ i := fun h => pj (h.symm ▸ zero)
      have val : q ⬝ᵥ (P.C j *ᵥ (B *ᵥ w)) = 0 := by
        rw [show B = vecMulVec _ _ from rfl,outer_mulVec,mulVec_smul,D.pair,
          ite_eq_right ji,smul_zero,dotProduct_zero]
      rw [← val,← Internal.pair (P.supp j),← Internal.pair (P.supp j)]
      refine sum_congr rfl fun u hu => ?_
      rw [hm u hu]
      by_cases au : active u
      · rw [ite_eq_left au]
      by_cases gu : gamma d u (P.C j) = 0
      · rw [gu,mul_zero,mul_zero]
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (D.image_U j gu w)
      have pu : b d p u w = 0 := not_ne_iff.mp fun hn => au ⟨w,hn⟩
      rw [b,← hc,dotProduct_smul,smul_eq_mul] at pu
      have hz : b d q u w = 0 := by
        rw [b,← hc,(mul_eq_zero.mp pu).resolve_right pj,zero_smul,dotProduct_zero]
      simp [hz]
    simpa [q,single_dotProduct] using eq
  have mz : M = 0 := by
    ext a c
    have hz : M *ᵥ Pi.single c 1 = 0 := by
      by_contra hn
      obtain ⟨j,hj⟩ := P.detect _ hn
      exact hj (vanish _ _)
    simpa using congrFun hz a
  by_cases pt : b d p t z = 0
  · rw [pt,zero_mul]
  have h := hm t ht
  rw [ite_eq_left (show active t from ⟨z,pt⟩),mz] at h
  change b d p t z * beta d B t = 0
  rw [← h]
  simp [beta]

variable {E : Evaluations d l} {j : Fin r} {M : Mat K}

theorem test_not_diagonal (hM : Circuit E j M) :
    ∃ i : P.S, M *ᵥ D.x i ∉ K ∙ D.a i := by
  classical
  by_contra! no
  choose w hw using fun i => Submodule.mem_span_singleton.mp (no i)
  have zero : M - ∑ i, w i • P.C i = 0 := by
    apply D.spanning
    intro i
    rw [sub_mulVec,sum_mulVec]
    simp only [smul_mulVec,D.pair]
    rw [sum_eq_single i]
    · simp [hw]
    · intro k _ ne
      simp [ne]
    · simp
  have gone : gammaForm d j M = 0 := by
    rw [sub_eq_zero.mp zero,map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_smul]
    exact (congrArg (w i • ·) (P.supp i j (mem_compl.mp (mem_sdiff.mp hM.added).1))).trans
      (smul_zero _)
  exact added_ne_zero E hM gone

theorem detected (many : 9 ≤ (labels d l).card) (hM : Circuit E j M) :
    ∃ i, Detects E M (D.x i) := by
  obtain ⟨i,hi⟩ := D.test_not_diagonal hM
  obtain ⟨p,hp,hm⟩ := Ninth.separate_rows (D.ne i) hi
  exact ⟨i,active_detect hM (D.internal_zero many i hp) hm⟩

/-- Each pivot has an external circuit visible on its own dual vector. -/
theorem visible (many : 9 ≤ (labels d l).card) (budget : Budget d l) (hl : l ≠ 0) (E : Evaluations d l)
    (i : P.S) {p : Vec 3 K} (zero : p ⬝ᵥ D.a i = 0) (outside : p ∉ K ∙ l) :
    ∃ j M, Circuit E j M ∧ p ⬝ᵥ (M *ᵥ D.x i) ≠ 0 := by
  obtain ⟨w,wl,wp⟩ := Ninth.separate_rows hl outside
  rw [dotProduct_comm] at wl wp
  have hx : D.x i ≠ 0 := by
    intro he
    have bad := D.hit i
    rw [he,mulVec_zero] at bad
    exact D.ne i bad.symm
  obtain ⟨N,hn,pn⟩ := Ninth.test_at hx wl wp
  apply Ninth.find_circuit budget E p _ N hn pn
  intro C hc
  have key := Internal.pair hc p (Pi.single 0 1) (vecMulVec (D.x i) (Pi.single 0 1))
  rw [sum_eq_zero (fun t ht => by rw [D.internal_zero many i zero t ht,zero_mul]),
    outer_mulVec, single_dotProduct] at key
  simpa using key.symm

include D in
/-- The external contribution of a matrix B vanishing on the class
is zero on every test whose image lies in the plane. -/
theorem external_zero (many : 9 ≤ (labels d l).card) (budget : Budget d l)
    (hM : Circuit E j M) {B C : Mat K}
    (zero : ∀ i ∈ cluster E j, beta d B i = 0) (hc : l ᵥ* C = 0) :
    ∀ i ∈ outside d l, beta d B i * gamma d i C = 0 := by
  obtain ⟨_,mx⟩ := D.detected many hM
  have all (B' : Mat K) (hb : ∀ i ∈ cluster E j, beta d B' i = 0)
      (k : Fin r) (hk : k ∈ outside d l \ E.Z) : beta d B' k = 0 := by
    obtain ⟨N,hN⟩ := circuit E budget hk
    obtain ⟨_,nx⟩ := D.detected many hN
    have hl : l ≠ 0 := by
      obtain ⟨z,hz⟩ := (mem_outside d).mp (mem_sdiff.mp hk).1
      intro eq
      exact hz (by rw [b,eq,zero_dotProduct])
    exact extend E hN fun i hi active => hb i
      (same_class hl budget hM hN mx nx i hi active)
  intro i hi
  by_cases iz : i ∈ E.Z
  · by_cases ig : i ∈ cluster E j
    · rw [zero i ig, zero_mul]
    obtain ⟨D',hD,away⟩ := External.dual E i iz
    have nz (k : Fin r) (hk : k ∈ cluster E j) : beta d D' k = 0 :=
      away k (in_cluster.mp hk).1 fun eq => ig (eq ▸ hk)
    obtain ⟨z,hz⟩ := (mem_outside d).mp hi
    have eq := evaluated d l z D' C
    rw [sum_eq_single_of_mem i hi,hD,mul_one,hc] at eq
    · simp at eq
      rw [eq.resolve_left hz,mul_zero]
    · intro k hk ki
      by_cases kz : k ∈ E.Z
      · rw [away k kz ki,mul_zero,zero_mul]
      rw [all D' nz k (mem_sdiff.mpr ⟨hk,kz⟩),mul_zero,zero_mul]
  rw [all B zero i (mem_sdiff.mpr ⟨hi,iz⟩),zero_mul]

theorem represent (hl : l ≠ 0) (budget : Budget d l) (hM : Circuit E j M)
    {x : Vec 3 K} (mx : Detects E M x) (B : Mat K) :
    ∃ y, ∀ i ∈ cluster E j, beta d (B - vecMulVec x y) i = 0 := by
  let f : Vec 3 K →ₗ[K] (cluster E j → K) :=
    LinearMap.pi fun i => Placement.row (V d i.val *ᵥ x)
  have ev (i : cluster E j) (y : Vec 3 K) : f y i = beta d (vecMulVec x y) i.val := by
    rw [eval_row,← dotProduct_mulVec,dotProduct_comm]
    rfl
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y zero
    exact mx y fun i hi act =>
      (ev ⟨i,member hM i hi act⟩ y).symm.trans (congrFun zero ⟨i,member hM i hi act⟩)
  have sur : Function.Surjective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    simp [Vec,Module.finrank_fintype_fun_eq_card,cluster_size hl budget hM mx]
  obtain ⟨y,hy⟩ := sur fun i => beta d B i.val
  refine ⟨y, fun i hi => ?_⟩
  change betaForm d i (B - _) = 0
  rw [map_sub,sub_eq_zero]
  exact (congrFun hy ⟨i,hi⟩).symm.trans (ev ⟨i,hi⟩ y)

/-- When p kills one pivot column and the test C kills its dual input,
the nine internal labels already recover this contraction. -/
theorem cut (many : 9 ≤ (labels d l).card) (budget : Budget d l) (hl : l ≠ 0)
    (i : P.S) {p : Vec 3 K} (zero : p ⬝ᵥ D.a i = 0) (out : p ∉ K ∙ l)
    {C : Mat K} (hc : l ᵥ* C = 0) (ci : C *ᵥ D.x i = 0) (z : Vec 3 K) (B : Mat K) :
    (∑ t ∈ labels d l, b d p t z * beta d B t * gamma d t C) =
      p ⬝ᵥ (C *ᵥ (B *ᵥ z)) := by
  obtain ⟨E⟩ := evaluations d hl
  obtain ⟨j,M,hM,visible⟩ := D.visible many budget hl E i zero out
  obtain ⟨y,hy⟩ := represent hl budget hM
    (active_detect hM (D.internal_zero many i zero) visible) B
  have hz := D.external_zero many budget hM hy hc
  have key := Internal.pair (d := d) (I := univ) (C := C)
    (fun _ h => (h (mem_univ _)).elim) p z (B - vecMulVec (D.x i) y)
  rw [sub_mulVec,outer_mulVec,mulVec_sub,mulVec_smul,ci,smul_zero,sub_zero,
    ← sum_subset (subset_univ (labels d l)) (fun t _ ht => by
      rw [mul_assoc, hz t (mem_compl.mpr ht),mul_zero])] at key
  rw [← key]
  refine sum_congr rfl fun t ht => ?_
  have eq : beta d (B - vecMulVec (D.x i) y) t = beta d B t - beta d (vecMulVec (D.x i) y) t :=
    map_sub (betaForm d t) _ _
  rw [eq,mul_sub,D.internal_zero many i zero t ht,sub_zero]

theorem cross (many : 9 ≤ (labels d l).card) (budget : Budget d l) (hl : l ≠ 0)
    {i k : P.S} (ki : k ≠ i) {p : Vec 3 K} (zero : p ⬝ᵥ D.a i = 0) (out : p ∉ K ∙ l) :
    p ⬝ᵥ D.a k ≠ 0 := by
  intro pk
  obtain ⟨v,vl,vp⟩ := Ninth.separate_rows hl out
  rw [dotProduct_comm] at vl vp
  let C := vecMulVec v (D.r k)
  have hc : l ᵥ* C = 0 := by rw [show C = _ from rfl,vecMul_vecMulVec,vl,zero_smul]
  have ci : C *ᵥ D.x i = 0 := by
    rw [show C = _ from rfl,outer_mulVec,D.dual,ite_eq_right ki,zero_smul]
  have eq := D.cut many budget hl i zero out hc ci (Pi.single 0 1) (vecMulVec (D.x k) (Pi.single 0 1))
  rw [sum_eq_zero (fun t ht => by rw [D.internal_zero many k pk t ht,zero_mul]),
    outer_mulVec,outer_mulVec,single_dotProduct] at eq
  exact vp (by simpa [C,outer_mulVec,D.dual] using eq.symm)

include D in
/-- The two cuts eliminate all external contributions. A third row
then gives a nonzero product with no remaining summands. -/
theorem impossible (many : 9 ≤ (labels d l).card) (budget : Budget d l) (hl : l ≠ 0) :
    False := by
  have n : (univ : Finset P.S).card = 3 := by
    rw [card_univ,Fintype.card_coe,(P.sizes many).2]
  obtain ⟨i,j,k,ij,ik,jk,_⟩ := card_eq_three.mp n
  obtain ⟨p,pj,po⟩ := Internal.perpendicular (a := D.a j) hl
  obtain ⟨q,qk,qo⟩ := Internal.perpendicular (a := D.a k) hl
  rw [dotProduct_comm] at pj qk
  have pk := D.cross many budget hl jk.symm pj po
  have qi := D.cross many budget hl ik qk qo
  let c := (p ⬝ᵥ D.a i) / (q ⬝ᵥ D.a i)
  let u := p - c • q
  have ui : u ⬝ᵥ D.a i = 0 := by
    rw [show u = _ from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ qi).symm
  let C := vecMulVec (D.a k) (D.r i)
  let z : Vec 3 K := Pi.single 0 1
  let B := vecMulVec (D.x i) z
  have hc : l ᵥ* C = 0 := by rw [show C = _ from rfl,vecMul_vecMulVec,D.inside,zero_smul]
  have cj : C *ᵥ D.x j = 0 := by
    rw [show C = _ from rfl,outer_mulVec,D.dual,ite_eq_right ij,zero_smul]
  have ck : C *ᵥ D.x k = 0 := by
    rw [show C = _ from rfl,outer_mulVec,D.dual,ite_eq_right ik,zero_smul]
  have val : C *ᵥ (B *ᵥ z) = D.a k := by
    rw [show B = _ from rfl, outer_mulVec (D.x i), show C = _ from rfl, outer_mulVec]
    simp [z,D.dual]
  have e1 := D.cut many budget hl j pj po hc cj z B
  have e2 := D.cut many budget hl k qk qo hc ck z B
  rw [val] at e1
  rw [val,qk] at e2
  apply pk
  rw [← e1,← sub_zero (∑ t ∈ labels d l, b d p t z * beta d B t * gamma d t C)]
  conv_lhs => rhs; rw [← mul_zero c, ← e2, Finset.mul_sum]
  rw [← sum_sub_distrib]
  apply sum_eq_zero
  intro t ht
  have vanish := D.internal_zero many i ui t ht z z
  change b d u t z * beta d B t = 0 at vanish
  have expand : b d u t z = b d p t z - c * b d q t z := by
    simp only [b,u,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [expand] at vanish
  calc
    _ = (b d p t z - c * b d q t z) * beta d B t * gamma d t C := by ring
    _ = 0 := by rw [vanish,zero_mul]

end Axes

/-- No column plane can contain nine complete first factors of any
formula of length at most 21, over any field. -/
theorem eight (size : r ≤ 21) (d : SquareAlgorithm K r) (l : Vec 3 K) (hl : l ≠ 0) :
    (labels d l).card ≤ 8 := by
  by_contra! many
  obtain ⟨P⟩ := coordinates size hl many
  obtain ⟨D⟩ := axes P (P.sizes many).2
  exact D.impossible many (Internal.budget size hl (by
    rw [outside,card_compl,Fintype.card_fin]; omega)) hl

theorem two (size : r ≤ 21) (d : SquareAlgorithm K r) : External.Two d :=
  Internal.two (eight size d)

end
end MatrixAlgebras.R017773.Sections
