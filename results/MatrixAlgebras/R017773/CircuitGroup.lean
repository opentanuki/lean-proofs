import MatrixAlgebras.R017773.Ninth

/-!
The common right-kernel case of the plane capacity argument. Two circuits
suffice. They share the same group of at most three basis labels, so
they have at most five labels available to supply six independent
entries of the product.
-/
namespace MatrixAlgebras.R017773.CircuitGroup

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups
open MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal MatrixAlgebras.R017773.Ninth

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r}
variable {l x : Vec 3 K} {j k : Fin r} {E : Evaluations d l}
variable {M N : Mat K}

/-- One class of projected rows, among the chosen nine basis labels. -/
def cluster (E : Evaluations d l) (j : Fin r) : Support r := by
  classical
  exact E.Z.filter fun i => ∀ v, b d l j v = 0 → b d l i v = 0

theorem in_cluster {i : Fin r} :
    i ∈ cluster E j ↔ i ∈ E.Z ∧ ∀ v, b d l j v = 0 → b d l i v = 0 := by
  classical
  exact mem_filter

/-- Every pivot touched by the circuit belongs to its row class. -/
theorem member (hM : Circuit E j M) (i : Fin r) (hi : i ∈ E.Z) (active : gamma d i M ≠ 0) :
    i ∈ cluster E j :=
  in_cluster.mpr ⟨hi,fun v => ((exchange E hM hi active).2 v).mpr⟩

/-- A matrix whose basis evaluations lie on this class must kill the
kernel of its defining row. -/
theorem support_kills (hl : l ≠ 0) (budget : Budget d l) {B : Mat K}
    (supported : ∀ i ∈ E.Z, i ∉ cluster E j → beta d B i = 0)
    {v : Vec 3 K} (hv : b d l j v = 0) : B *ᵥ v = 0 := by
  classical
  obtain ⟨D, hd⟩ := External.split hl budget B v
  have dz : D = 0 := by
    apply E.map.injective
    funext i
    rw [E.apply, hd i.val (E.sub i.property), map_zero]
    split
    · rfl
    · rename_i hn
      exact supported i.val i.property fun h => hn ((in_cluster.mp h).2 v hv)
  obtain ⟨c,hc⟩ := nonzero_coord hl
  funext e
  have key := evaluated d l v B (vecMulVec (Pi.single c 1) (Pi.single e 1))
  have zero (i : Fin r) (hi : i ∈ outside d l) :
      b d l i v * beta d B i * gamma d i (vecMulVec (Pi.single c 1) (Pi.single e 1)) = 0 := by
    by_cases h : b d l i v = 0
    · rw [h,zero_mul,zero_mul]
    have he := hd i hi
    rw [dz,ite_eq_right h] at he
    rw [← he]; simp [beta]
  rw [sum_eq_zero zero, vecMul_vecMulVec, dotProduct_single_one] at key
  have eq : l c * (B *ᵥ v) e = 0 := by simpa [Pi.single_apply] using key.symm
  exact (mul_eq_zero.mp eq).resolve_left hc

/-- The active pivot evaluations in a circuit detect the whole row at x. -/
def Detects (E : Evaluations d l) (M : Mat K) (x : Vec 3 K) : Prop :=
  ∀ y : Vec 3 K, (∀ i ∈ E.Z, gamma d i M ≠ 0 → beta d (vecMulVec x y) i = 0) → y = 0

theorem active_detect (hM : Circuit E j M) {p : Vec 3 K}
    (right : ∀ i ∈ labels d l, ∀ z y, b d p i z * beta d (vecMulVec x y) i = 0)
    (hp : p ⬝ᵥ (M *ᵥ x) ≠ 0) : Detects E M x := by
  intro y zero
  have j0 := extend E hM zero
  funext b'
  have key := pair (d := d) (I := univ) (C := M)
    (fun _ h => (h (mem_univ _)).elim) p (Pi.single b' 1) (vecMulVec x y)
  rw [sum_eq_zero, outer_mulVec, dotProduct_single_one, mulVec_smul,
    dotProduct_smul, smul_eq_mul] at key
  · exact (mul_eq_zero.mp key.symm).resolve_right hp
  · intro i _
    by_cases hi : i ∈ labels d l
    · rw [right i hi,zero_mul]
    have out : i ∈ outside d l := mem_compl.mpr hi
    by_cases iz : i ∈ E.Z
    · by_cases active : gamma d i M = 0
      · rw [active, mul_zero]
      rw [zero i iz active,mul_zero,zero_mul]
    by_cases ij : i = j
    · subst i
      rw [j0,mul_zero,zero_mul]
    rw [hM.support i (mem_sdiff.mpr ⟨out,iz⟩) ij,mul_zero]

theorem column_detect (hM : Circuit E j M)
    (right : ∀ i ∈ labels d l, V d i *ᵥ x = 0) (mx : M *ᵥ x ≠ 0) : Detects E M x := by
  obtain ⟨a,ha⟩ := nonzero_coord mx
  refine active_detect hM (p := Pi.single a 1) ?_ (by simpa [single_dotProduct] using ha)
  intro i hi z y
  rw [eval_row, ← dotProduct_mulVec, right i hi, dotProduct_zero, mul_zero]

def lift (E : Evaluations d l) (j : Fin r) : (cluster E j → K) →ₗ[K] Mat K := by
  classical
  exact E.map.symm.toLinearMap.comp (LinearMap.pi fun i : E.Z =>
    if h : i.val ∈ cluster E j then LinearMap.proj ⟨i.val,h⟩ else 0)

theorem lift_inside (w : cluster E j → K) (i : cluster E j) :
    beta d (lift E j w) i.val = w i := by
  rw [← E.apply _ ⟨i.val, (in_cluster.mp i.property).1⟩]
  simp [lift,i.property]

theorem lift_away (w : cluster E j → K) (i : Fin r) (hi : i ∈ E.Z)
    (miss : i ∉ cluster E j) : beta d (lift E j w) i = 0 := by
  rw [← E.apply _ ⟨i,hi⟩]
  simp [lift,miss]

def sample (E : Evaluations d l) (j : Fin r) (u : Vec 3 K) :
    (cluster E j → K) →ₗ[K] Vec 3 K where
  toFun w := lift E j w *ᵥ u
  map_add' _ _ := by rw [map_add,add_mulVec]
  map_smul' _ _ := by rw [map_smul,smul_mulVec]; rfl

theorem action (hl : l ≠ 0) (budget : Budget d l) {u : Vec 3 K} (hu : b d l j u ≠ 0)
    (w : cluster E j → K) (v : Vec 3 K) :
    lift E j w *ᵥ v = (b d l j v / b d l j u) • sample E j u w := by
  let t := b d l j v / b d l j u
  have hz : b d l j (v - t • u) = 0 := by
    simp only [b,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hu).symm
  have eq := support_kills hl budget (lift_away w) hz
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at eq
  exact eq

theorem injective_sample (hl : l ≠ 0) (budget : Budget d l)
    {u : Vec 3 K} (hu : b d l j u ≠ 0) :
    Function.Injective (sample E j u) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have zero : lift E j w = 0 := by
    ext i k
    have hz := action hl budget hu w (Pi.single k 1)
    rw [hw,smul_zero,mulVec_single_one] at hz
    exact congrFun hz i
  funext i
  rw [← lift_inside w i, zero]
  simp [beta]

theorem cluster_size (hl : l ≠ 0) (budget : Budget d l)
    (hM : Circuit E j M) (mx : Detects E M x) :
    (cluster E j).card = 3 := by
  obtain ⟨u, hu⟩ := (mem_outside d).mp (mem_sdiff.mp hM.added).1
  apply Nat.le_antisymm
  · have le := LinearMap.finrank_le_finrank_of_injective (injective_sample (E := E) hl budget hu)
    simpa [Vec,Module.finrank_fintype_fun_eq_card] using le
  let f (i : Fin r) : Vec 3 K →ₗ[K] K := Placement.row (V d i *ᵥ x)
  have det (y : Vec 3 K) (zero : ∀ i ∈ cluster E j, f i y = 0) : y = 0 := by
    apply mx y
    intro i hi active
    rw [eval_row,← dotProduct_mulVec,dotProduct_comm]
    exact zero i (member hM i hi active)
  obtain ⟨_,sub,n,_⟩ := exists_eval_basis_in _ f det
  have le := card_le_card sub
  rw [n] at le
  simpa [Vec,Module.finrank_fintype_fun_eq_card] using le

/-- Any two circuits with nonzero columns at x must use the same
three-label class. -/
theorem same_class (hl : l ≠ 0) (budget : Budget d l) {x' : Vec 3 K}
    (hM : Circuit E j M) (hN : Circuit E k N)
    (mx : Detects E M x) (nx : Detects E N x')
    (i : Fin r) (hi : i ∈ E.Z) (active : gamma d i N ≠ 0) :
    i ∈ cluster E j := by
  obtain ⟨u, hu⟩ := (mem_outside d).mp (mem_sdiff.mp hM.added).1
  have card := cluster_size hl budget hM mx
  have sur : Function.Surjective (sample E j u) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp
      (injective_sample hl budget hu)
    simp [Vec,Module.finrank_fintype_fun_eq_card,card]
  obtain ⟨w,hw⟩ := sur x'
  let y : Vec 3 K := (b d l j u)⁻¹ • (l ᵥ* U d j)
  have ev (v : Vec 3 K) : y ⬝ᵥ v = b d l j v / b d l j u := by
    rw [show y = _ from rfl, smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec, inv_mul_eq_div]
    rfl
  have hy : y ≠ 0 := by
    intro zero
    have he := ev u
    rw [zero,zero_dotProduct,div_self hu] at he
    exact zero_ne_one he
  have eq : lift E j w = vecMulVec x' y := by
    ext c e
    have he := action hl budget hu w (Pi.single e 1)
    rw [← ev,hw,← outer_mulVec,mulVec_single_one,mulVec_single_one] at he
    exact congrFun he c
  refine in_cluster.mpr ⟨hi,fun v hv => ?_⟩
  by_contra hn
  have kv : b d l k v ≠ 0 := ((exchange E hN hi active).2 v).not.mp hn
  apply hy
  apply nx
  intro a ha nz
  have av := ((exchange E hN ha nz).2 v).not.mpr kv
  rw [← eq]
  exact lift_away w a ha fun mem => av ((in_cluster.mp mem).2 v hv)

private def form (d : SquareAlgorithm K r) (p q : Vec 3 K)
    (i : Fin r) : (Vec 3 K × Vec 3 K) →ₗ[K] K where
  toFun z := b d p i z.1 + b d q i z.2
  map_add' x y := by simp only [b, Prod.fst_add, Prod.snd_add, mulVec_add,dotProduct_add]; abel
  map_smul' c x := by
    simp only [b,Prod.smul_fst,Prod.smul_snd,mulVec_smul,dotProduct_smul,smul_add,RingHom.id_apply]

private theorem zero_output {p q z w : Vec 3 K} {S : Support r}
    (zero : ∀ i ∈ S, b d p i z + b d q i w = 0)
    (right : ∀ i ∈ labels d l, V d i *ᵥ x = 0)
    (supp : ∀ i ∈ outside d l, gamma d i M ≠ 0 → i ∈ S) (y : Vec 3 K) :
    (y ⬝ᵥ z) * (p ⬝ᵥ (M *ᵥ x)) + (y ⬝ᵥ w) * (q ⬝ᵥ (M *ᵥ x)) = 0 := by
  have supported : Supported d univ M := fun _ h => (h (mem_univ _)).elim
  have he := congrArg₂ (· + ·) (pair supported p z (vecMulVec x y))
    (pair supported q w (vecMulVec x y))
  simp only [outer_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul, ← sum_add_distrib] at he
  rw [← he]
  apply sum_eq_zero
  intro i _
  rw [← add_mul, ← add_mul]
  by_cases hi : i ∈ labels d l
  · rw [eval_row, ← dotProduct_mulVec, right i hi, dotProduct_zero, mul_zero, zero_mul]
  by_cases hz : gamma d i M = 0
  · rw [hz,mul_zero]
  rw [zero i (supp i (mem_compl.mpr hi) hz),zero_mul,zero_mul]

theorem simultaneous_impossible (hl : l ≠ 0) (budget : Budget d l)
    (hM : Circuit E j M) (hN : Circuit E k N)
    (right : ∀ i ∈ labels d l, V d i *ᵥ x = 0)
    {p q : Vec 3 K} (pm : p ⬝ᵥ (M *ᵥ x) ≠ 0) (pn : p ⬝ᵥ (N *ᵥ x) = 0)
    (qm : q ⬝ᵥ (M *ᵥ x) = 0) (qn : q ⬝ᵥ (N *ᵥ x) ≠ 0) : False := by
  have mx : M *ᵥ x ≠ 0 := fun h => pm (by rw [h,dotProduct_zero])
  have nx : N *ᵥ x ≠ 0 := fun h => qn (by rw [h,dotProduct_zero])
  let S := insert j (insert k (cluster E j))
  have sm (i : Fin r) (hi : i ∈ outside d l) (act : gamma d i M ≠ 0) : i ∈ S := by
    by_cases iz : i ∈ E.Z
    · exact mem_insert_of_mem (mem_insert_of_mem (member hM i iz act))
    exact mem_insert.mpr (.inl (not_ne_iff.mp (mt (hM.support i (mem_sdiff.mpr ⟨hi,iz⟩)) act)))
  have sn (i : Fin r) (hi : i ∈ outside d l) (act : gamma d i N ≠ 0) : i ∈ S := by
    by_cases iz : i ∈ E.Z
    · exact mem_insert_of_mem (mem_insert_of_mem (same_class hl budget hM hN
        (column_detect hM right mx) (column_detect hN right nx) i iz act))
    have ik := not_ne_iff.mp (mt (hN.support i (mem_sdiff.mpr ⟨hi,iz⟩)) act)
    exact mem_insert_of_mem (mem_insert.mpr (.inl ik))
  have det (z : Vec 3 K × Vec 3 K) (zero : ∀ i ∈ S, form d p q i z = 0) : z = 0 := by
    apply Prod.ext
    · funext a
      have hv := zero_output (p := p) (q := q) (z := z.1) (w := z.2) zero right sm (Pi.single a 1)
      rw [qm,mul_zero,add_zero,single_dotProduct,one_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_right pm
    · funext a
      have hv := zero_output (p := p) (q := q) (z := z.1) (w := z.2) zero right sn (Pi.single a 1)
      rw [pn,mul_zero,zero_add,single_dotProduct,one_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_right qn
  obtain ⟨_, sub, size, _⟩ := exists_eval_basis_in _ _ det
  have ge := card_le_card sub
  rw [size] at ge
  simp only [Vec,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at ge
  have c := cluster_size hl budget hM (column_detect hM right mx)
  have hi := card_insert_le j (insert k (cluster E j))
  have hk := card_insert_le k (cluster E j)
  unfold S at ge
  omega

/-- In a length-at-most-21 formula a plane carrying nine labels must
support tests whose joint rows span the entire three-space. -/
theorem no_common_kernel (size : r ≤ 21) (hl : l ≠ 0) (many : 9 ≤ (labels d l).card)
    (hx : x ≠ 0) (miss : ∀ C, Supported d (labels d l) C → C *ᵥ x = 0) : False := by
  have budget := Internal.budget size hl (d := d) (by
    rw [outside,card_compl,Fintype.card_fin]; omega)
  obtain ⟨E⟩ := evaluations d hl
  obtain ⟨_,_,_,_,_,_,hM,hN,pm,pn,qm,qn⟩ := two_circuits budget E hl hx miss
  exact simultaneous_impossible hl budget hM hN (right_kernel size hl many hx miss) pm pn qm qn

end
end MatrixAlgebras.R017773.CircuitGroup
