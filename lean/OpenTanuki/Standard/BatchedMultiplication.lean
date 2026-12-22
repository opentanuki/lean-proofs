import OpenTanuki.Standard.Strassen
import OpenTanuki.Tensor.KroneckerTransform

/-! Independent copies of the same matrix multiplication can be used in batches
at each level of a recursive matrix multiplication. Cycling the tensor modes
gives the bound for rectangular multiplications. -/

namespace OpenTanuki

variable {F : Type*} [Field F]

theorem matMulExponent_nonneg (F : Type*) [Field F] : 0 ≤ matMulExponent F :=
  le_csInf ⟨_, matMulExponentBound_strassen F⟩ fun _ h => h.nonneg

theorem matMulExponent_le_of_bound {τ : ℝ} (h : MatMulExponentBound F τ) : matMulExponent F ≤ τ :=
  csInf_le ⟨0, fun _ h' => h'.nonneg⟩ h

/-- A rank bound on all powers of one matrix size implies the corresponding exponent bound. -/
theorem matMulExponentBound_of_pow {q : ℕ} (hq : 1 < q) {b C : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C)
    (h : ∀ l : ℕ, (tensorRank (Tensor.matMul (q ^ l) (q ^ l) (q ^ l) : Tensor _ _ _ F) : ℝ) ≤
      C * b ^ l) : MatMulExponentBound F (Real.logb q b) := by
  refine ⟨C * b, fun n hn => ?_⟩
  let l := (Nat.log q n).succ
  have hnle : n ≤ q ^ l := (Nat.lt_pow_succ_log_self hq n).le
  have hpad : q ^ l ≤ q * n := by
    dsimp only [l]
    rw [Nat.succ_eq_add_one, pow_succ, Nat.mul_comm (q ^ _)]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self q (by omega))
  have hbase : (q : ℝ) ^ Real.logb q b = b := Real.rpow_logb (by positivity)
    (by exact_mod_cast (ne_of_gt hq)) (zero_lt_one.trans_le hb)
  have hlog : 0 ≤ Real.logb q b := Real.logb_nonneg (by exact_mod_cast hq) hb
  calc
    (tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) : ℝ) ≤
        (tensorRank (Tensor.matMul (q ^ l) (q ^ l) (q ^ l) : Tensor _ _ _ F) : ℝ) := by
      exact_mod_cast tensorRank_matMul_mono (R := F) hnle hnle hnle
    _ ≤ C * b ^ l := h l
    _ = C * (((q : ℝ) ^ l) ^ Real.logb q b) := by rw [← Real.rpow_pow_comm (by positivity), hbase]
    _ ≤ C * ((q : ℝ) * (n : ℝ)) ^ Real.logb q b := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpad) hlog) hC
    _ = C * b * (n : ℝ) ^ Real.logb q b := by
      rw [Real.mul_rpow (by positivity) (by positivity), hbase, mul_assoc]

namespace Tensor

/-- `B` independent copies of `⟨m,n,p⟩`. -/
def batchedMatMul (B m n p : ℕ) : Tensor (B * (m * n)) (B * (n * p)) (B * (m * p)) F :=
  (unit B).kron (matMul m n p)

private def transposeIndex (a b : ℕ) : Fin (a * b) ≃ Fin (b * a) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

private theorem matMul_cycle_reindex (m n p : ℕ) :
    ((matMul m n p : Tensor _ _ _ F).cycle).reindex id (transposeIndex p m) (transposeIndex n m) =
      matMul n p m := by
  funext x y z
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j', o⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨i', o'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp [reindex, cycle, transposeIndex, matMul_apply, and_left_comm, and_comm, eq_comm]

private theorem batched_cycle_reindex (B m n p : ℕ) :
    (batchedMatMul (F := F) B m n p).cycle.reindex id
      (kronMapIndex id (transposeIndex p m)) (kronMapIndex id (transposeIndex n m)) =
      batchedMatMul B n p m := by
  have he := kron_reindex (unit B : Tensor B B B F) (matMul m n p).cycle
    id id id id (transposeIndex p m) (transposeIndex n m)
  simpa only [batchedMatMul, cycle_kron, cycle_unit, reindex_id, kronMapIndex_id, matMul_cycle_reindex]
    using he.symm

private theorem batched_product_reindex (B B' m n p m' n' p' : ℕ) :
    let T : Tensor _ _ _ F := batchedMatMul B m n p
    let U : Tensor _ _ _ F := batchedMatMul B' m' n' p'
    ∃ f g h, (T.kron U).reindex f g h = batchedMatMul (B * B') (m * m') (n * n') (p * p') := by
  dsimp only
  unfold batchedMatMul
  have he := kron_reindex (unit (B * B') : Tensor _ _ _ F) ((matMul m n p).kron (matMul m' n' p'))
    id id id (matMulKronIndex m n m' n') (matMulKronIndex n p n' p') (matMulKronIndex m p m' p')
  rw [reindex_id, matMul_kron_reindex, ← kron_unit B B'] at he
  rw [← kron_unit B B', he]
  let e₁ := kronShuffleIndex B (m * n) B' (m' * n')
  let e₂ := kronShuffleIndex B (n * p) B' (n' * p')
  let e₃ := kronShuffleIndex B (m * p) B' (m' * p')
  let i₀ : Fin (B * B') → Fin (B * B') := id
  let f := kronMapIndex i₀ (matMulKronIndex m n m' n')
  let g := kronMapIndex i₀ (matMulKronIndex n p n' p')
  let h := kronMapIndex i₀ (matMulKronIndex m p m' p')
  refine ⟨e₁ ∘ f, e₂ ∘ g, e₃ ∘ h, ?_⟩
  change ((((unit B).kron (matMul m n p)).kron ((unit B').kron (matMul m' n' p'))).reindex
    e₁ e₂ e₃).reindex f g h = _
  rw [kron_shuffle_reindex]

end Tensor

private theorem batch_count_le_rank {B m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    B ≤ tensorRank (Tensor.batchedMatMul (F := F) B m n p) := by
  let x : Fin (m * n) := finProdFinEquiv (⟨0, hm⟩, ⟨0, hn⟩)
  let y : Fin (n * p) := finProdFinEquiv (⟨0, hn⟩, ⟨0, hp⟩)
  let z : Fin (m * p) := finProdFinEquiv (⟨0, hm⟩, ⟨0, hp⟩)
  have he : (Tensor.batchedMatMul (F := F) B m n p).reindex (fun b => finProdFinEquiv (b, x))
      (fun b => finProdFinEquiv (b, y)) (fun b => finProdFinEquiv (b, z)) = Tensor.unit B := by
    funext i j o
    simp [Tensor.batchedMatMul, Tensor.reindex, x, y, z]
  have hr := tensorRank_reindex_le (Tensor.batchedMatMul (F := F) B m n p)
    (fun b => finProdFinEquiv (b, x)) (fun b => finProdFinEquiv (b, y)) (fun b => finProdFinEquiv (b, z))
  rwa [he, tensorRank_unit] at hr

private theorem batch_rank_step (q N B : ℕ) (hB : 0 < B) :
    tensorRank (Tensor.matMul (q ^ (N + 1)) (q ^ (N + 1)) (q ^ (N + 1)) : Tensor _ _ _ F) ≤
      (tensorRank (Tensor.matMul (q ^ N) (q ^ N) (q ^ N) : Tensor _ _ _ F) / B + 1) *
        tensorRank (Tensor.batchedMatMul (F := F) B q q q) := by
  let T : Tensor _ _ _ F := Tensor.matMul (q ^ N) (q ^ N) (q ^ N)
  let U : Tensor _ _ _ F := Tensor.matMul q q q
  let L := tensorRank T
  let G := L / B + 1
  have hpad : L ≤ G * B := by
    simpa only [G, Nat.mul_comm B] using (Nat.lt_mul_div_succ L hB).le
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  calc
    tensorRank (Tensor.matMul (q ^ (N + 1)) (q ^ (N + 1)) (q ^ (N + 1)) : Tensor _ _ _ F)
      ≤ tensorRank (T.kron U) := by
        rw [pow_succ, ← Tensor.matMul_kron_reindex]
        exact tensorRank_reindex_le _ _ _ _
    _ ≤ tensorRank ((Tensor.unit L).kron U) := (d.isRestriction_unit.kron_left U).tensorRank_le
    _ ≤ tensorRank ((Tensor.unit (G * B)).kron U) := by
      have he := Tensor.kron_reindex (Tensor.unit (G * B)) U
        (Fin.castLE hpad) (Fin.castLE hpad) (Fin.castLE hpad) id id id
      rw [unit_reindex_castLE hpad, Tensor.reindex_id] at he
      rw [he]
      exact tensorRank_reindex_le _ _ _ _
    _ ≤ G * tensorRank (Tensor.batchedMatMul (F := F) B q q q) := by
      rw [← Tensor.kron_unit G B]
      have he := Tensor.kron_assoc_reindex (Tensor.unit G) (Tensor.unit B) U
      have hr := congrArg tensorRank he
      rw [tensorRank_reindex_eq] at hr
      exact hr.trans_le (tensorRank_kron_unit_le G _)

private theorem square_batch_bound {q B : ℕ} (hq : 0 < q) (hB : 0 < B) :
    (B : ℝ) * (q : ℝ) ^ matMulExponent F ≤ tensorRank (Tensor.batchedMatMul (F := F) B q q q) := by
  let A := tensorRank (Tensor.batchedMatMul (F := F) B q q q)
  have hBA : B ≤ A := batch_count_le_rank hq hq hq
  by_cases hq' : q = 1
  · simpa [hq'] using (show (B : ℝ) ≤ A by exact_mod_cast hBA)
  have hq1 : 1 < q := by omega
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hAB : 1 ≤ (A : ℝ) / B := (le_div_iff₀ hB').2 (by simpa using (show (B : ℝ) ≤ A by exact_mod_cast hBA))
  have hs (s : ℝ) (hs : (A : ℝ) / B < s) : (q : ℝ) ^ matMulExponent F ≤ s := by
    have h₁ : 1 ≤ s := hAB.trans hs.le
    let C := max 1 ((A : ℝ) / (s - (A : ℝ) / B))
    have hC : 1 ≤ C := le_max_left _ _
    have hC' : (A : ℝ) ≤ C * (s - (A : ℝ) / B) :=
      (div_le_iff₀ (sub_pos.mpr hs)).1 (le_max_right _ _)
    let r (n : ℕ) := tensorRank (Tensor.matMul (q ^ n) (q ^ n) (q ^ n) : Tensor _ _ _ F)
    have hpow (n : ℕ) : (r n : ℝ) ≤ C * s ^ n := by
      induction n with
      | zero =>
        have hr : r 0 ≤ 1 := by
          simpa [r] using tensorRank_le_mul_left (Tensor.matMul 1 1 1 : Tensor _ _ _ F)
        simpa using (show (r 0 : ℝ) ≤ 1 by exact_mod_cast hr).trans hC
      | succ n ih =>
        have hstep : r (n + 1) ≤ (r n / B + 1) * A := batch_rank_step q n B hB
        have hdiv : ((r n / B : ℕ) : ℝ) ≤ (r n : ℝ) / B := (le_div_iff₀ hB').2
          (by exact_mod_cast Nat.div_mul_le_self (r n) B)
        have hAn := hC'.trans (le_mul_of_one_le_right (by positivity : 0 ≤ C * (s - (A : ℝ) / B))
          (one_le_pow₀ h₁ (n := n)))
        calc
          (r (n + 1) : ℝ) ≤ (((r n / B : ℕ) : ℝ) + 1) * A := by exact_mod_cast hstep
          _ ≤ ((r n : ℝ) / B + 1) * A :=
            mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (by positivity)
          _ ≤ (C * s ^ n / B + 1) * A := by gcongr
          _ ≤ C * s ^ (n + 1) := by rw [pow_succ]; rw [div_eq_mul_inv] at hAn ⊢; nlinarith only [hAn]
    have hbound := matMulExponent_le_of_bound (matMulExponentBound_of_pow (F := F) hq1 h₁
      (zero_le_one.trans hC) hpow)
    exact (Real.le_logb_iff_rpow_le (by exact_mod_cast hq1) (zero_lt_one.trans_le h₁)).1 hbound
  rw [mul_comm, ← le_div_iff₀ hB']
  by_contra! ht
  obtain ⟨s, hs₁, hs₂⟩ := exists_between ht
  exact hs₂.not_ge (hs s hs₁)

private theorem tensorRank_batched_cycle_le (B m n p : ℕ) :
    tensorRank (Tensor.batchedMatMul (F := F) B n p m) ≤
      tensorRank (Tensor.batchedMatMul (F := F) B m n p) := by
  rw [← Tensor.batched_cycle_reindex (F := F) B m n p]
  exact (tensorRank_reindex_le _ _ _ _).trans_eq (tensorRank_cycle _)

private theorem tensorRank_batched_product_le (B B' m n p m' n' p' : ℕ) :
    tensorRank (Tensor.batchedMatMul (F := F) (B * B') (m * m') (n * n') (p * p')) ≤
      tensorRank (Tensor.batchedMatMul (F := F) B m n p) *
        tensorRank (Tensor.batchedMatMul (F := F) B' m' n' p') := by
  obtain ⟨f, g, h, he⟩ := Tensor.batched_product_reindex (F := F) B B' m n p m' n' p'
  rw [← he]
  exact (tensorRank_reindex_le _ _ _ _).trans (tensorRank_kron_le _ _)

/-- The volume contribution of independent copies of a rectangular matrix multiplication
is at most their total exact tensor rank. -/
theorem batch_volume_le_tensorRank (B : ℕ) {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    (B : ℝ) * ((m * n * p : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
      tensorRank (Tensor.batchedMatMul (F := F) B m n p) := by
  by_cases hB : B = 0
  · simp [hB]
  let A := tensorRank (Tensor.batchedMatMul (F := F) B m n p)
  have h₁ : tensorRank (Tensor.batchedMatMul (F := F) B n p m) ≤ A :=
    tensorRank_batched_cycle_le B m n p
  have h₂ : tensorRank (Tensor.batchedMatMul (F := F) B p m n) ≤ A :=
    (tensorRank_batched_cycle_le B n p m).trans h₁
  have hprod := (tensorRank_batched_product_le (F := F) (B * B) B (m * n) (n * p) (p * m) p m n).trans
    (Nat.mul_le_mul (tensorRank_batched_product_le (F := F) B B m n p n p m) le_rfl)
  rw [show n * p * m = m * n * p by ac_rfl, show p * m * n = m * n * p by ac_rfl] at hprod
  have hcube : tensorRank (Tensor.batchedMatMul (F := F) (B ^ 3) (m * n * p) (m * n * p) (m * n * p)) ≤
      A ^ 3 := by
    rw [show B ^ 3 = B * B * B by ring]
    simpa only [pow_succ, pow_zero, one_mul] using
      hprod.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl A) h₁) h₂)
  have hh := (square_batch_bound (F := F) (mul_pos (mul_pos hm hn) hp)
    (pow_pos (Nat.pos_of_ne_zero hB) 3)).trans (by exact_mod_cast hcube : _ ≤ (A : ℝ) ^ 3)
  have he : ((((m * n * p : ℕ) : ℝ) ^ (matMulExponent F / 3)) ^ (3 : ℕ)) =
      ((m * n * p : ℕ) : ℝ) ^ matMulExponent F := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  rw [Nat.cast_pow] at hh
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1
  simpa only [mul_pow, he] using hh

end OpenTanuki
