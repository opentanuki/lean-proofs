import OpenTanuki.Complexity.BilinearRank
import OpenTanuki.Standard.MatrixMultiplication

/-! Programs built one wire at a time. A set of polynomials is reachable at cost `c` when some
straight-line program of cost at most `c` has a wire for each of them. Products and sums of
reachable polynomials are reachable at the cost of one more instruction, so an inner product of
length `k + 1` costs `k + 1` products and `k` sums. The schoolbook program for the product of an
`m × n` and an `n × p` matrix therefore has `m p (2 n - 1)` operations. -/

namespace OpenTanuki.StraightLine

open MvPolynomial Finset

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Some program of cost at most `c` has a wire for each polynomial in `S`. -/
def Reaches (w : Costs) (c : ℕ) (S : Set (MvPolynomial (Fin n) F)) : Prop :=
  ∃ m, ∃ P : Program F n m, P.cost w ≤ c ∧ ∀ f ∈ S, ∃ i, P.run X i = f

namespace Reaches

variable {w : Costs} {c c' : ℕ} {S T : Set (MvPolynomial (Fin n) F)}

/-- The input variables are reachable at no cost. -/
theorem inputs (w : Costs) : Reaches w 0 (Set.range (X : Fin n → MvPolynomial (Fin n) F)) :=
  ⟨n, .input, le_of_eq rfl, fun _ ⟨i, hi⟩ => ⟨i, hi⟩⟩

theorem mono (h : Reaches w c S) (hc : c ≤ c') (hT : T ⊆ S) : Reaches w c' T := by
  obtain ⟨m, P, hP, hS⟩ := h
  exact ⟨m, P, hP.trans hc, fun f hf => hS f (hT hf)⟩

/-- Appending one instruction whose value is `g` keeps every reachable polynomial. -/
theorem step (h : Reaches w c S) {g : MvPolynomial (Fin n) F}
    (hg : ∀ {m} (P : Program F n m), (∀ f ∈ S, ∃ i, P.run X i = f) →
      ∃ ins : Instr F m, ins.cost w ≤ c' ∧ ins.eval (P.run X) = g) :
    Reaches w (c + c') (insert g S) := by
  obtain ⟨m, P, hP, hS⟩ := h
  obtain ⟨ins, hc, hins⟩ := hg P hS
  refine ⟨m + 1, P.step ins, Nat.add_le_add hP hc, ?_⟩
  rintro u (rfl | hu)
  · exact ⟨Fin.last m, by simp only [Program.run, Fin.snoc_last, hins]⟩
  · obtain ⟨k, hk⟩ := hS u hu
    exact ⟨Fin.castSucc k, by simp only [Program.run, Fin.snoc_castSucc, hk]⟩

/-- A product of two reachable polynomials costs one product. -/
theorem mul (h : Reaches w c S) {f g : MvPolynomial (Fin n) F} (hf : f ∈ S) (hg : g ∈ S) :
    Reaches w (c + w.mul) (insert (f * g) S) :=
  h.step fun P hS => by
    obtain ⟨i, hi⟩ := hS f hf
    obtain ⟨j, hj⟩ := hS g hg
    exact ⟨.mul i j, le_rfl, by simp only [Instr.eval, hi, hj]⟩

/-- A sum of two reachable polynomials costs one addition. -/
theorem add (h : Reaches w c S) {f g : MvPolynomial (Fin n) F} (hf : f ∈ S) (hg : g ∈ S) :
    Reaches w (c + w.add) (insert (f + g) S) :=
  h.step fun P hS => by
    obtain ⟨i, hi⟩ := hS f hf
    obtain ⟨j, hj⟩ := hS g hg
    exact ⟨.add i j, le_rfl, by simp only [Instr.eval, hi, hj]⟩

/-- A difference of two reachable polynomials costs one addition. -/
theorem sub (h : Reaches w c S) {f g : MvPolynomial (Fin n) F} (hf : f ∈ S) (hg : g ∈ S) :
    Reaches w (c + w.add) (insert (f - g) S) :=
  h.step fun P hS => by
    obtain ⟨i, hi⟩ := hS f hf
    obtain ⟨j, hj⟩ := hS g hg
    exact ⟨.sub i j, le_rfl, by simp only [Instr.eval, hi, hj]⟩

/-- A scalar multiple of a reachable polynomial costs one scalar multiplication. -/
theorem smul (h : Reaches w c S) (a : F) {f : MvPolynomial (Fin n) F} (hf : f ∈ S) :
    Reaches w (c + w.smul) (insert (a • f) S) :=
  h.step fun P hS => by
    obtain ⟨i, hi⟩ := hS f hf
    exact ⟨.smul a i, le_rfl, by simp only [Instr.eval, hi]⟩

/-- A family whose members are all reachable is computable within the same cost. -/
theorem computableWithin (h : Reaches w c S) {d : ℕ} {f : Fin d → MvPolynomial (Fin n) F}
    (hf : ∀ k, f k ∈ S) : ComputableWithin w f c := by
  obtain ⟨m, P, hP, hS⟩ := h
  choose outs houts using fun k => hS (f k) (hf k)
  exact ⟨m, P, outs, houts, hP⟩

private theorem innerProduct_aux (k : ℕ) :
    ∀ {c : ℕ} {S : Set (MvPolynomial (Fin n) F)} (u v : Fin (k + 1) → MvPolynomial (Fin n) F),
      Reaches w c S → (∀ b, u b ∈ S) → (∀ b, v b ∈ S) →
      Reaches w (c + (w.mul + k * (w.mul + w.add))) (insert (∑ b, u b * v b) S) := by
  induction k with
  | zero =>
    intro c S u v h hu hv
    simpa only [Nat.zero_mul, Nat.add_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      using h.mul (hu 0) (hv 0)
  | succ k ih =>
    intro c S u v h hu hv
    have h1 := ih (fun b => u b.castSucc) (fun b => v b.castSucc) h
      (fun b => hu b.castSucc) (fun b => hv b.castSucc)
    have h2 := h1.mul (Set.mem_insert_of_mem _ (hu (Fin.last _)))
      (Set.mem_insert_of_mem _ (hv (Fin.last _)))
    have h3 := h2.add (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
    refine h3.mono (le_of_eq (by ring)) ?_
    rw [Fin.sum_univ_castSucc]
    exact Set.insert_subset_insert
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _))

/-- An inner product of length `k + 1` of reachable polynomials costs `k + 1` products and `k`
additions. -/
theorem innerProduct (h : Reaches w c S) {k : ℕ} {u v : Fin (k + 1) → MvPolynomial (Fin n) F}
    (hu : ∀ b, u b ∈ S) (hv : ∀ b, v b ∈ S) :
    Reaches w (c + (w.mul + k * (w.mul + w.add))) (insert (∑ b, u b * v b) S) :=
  innerProduct_aux k u v h hu hv

/-- A finite family of inner products of length `k + 1` of reachable polynomials costs `k + 1`
products and `k` additions each. -/
theorem innerProducts {ι : Type*} [DecidableEq ι] (s : Finset ι) {k : ℕ}
    (u v : ι → Fin (k + 1) → MvPolynomial (Fin n) F) (h : Reaches w c S)
    (hu : ∀ o b, u o b ∈ S) (hv : ∀ o b, v o b ∈ S) :
    Reaches w (c + s.card * (w.mul + k * (w.mul + w.add)))
      (S ∪ (fun o => ∑ b, u o b * v o b) '' s) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.card_empty, Nat.zero_mul, Nat.add_zero, Finset.coe_empty,
      Set.image_empty, Set.union_empty] using h
  | insert o s ho ih =>
    have h2 := ih.innerProduct (u := u o) (v := v o) (fun b => Or.inl (hu o b))
      (fun b => Or.inl (hv o b))
    refine h2.mono (le_of_eq ?_) ?_
    · rw [Finset.card_insert_of_notMem ho]
      ring
    · rw [Finset.coe_insert, Set.image_insert_eq]
      rintro x (hx | rfl | hx)
      · exact Or.inr (Or.inl hx)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hx)

end Reaches

/-- Each output of `⟨m, n, p⟩` is the inner product of a row of the first matrix and a column
of the second. -/
theorem matMul_bilinearPolynomial {m n p : ℕ} (a : Fin m) (c : Fin p) :
    (Tensor.matMul m n p : Tensor _ _ _ F).bilinearPolynomial (finProdFinEquiv (a, c)) =
      ∑ b, X (Fin.castAdd (n * p) (finProdFinEquiv (a, b))) *
        X (Fin.natAdd (m * n) (finProdFinEquiv (b, c))) := by
  rw [Tensor.bilinearPolynomial_eq_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [← finProdFinEquiv.sum_comp (fun y : Fin (n * p) => _), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b, Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      simp [hc']
    · simp
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp [Ne.symm hb']
    · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ =>
      Finset.sum_eq_zero fun c' _ => ?_
    simp [ha']
  · simp

/-- The schoolbook program multiplies an `m × (k + 1)` matrix by a `(k + 1) × p` matrix with
`m p (2 k + 1)` operations. -/
theorem computableWithin_total_matMul (m k p : ℕ) :
    ComputableWithin Costs.total
      (Tensor.matMul m (k + 1) p : Tensor _ _ _ F).bilinearPolynomial (m * p * (2 * k + 1)) := by
  classical
  let u : Fin m × Fin p → Fin (k + 1) → MvPolynomial (Fin (m * (k + 1) + (k + 1) * p)) F :=
    fun ac b => X (Fin.castAdd ((k + 1) * p) (finProdFinEquiv (ac.1, b)))
  let v : Fin m × Fin p → Fin (k + 1) → MvPolynomial (Fin (m * (k + 1) + (k + 1) * p)) F :=
    fun ac b => X (Fin.natAdd (m * (k + 1)) (finProdFinEquiv (b, ac.2)))
  have h := (Reaches.inputs (F := F) Costs.total).innerProducts Finset.univ u v
    (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
  refine ComputableWithin.mono (h.computableWithin fun o => ?_) (le_of_eq ?_)
  · obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective o
    exact Or.inr ⟨(a, c), Finset.mem_coe.2 (Finset.mem_univ _),
      (matMul_bilinearPolynomial a c).symm⟩
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Costs.total]
    ring

/-- Over every commutative ring, the total number of operations of a straight-line program for
`⟨m, n, p⟩` with `n ≥ 1` is at most `m p (2 n - 1)`. -/
theorem totalComplexity_matMul_le (F : Type*) [CommRing F] (m n p c : ℕ) (hn : 0 < n)
    (hc : m * p * (2 * n - 1) ≤ c) :
    totalComplexity (Tensor.matMul m n p : Tensor _ _ _ F).bilinearPolynomial ≤ c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hk] at hc
  exact Nat.sInf_le ((computableWithin_total_matMul m k p).mono hc)

end OpenTanuki.StraightLine
