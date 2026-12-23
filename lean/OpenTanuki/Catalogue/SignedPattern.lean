import OpenTanuki.Catalogue.StructuredMatrices
import OpenTanuki.Complexity.BilinearRank

/-! Bilinear maps whose coefficients are `1`, `-1`, or `0`. Each output is a signed sum of
products of one coordinate of each input. When it has `s ≥ 1` terms and one of them has sign
`1`, a straight-line program computes it with `s` products and `s - 1` additions or
subtractions, starting from a term with sign `1`. An output with no terms is the constant `0`,
which costs nothing. The Heisenberg Lie bracket and the multiplication of `R[x₁, …, xᵣ]/(x)²`
have tensors of this kind. -/

namespace OpenTanuki

open MvPolynomial Finset StraightLine

variable {R : Type*} [CommRing R] {a b c : ℕ}

/-- The tensor with coefficient `0`, `1`, or `-1` at each position as given by a sign pattern:
`none` gives `0`, `some false` gives `1`, and `some true` gives `-1`. -/
def Tensor.ofSigns (P : Fin a → Fin b → Fin c → Option Bool) : Tensor a b c R :=
  fun i j o => match P i j o with
    | none => 0
    | some false => 1
    | some true => -1

/-- The positions of the nonzero coefficients of output `o`. -/
def signSupport (P : Fin a → Fin b → Fin c → Option Bool) (o : Fin c) : Finset (Fin a × Fin b) :=
  univ.filter fun q => (P q.1 q.2 o).isSome

/-- The number of operations of the program that expands every output, `2 s - 1` for an output
with `s ≥ 1` terms and `0` for an output without terms. -/
def signCost (P : Fin a → Fin b → Fin c → Option Bool) : ℕ :=
  ∑ o, (2 * (signSupport P o).card - 1)

namespace StraightLine.Reaches

variable {n : ℕ} {w : Costs} {k : ℕ} {S : Set (MvPolynomial (Fin n) R)}

/-- Adding a sum over `s` of products of signed coordinates to a reachable polynomial costs one
product and one addition or subtraction for each term. -/
theorem entrySumFrom {N₁ N₂ : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {acc : MvPolynomial (Fin n) R} (hacc : acc ∈ S)
    (va : Fin N₁ → MvPolynomial (Fin n) R) (vb : Fin N₂ → MvPolynomial (Fin n) R)
    (hva : ∀ t, va t ∈ S) (hvb : ∀ t, vb t ∈ S) (e₁ : ι → SEntry N₁) (e₂ : ι → SEntry N₂)
    (he : ∀ j ∈ s, (e₁ j).isSome ∧ (e₂ j).isSome) (h : Reaches w k S) :
    Reaches w (k + s.card * (w.mul + w.add))
      (insert (acc + ∑ j ∈ s, SEntry.toPoly va (e₁ j) * SEntry.toPoly vb (e₂ j)) S) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero, add_zero,
      Set.insert_eq_of_mem hacc] using h
  | insert j s hj ih =>
    have h1 := ih fun i hi => he i (Finset.mem_insert_of_mem hi)
    have h2 := h1.addEntryProduct (Set.mem_insert _ _) va vb
      (fun t => Set.mem_insert_of_mem _ (hva t)) (fun t => Set.mem_insert_of_mem _ (hvb t))
      (he j (Finset.mem_insert_self j s)).1 (he j (Finset.mem_insert_self j s)).2
    refine h2.mono (le_of_eq ?_) ?_
    · rw [Finset.card_insert_of_notMem hj]
      ring
    · rw [Finset.sum_insert hj, ← add_assoc, add_right_comm]
      exact Set.insert_subset_insert (Set.subset_insert _ _)

end StraightLine.Reaches

private theorem ofSigns_term (P : Fin a → Fin b → Fin c → Option Bool) (o : Fin c)
    (i : Fin a) (j : Fin b) :
    ((Tensor.ofSigns P : Tensor a b c R) i j o • X (Fin.castAdd b i)) * X (Fin.natAdd a j) =
      SEntry.toPoly (fun t => X (Fin.castAdd b t)) ((P i j o).map fun s => (s, i)) *
        SEntry.toPoly (fun t => (X (Fin.natAdd a t) : MvPolynomial (Fin (a + b)) R))
          (some (false, j)) := by
  simp only [Tensor.ofSigns]
  rcases P i j o with _ | _ | _ <;> simp [SEntry.toPoly]

/-- A straight-line program computes the bilinear map of a sign pattern with `signCost P`
operations, provided every output with a term has a term with sign `1`. -/
theorem totalComplexity_ofSigns_le (P : Fin a → Fin b → Fin c → Option Bool)
    (hpos : ∀ o, (signSupport P o).Nonempty → ∃ q : Fin a × Fin b, P q.1 q.2 o = some false) (v : ℕ)
    (hv : signCost P ≤ v) :
    totalComplexity (Tensor.ofSigns P : Tensor a b c R).bilinearPolynomial ≤ v := by
  classical
  let va : Fin a → MvPolynomial (Fin (a + b)) R := fun t => X (Fin.castAdd b t)
  let vb : Fin b → MvPolynomial (Fin (a + b)) R := fun t => X (Fin.natAdd a t)
  let S : Set (MvPolynomial (Fin (a + b)) R) := Set.range X
  let f := (Tensor.ofSigns P : Tensor a b c R).bilinearPolynomial
  let term : Fin c → Fin a × Fin b → MvPolynomial (Fin (a + b)) R := fun o q =>
    SEntry.toPoly va ((P q.1 q.2 o).map fun s => (s, q.1)) * SEntry.toPoly vb (some (false, q.2))
  have hf (o : Fin c) : f o = ∑ q ∈ signSupport P o, term o q := by
    simp only [f, Tensor.bilinearPolynomial_eq_sum, ofSigns_term]
    rw [← Finset.sum_product', signSupport, Finset.sum_filter]
    refine Finset.sum_congr (by simp) fun q _ => ?_
    split_ifs with hq
    · rfl
    · simp only [Option.not_isSome_iff_eq_none.mp hq, Option.map_none, SEntry.toPoly, zero_mul]
  -- One output.
  have hone (o : Fin c) (T : Set (MvPolynomial (Fin (a + b)) R)) (hT : S ⊆ T) (k : ℕ)
      (h : Reaches Costs.total k T) :
      Reaches Costs.total (k + (2 * (signSupport P o).card - 1)) (insert (f o) T) := by
    rw [hf]
    by_cases hne : (signSupport P o).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hpos o hne
      have hmem : q₀ ∈ signSupport P o := by simp [signSupport, hq₀]
      have h1 := h.mul (hT ⟨Fin.castAdd b q₀.1, rfl⟩) (hT ⟨Fin.natAdd a q₀.2, rfl⟩)
      have h2 := h1.entrySumFrom ((signSupport P o).erase q₀) (Set.mem_insert _ _) va vb
        (fun t => Set.mem_insert_of_mem _ (hT ⟨_, rfl⟩))
        (fun t => Set.mem_insert_of_mem _ (hT ⟨_, rfl⟩))
        (fun q => (P q.1 q.2 o).map fun s => (s, q.1)) (fun q => some (false, q.2))
        (fun q hq => ⟨by simpa [signSupport] using (Finset.mem_of_mem_erase hq), rfl⟩)
      refine h2.mono (le_of_eq ?_) ?_
      · have hc := Finset.card_erase_add_one hmem
        simp only [Costs.total]
        omega
      · rw [← Finset.add_sum_erase _ _ hmem]
        have ht : term o q₀ = va q₀.1 * vb q₀.2 := by
          simp only [term, hq₀, Option.map_some, SEntry.toPoly]
        rw [ht]
        exact Set.insert_subset_insert (Set.subset_insert _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simpa only [Finset.sum_empty, Finset.card_empty, Nat.mul_zero, Nat.zero_sub, Nat.add_zero,
        Costs.total] using h.zero
  have hall : ∀ U : Finset (Fin c), Reaches Costs.total
      (∑ o ∈ U, (2 * (signSupport P o).card - 1)) (S ∪ f '' U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.coe_empty, Set.image_empty,
        Set.union_empty, S] using Reaches.inputs (F := R) (n := a + b) Costs.total
    | insert o U ho ih =>
      have h2 := hone o _ Set.subset_union_left _ ih
      refine h2.mono (le_of_eq ?_) ?_
      · rw [Finset.sum_insert ho]
        ring
      · rw [Finset.coe_insert, Set.image_insert_eq]
        rintro x (hx | rfl | hx)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hx)
  exact Nat.sInf_le ((hall univ).computableWithin (fun o => Or.inr ⟨o, by simp, rfl⟩) |>.mono hv)

/-- The structure constants of the Heisenberg Lie algebra `𝔥_{2m+1}` in the basis
`x₁, …, x_m, y₁, …, y_m, z`, with indices `0, …, 2m`: `[x_i, y_i] = z`, `[y_i, x_i] = -z`, and
every other bracket of basis elements is `0`. -/
def heisenbergSigns (m : ℕ) (i j o : Fin (2 * m + 1)) : Option Bool :=
  if (o : ℕ) = 2 * m ∧ (i : ℕ) < m ∧ (j : ℕ) = i + m then some false
  else if (o : ℕ) = 2 * m ∧ (j : ℕ) < m ∧ (i : ℕ) = j + m then some true else none

/-- The structure constants of `R[x₁, …, x_r]/(x₁, …, x_r)²` in the basis `1, x₁, …, x_r`, with
indices `0, …, r`: `1 · 1 = 1`, `1 · x_k = x_k · 1 = x_k`, and `x_k x_l = 0`. -/
def truncLinearSigns (r : ℕ) (i j o : Fin (r + 1)) : Option Bool :=
  if ((i : ℕ) = 0 ∧ j = o) ∨ ((j : ℕ) = 0 ∧ i = o ∧ (i : ℕ) ≠ 0) then some false else none

/-- The structure constants of `FQ/J²` for a quiver `Q` with `V` vertices and `A` arrows, the
arrow `α` going from `s α` to `t α`, in the basis of the trivial paths `e_0, …, e_{V-1}` followed
by the arrows. Reading paths from left to right, the nonzero products of basis elements are
`e_i e_i = e_i`, `e_{s α} α = α`, and `α e_{t α} = α`. -/
def pathSquareZeroSigns (V A : ℕ) (s t : Fin A → Fin V) (x y z : Fin (V + A)) : Option Bool :=
  if (∃ i, x = Fin.castAdd A i ∧ y = Fin.castAdd A i ∧ z = Fin.castAdd A i) ∨
      (∃ α, x = Fin.castAdd A (s α) ∧ y = Fin.natAdd V α ∧ z = Fin.natAdd V α) ∨
      (∃ α, x = Fin.natAdd V α ∧ y = Fin.castAdd A (t α) ∧ z = Fin.natAdd V α) then some false
  else none

end OpenTanuki
