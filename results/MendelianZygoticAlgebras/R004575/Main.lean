import Catalogue.MendelianZygoticAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.Zygotic
import OpenTanuki.Tensor.Transform

/-! The product of Z(n) factors through the gametic output e_ij ↦ (e_i + e_j)/2 of each factor followed by the symmetric product, which gives one term per genotype: the integer identity behind the decomposition holds for every n, by reducing the sum over genotypes to a pointwise identity in the alleles. The products e_aa e_bb = e_ab select every output, so the rank, the border rank and the number of products all equal n(n+1)/2. -/

namespace MendelianZygoticAlgebras.R004575
open OpenTanuki Catalogue Zygotic Finset

theorem mem_genotypes {n : ℕ} (p : Fin n × Fin n) : p ∈ genotypes n ↔ p.1 ≤ p.2 := by
  simp only [genotypes, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, h, rfl⟩; exact h
  · intro h; exact ⟨p.1, p.2, h, rfl⟩

theorem nodup_genotypes (n : ℕ) : (genotypes n).Nodup := by
  unfold genotypes
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_finRange n).filter _).map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_finRange n).imp fun {i i'} hii' => ?_
  intro p hp hp'
  simp only [List.mem_map, List.mem_filter] at hp hp'
  obtain ⟨j, _, rfl⟩ := hp
  obtain ⟨j', _, h⟩ := hp'
  exact hii' (congrArg Prod.fst h).symm

theorem genotype_le {n : ℕ} (t : Fin (dim n)) : (genotype n t).1 ≤ (genotype n t).2 :=
  (mem_genotypes _).mp (List.get_mem _ _)

theorem genotype_injective (n : ℕ) : Function.Injective (genotype n) := by
  intro a b h
  exact (nodup_genotypes n).get_inj_iff.mp h

theorem exists_genotype {n : ℕ} (p : Fin n × Fin n) (h : p.1 ≤ p.2) : ∃ t, genotype n t = p := by
  obtain ⟨t, ht⟩ := List.get_of_mem ((mem_genotypes p).mpr h)
  exact ⟨t, ht⟩

/-- Twice the gametic share of allele `α` in the term of genotype `p`. -/
def phi {n : ℕ} (p : Fin n × Fin n) (α : Fin n) : ℤ :=
  if p.1 = p.2 then (if α = p.1 then 1 else 0)
  else (if α = p.1 then 1 else 0) + (if α = p.2 then 1 else 0)

theorem form_eq {n : ℕ} (t x : Fin (dim n)) :
    (form n t x : ℤ) = phi (genotype n t) (genotype n x).1 + phi (genotype n t) (genotype n x).2 := by
  unfold form phi
  split_ifs <;> push_cast

theorem count_eq {n : ℕ} (x y z : Fin (dim n)) :
    (count n x y z : ℤ) =
      (if sortPair (genotype n x).1 (genotype n y).1 = genotype n z then 1 else 0) +
      (if sortPair (genotype n x).1 (genotype n y).2 = genotype n z then 1 else 0) +
      (if sortPair (genotype n x).2 (genotype n y).1 = genotype n z then 1 else 0) +
      (if sortPair (genotype n x).2 (genotype n y).2 = genotype n z then 1 else 0) := by
  unfold count
  simp only [List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

/-- The output of the term of genotype `p` at the genotype `q`. -/
def outP {n : ℕ} (p q : Fin n × Fin n) : ℤ :=
  if p.1 = p.2 then (if q = p then 1 else if q.1 = p.1 ∨ q.2 = p.1 then -1 else 0)
  else (if q = p then 1 else 0)

theorem output_eq {n : ℕ} (t z : Fin (dim n)) : output n t z = outP (genotype n t) (genotype n z) := by
  unfold output outP; rfl

/-- Sums over the basis are sums over the genotypes `p.1 ≤ p.2`. -/
theorem sum_genotype {n : ℕ} (f : Fin n × Fin n → ℤ) :
    ∑ t, f (genotype n t) = ∑ a : Fin n, ∑ b : Fin n, if a ≤ b then f (a, b) else 0 := by
  rw [← Fintype.sum_prod_type' (fun a b => if a ≤ b then f (a, b) else 0), ← Finset.sum_filter]
  refine Finset.sum_nbij (genotype n) (fun t _ => by simpa using genotype_le t)
    (fun a _ b _ h => genotype_injective n h) (fun p hp => ?_) (fun _ _ => rfl)
  obtain ⟨t, ht⟩ := exists_genotype p (by simpa using hp)
  exact ⟨t, by simp, ht⟩

/-- The pointwise identity behind the decomposition. -/
theorem pw {n : ℕ} (α β : Fin n) (q : Fin n × Fin n) (hq : q.1 ≤ q.2) :
    (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then phi (a, b) α * phi (a, b) β * outP (a, b) q else 0) =
      if sortPair α β = q then 1 else 0 := by
  have e : ∀ a b : Fin n, (if a ≤ b then phi (a, b) α * phi (a, b) β * outP (a, b) q else 0) =
      (if b = a then (if α = a ∧ β = a then outP (a, a) q else 0) else 0) +
      (if a = q.1 ∧ b = q.2 ∧ q.1 < q.2 then
        ((if α = q.1 then 1 else 0) + (if α = q.2 then 1 else 0)) *
        ((if β = q.1 then 1 else 0) + (if β = q.2 then 1 else 0)) else 0) := by
    intro a b
    by_cases hab : a ≤ b
    · by_cases hba : b = a
      · subst hba
        have : ¬ (b = q.1 ∧ b = q.2 ∧ q.1 < q.2) := by
          rintro ⟨h1, h2, h3⟩; rw [← h1, ← h2] at h3; exact lt_irrefl _ h3
        simp only [le_refl, ite_true, this, ite_false, add_zero, phi, outP]
        by_cases hα : α = b <;> by_cases hβ : β = b <;> simp [hα, hβ]
      · have hlt : a < b := lt_of_le_of_ne hab (Ne.symm hba)
        simp only [hab, ite_true, hba, ite_false, zero_add, phi, outP, hlt.ne, ite_false]
        by_cases hq' : q = (a, b)
        · subst hq'; simp [hlt]
        · have : ¬ (a = q.1 ∧ b = q.2 ∧ q.1 < q.2) := by
            rintro ⟨h1, h2, _⟩; exact hq' (Prod.ext h1.symm h2.symm)
          simp [hq', this]
    · have hba : ¬ b = a := fun h => hab (h ▸ le_refl a)
      have : ¬ (a = q.1 ∧ b = q.2 ∧ q.1 < q.2) := by
        rintro ⟨h1, h2, h3⟩; rw [← h1, ← h2] at h3; exact hab h3.le
      simp [hab, hba, this]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have s1 : (∑ x : Fin n, if α = x ∧ β = x then outP (x, x) q else 0) =
      if α = β then outP (α, α) q else 0 := by
    by_cases hab : α = β
    · subst hab; simp
    · simp only [hab, ite_false]
      exact Finset.sum_eq_zero fun x _ => by
        simp only [ite_eq_right_iff]; intro h; exact absurd (h.1.trans h.2.symm) hab
  have s2 : ∀ C : ℤ, (∑ x : Fin n, ∑ x_1 : Fin n, if x = q.1 ∧ x_1 = q.2 ∧ q.1 < q.2 then C else 0) =
      if q.1 < q.2 then C else 0 := by
    intro C
    simp only [ite_and]
    simp
  rw [s1, s2]
  obtain ⟨c, d⟩ := q
  simp only at hq ⊢
  unfold outP sortPair
  by_cases hab : α = β
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : α = c
      · subst hac; simp
      · have hca : c ≠ α := Ne.symm hac
        simp_all
    · have hlt : c < d := lt_of_le_of_ne hq hcd
      have hdc : d ≠ c := Ne.symm hcd
      by_cases hac : α = c
      · subst hac; simp_all
      · have hca : c ≠ α := Ne.symm hac
        by_cases had : α = d
        · subst had; simp_all
        · have hda : d ≠ α := Ne.symm had
          simp_all
  · simp only [hab, ite_false, zero_add]
    by_cases hcd : c = d
    · subst hcd
      have : ¬ c < c := lt_irrefl c
      simp only [this, ite_false]
      split_ifs with h1 h2 <;> simp_all
    · have hlt : c < d := lt_of_le_of_ne hq hcd
      simp only [hlt, ite_true]
      by_cases hab' : α ≤ β
      · simp only [hab', ite_true, Prod.mk.injEq]
        have hlt' : ¬ d ≤ c := not_le.mpr hlt
        by_cases hac : α = c <;> by_cases had : α = d <;> by_cases hbc : β = c <;>
          by_cases hbd : β = d <;> simp_all
      · simp only [hab', ite_false, Prod.mk.injEq]
        by_cases hac : α = c <;> by_cases had : α = d <;> by_cases hbc : β = c <;>
          by_cases hbd : β = d <;> simp_all

theorem hid (n : ℕ) : ∀ x y z : Fin (dim n),
    ∑ t, (form n t x * form n t y : ℤ) * output n t z = count n x y z := by
  intro x y z
  rw [count_eq]
  simp only [form_eq, output_eq]
  have e : ∀ t : Fin (dim n),
      (phi (genotype n t) (genotype n x).1 + phi (genotype n t) (genotype n x).2) *
        (phi (genotype n t) (genotype n y).1 + phi (genotype n t) (genotype n y).2) *
        outP (genotype n t) (genotype n z) =
      phi (genotype n t) (genotype n x).1 * phi (genotype n t) (genotype n y).1 *
          outP (genotype n t) (genotype n z) +
        phi (genotype n t) (genotype n x).1 * phi (genotype n t) (genotype n y).2 *
          outP (genotype n t) (genotype n z) +
        phi (genotype n t) (genotype n x).2 * phi (genotype n t) (genotype n y).1 *
          outP (genotype n t) (genotype n z) +
        phi (genotype n t) (genotype n x).2 * phi (genotype n t) (genotype n y).2 *
          outP (genotype n t) (genotype n z) := fun t => by ring
  rw [Finset.sum_congr rfl fun t _ => e t]
  simp only [Finset.sum_add_distrib]
  have key : ∀ α β : Fin n, ∑ t, phi (genotype n t) α * phi (genotype n t) β *
      outP (genotype n t) (genotype n z) = if sortPair α β = genotype n z then 1 else 0 :=
    fun α β => (sum_genotype (fun p => phi p α * phi p β * outP p (genotype n z))).trans
      (pw α β (genotype n z) (genotype_le z))
  rw [key, key, key, key]

/-- The basis index of the homozygous genotype `(a, a)`. -/
noncomputable def diagIdx {n : ℕ} (a : Fin n) : Fin (dim n) :=
  Classical.choose (exists_genotype (a, a) le_rfl)

theorem genotype_diagIdx {n : ℕ} (a : Fin n) : genotype n (diagIdx a) = (a, a) :=
  Classical.choose_spec (exists_genotype (a, a) le_rfl)

theorem hg (n : ℕ) : ∀ z z' : Fin (dim n),
    count n (diagIdx (genotype n z').1, diagIdx (genotype n z').2).1
      (diagIdx (genotype n z').1, diagIdx (genotype n z').2).2 z = if z = z' then 4 else 0 := by
  intro z z'
  apply Nat.cast_injective (R := ℤ)
  rw [count_eq]
  simp only [genotype_diagIdx]
  have hs : sortPair (genotype n z').1 (genotype n z').2 = genotype n z' := by
    unfold sortPair; simp only [genotype_le z', ite_true]
  rw [hs]
  by_cases h : z = z'
  · subst h; simp
  · have h' : ¬ genotype n z' = genotype n z := fun e => h (genotype_injective n e).symm
    simp [h, h']

/-- Over the real numbers, multiplication in `Z(n)` needs exactly `n (n + 1) / 2` products: the
decomposition of the zygotic tensor bounds it above, and the products `e_{aa} e_{bb} = e_{ab}`
make the outputs linearly independent. -/
theorem quadraticComplexity_zygotic (n : ℕ) [Invertible (2 : ℝ)]
    (hid : ∀ x y z, ∑ t, (Zygotic.form n t x * Zygotic.form n t y : ℤ) * Zygotic.output n t z =
      Zygotic.count n x y z)
    (g : Fin (Zygotic.dim n) → Fin (Zygotic.dim n) × Fin (Zygotic.dim n))
    (hg : ∀ z z', Zygotic.count n (g z').1 (g z').2 z = if z = z' then 4 else 0) :
    StraightLine.quadraticComplexity (bilinearPolynomials (mendelianZygoticMultiplication n ℝ)) =
      n * (n + 1) / 2 := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (mendelianZygoticMultiplication n ℝ)) =
      StraightLine.quadraticComplexity (MendelianZygoticAlgebras.tensor n ℝ).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  have hT : MendelianZygoticAlgebras.tensor n ℝ = (Tensor.zygotic (R := ℝ) n).reindex
      (Fin.cast (MendelianZygoticAlgebras.dim_eq n)) (Fin.cast (MendelianZygoticAlgebras.dim_eq n))
      (Fin.cast (MendelianZygoticAlgebras.dim_eq n)) := rfl
  apply le_antisymm
  · refine (Tensor.quadraticComplexity_le_tensorRank _).trans ?_
    rw [hT]
    exact (tensorRank_reindex_le _ _ _ _).trans
      ((Tensor.rank_zygotic n hid g hg ℝ two_ne_zero).1.le.trans (MendelianZygoticAlgebras.dim_eq n).ge)
  · refine le_trans ?_ (Tensor.multiplicativeComplexity_le_quadraticComplexity _)
    have he : ∀ x : Fin (Zygotic.dim n),
        Fin.cast (MendelianZygoticAlgebras.dim_eq n) (Fin.cast (MendelianZygoticAlgebras.dim_eq n).symm x) = x :=
      fun x => Fin.ext rfl
    refine Tensor.le_multiplicativeComplexity_of_linearIndependent _ id
      (Tensor.linearIndependent_bilinearPolynomial _ id
        (fun a => Fin.cast (MendelianZygoticAlgebras.dim_eq n).symm
          (g (Fin.cast (MendelianZygoticAlgebras.dim_eq n) a)).1)
        (fun a => Fin.cast (MendelianZygoticAlgebras.dim_eq n).symm
          (g (Fin.cast (MendelianZygoticAlgebras.dim_eq n) a)).2) (fun a b hab => ?_) (fun a => ?_))
    · rw [hT]
      simp only [Tensor.reindex, Tensor.zygotic, he, id, hg]
      split_ifs with h
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h.symm)) hab
      · simp
    · rw [hT]
      simp only [Tensor.reindex, Tensor.zygotic, he, id, hg]
      norm_num

theorem cast_tri (n : ℕ) : (((n * (n + 1) / 2 : ℕ)) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]
  push_cast
  ring

theorem cast_tensorRank {d e : ℕ} (h : d = e) (T : Tensor e e e ℝ) :
    tensorRank (fun a b c => T (Fin.cast h a) (Fin.cast h b) (Fin.cast h c) : Tensor d d d ℝ) =
      tensorRank T := by
  subst h; rfl

theorem cast_borderRank {d e : ℕ} (h : d = e) (T : Tensor e e e ℝ) :
    borderRank (fun a b c => T (Fin.cast h a) (Fin.cast h b) (Fin.cast h c) : Tensor d d d ℝ) =
      borderRank T := by
  subst h; rfl

theorem main (n : ℕ) [Invertible (2 : ℝ)] (h_n : 2 ≤ n) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.mendelianZygoticMultiplication n ℝ) : ℕ) : ℚ) = (((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) := by
  have _ := h_n
  have h := (Tensor.rank_zygotic n (hid n)
    (fun z' => (diagIdx (genotype n z').1, diagIdx (genotype n z').2)) (hg n) ℝ two_ne_zero).2
  have e : OpenTanuki.bilinearBorderRank (Catalogue.mendelianZygoticMultiplication n ℝ) =
      borderRank (MendelianZygoticAlgebras.tensor n ℝ) := Phase1.bilinearBorderRank_structAlg _
  rw [e]
  unfold MendelianZygoticAlgebras.tensor
  rw [cast_borderRank (MendelianZygoticAlgebras.dim_eq n), h, ← MendelianZygoticAlgebras.dim_eq n,
    cast_tri]

end MendelianZygoticAlgebras.R004575