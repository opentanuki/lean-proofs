import OpenTanuki.Catalogue.SelectionFlattening

/-! The Mendelian zygotic algebra with `n` alleles has basis `e_{ij} = e_{ji}` for `i ≤ j`, in
lexicographic order, and products `e_{ij} e_{kl} = (e_{ik} + e_{il} + e_{jk} + e_{jl}) / 4`. Its
multiplication factors through the gametic output `e_{ij} ↦ (e_i + e_j) / 2` of each factor
followed by the symmetric product, which gives a decomposition with one term for each genotype.
The products `e_{aa} e_{bb} = e_{ab}` show that every output coordinate is used, so the third
flattening has an identity submatrix of the same size. When `2` is invertible, the tensor rank
and the border rank both equal the dimension `n (n + 1) / 2`. The finite checks behind both
bounds are integer identities, which are verified for each `n` by evaluation. -/

namespace OpenTanuki

namespace Zygotic

/-- The genotypes `(i, j)` with `i ≤ j`, in lexicographic order. -/
def genotypes (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter (i ≤ ·)).map fun j => (i, j)

/-- The dimension of the zygotic algebra, the number of genotypes. -/
abbrev dim (n : ℕ) : ℕ := (genotypes n).length

/-- The genotype of a basis index. -/
def genotype (n : ℕ) (x : Fin (dim n)) : Fin n × Fin n := (genotypes n).get x

/-- The unordered pair `{a, b}` written with its smaller entry first. -/
def sortPair {n : ℕ} (a b : Fin n) : Fin n × Fin n := if a ≤ b then (a, b) else (b, a)

/-- Four times the coefficient of `e_z` in the product `e_x e_y`. -/
def count (n : ℕ) (x y z : Fin (dim n)) : ℕ :=
  ([((genotype n x).1, (genotype n y).1), ((genotype n x).1, (genotype n y).2),
    ((genotype n x).2, (genotype n y).1), ((genotype n x).2, (genotype n y).2)].filter
      fun ab => sortPair ab.1 ab.2 = genotype n z).length

/-- Twice the coefficient of `e_x` in the linear form of the `t`-th term: the gametic share of
allele `a` for `t = (a, a)`, and of the alleles `a` and `b` for `t = (a, b)` with `a < b`. -/
def form (n : ℕ) (t x : Fin (dim n)) : ℕ :=
  if (genotype n t).1 = (genotype n t).2 then
    (if (genotype n x).1 = (genotype n t).1 then 1 else 0) +
      (if (genotype n x).2 = (genotype n t).1 then 1 else 0)
  else
    (if (genotype n x).1 = (genotype n t).1 then 1 else 0) +
      (if (genotype n x).2 = (genotype n t).1 then 1 else 0) +
      (if (genotype n x).1 = (genotype n t).2 then 1 else 0) +
      (if (genotype n x).2 = (genotype n t).2 then 1 else 0)

/-- The output of the `t`-th term: `e_{aa}` minus every `e_{ab}` with `b ≠ a` for `t = (a, a)`,
and `e_{ab}` for `t = (a, b)` with `a < b`. -/
def output (n : ℕ) (t z : Fin (dim n)) : ℤ :=
  if (genotype n t).1 = (genotype n t).2 then
    (if genotype n z = genotype n t then 1
    else if (genotype n z).1 = (genotype n t).1 ∨ (genotype n z).2 = (genotype n t).1 then -1
    else 0)
  else if genotype n z = genotype n t then 1 else 0

end Zygotic

open Zygotic

/-- The structure tensor of the Mendelian zygotic algebra with `n` alleles. -/
def Tensor.zygotic {R : Type*} [Field R] (n : ℕ) : Tensor (dim n) (dim n) (dim n) R :=
  fun x y z => (count n x y z : R) / 4

/-- If the integer identity behind the decomposition holds and the products `e_{aa} e_{bb}`
select every output, then over every field in which `2` is invertible the zygotic algebra with
`n` alleles has tensor rank and border rank equal to its dimension. -/
theorem Tensor.rank_zygotic (n : ℕ)
    (hid : ∀ x y z, ∑ t, (form n t x * form n t y : ℤ) * output n t z = count n x y z)
    (g : Fin (dim n) → Fin (dim n) × Fin (dim n))
    (hg : ∀ z z', count n (g z').1 (g z').2 z = if z = z' then 4 else 0)
    (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    tensorRank (Tensor.zygotic (R := F) n) = dim n ∧
      borderRank (Tensor.zygotic (R := F) n) = dim n := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  let d : Decomposition (Tensor.zygotic (R := F) n) (dim n) :=
    { a := fun t x => (form n t x : F) / 2
      b := fun t y => (form n t y : F) / 2
      c := fun t z => (output n t z : F)
      coefficients := fun x y z => by
        have h := congrArg (fun v : ℤ => (v : F)) (hid x y z)
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
        simp only [Tensor.zygotic]
        rw [← h, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp
        ring }
  have hup := tensorRank_le d
  have hlow : dim n ≤ borderRank (Tensor.zygotic (R := F) n) := by
    refine le_borderRank_of_selection_third _ g fun z z' => ?_
    simp only [Tensor.zygotic, hg]
    split_ifs
    · push_cast
      exact div_self h4
    · simp
  have hbt := borderRank_le_tensorRank (Tensor.zygotic (R := F) n)
  omega

end OpenTanuki
