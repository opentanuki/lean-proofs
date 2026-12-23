import Catalogue.Support.JordanNonassociative
import OpenTanuki.Catalogue.Zygotic

/-! The Mendelian zygotic algebras and their maps: O000254 (Mendelian zygotic algebras of one
locus), M000504 (Multiplication of the Mendelian zygotic algebras), M000777 (Mendelian zygotic
algebra squaring), M000778 (Mendelian zygotic algebra associator), and M000955 (Mendelian zygotic
algebra weight).

The zygotic algebra `Z(n)` with `n` alleles has the basis of genotypes `e_ij = e_ji` for
`1 ≤ i ≤ j ≤ n` in lexicographic order, the library's list `Zygotic.genotypes n` (with alleles
numbered from `0`), and its structure constants are the library's tensor `Tensor.zygotic`, with
`e_ij e_kl = (e_ik + e_il + e_jk + e_jl) / 4`. That list has `n (n + 1) / 2` genotypes, and the
basis is indexed by `Fin (n * (n + 1) / 2)` through this equality; `1/4` is `4⁻¹`. The object
record O000254 requires a field `F` of characteristic other than `2`, which the multiplication
record M000504 does not repeat; all the definitions here take it as an invertible `2`
(`[Invertible (2 : F)]`), so that `4⁻¹ = ⅟2 ⅟2`. The squaring map takes as
variables the coordinates of its input. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

namespace MendelianZygoticAlgebras

private theorem length_filter_le (n : ℕ) (i : Fin n) :
    ((List.finRange n).filter (i ≤ ·)).length = n - i := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  have : (univ.filter fun j : Fin n => decide (i ≤ j) = true) = Ici i := by ext; simp
  rw [this, Fin.card_Ici]

private theorem two_mul_sum_sub (n : ℕ) : 2 * ∑ i ∈ range n, (n - i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [mul_add, ih]
    ring

/-- There are `n (n + 1) / 2` genotypes. -/
theorem dim_eq (n : ℕ) : n * (n + 1) / 2 = Zygotic.dim n := by
  simp only [Zygotic.dim, Zygotic.genotypes, List.length_flatMap, List.length_map, length_filter_le]
  rw [← List.ofFn_eq_map, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i => n - i),
    ← two_mul_sum_sub n, Nat.mul_div_cancel_left _ two_pos]

/-- The structure constants of `Z(n)` in the basis of genotypes:
`e_ij e_kl := (e_ik + e_il + e_jk + e_jl) / 4`, the library's tensor `Tensor.zygotic` with its
genotypes indexed by `Fin (n * (n + 1) / 2)`. -/
noncomputable def tensor (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * (n + 1) / 2) F :=
  fun a b c => Tensor.zygotic n (Fin.cast (dim_eq n) a) (Fin.cast (dim_eq n) b)
    (Fin.cast (dim_eq n) c)

end MendelianZygoticAlgebras

/-- The Mendelian zygotic algebra `Z(n)` of one locus with `n` alleles over a field `F`: the
algebra with the basis of genotypes `e_ij = e_ji` for `i ≤ j` and the products
`e_ij e_kl := (e_ik + e_il + e_jk + e_jl) / 4`. -/
abbrev MendelianZygoticAlgebras (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] : Type _ :=
  StructAlg F (MendelianZygoticAlgebras.tensor n F)

/-- The basis of genotypes `e_ij`, `i ≤ j`, of `Z(n)` in lexicographic order. -/
noncomputable def MendelianZygoticAlgebras.basis (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Basis (Fin (n * (n + 1) / 2)) F (MendelianZygoticAlgebras n F) :=
  StructAlg.basis

/-- The multiplication of `Z(n)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def mendelianZygoticMultiplication (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    MendelianZygoticAlgebras n F →ₗ[F] MendelianZygoticAlgebras n F →ₗ[F]
      MendelianZygoticAlgebras n F :=
  LinearMap.mul F (MendelianZygoticAlgebras n F)

/-- Squaring in `Z(n)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of genotypes as
polynomials in the coordinates of `x`. -/
noncomputable def mendelianZygoticSquaring (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) F :=
  diagonalPolynomial (MendelianZygoticAlgebras.basis n F) (MendelianZygoticAlgebras.basis n F)
    (LinearMap.mul F (MendelianZygoticAlgebras n F))

/-- The associator `(x, y, z) := (xy)z - x(yz)` of `Z(n)`, a trilinear map. -/
noncomputable def mendelianZygoticAssociator (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    MendelianZygoticAlgebras n F →ₗ[F] MendelianZygoticAlgebras n F →ₗ[F]
      MendelianZygoticAlgebras n F →ₗ[F] MendelianZygoticAlgebras n F :=
  associatorMap F (MendelianZygoticAlgebras n F)

/-- The weight `ω(x) := ∑_{i ≤ j} x_ij` of `x = ∑_{i ≤ j} x_ij e_ij` in `Z(n)`, the linear form
that takes the value `1` on every genotype, as a vector with one coordinate. -/
noncomputable def mendelianZygoticWeight (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    MendelianZygoticAlgebras n F →ₗ[F] (Fin 1 → F) where
  toFun x := fun _ => ∑ i, x i
  map_add' x y := funext fun _ => by
    simp only [StructAlg.add_apply, Pi.add_apply]
    exact Finset.sum_add_distrib
  map_smul' c x := funext fun _ => by
    simp only [StructAlg.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.mul_sum _ _ _).symm

end Catalogue
