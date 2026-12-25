import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Ideal.Operations

/-!
# Effective certificates for the Nullstellensatz

Let `F` be a field and let `f₁, …, f_s` be polynomials in `N` variables over `F` that generate
the unit ideal. A certificate is an identity `1 = g₁ f₁ + ⋯ + g_s f_s` with polynomial
coefficients `gᵢ`. Hermann's theorem bounds the degrees of the `gᵢ` by a function of `N` and of
the largest total degree `d` of the `fᵢ` alone. Aschenbrenner gives the bound `(2d)^{2^N}`, which
holds over every field and for any number of polynomials (M. Aschenbrenner, *Ideal membership
in polynomial rings over the integers*, J. Amer. Math. Soc. 17 (2004), 407–441, §3,
Theorem 3.4, and §6). The products then satisfy `deg(gᵢ fᵢ) ≤ (2d)^{2^N} + d`.

The bound comes from a statement about linear systems. Let `A` be an `m × n` matrix and `b` a
vector of length `m` with entries in `F[X₁, …, X_N]`, all of total degree at most `d`. If
`A y = b` has a solution with entries in `F[X₁, …, X_N]`, then it has one whose entries have
total degree at most `(2md)^{2^N}` (Aschenbrenner, Theorem 3.4). Total degrees here are those
of Mathlib, which give the zero polynomial total degree `0`. Aschenbrenner gives it the degree
`-∞` instead, and the two conventions yield the same statements, because every bound below is
a natural number.

This module states both bounds as propositions.

* `HermannLinearBound` is Theorem 3.4 for linear systems.
* `EffectiveCertificateBound` is its case `m = 1`, `b = 1`: the certificate bound.
* `HermannLinearBound.effectiveCertificateBound` derives the second from the first.
* `EffectiveCertificateBound.exists_certificate` restates the certificate bound for variables and
  polynomials indexed by arbitrary finite types, and
  `EffectiveCertificateBound.exists_certificate_add` bounds `deg gᵢ + deg fᵢ` by
  `(2d)^{2^N} + d`.

The module `OpenTanuki.Algebra.HermannBound.Certificate` proves both propositions, as
`OpenTanuki.hermannLinearBound` and `OpenTanuki.effectiveCertificateBound`. The lemmas above that
take a bound as a hypothesis therefore hold unconditionally, for example
`effectiveCertificateBound.exists_certificate`. The module
`OpenTanuki.Algebra.SpecializationExplicit` states the explicit specialization lemmas of
`OpenTanuki.Algebra.Specialization` without the hypothesis.
-/

universe u

namespace OpenTanuki

open MvPolynomial Matrix

/-- Hermann's theorem for linear systems over polynomial rings, in the form of Aschenbrenner
(J. Amer. Math. Soc. 17 (2004), §3, Theorem 3.4). Let `F` be a field, let `A` be an `m × n`
matrix and `b` a vector of length `m`, with entries in `F[X₁, …, X_N]` of total degree at most
`d`. If `A y = b` has a solution `y` with entries in `F[X₁, …, X_N]`, then it has a solution
whose entries have total degree at most `(2md)^{2^N}`. The module
`OpenTanuki.Algebra.HermannBound.Certificate` proves it as `OpenTanuki.hermannLinearBound`. -/
def HermannLinearBound : Prop :=
  ∀ (F : Type u) [Field F] (N m n d : ℕ) (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin N) F))
    (b : Fin m → MvPolynomial (Fin N) F),
    (∀ i j, (A i j).totalDegree ≤ d) → (∀ i, (b i).totalDegree ≤ d) →
    (∃ y : Fin n → MvPolynomial (Fin N) F, A *ᵥ y = b) →
    ∃ y : Fin n → MvPolynomial (Fin N) F, A *ᵥ y = b ∧
      ∀ j, (y j).totalDegree ≤ (2 * m * d) ^ (2 ^ N)

/-- The degree bound for Nullstellensatz certificates, in the form of Aschenbrenner
(J. Amer. Math. Soc. 17 (2004), §6, from §3, Theorem 3.4). Let `F` be a field and let
`f₁, …, f_s` be polynomials in `F[X₁, …, X_N]` of total degree at most `d` that generate the unit
ideal. Then `1 = g₁ f₁ + ⋯ + g_s f_s` for some polynomials `gᵢ` of total degree at most
`(2d)^{2^N}`. The module `OpenTanuki.Algebra.HermannBound.Certificate` proves it as
`OpenTanuki.effectiveCertificateBound`. -/
def EffectiveCertificateBound : Prop :=
  ∀ (F : Type u) [Field F] (N s d : ℕ) (f : Fin s → MvPolynomial (Fin N) F),
    (∀ i, (f i).totalDegree ≤ d) → (1 : MvPolynomial (Fin N) F) ∈ Ideal.span (Set.range f) →
    ∃ g : Fin s → MvPolynomial (Fin N) F, ∑ i, g i * f i = 1 ∧
      ∀ i, (g i).totalDegree ≤ (2 * d) ^ (2 ^ N)

/-- The bound for linear systems gives the certificate bound. A certificate for `f₁, …, f_s` is
a solution of the system with one equation `f₁ y₁ + ⋯ + f_s y_s = 1`, so `m = 1`. -/
theorem HermannLinearBound.effectiveCertificateBound (h : HermannLinearBound.{u}) :
    EffectiveCertificateBound.{u} := by
  intro F _ N s d f hf h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  let A : Matrix (Fin 1) (Fin s) (MvPolynomial (Fin N) F) := Matrix.of fun _ j => f j
  have hA : ∀ y : Fin s → MvPolynomial (Fin N) F, A *ᵥ y = fun _ => ∑ i, y i * f i := by
    intro y
    funext k
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (f i) (y i)
  obtain ⟨y, hy, hdeg⟩ := h F N 1 s d A (fun _ => 1) (fun _ j => hf j)
    (fun _ => by simp) ⟨c, by rw [hA, hc]⟩
  refine ⟨y, ?_, fun i => by simpa using hdeg i⟩
  have := congrFun hy 0
  rw [hA] at this
  exact this

/-- The certificate bound for variables indexed by a finite type `τ` and polynomials indexed by a
finite type `κ`. Let `f_ν`, `ν ∈ κ`, be polynomials over a field `F` in the variables `X_i`,
`i ∈ τ`, of total degree at most `d`, that generate the unit ideal. Then `1 = ∑ ν, g_ν f_ν` for
some polynomials `g_ν` of total degree at most `(2d)^{2^N}`, where `N` is the number of
variables. -/
theorem EffectiveCertificateBound.exists_certificate (h : EffectiveCertificateBound.{u})
    {F : Type u} [Field F] {τ κ : Type*} [Fintype τ] [Fintype κ] (f : κ → MvPolynomial τ F)
    {d : ℕ} (hf : ∀ ν, (f ν).totalDegree ≤ d)
    (h1 : (1 : MvPolynomial τ F) ∈ Ideal.span (Set.range f)) :
    ∃ g : κ → MvPolynomial τ F, ∑ ν, g ν * f ν = 1 ∧
      ∀ ν, (g ν).totalDegree ≤ (2 * d) ^ (2 ^ Fintype.card τ) := by
  set eτ := Fintype.equivFin τ
  set eκ := Fintype.equivFin κ
  have hback : ∀ p : MvPolynomial τ F, rename eτ.symm (rename eτ p) = p := fun p => by
    rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
  set f' : Fin (Fintype.card κ) → MvPolynomial (Fin (Fintype.card τ)) F :=
    fun i => rename eτ (f (eκ.symm i))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have h1' : (1 : MvPolynomial (Fin (Fintype.card τ)) F) ∈ Ideal.span (Set.range f') := by
    refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => rename eτ (c (eκ.symm i)), ?_⟩
    simp only [f', ← map_mul, ← map_sum]
    rw [Equiv.sum_comp eκ.symm (fun ν => c ν * f ν), hc, map_one]
  obtain ⟨g', hg', hdeg⟩ := h F (Fintype.card τ) (Fintype.card κ) d f'
    (fun i => (totalDegree_rename_le _ _).trans (hf _)) h1'
  refine ⟨fun ν => rename eτ.symm (g' (eκ ν)), ?_, fun ν =>
    (totalDegree_rename_le _ _).trans (hdeg _)⟩
  have hf' : ∀ ν, f ν = rename eτ.symm (f' (eκ ν)) := fun ν => by
    simp only [f', Equiv.symm_apply_apply, hback]
  calc ∑ ν, rename eτ.symm (g' (eκ ν)) * f ν
      = rename eτ.symm (∑ ν, g' (eκ ν) * f' (eκ ν)) := by
        simp only [map_sum, map_mul, ← hf']
    _ = rename eτ.symm (∑ i, g' i * f' i) := by
        rw [Equiv.sum_comp eκ (fun i => g' i * f' i)]
    _ = 1 := by rw [hg', map_one]

/-- The certificate bound in the form `deg g_ν + deg f_ν ≤ (2d)^{2^N} + d`, for variables and
polynomials indexed by finite types `τ` and `κ`, with `N` the number of variables. -/
theorem EffectiveCertificateBound.exists_certificate_add (h : EffectiveCertificateBound.{u})
    {F : Type u} [Field F] {τ κ : Type*} [Fintype τ] [Fintype κ] (f : κ → MvPolynomial τ F)
    {d : ℕ} (hf : ∀ ν, (f ν).totalDegree ≤ d)
    (h1 : (1 : MvPolynomial τ F) ∈ Ideal.span (Set.range f)) :
    ∃ g : κ → MvPolynomial τ F, ∑ ν, g ν * f ν = 1 ∧
      ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ (2 * d) ^ (2 ^ Fintype.card τ) + d := by
  obtain ⟨g, hg, hdeg⟩ := h.exists_certificate f hf h1
  exact ⟨g, hg, fun ν => Nat.add_le_add (hdeg ν) (hf ν)⟩

end OpenTanuki
