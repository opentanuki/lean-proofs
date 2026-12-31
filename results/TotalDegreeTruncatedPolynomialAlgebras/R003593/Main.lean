import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.Substitution
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Data.Nat.Choose.Cast
import OpenTanuki.Algebra.QuadraticAlderStrassen

/-! Quadratic algorithms for multiplication in `R[x,y]/(x,y)^(d+1)` with `b := ⌊d/2⌋` and `a := ⌈d/2⌉`: substitute away the
monomials of degree above `b` in the first factor and above `a` in the second. The remaining
products still give every monomial of degree at most `d`, since each one is `x^α x^β` with
`|α| ≤ b` and `|β| ≤ a`, up to terms of higher degree. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R003593
open OpenTanuki Catalogue

section Generic2
open Finset Module

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- Substitution in the first argument: if `f` is concise on the image of `ι`, then some linear
correction `p` into the domain of `ι` removes `dim V` terms. -/
theorem subst_first (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] M) (hι : ∀ v, f (ι v) = 0 → v = 0) :
    ∃ p : M →ₗ[F] V,
      bilinearRank (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) + finrank F V ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hker : ∀ v, (∀ i ∈ (univ : Finset (Fin (bilinearRank f))), (a i ∘ₗ ι) v = 0) →
      v = 0 := by
    intro v hv
    apply hι
    ext y
    rw [h, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show (a i) (ι v) = 0 from hv i (mem_univ i), zero_mul, zero_smul]
  obtain ⟨s, -, hcard, e, he⟩ := exists_eval_basis_in univ (fun i => a i ∘ₗ ι) hker
  let p : M →ₗ[F] V := e.symm.toLinearMap ∘ₗ LinearMap.pi (fun i : s => a i)
  have hp : ∀ x, ∀ i ∈ s, a i (x - ι (p x)) = 0 := by
    intro x i hi
    have h1 := he (p x) ⟨i, hi⟩
    simp only [p, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.pi_apply] at h1
    rw [map_sub, sub_eq_zero]
    exact h1
  have hsum : ∀ x y, (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) x y =
      ∑ i ∈ univ \ s, ((a i ∘ₗ (LinearMap.id - ι ∘ₗ p)) x * b i y) • c i := by
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [h, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [hp x i hi, zero_mul, zero_smul]),
      add_zero]
  have hle := bilinearRank_le_of_sum (univ \ s) _ b c hsum
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact ⟨p, by omega⟩

/-- Substitution in the second argument. -/
theorem subst_second (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] N) (hι : ∀ v, f.flip (ι v) = 0 → v = 0) :
    ∃ q : N →ₗ[F] V,
      bilinearRank (f.compl₂ (LinearMap.id - ι ∘ₗ q)) + finrank F V ≤ bilinearRank f := by
  obtain ⟨q, hq⟩ := subst_first f.flip ι hι
  refine ⟨q, ?_⟩
  have e : (f.flip ∘ₗ (LinearMap.id - ι ∘ₗ q)).flip = f.compl₂ (LinearMap.id - ι ∘ₗ q) := by
    ext x y
    rfl
  rw [← e, bilinearRank_flip, ← bilinearRank_flip f]
  exact hq
end Generic2

/-- A product of two basis vectors of `StructAlg R T` whose structure constants vanish except at
`k₀`. -/
theorem structAlg_basis_mul {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (i j k0 : Fin d) (s : R) (h : ∀ k, T i j k = if k = k0 then s else 0) :
    (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) * Catalogue.StructAlg.basis j =
      s • Catalogue.StructAlg.basis k0 := by
  have hb : ∀ i k : Fin d, (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) k =
      if k = i then 1 else 0 := fun i k => by
    have := Catalogue.StructAlg.basis_repr (T := T) (Catalogue.StructAlg.basis i) k
    rw [Module.Basis.repr_self, Finsupp.single_apply] at this
    exact this.symm.trans (if_congr eq_comm rfl rfl)
  refine Catalogue.StructAlg.ext fun k => ?_
  rw [Catalogue.StructAlg.mul_apply, Catalogue.StructAlg.smul_apply]
  simp [hb, h]

section Truncated

open Catalogue TotalDegreeTruncatedPolynomialAlgebras Module

variable {r : ℕ} {K : Type*} [Field K]

/-- The degree of the basis monomial with index `a`. -/
def tdeg {d : ℕ} (a : Fin (totalDegreeMonomials r d).length) : ℕ :=
  ∑ l, (totalDegreeMonomials r d)[a] l

theorem tdm_append (r b e : ℕ) : totalDegreeMonomials r (b + e) =
    totalDegreeMonomials r b ++ ((List.range e).map ((b + 1) + ·)).flatMap (vecsOfSum r) := by
  unfold totalDegreeMonomials
  rw [show b + e + 1 = (b + 1) + e by omega, List.range_add, List.flatMap_append]

theorem tdm_length_le {b d : ℕ} (hbd : b ≤ d) :
    (totalDegreeMonomials r b).length ≤ (totalDegreeMonomials r d).length := by
  obtain ⟨e, rfl⟩ : ∃ e, d = b + e := ⟨d - b, by omega⟩
  rw [tdm_append r b e, List.length_append]
  omega

theorem tdeg_le {d : ℕ} (a : Fin (totalDegreeMonomials r d).length) : tdeg a ≤ d :=
  sum_monomial_le a

/-- The monomials after the first `|{α : |α| ≤ b}|` have degree above `b`. -/
theorem tdeg_high {d b : ℕ} (hbd : b ≤ d) (i : Fin (totalDegreeMonomials r d).length)
    (hi : (totalDegreeMonomials r b).length ≤ i) : b < tdeg i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = b + e := ⟨d - b, by omega⟩
  have h := tdm_append r b e
  have hmem : (totalDegreeMonomials r (b + e))[(i : ℕ)] ∈
      ((List.range e).map ((b + 1) + ·)).flatMap (vecsOfSum r) := by
    rw [List.getElem_of_eq h i.isLt, List.getElem_append_right hi]
    exact List.getElem_mem _
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hmem
  obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
  have := mem_vecsOfSum.mp hu
  unfold tdeg
  rw [Fin.getElem_fin]
  omega

theorem tb_apply {d : ℕ} (j k : Fin (totalDegreeMonomials r d).length) :
    (StructAlg.basis j : TotalDegreeTruncatedPolynomialAlgebras r d K) k = if k = j then 1 else 0 := by
  have := StructAlg.basis_repr (T := TotalDegreeTruncatedPolynomialAlgebras.tensor r d K)
    (StructAlg.basis j) k
  rw [Module.Basis.repr_self, Finsupp.single_apply] at this
  exact this.symm.trans (if_congr eq_comm rfl rfl)

/-- The elements whose coordinates vanish at every monomial of degree below `s`. -/
def HiS {d : ℕ} (s : ℕ) : Submodule K (TotalDegreeTruncatedPolynomialAlgebras r d K) where
  carrier := {x | ∀ k, tdeg k < s → x k = 0}
  add_mem' := fun {x y} hx hy k hk => by rw [StructAlg.add_apply, hx k hk, hy k hk, add_zero]
  zero_mem' := fun k _ => StructAlg.zero_apply k
  smul_mem' := fun c x hx k hk => by rw [StructAlg.smul_apply, hx k hk, mul_zero]

/-- Membership in `HiS s`. -/
def Hi {d : ℕ} (s : ℕ) (x : TotalDegreeTruncatedPolynomialAlgebras r d K) : Prop :=
  x ∈ HiS (K := K) s

theorem hi_mul {d s s' : ℕ} {x y : TotalDegreeTruncatedPolynomialAlgebras r d K} (hx : Hi s x)
    (hy : Hi s' y) : Hi (s + s') (x * y) := by
  show ∀ k, tdeg k < s + s' → (x * y) k = 0
  intro k hk
  rw [StructAlg.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : tdeg i < s
  · rw [show x i = 0 from hx i hi]; ring
  by_cases hj : tdeg j < s'
  · rw [show y j = 0 from hy j hj]; ring
  rw [tensor_eq]
  split_ifs with h
  · exfalso
    have : tdeg k = tdeg i + tdeg j := by
      show ∑ l, (totalDegreeMonomials r d)[k] l = ∑ l, (totalDegreeMonomials r d)[i] l +
        ∑ l, (totalDegreeMonomials r d)[j] l
      rw [← h]
      simp [Finset.sum_add_distrib]
    omega
  · ring

theorem hi_basis {d : ℕ} (i : Fin (totalDegreeMonomials r d).length) :
    Hi (tdeg i) (StructAlg.basis i : TotalDegreeTruncatedPolynomialAlgebras r d K) := by
  show ∀ k, tdeg k < tdeg i → _
  intro k hk
  rw [tb_apply]
  have : k ≠ i := fun e => by subst e; omega
  simp [this]

theorem hi_mono {d s s' : ℕ} {x : TotalDegreeTruncatedPolynomialAlgebras r d K} (h : Hi s x)
    (hs : s' ≤ s) : Hi s' x := fun k hk => h k (by omega)

theorem hi_zero_of_gt {d s : ℕ} {x : TotalDegreeTruncatedPolynomialAlgebras r d K} (h : Hi s x)
    (hs : d < s) : x = 0 :=
  StructAlg.ext fun k => by
    rw [show x k = 0 from h k (by have := tdeg_le k; omega), StructAlg.zero_apply]

theorem hi_mem {d s : ℕ} {x : TotalDegreeTruncatedPolynomialAlgebras r d K}
    {S : Submodule K (TotalDegreeTruncatedPolynomialAlgebras r d K)} (h : Hi s x)
    (hS : ∀ k, s ≤ tdeg k → StructAlg.basis k ∈ S) : x ∈ S := by
  rw [← (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r d K)).sum_repr x]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : tdeg k < s
  · rw [StructAlg.basis_repr, show x k = 0 from h k hk, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hS k (by omega))

theorem unit_mul_right {d : ℕ} (z : Fin (totalDegreeMonomials r d).length)
    (hz : (totalDegreeMonomials r d)[z] = 0) (x : TotalDegreeTruncatedPolynomialAlgebras r d K) :
    x * StructAlg.basis z = x := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply]
  simp only [tb_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    tensor_eq, hz, add_zero]
  rw [Finset.sum_eq_single k (fun i _ hi => by
    split_ifs with hc
    · exact absurd (monomial_injective r d hc) hi
    · simp) (by simp)]
  simp

theorem unit_mul_left {d : ℕ} (z : Fin (totalDegreeMonomials r d).length)
    (hz : (totalDegreeMonomials r d)[z] = 0) (x : TotalDegreeTruncatedPolynomialAlgebras r d K) :
    StructAlg.basis z * x = x := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply, Finset.sum_comm]
  simp only [tb_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, tensor_eq, hz, zero_add]
  rw [Finset.sum_eq_single k (fun i _ hi => by
    split_ifs with hc
    · exact absurd (monomial_injective r d hc) hi
    · simp) (by simp)]
  simp

theorem exists_split (m : Fin r → ℕ) (s : ℕ) (hs : s ≤ ∑ l, m l) :
    ∃ m1 : Fin r → ℕ, m1 ≤ m ∧ ∑ l, m1 l = s := by
  induction s with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ s ih =>
    obtain ⟨m1, hle, hsum⟩ := ih (by omega)
    have hex : ∃ l, m1 l < m l := by
      by_contra hc
      have h1 : ∀ l, m l ≤ m1 l := fun l => not_lt.mp (fun h => hc ⟨l, h⟩)
      have : ∑ l, m l ≤ ∑ l, m1 l := Finset.sum_le_sum fun l _ => h1 l
      omega
    obtain ⟨l, hl⟩ := hex
    refine ⟨m1 + Pi.single l 1, fun l' => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs with h
      · subst h; omega
      · simpa using hle l'
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hsum]
      simp [Finset.sum_pi_single']

/-- If for all monomials `x^α`, `x^β` some `(x^α - X)(x^β - Y)` with `X` of degree above `b` and
`Y` of degree above `a` lies in `S`, then `S` is everything: by downward induction on the degree,
every monomial `x^γ` is `x^α x^β` with `|α| = min(|γ|, b)`, up to terms of higher degree. -/
theorem span_top (a b : ℕ) {K : Type*} [Field K]
    (S : Submodule K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K))
    (hS : ∀ i j : Fin (totalDegreeMonomials r (b + a)).length, ∃ X Y, Hi (b + 1) X ∧
      Hi (a + 1) Y ∧ (StructAlg.basis i - X) * (StructAlg.basis j - Y) ∈ S) : S = ⊤ := by
  classical
  let e : Fin (totalDegreeMonomials r (b + a)).length → TotalDegreeTruncatedPolynomialAlgebras r (b + a) K :=
    fun i => StructAlg.basis i
  have key : ∀ n, ∀ c : Fin (totalDegreeMonomials r (b + a)).length, b + a + 1 - n ≤ tdeg c →
      e c ∈ S := by
    intro n
    induction n with
    | zero => intro c hc; exfalso; have := tdeg_le c; omega
    | succ n ih =>
      intro c hc
      by_cases hc' : b + a + 1 - n ≤ tdeg c
      · exact ih c hc'
      have hn : n ≤ b + a := by omega
      have ht : tdeg c = b + a - n := by omega
      set t := tdeg c with htdef
      have hct : ∑ l, (totalDegreeMonomials r (b + a))[c] l = t := by rw [htdef]; rfl
      obtain ⟨m1, hm1, hs1⟩ := exists_split (totalDegreeMonomials r (b + a))[c] (min t b) (by
        rw [hct]; exact min_le_left _ _)
      have hsum2 : ∑ l, ((totalDegreeMonomials r (b + a))[c] - m1) l = t - min t b := by
        have : ∑ l, ((totalDegreeMonomials r (b + a))[c] - m1) l + ∑ l, m1 l =
            ∑ l, (totalDegreeMonomials r (b + a))[c] l := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by
            simp only [Pi.sub_apply]
            have : m1 l ≤ (totalDegreeMonomials r (b + a))[c] l := hm1 l
            omega
        omega
      obtain ⟨i, hi⟩ := exists_monomial (r := r) (d := b + a) (u := m1) (by
        rw [hs1]; have := tdeg_le c; omega)
      obtain ⟨j, hj⟩ := exists_monomial (r := r) (d := b + a)
        (u := (totalDegreeMonomials r (b + a))[c] - m1) (by rw [hsum2]; have := tdeg_le c; omega)
      have hdi : tdeg i = min t b := by
        show ∑ l, (totalDegreeMonomials r (b + a))[i] l = _
        rw [hi, hs1]
      have hdj : tdeg j = t - min t b := by
        show ∑ l, (totalDegreeMonomials r (b + a))[j] l = _
        rw [hj, hsum2]
      have hprod : e i * e j = e c := by
        have hT : ∀ k, TotalDegreeTruncatedPolynomialAlgebras.tensor r (b + a) K i j k =
            if k = c then 1 else 0 := fun k => by
          rw [tensor_eq]
          have : ((totalDegreeMonomials r (b + a))[i] + (totalDegreeMonomials r (b + a))[j] =
              (totalDegreeMonomials r (b + a))[k]) ↔ k = c := by
            rw [hi, hj]
            constructor
            · intro hk
              apply monomial_injective r (b + a)
              show (totalDegreeMonomials r (b + a))[k] = (totalDegreeMonomials r (b + a))[c]
              rw [← hk]
              funext l
              simp only [Pi.add_apply, Pi.sub_apply]
              have : m1 l ≤ (totalDegreeMonomials r (b + a))[c] l := hm1 l
              omega
            · intro hk
              rw [hk]
              funext l
              simp only [Pi.add_apply, Pi.sub_apply]
              have : m1 l ≤ (totalDegreeMonomials r (b + a))[c] l := hm1 l
              omega
          exact if_congr this rfl rfl
        have h1 := structAlg_basis_mul (T := TotalDegreeTruncatedPolynomialAlgebras.tensor r (b + a) K)
          i j c 1 hT
        rw [one_smul] at h1
        exact h1
      obtain ⟨X, Y, hX, hY, hXY⟩ := hS i j
      change (e i - X) * (e j - Y) ∈ S at hXY
      have hrest : Hi (t + 1) ((e i - X) * (e j - Y) - e c) := by
        rw [sub_mul, mul_sub, mul_sub, hprod]
        have h1 : Hi (t + 1) (e i * Y) :=
          hi_mono (hi_mul (hi_basis i) hY) (by rw [hdi]; omega)
        have h2 : Hi (t + 1) (X * e j) :=
          hi_mono (hi_mul hX (hi_basis j)) (by rw [hdj]; omega)
        have h3 : Hi (t + 1) (X * Y) :=
          hi_mono (hi_mul hX hY) (by omega)
        have : e c - e i * Y - (X * e j - X * Y) -
            e c = -(e i * Y) - X * e j + X * Y := by
          abel
        rw [this]
        exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ h1) h2) h3
      have hmem : (e i - X) * (e j - Y) - e c ∈ S := hi_mem hrest (fun k hk => ih k (by omega))
      have := S.sub_mem hXY hmem
      simpa using this
  rw [eq_top_iff]
  intro x _
  rw [← (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K)).sum_repr x]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (key (b + a + 1) c (by omega))

/-- The substitution bound: kill the monomials of degree above `b` in the first factor and above
`a` in the second; the remaining products still give every monomial of degree at most `a + b`. -/
theorem trunc_lower' (r a b : ℕ) (K : Type*) [Field K] :
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r (b + a)).length ≤
      bilinearRank (totalDegreeTruncatedPolynomialMultiplication r (b + a) K) := by
  classical
  have hLb : (totalDegreeMonomials r b).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  have hLa : (totalDegreeMonomials r a).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  set L := (totalDegreeMonomials r (b + a)).length with hL
  set Lb := (totalDegreeMonomials r b).length with hLbdef
  set La := (totalDegreeMonomials r a).length with hLadef
  let f := totalDegreeTruncatedPolynomialMultiplication r (b + a) K
  let e : Fin L → TotalDegreeTruncatedPolynomialAlgebras r (b + a) K := fun i => StructAlg.basis i
  have he : ∀ i k, e i k = if k = i then 1 else 0 := fun i k => tb_apply i k
  obtain ⟨z, hz⟩ := exists_monomial (r := r) (d := b + a) (u := 0) (by simp)
  let ιx : (Fin (L - Lb) → K) →ₗ[K] TotalDegreeTruncatedPolynomialAlgebras r (b + a) K :=
    Fintype.linearCombination K (fun j => e ⟨Lb + j, by omega⟩)
  let ιy : (Fin (L - La) → K) →ₗ[K] TotalDegreeTruncatedPolynomialAlgebras r (b + a) K :=
    Fintype.linearCombination K (fun j => e ⟨La + j, by omega⟩)
  have hli : ∀ (n M : ℕ) (hM : M + n ≤ L),
      LinearIndependent K (fun j : Fin n => e ⟨M + j, by omega⟩) := fun n M hM =>
    (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K)).linearIndependent.comp
      (fun j : Fin n => (⟨M + j, by omega⟩ : Fin L)) (fun j j' h => by
        have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega))
  have hix : ∀ v, Hi (b + 1) (ιx v) := fun v => by
    simp only [ιx, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hiy : ∀ w, Hi (a + 1) (ιy w) := fun w => by
    simp only [ιy, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hιx : ∀ v, f (ιx v) = 0 → v = 0 := by
    intro v hv
    have h1 : ιx v = 0 := by
      have := congrArg (fun φ => φ (e z)) hv
      simpa [f, totalDegreeTruncatedPolynomialMultiplication, LinearMap.mul_apply', e,
        unit_mul_right z hz] using this
    funext j
    exact (Fintype.linearIndependent_iff.mp (hli _ Lb (by omega))) v h1 j
  obtain ⟨p, hp⟩ := TotalDegreeTruncatedPolynomialAlgebras.R003593.subst_first f ιx hιx
  let g := f ∘ₗ (LinearMap.id - ιx ∘ₗ p)
  have hg : ∀ x y, g x y = (x - ιx (p x)) * y := fun x y => rfl
  have hιy : ∀ w, g.flip (ιy w) = 0 → w = 0 := by
    intro w hw
    have h1 : ιy w = 0 := by
      have := congrArg (fun φ => φ (e z)) hw
      simp only [LinearMap.flip_apply, hg, sub_mul, LinearMap.zero_apply] at this
      have h0 : ιx (p (e z)) * ιy w = 0 := hi_zero_of_gt (hi_mul (hix _) (hiy _)) (by omega)
      rwa [h0, sub_zero, unit_mul_left z hz] at this
    funext j
    exact (Fintype.linearIndependent_iff.mp (hli _ La (by omega))) w h1 j
  obtain ⟨q, hq⟩ := TotalDegreeTruncatedPolynomialAlgebras.R003593.subst_second g ιy hιy
  let h := g.compl₂ (LinearMap.id - ιy ∘ₗ q)
  let S := Submodule.span K (Set.range fun xy : TotalDegreeTruncatedPolynomialAlgebras r (b + a) K ×
    TotalDegreeTruncatedPolynomialAlgebras r (b + a) K => h xy.1 xy.2)
  have hall : S = ⊤ := span_top a b S fun i j =>
    ⟨ιx (p (e i)), ιy (q (e j)), hix _, hiy _, Submodule.subset_span ⟨(e i, e j), rfl⟩⟩
  have hrk := finrank_span_values_le_bilinearRank h
  have hS : Submodule.span K (Set.range fun xy : TotalDegreeTruncatedPolynomialAlgebras r (b + a) K ×
      TotalDegreeTruncatedPolynomialAlgebras r (b + a) K => h xy.1 xy.2) = ⊤ := hall
  rw [hS, finrank_top, Module.finrank_eq_card_basis
    (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K)),
    Fintype.card_fin] at hrk
  rw [Module.finrank_fin_fun] at hp hq
  have e1 : bilinearRank g = bilinearRank (f ∘ₗ (LinearMap.id - ιx ∘ₗ p)) := rfl
  have e2 : bilinearRank h = bilinearRank (g.compl₂ (LinearMap.id - ιy ∘ₗ q)) := rfl
  have e3 : bilinearRank f =
      bilinearRank (totalDegreeTruncatedPolynomialMultiplication r (b + a) K) := rfl
  omega

theorem trunc_lower (r a b d : ℕ) (hd : b + a = d) (K : Type*) [Field K] :
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r d).length ≤
      bilinearRank (totalDegreeTruncatedPolynomialMultiplication r d K) := by
  subst hd
  exact trunc_lower' r a b K

/-- The same bound for quadratic algorithms. Kill products on a subspace `L` with
`L ⊕ (X_high × Y_high)` everything; every surviving product vanishes on `L ∩ (X_high × Y_high)`,
which the polar identity and the unit force to be `0`. The surviving products span the polar values
`(x^α - X)(x^β - Y)` of points of `L`, which give everything. -/
theorem quad_trunc_lower' (r a b : ℕ) (K : Type*) [Field K] (ℓ : ℕ)
    (hq : QuadraticAlgorithmWithin (totalDegreeTruncatedPolynomialMultiplication r (b + a) K) ℓ) :
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r (b + a)).length ≤ ℓ := by
  classical
  have hLb : (totalDegreeMonomials r b).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  have hLa : (totalDegreeMonomials r a).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  set L := (totalDegreeMonomials r (b + a)).length with hL
  set Lb := (totalDegreeMonomials r b).length with hLbdef
  set La := (totalDegreeMonomials r a).length with hLadef
  let A := TotalDegreeTruncatedPolynomialAlgebras r (b + a) K
  let e : Fin L → A := fun i => StructAlg.basis i
  obtain ⟨z, hz⟩ := exists_monomial (r := r) (d := b + a) (u := 0) (by simp)
  let ιx : (Fin (L - Lb) → K) →ₗ[K] A := Fintype.linearCombination K (fun j => e ⟨Lb + j, by omega⟩)
  let ιy : (Fin (L - La) → K) →ₗ[K] A := Fintype.linearCombination K (fun j => e ⟨La + j, by omega⟩)
  have hli : ∀ (n M : ℕ) (hM : M + n ≤ L),
      LinearIndependent K (fun j : Fin n => e ⟨M + j, by omega⟩) := fun n M hM =>
    (StructAlg.basis : Basis _ K A).linearIndependent.comp
      (fun j : Fin n => (⟨M + j, by omega⟩ : Fin L)) (fun j j' h => by
        have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega))
  have hix : ∀ x ∈ LinearMap.range ιx, Hi (b + 1) x := by
    rintro _ ⟨v, rfl⟩
    simp only [ιx, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hiy : ∀ y ∈ LinearMap.range ιy, Hi (a + 1) y := by
    rintro _ ⟨w, rfl⟩
    simp only [ιy, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hinjx : Function.Injective ιx := fun v v' h => by
    have := (Fintype.linearIndependent_iff.mp (hli _ Lb (by omega))) (v - v') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h)
    funext j; exact sub_eq_zero.mp (this j)
  have hinjy : Function.Injective ιy := fun v v' h => by
    have := (Fintype.linearIndependent_iff.mp (hli _ La (by omega))) (v - v') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h)
    funext j; exact sub_eq_zero.mp (this j)
  have hzero2 : ∀ x y : A, Hi (b + 1) x → Hi (a + 1) y → x * y = 0 := fun x y hx hy =>
    hi_zero_of_gt (hi_mul hx hy) (by omega)
  obtain ⟨u, v, c, hc⟩ := hq
  have hpol := polar_of_quadraticAlgorithm hc
  let J : Submodule K (A × A) := (LinearMap.range ιx).prod (LinearMap.range ιy)
  obtain ⟨Ls, Ks, -, -, hkill, hsup, hdim, hstuck⟩ := exists_kill u v Finset.univ J ⊤
  rw [top_inf_eq] at hsup
  have hpz : ∀ w ∈ Ls ⊓ J, ∀ w' ∈ Ls, w.1 * w'.2 + w'.1 * w.2 = 0 := by
    intro w hw w' hw'
    have he := hpol w w'
    simp only [totalDegreeTruncatedPolynomialMultiplication, LinearMap.mul_apply'] at he
    rw [he]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases htK : t ∈ Ks
    · rcases hkill t htK with h0 | h0
      · rw [h0 w (Submodule.mem_inf.mp hw).1, h0 w' hw', zero_mul, zero_mul, add_zero, zero_smul]
      · rw [h0 w (Submodule.mem_inf.mp hw).1, h0 w' hw', mul_zero, mul_zero, add_zero, zero_smul]
    · obtain ⟨h1, h2⟩ := hstuck t (Finset.mem_univ t) htK w hw
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  have hmem : ∀ p : A × A, p ∈ Ls ⊔ J := fun p => by rw [hsup]; exact Submodule.mem_top
  have hbot : Ls ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp (Submodule.mem_inf.mp hw).2
    obtain ⟨l₁, hl₁, j₁, hj₁, h₁⟩ := Submodule.mem_sup.mp (hmem ((0 : A), e z))
    obtain ⟨l₂, hl₂, j₂, hj₂, h₂⟩ := Submodule.mem_sup.mp (hmem (e z, (0 : A)))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp hj₁
    obtain ⟨hc', hd⟩ := Submodule.mem_prod.mp hj₂
    have e₁ := hpz w hw l₁ hl₁
    have e₂ := hpz w hw l₂ hl₂
    rw [eq_sub_of_add_eq h₁] at e₁
    rw [eq_sub_of_add_eq h₂] at e₂
    simp only [Prod.fst_sub, Prod.snd_sub] at e₁ e₂
    have k1 : w.1 = w.1 * j₁.2 + j₁.1 * w.2 := by
      have : w.1 * (e z - j₁.2) + (0 - j₁.1) * w.2 = 0 := e₁
      rw [mul_sub, zero_sub, neg_mul, unit_mul_right z hz] at this
      rw [← sub_eq_zero, ← this]; abel
    have k2 : w.2 = j₂.1 * w.2 + w.1 * j₂.2 := by
      have : w.1 * (0 - j₂.2) + (e z - j₂.1) * w.2 = 0 := e₂
      rw [sub_mul, zero_sub, mul_neg, unit_mul_left z hz] at this
      rw [← sub_eq_zero, ← this]; abel
    have hx' := hix _ hx
    have hy' := hiy _ hy
    rw [hzero2 _ _ hx' (hiy _ hb), hzero2 _ _ (hix _ ha) hy', add_zero] at k1
    rw [hzero2 _ _ (hix _ hc') hy', hzero2 _ _ hx' (hiy _ hd), add_zero] at k2
    exact Prod.ext k1 k2
  have hJ : finrank K J = (L - Lb) + (L - La) := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
      LinearMap.finrank_range_of_inj hinjx, LinearMap.finrank_range_of_inj hinjy,
      Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hcard : Ks.card = (L - Lb) + (L - La) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Ls J
    rw [hsup, hbot, finrank_bot, finrank_top] at h
    rw [finrank_top] at hdim
    have h2 : Ks.card = finrank K J := by
      rw [add_zero] at h
      rw [h] at hdim
      exact Nat.add_left_cancel hdim
    rw [h2, hJ]
  obtain ⟨σ, hσ⟩ := exists_retraction_of_sup_eq_top Ls J hsup
  let S := Submodule.span K ((Finset.univ \ Ks).image c : Set A)
  have hspan : S = ⊤ := span_top a b S fun i j => by
    obtain ⟨hl1, hj1⟩ := hσ (e i, 0)
    obtain ⟨hl2, hj2⟩ := hσ (0, e j)
    obtain ⟨hx1, hy1⟩ := Submodule.mem_prod.mp hj1
    obtain ⟨hx2, hy2⟩ := Submodule.mem_prod.mp hj2
    refine ⟨((e i, 0) - σ (e i, 0)).1, ((0, e j) - σ (0, e j)).2, hix _ hx1, hiy _ hy2, ?_⟩
    have hval := hpol (σ (e i, 0)) (σ (0, e j))
    simp only [totalDegreeTruncatedPolynomialMultiplication, LinearMap.mul_apply'] at hval
    have hS : (σ (e i, 0)).1 * (σ (0, e j)).2 + (σ (0, e j)).1 * (σ (e i, 0)).2 ∈ S := by
      rw [hval, ← Finset.sum_sdiff (Finset.subset_univ Ks)]
      rw [Finset.sum_eq_zero (s := Ks) (fun t ht => by
        rcases hkill t ht with h0 | h0
        · rw [h0 _ hl1, h0 _ hl2, zero_mul, zero_mul, add_zero, zero_smul]
        · rw [h0 _ hl1, h0 _ hl2, mul_zero, mul_zero, add_zero, zero_smul]), add_zero]
      refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [Finset.coe_image]
      exact ⟨t, ht, rfl⟩
    have hrest : (σ (0, e j)).1 * (σ (e i, 0)).2 = 0 := by
      have h1 : (σ (0, e j)).1 = -((0, e j) - σ (0, e j)).1 := by simp
      have h2 : (σ (e i, 0)).2 = -((e i, 0) - σ (e i, 0)).2 := by simp
      rw [h1, h2, neg_mul, mul_neg, neg_neg]
      exact hzero2 _ _ (hix _ hx2) (hiy _ hy1)
    rw [hrest, add_zero] at hS
    have h3 : (σ (e i, 0)).1 = StructAlg.basis i - ((e i, 0) - σ (e i, 0)).1 := by simp [e]
    have h4 : (σ (0, e j)).2 = StructAlg.basis j - ((0, e j) - σ (0, e j)).2 := by simp [e]
    rw [h3, h4] at hS
    exact hS
  have hfin : finrank K S ≤ ℓ - Ks.card := by
    have := finrank_span_finset_le_card (R := K) ((Finset.univ \ Ks).image c)
    have h2 := Finset.card_image_le (s := Finset.univ \ Ks) (f := c)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact this.trans h2
  rw [hspan, finrank_top, Module.finrank_eq_card_basis (StructAlg.basis : Basis _ K A),
    Fintype.card_fin] at hfin
  have hKle : Ks.card ≤ ℓ := (Finset.card_le_univ Ks).trans (by simp)
  omega

theorem quad_trunc_lower (r a b d : ℕ) (hd : b + a = d) (K : Type*) [Field K] :
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r d).length ≤
      StraightLine.multiplicativeComplexity
        (bilinearPolynomials (totalDegreeTruncatedPolynomialMultiplication r d K)) := by
  subst hd
  exact le_multiplicativeComplexity_of_forall _ fun ℓ hℓ => quad_trunc_lower' r a b K ℓ hℓ

end Truncated

theorem core3590_rank (d a b : ℕ) (hab : b + a = d) (R : Type) [Field R] :
    (3 : ℚ) * ((d : ℚ) + 2) * ((d : ℚ) + 1) / 2 - ((a : ℚ) + 2) * ((a : ℚ) + 1) / 2 -
      ((b : ℚ) + 2) * ((b : ℚ) + 1) / 2 ≤
      ((OpenTanuki.bilinearRank (Catalogue.totalDegreeTruncatedPolynomialMultiplication 2 d R) : ℕ) : ℚ) := by
  have hl := trunc_lower 2 a b d hab R
  generalize OpenTanuki.bilinearRank (Catalogue.totalDegreeTruncatedPolynomialMultiplication 2 d R) = B at hl ⊢
  have hLb := tdm_length_le (r := 2) (show b ≤ d by omega)
  have hLa := tdm_length_le (r := 2) (show a ≤ d by omega)
  simp only [OpenTanuki.Phase1.length_totalDegreeMonomials_choose] at hl hLb hLa
  have hq : ((((2 + d).choose 2 - (2 + b).choose 2) + ((2 + d).choose 2 - (2 + a).choose 2) +
      (2 + d).choose 2 : ℕ) : ℚ) ≤ ((B : ℕ) : ℚ) := by exact_mod_cast hl
  push_cast [Nat.cast_sub hLb, Nat.cast_sub hLa] at hq
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two] at hq
  push_cast at hq
  have hd' : (d : ℚ) = (b : ℚ) + (a : ℚ) := by exact_mod_cast hab.symm
  rw [hd'] at hq ⊢
  linarith

theorem core3593 (d a b : ℕ) (hab : b + a = d) (R : Type) [Field R] :
    (3 : ℚ) * ((d : ℚ) + 2) * ((d : ℚ) + 1) / 2 - ((a : ℚ) + 2) * ((a : ℚ) + 1) / 2 -
      ((b : ℚ) + 2) * ((b : ℚ) + 1) / 2 ≤
      ((OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials
        (Catalogue.totalDegreeTruncatedPolynomialMultiplication 2 d R)) : ℕ) : ℚ) := by
  have hl := quad_trunc_lower 2 a b d hab R
  generalize OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials
    (Catalogue.totalDegreeTruncatedPolynomialMultiplication 2 d R)) = B at hl ⊢
  have hLb := tdm_length_le (r := 2) (show b ≤ d by omega)
  have hLa := tdm_length_le (r := 2) (show a ≤ d by omega)
  simp only [OpenTanuki.Phase1.length_totalDegreeMonomials_choose] at hl hLb hLa
  have hq : ((((2 + d).choose 2 - (2 + b).choose 2) + ((2 + d).choose 2 - (2 + a).choose 2) +
      (2 + d).choose 2 : ℕ) : ℚ) ≤ ((B : ℕ) : ℚ) := by exact_mod_cast hl
  push_cast [Nat.cast_sub hLb, Nat.cast_sub hLa] at hq
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two] at hq
  push_cast at hq
  have hd' : (d : ℚ) = (b : ℚ) + (a : ℚ) := by exact_mod_cast hab.symm
  rw [hd'] at hq ⊢
  linarith

theorem main (d : ℕ) (R : Type) [Field R] (h_d : 3 ≤ d) :
    ((((((3 : ℚ) * ((d : ℚ) + (2 : ℚ))) * ((d : ℚ) + (1 : ℚ))) / (2 : ℚ)) - (((((⌈((d : ℚ) / (2 : ℚ))⌉ : ℤ) : ℚ) + (2 : ℚ)) * (((⌈((d : ℚ) / (2 : ℚ))⌉ : ℤ) : ℚ) + (1 : ℚ))) / (2 : ℚ))) - (((((⌊((d : ℚ) / (2 : ℚ))⌋ : ℤ) : ℚ) + (2 : ℚ)) * (((⌊((d : ℚ) / (2 : ℚ))⌋ : ℤ) : ℚ) + (1 : ℚ))) / (2 : ℚ))) ≤ ((OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.totalDegreeTruncatedPolynomialMultiplication 2 d R)) : ℕ) : ℚ) := by

  have _ := h_d
  obtain ⟨m, hm⟩ := Nat.even_or_odd' d
  rcases hm with hm | hm
  · have hc : ⌈((d : ℚ) / (2 : ℚ))⌉ = ((m : ℕ) : ℤ) := by
      rw [hm, show ((2 * m : ℕ) : ℚ) / 2 = ((m : ℕ) : ℚ) by push_cast; ring, Int.ceil_natCast]
    have hf : ⌊((d : ℚ) / (2 : ℚ))⌋ = ((m : ℕ) : ℤ) := by
      rw [hm, show ((2 * m : ℕ) : ℚ) / 2 = ((m : ℕ) : ℚ) by push_cast; ring, Int.floor_natCast]
    rw [hc, hf]
    have := core3593 d m m (by omega) R
    push_cast at this ⊢
    linarith
  · have hc : ⌈((d : ℚ) / (2 : ℚ))⌉ = ((m + 1 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff, hm]
      push_cast
      constructor <;> linarith
    have hf : ⌊((d : ℚ) / (2 : ℚ))⌋ = ((m : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff, hm]
      push_cast
      constructor <;> linarith
    rw [hc, hf]
    have := core3593 d (m + 1) m (by omega) R
    push_cast at this ⊢
    linarith

end TotalDegreeTruncatedPolynomialAlgebras.R003593