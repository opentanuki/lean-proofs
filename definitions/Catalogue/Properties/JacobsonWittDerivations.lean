import Catalogue.JacobsonWittAlgebras
import Catalogue.Properties.Families.ModularLieAlgebras
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing

/-! The Jacobson-Witt algebras `W(n; 1)` are Lie algebras, and simple for `p ≥ 3` (record O000215).

Let `O := F[x_1, …, x_n]/(x_1^p, …, x_n^p)` over a field `F` of characteristic `p`, with the basis
of monomials `x^δ`, `δ ∈ {0, …, p - 1}^n`. The basis element `x^α ∂_i` of `W(n; 1)` acts on `O` by
`x^α ∂_i(x^δ) = δ_i x^{α + δ - ε_i}`, the monomials with an exponent `p` or more read as zero; the
coefficient of `x^γ` is `coef F i α δ γ`.

* Composing two such actions on a monomial gives the coefficient
  `δ_j (β_i + δ_i - [i = j])` of `x^{α + β + δ - ε_i - ε_j}`, in characteristic `p`
  (`sum_coef_comp`), and the structure constants of the bracket give `β_i δ_j - α_j δ_i`
  (`sum_coef_bracket`, `basis_identity`). So the matrices `M x` of the action satisfy
  `M (x y) = M x M y - M y M x` (`M_mul`), and `M` is injective, since `x^α ∂_l` sends `x_l` to
  `x^α` (`M_injective`); the Jacobi identity of commutators of matrices then gives the Jacobi
  identity of `W(n; 1)` (`isLie`).
* For `p ≥ 3` a nonzero ideal contains, after brackets with the `∂_k`, a nonzero combination of the
  `∂_i` (`exists_deg0`), hence every `∂_j` (`partial_mem`), hence every `x^α ∂_i`: by
  `[∂_k, x^{α + ε_k} ∂_i] = (α_k + 1) x^α ∂_i` when some `α_k ≤ p - 2`, and by
  `[x_i ∂_i, x^τ ∂_i] = (p - 2) x^τ ∂_i` for the top monomial `τ` (`basis_mem`). With
  `[∂_k, x_k ∂_k] = ∂_k` this makes `W(n; 1)` simple for `n ≥ 1` (`isSimpleLie`). -/

namespace Catalogue.Properties.JacobsonWittDerivations

open OpenTanuki Properties JacobsonWittAlgebras Finset

/-! ### The coefficients of `x^α ∂_i` on monomials -/

section Coef

variable {n : ℕ}

/-- The coordinate `s` of the unit vector `ε_i`. -/
def ε (i s : Fin n) : ℕ := if s = i then 1 else 0

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^γ` in `x^α ∂_i(x^δ)`: `δ_i` when `δ_i ≥ 1` and `γ + ε_i = α + δ`, and
zero otherwise. -/
def coef (i : Fin n) (α δ γ : Fin n → ℕ) : R :=
  if 1 ≤ δ i ∧ ∀ s, γ s + ε i s = α s + δ s then (δ i : R) else 0

theorem part_eq (i j l : ℕ) (hi : i < n) (α β γ : Fin n → ℕ) :
    part n R i j l α β γ = if l = j then coef R ⟨i, hi⟩ α β γ else 0 := by
  unfold part coef ε
  by_cases hl : l = j
  · have hsum : (∑ t : Fin n, if (t : ℕ) = i then β t else 0) = β ⟨i, hi⟩ := by
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => by
        simp only [show ¬ ((b : ℕ) = i) from fun h => hb (Fin.ext h), ite_false]) (by simp)]
      simp
    have hex : (∃ t : Fin n, (t : ℕ) = i ∧ 1 ≤ β t ∧
        ∀ s : Fin n, γ s + (if (s : ℕ) = i then 1 else 0) = α s + β s) ↔
        (1 ≤ β ⟨i, hi⟩ ∧ ∀ s, γ s + (if s = ⟨i, hi⟩ then 1 else 0) = α s + β s) := by
      have e : ∀ s : Fin n, (s = ⟨i, hi⟩) ↔ ((s : ℕ) = i) := fun s => Fin.ext_iff
      constructor
      · rintro ⟨t, ht, h1, h2⟩
        obtain rfl : t = ⟨i, hi⟩ := Fin.ext ht
        exact ⟨h1, fun s => by simpa only [e] using h2 s⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨i, hi⟩, rfl, h1, fun s => by simpa only [e] using h2 s⟩
    simp only [hl, true_and, ite_true, hsum]
    exact if_congr hex rfl rfl
  · simp [hl]

end Coef

/-! ### The basis indices -/

section Index

variable (n p : ℕ) [hp : Fact p.Prime]

theorem pow_pos' : 0 < p ^ n := pow_pos hp.out.pos n

/-- The index `i` of the basis element `x^α ∂_i` at the index `a`. -/
def D (a : Fin (n * p ^ n)) : Fin n :=
  ⟨a / p ^ n, (Nat.div_lt_iff_lt_mul (pow_pos' n p)).2 a.2⟩

/-- The exponent vector `α` of the basis element `x^α ∂_i` at the index `a`. -/
def Ex (a : Fin (n * p ^ n)) : Fin n → ℕ := expo n p a

/-- The exponent vector of the monomial with index `t`. -/
def dv (t : ℕ) : Fin n → ℕ := digitsVec p n t

/-- The index of `x^α ∂_i` for `i < n` and the index `t` of `x^α`. -/
def e : Fin n × Fin (p ^ n) ≃ Fin (n * p ^ n) := finProdFinEquiv

variable {n p}

theorem D_e (i : Fin n) (t : Fin (p ^ n)) : D n p (e n p (i, t)) = i := by
  have ht := t.2
  ext
  simp only [D, e, finProdFinEquiv_apply_val]
  rw [Nat.add_mul_div_left _ _ (pow_pos' n p), Nat.div_eq_of_lt ht, zero_add]

omit hp in
theorem Ex_e (i : Fin n) (t : Fin (p ^ n)) : Ex n p (e n p (i, t)) = dv n p t := by
  have ht := t.2
  simp only [Ex, expo, dv, e, finProdFinEquiv_apply_val]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem der_eq (a : Fin (n * p ^ n)) : der n p a = (D n p a : ℕ) := rfl

/-- A vector of exponents below `p`. -/
def Valid (p : ℕ) (v : Fin n → ℕ) : Prop := ∀ s, v s < p

theorem dv_valid (t : ℕ) : Valid p (dv n p t) := digitsVec_lt hp.out.pos n t

omit hp in
theorem dv_injective {t t' : Fin (p ^ n)} (h : dv n p t = dv n p t') : t = t' :=
  Fin.ext (digitsVec_injective n t.2 t'.2 h)

omit hp in
theorem exists_dv {v : Fin n → ℕ} (hv : Valid p v) : ∃ t : Fin (p ^ n), dv n p t = v := by
  obtain ⟨t, ht, h⟩ := exists_digitsVec_eq (b := p) n v hv
  exact ⟨⟨t, ht⟩, h⟩

/-- A sum over the monomials of terms supported at the exponent vector `v`. -/
theorem sum_dv {M : Type*} [AddCommMonoid M] (f : (Fin n → ℕ) → M) (v : Fin n → ℕ)
    [Decidable (Valid p v)] :
    ∑ t : Fin (p ^ n), (if dv n p t = v then f (dv n p t) else 0) =
      if Valid p v then f v else 0 := by
  split_ifs with hv
  · obtain ⟨t₀, ht₀⟩ := exists_dv (n := n) hv
    rw [Finset.sum_eq_single t₀ (fun t _ ht => by
      rw [ite_eq_right (fun h => ht (dv_injective (h.trans ht₀.symm)))]) (by simp), ite_eq_left ht₀,
      ht₀]
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h : dv n p t = v) => hv (h ▸ dv_valid t)

omit hp in
/-- A sum over the basis indices, as a double sum over `i` and the monomials. -/
theorem sum_e {M : Type*} [AddCommMonoid M] (f : Fin (n * p ^ n) → M) :
    ∑ a, f a = ∑ i : Fin n, ∑ t : Fin (p ^ n), f (e n p (i, t)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (e n p)]

end Index

/-! ### Composing two derivations on a monomial -/

section Core

variable {n p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]

/-- The unique exponent vector `μ` with `μ + ε_j = β + δ`, when `δ_j ≥ 1`. -/
def shift (j : Fin n) (β δ : Fin n → ℕ) : Fin n → ℕ := fun s => β s + δ s - ε j s

theorem coef_mul_eq_ite (j : Fin n) (β δ μ : Fin n → ℕ) (X : F) :
    coef F j β δ μ * X = if μ = shift j β δ then coef F j β δ μ * X else 0 := by
  split_ifs with h
  · rfl
  · unfold coef
    rw [ite_eq_right (fun hc => h (funext fun s => ?_)), zero_mul]
    have := hc.2 s
    unfold shift ε at *
    split_ifs at * <;> omega

/-- Composing `x^β ∂_j` and then `x^α ∂_i` on `x^δ`: the coefficient of `x^γ` in
`x^α ∂_i(x^β ∂_j(x^δ))` is `δ_j (β_i + δ_i - [i = j])` when `γ + ε_i + ε_j = α + β + δ`, in
characteristic `p`. -/
theorem sum_coef_comp [CharP F p] (i j : Fin n) (α β δ γ : Fin n → ℕ) (hγ : Valid p γ) :
    ∑ t : Fin (p ^ n), coef F j β δ (dv n p t) * coef F i α (dv n p t) γ =
      if ∀ s, γ s + ε i s + ε j s = α s + β s + δ s then
        ((δ j * (β i + δ i - ε j i) : ℕ) : F) else 0 := by
  classical
  have h1 : ∀ t : Fin (p ^ n), coef F j β δ (dv n p t) * coef F i α (dv n p t) γ =
      if dv n p t = shift j β δ then coef F j β δ (dv n p t) * coef F i α (dv n p t) γ else 0 :=
    fun t => coef_mul_eq_ite j β δ _ _
  rw [Finset.sum_congr rfl fun t _ => h1 t,
    sum_dv (fun μ => coef F j β δ μ * coef F i α μ γ) (shift j β δ)]
  set μ := shift j β δ with hμ
  by_cases hE : ∀ s, γ s + ε i s + ε j s = α s + β s + δ s
  · rw [ite_eq_left hE]
    by_cases hδ : 1 ≤ δ j
    · have hμs : ∀ s, μ s + ε j s = β s + δ s := fun s => by
        simp only [hμ, shift, ε]; split_ifs with h
        · subst h; omega
        · omega
      have hγμ : ∀ s, γ s + ε i s = α s + μ s := fun s => by have := hE s; have := hμs s; omega
      have hcj : coef F j β δ μ = (δ j : F) := by
        unfold coef; rw [ite_eq_left ⟨hδ, fun s => hμs s⟩]
      have hμi : μ i = β i + δ i - ε j i := rfl
      by_cases hv : Valid p μ
      · rw [ite_eq_left hv, hcj]
        unfold coef
        by_cases hμ1 : 1 ≤ μ i
        · rw [ite_eq_left ⟨hμ1, hγμ⟩, hμi]; push_cast; ring
        · rw [ite_eq_right (fun h => hμ1 h.1), mul_zero]
          rw [show β i + δ i - ε j i = 0 by omega]; simp
      · rw [ite_eq_right hv]
        obtain ⟨s, hs⟩ : ∃ s, ¬ μ s < p := by
          by_contra h; exact hv fun s => by by_contra h'; exact h ⟨s, h'⟩
        have hγs := hγ s
        have hγμs := hγμ s
        have hsi : s = i := by by_contra h; simp only [ε, h, ite_false] at hγμs; omega
        subst hsi
        have hεs : ε s s = 1 := by simp [ε]
        have hμp : μ s = p := by omega
        rw [← hμi, hμp]
        push_cast
        rw [CharP.cast_eq_zero F p, mul_zero]
    · rw [show δ j = 0 by omega]
      simp only [zero_mul, Nat.cast_zero]
      split_ifs
      · unfold coef; rw [ite_eq_right (fun h => hδ h.1), zero_mul]
      · rfl
  · rw [ite_eq_right hE]
    split_ifs with hv
    · unfold coef
      by_cases hc : 1 ≤ δ j ∧ ∀ s, μ s + ε j s = β s + δ s
      · by_cases hc' : 1 ≤ μ i ∧ ∀ s, γ s + ε i s = α s + μ s
        · exact absurd (fun s => by have := hc.2 s; have := hc'.2 s; omega) hE
        · rw [ite_eq_right hc', mul_zero]
      · rw [ite_eq_right hc, zero_mul]
    · rfl

/-- The coefficient of `x^γ` in `x^ν ∂_j(x^δ)` for the exponent `ν` of `x^α ∂_i(x^β) = β_i x^ν`,
summed over `ν`: `β_i δ_j` when `γ + ε_i + ε_j = α + β + δ`. -/
theorem sum_coef_bracket (i j : Fin n) (α β δ γ : Fin n → ℕ) (hγ : Valid p γ) :
    ∑ t : Fin (p ^ n), coef F i α β (dv n p t) * coef F j (dv n p t) δ γ =
      if ∀ s, γ s + ε i s + ε j s = α s + β s + δ s then ((β i * δ j : ℕ) : F) else 0 := by
  classical
  have h1 : ∀ t : Fin (p ^ n), coef F i α β (dv n p t) * coef F j (dv n p t) δ γ =
      if dv n p t = shift i α β then coef F i α β (dv n p t) * coef F j (dv n p t) δ γ else 0 :=
    fun t => coef_mul_eq_ite i α β _ _
  rw [Finset.sum_congr rfl fun t _ => h1 t,
    sum_dv (fun ν => coef F i α β ν * coef F j ν δ γ) (shift i α β)]
  set ν := shift i α β with hν
  by_cases hE : ∀ s, γ s + ε i s + ε j s = α s + β s + δ s
  · rw [ite_eq_left hE]
    by_cases hβ : 1 ≤ β i
    · have hνs : ∀ s, ν s + ε i s = α s + β s := fun s => by
        simp only [hν, shift, ε]; split_ifs with h
        · subst h; omega
        · omega
      have hγν : ∀ s, γ s + ε j s = ν s + δ s := fun s => by have := hE s; have := hνs s; omega
      have hci : coef F i α β ν = (β i : F) := by
        unfold coef; rw [ite_eq_left ⟨hβ, fun s => hνs s⟩]
      by_cases hv : Valid p ν
      · rw [ite_eq_left hv, hci]
        unfold coef
        by_cases hδ : 1 ≤ δ j
        · rw [ite_eq_left ⟨hδ, hγν⟩]; push_cast; ring
        · rw [ite_eq_right (fun h => hδ h.1), show δ j = 0 by omega]; simp
      · rw [ite_eq_right hv]
        obtain ⟨s, hs⟩ : ∃ s, ¬ ν s < p := by
          by_contra h; exact hv fun s => by by_contra h'; exact h ⟨s, h'⟩
        have hγs := hγ s
        have hγνs := hγν s
        have hsj : s = j := by by_contra h; simp only [ε, h, ite_false] at hγνs; omega
        subst hsj
        have : ε s s = 1 := by simp [ε]
        rw [show δ s = 0 by omega]; simp
    · rw [show β i = 0 by omega]
      simp only [zero_mul, Nat.cast_zero]
      split_ifs
      · unfold coef; rw [ite_eq_right (fun h => hβ h.1), zero_mul]
      · rfl
  · rw [ite_eq_right hE]
    split_ifs with hv
    · unfold coef
      by_cases hc : 1 ≤ β i ∧ ∀ s, ν s + ε i s = α s + β s
      · by_cases hc' : 1 ≤ δ j ∧ ∀ s, γ s + ε j s = ν s + δ s
        · exact absurd (fun s => by have := hc.2 s; have := hc'.2 s; omega) hE
        · rw [ite_eq_right hc', mul_zero]
      · rw [ite_eq_right hc, zero_mul]
    · rfl

end Core

/-! ### The representation on the truncated polynomial ring -/

section Rep

variable {n p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [CharP F p]

/-- The coefficient of the monomial with index `γ` in the image of the monomial with index `t`
under the basis element `a`. -/
def cA (a : Fin (n * p ^ n)) (t γ : Fin (p ^ n)) : F :=
  coef F (D n p a) (Ex n p a) (dv n p t) (dv n p γ)

omit [CharP F p] in
theorem tensor_eq (a b c : Fin (n * p ^ n)) :
    tensor n p F a b c =
      (if D n p c = D n p b then coef F (D n p a) (Ex n p a) (Ex n p b) (Ex n p c) else 0) -
        (if D n p c = D n p a then coef F (D n p b) (Ex n p b) (Ex n p a) (Ex n p c) else 0) := by
  unfold tensor
  rw [part_eq F (der n p a) (der n p b) (der n p c) (D n p a).2,
    part_eq F (der n p b) (der n p a) (der n p c) (D n p b).2]
  have e1 : (der n p c = der n p b) ↔ (D n p c = D n p b) :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have e2 : (der n p c = der n p a) ↔ (D n p c = D n p a) :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  rfl

omit [CharP F p] hp in
theorem arith (i j : Fin n) (α β δ : Fin n → ℕ) :
    ((β i * δ j : ℕ) : F) - ((α j * δ i : ℕ) : F) =
      ((δ j * (β i + δ i - ε j i) : ℕ) : F) - ((δ i * (α j + δ j - ε i j) : ℕ) : F) := by
  by_cases h : i = j
  · subst h
    have : ε i i = 1 := by simp [ε]
    rw [this]
    by_cases hδ : δ i = 0
    · simp [hδ]
    · push_cast [Nat.cast_sub (show 1 ≤ β i + δ i by omega),
        Nat.cast_sub (show 1 ≤ α i + δ i by omega)]
      ring
  · have h1 : ε j i = 0 := by simp [ε, h]
    have h2 : ε i j = 0 := by simp [ε, Ne.symm h]
    rw [h1, h2]; simp only [Nat.sub_zero]; push_cast; ring

/-- The bracket of two basis elements acts on the monomials as the commutator of their actions. -/
theorem basis_identity (a b : Fin (n * p ^ n)) (t γ : Fin (p ^ n)) :
    ∑ c, tensor n p F a b c * cA c t γ =
      ∑ μ, cA b t μ * cA a μ γ - ∑ μ, cA a t μ * cA b μ γ := by
  classical
  rw [sum_e]
  simp only [tensor_eq, D_e, Ex_e, cA]
  rw [Finset.sum_comm]
  have hin : ∀ t' : Fin (p ^ n), ∑ l : Fin n,
      ((if l = D n p b then coef F (D n p a) (Ex n p a) (Ex n p b) (dv n p t') else 0) -
        (if l = D n p a then coef F (D n p b) (Ex n p b) (Ex n p a) (dv n p t') else 0)) *
        coef F l (dv n p t') (dv n p t) (dv n p γ) =
      coef F (D n p a) (Ex n p a) (Ex n p b) (dv n p t') *
          coef F (D n p b) (dv n p t') (dv n p t) (dv n p γ) -
        coef F (D n p b) (Ex n p b) (Ex n p a) (dv n p t') *
          coef F (D n p a) (dv n p t') (dv n p t) (dv n p γ) := by
    intro t'
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun t' _ => hin t', Finset.sum_sub_distrib,
    sum_coef_bracket (D n p a) (D n p b) _ _ _ _ (dv_valid γ),
    sum_coef_bracket (D n p b) (D n p a) _ _ _ _ (dv_valid γ),
    sum_coef_comp (D n p a) (D n p b) _ _ _ _ (dv_valid γ),
    sum_coef_comp (D n p b) (D n p a) _ _ _ _ (dv_valid γ)]
  have hE : (∀ s, dv n p γ s + ε (D n p b) s + ε (D n p a) s =
      Ex n p b s + Ex n p a s + dv n p t s) ↔
      (∀ s, dv n p γ s + ε (D n p a) s + ε (D n p b) s = Ex n p a s + Ex n p b s + dv n p t s) :=
    forall_congr' fun s => by omega
  rw [if_congr hE rfl rfl, if_congr hE rfl rfl]
  split_ifs
  · exact arith _ _ _ _ _
  · simp

/-- The matrix of an element of `W(n; 1)` acting on the truncated polynomial ring, in the basis of
monomials. -/
def M (x : JacobsonWittAlgebras n p F) : Matrix (Fin (p ^ n)) (Fin (p ^ n)) F :=
  fun γ t => ∑ a, x a * cA a t γ

theorem M_add (x y : JacobsonWittAlgebras n p F) : M (x + y) = M x + M y := by
  ext γ t
  simp only [M, StructAlg.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem M_zero : M (0 : JacobsonWittAlgebras n p F) = 0 := by
  ext γ t; simp [M]

/-- The action is a representation: the matrix of a bracket is the commutator of the matrices. -/
theorem M_mul (x y : JacobsonWittAlgebras n p F) : M (x * y) = M x * M y - M y * M x := by
  ext γ t
  have lhs : M (x * y) γ t = ∑ a, ∑ b, x a * y b * ∑ c, tensor n p F a b c * cA c t γ := by
    simp only [M, StructAlg.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have r1 : (M x * M y) γ t = ∑ a, ∑ b, x a * y b * ∑ μ, cA b t μ * cA a μ γ := by
    simp only [M, Matrix.mul_apply]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun μ _ => ?_
    ring
  have r2 : (M y * M x) γ t = ∑ a, ∑ b, x a * y b * ∑ μ, cA a t μ * cA b μ γ := by
    simp only [M, Matrix.mul_apply]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun μ _ => ?_
    ring
  rw [Matrix.sub_apply, lhs, r1, r2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [basis_identity, mul_sub]

/-- The representation is faithful: `x^α ∂_l` sends `x_l` to `x^α`. -/
theorem M_injective {x : JacobsonWittAlgebras n p F} (h : M x = 0) : x = 0 := by
  classical
  refine StructAlg.ext fun a => ?_
  obtain ⟨⟨l, t'⟩, rfl⟩ := (e n p).surjective a
  obtain ⟨tl, htl⟩ := exists_dv (p := p) (v := ε l) (fun s => by
    simp only [ε]; split_ifs <;> [exact hp.out.one_lt; exact hp.out.pos])
  have h0 := congrFun (congrFun h t') tl
  simp only [M, Matrix.zero_apply, cA] at h0
  rw [sum_e] at h0
  simp only [D_e, Ex_e, htl] at h0
  have hc : ∀ (l' : Fin n) (t'' : Fin (p ^ n)),
      coef F l' (dv n p t'') (ε l) (dv n p t') = if l' = l ∧ t'' = t' then 1 else 0 := by
    intro l' t''
    unfold coef
    by_cases hl : l' = l
    · subst hl
      have : ε l' l' = 1 := by simp [ε]
      by_cases ht : t'' = t'
      · subst ht; rw [ite_eq_left ⟨by omega, fun s => by omega⟩, this]; simp
      · rw [ite_eq_right (fun hc => ht (dv_injective (funext fun s => by
          have := hc.2 s; omega)).symm)]
        simp [ht]
    · have : ε l l' = 0 := by simp [ε, hl]
      rw [ite_eq_right (fun hc => by omega)]
      simp [hl]
  simp only [hc, mul_ite, mul_one, mul_zero] at h0
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)] at h0
  simpa using h0

/-- The Jacobson-Witt algebra `W(n; 1)` over a field of characteristic `p` is a Lie algebra: its
bracket is alternating, and the faithful representation by derivations of
`F[x_1, …, x_n]/(x_1^p, …, x_n^p)` carries the Jacobi identity of commutators to it. -/
theorem isLie (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    IsLie (JacobsonWittAlgebras n p F) := by
  refine ⟨JacobsonWittAlgebras.mul_self n p F, fun x y z => M_injective ?_⟩
  rw [M_add, M_add, M_mul, M_mul, M_mul, M_mul, M_mul, M_mul]
  noncomm_ring

end Rep

/-! ### Simplicity -/

section Simple

variable {n p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [CharP F p]

/-- The Lie ring structure on `W(n; 1)` whose bracket is the product. -/
abbrev lieRingW (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    LieRing (JacobsonWittAlgebras n p F) :=
  StructAlg.lieRing (isLie n p F).1 (isLie n p F).leibniz

/-- The Lie algebra structure over `F` of `lieRingW`. -/
abbrev lieAlgebraW (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    @LieAlgebra F (JacobsonWittAlgebras n p F) _ (lieRingW n p F) :=
  StructAlg.lieAlgebra (isLie n p F).1 (isLie n p F).leibniz

/-- The index of a monomial with exponent vector `v` below `p`. -/
noncomputable def tOf (v : Fin n → ℕ) (hv : Valid p v) : Fin (p ^ n) := (exists_dv hv).choose

omit hp in
theorem dv_tOf (v : Fin n → ℕ) (hv : Valid p v) : dv n p (tOf v hv) = v := (exists_dv hv).choose_spec

/-- The basis element `x^α ∂_i` for the index `t` of `x^α`. -/
noncomputable def E (i : Fin n) (t : Fin (p ^ n)) : JacobsonWittAlgebras n p F :=
  JacobsonWittAlgebras.basis n p F (e n p (i, t))

omit [CharP F p] in
theorem DEx_inj {b c : Fin (n * p ^ n)} (hD : D n p b = D n p c) (hE : Ex n p b = Ex n p c) :
    b = c := by
  obtain ⟨⟨l, t⟩, rfl⟩ := (e n p).surjective b
  obtain ⟨⟨l', t'⟩, rfl⟩ := (e n p).surjective c
  rw [D_e, D_e] at hD
  rw [Ex_e, Ex_e] at hE
  rw [hD, dv_injective hE]

theorem E_apply (i : Fin n) (t : Fin (p ^ n)) (c : Fin (n * p ^ n)) :
    (E (F := F) i t) c = if D n p c = i ∧ Ex n p c = dv n p t then 1 else 0 := by
  unfold E JacobsonWittAlgebras.basis
  rw [StructAlg.basis_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · subst h; exact ⟨D_e i t, Ex_e i t⟩
  · exact DEx_inj (by rw [D_e, h.1]) (by rw [Ex_e, h.2])

theorem E_mul_E_apply (i j : Fin n) (t t' : Fin (p ^ n)) (c : Fin (n * p ^ n)) :
    (E (F := F) i t * E (F := F) j t') c = tensor n p F (e n p (i, t)) (e n p (j, t')) c :=
  StructAlg.basis_mul_basis_apply _ _ _

omit hp in
theorem natCast_ne_zero {k : ℕ} (h1 : 1 ≤ k) (h2 : k < p) : (k : F) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff F p]
  intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

omit hp [CharP F p] in
theorem coef_of_add (i : Fin n) (α β μ : Fin n → ℕ) (hβ : 1 ≤ β i)
    (h : ∀ s, α s + β s = μ s + ε i s) (γ : Fin n → ℕ) :
    coef F i α β γ = if γ = μ then (β i : F) else 0 := by
  unfold coef
  by_cases hγ : γ = μ
  · subst hγ; rw [ite_eq_left ⟨hβ, fun s => (h s).symm⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun hc => hγ (funext fun s => by have := hc.2 s; have := h s; omega)),
      ite_eq_right hγ]

omit hp [CharP F p] in
theorem coef_of_zero (i : Fin n) (α β γ : Fin n → ℕ) (hβ : β i = 0) : coef F i α β γ = 0 := by
  unfold coef; rw [ite_eq_right (fun hc => by omega)]

theorem E_mul_E_e (i j : Fin n) (t t' : Fin (p ^ n)) (l : Fin n) (u : Fin (p ^ n)) :
    (E (F := F) i t * E (F := F) j t') (e n p (l, u)) =
      (if l = j then coef F i (dv n p t) (dv n p t') (dv n p u) else 0) -
        (if l = i then coef F j (dv n p t') (dv n p t) (dv n p u) else 0) := by
  rw [E_mul_E_apply, tensor_eq]
  simp only [D_e, Ex_e]

theorem smul_E_e (r : F) (j : Fin n) (t : Fin (p ^ n)) (l : Fin n) (u : Fin (p ^ n)) :
    (r • E (F := F) j t) (e n p (l, u)) = if l = j ∧ dv n p u = dv n p t then r else 0 := by
  rw [StructAlg.smul_apply, E_apply, D_e, Ex_e]
  split_ifs <;> simp

omit hp in
theorem eps_valid (hp3 : 3 ≤ p) (k : Fin n) : Valid p (ε k) := fun s => by
  simp only [ε]; split_ifs <;> omega

theorem zero_valid : Valid p (0 : Fin n → ℕ) := fun _ => hp.out.pos

/-- `[∂_k, x^ν ∂_i] = ν_k x^α ∂_i` for `ν = α + ε_k`. -/
theorem E_zero_mul_E (k i : Fin n) (α : Fin n → ℕ) (hα : Valid p α)
    (hν : Valid p (fun s => α s + ε k s)) :
    E (F := F) k (tOf 0 zero_valid) * E (F := F) i (tOf (fun s => α s + ε k s) hν) =
      ((α k + 1 : ℕ) : F) • E (F := F) i (tOf α hα) := by
  refine StructAlg.ext fun c => ?_
  obtain ⟨⟨l, u⟩, rfl⟩ := (e n p).surjective c
  have hk : ε k k = 1 := by simp [ε]
  rw [E_mul_E_e, smul_E_e]
  simp only [dv_tOf]
  rw [coef_of_add k 0 _ α (by simp [hk]) (fun s => by simp) (dv n p u),
    coef_of_zero i _ 0 _ rfl]
  simp only [hk, sub_zero, ite_self]
  by_cases hl : l = i
  · by_cases hu : dv n p u = α <;> simp [hl, hu]
  · simp [hl]

/-- `[x_i ∂_i, x^τ ∂_i] = (τ_i - 1) x^τ ∂_i`. -/
theorem E_eps_mul_E (hp3 : 3 ≤ p) (i : Fin n) (τ : Fin n → ℕ) (hτ : Valid p τ) (hτi : 1 ≤ τ i) :
    E (F := F) i (tOf (ε i) (eps_valid hp3 i)) * E (F := F) i (tOf τ hτ) =
      ((τ i : F) - 1) • E (F := F) i (tOf τ hτ) := by
  refine StructAlg.ext fun c => ?_
  obtain ⟨⟨l, u⟩, rfl⟩ := (e n p).surjective c
  have hk : ε i i = 1 := by simp [ε]
  rw [E_mul_E_e, smul_E_e]
  simp only [dv_tOf]
  rw [coef_of_add i (ε i) τ τ hτi (fun s => by omega) (dv n p u),
    coef_of_add i τ (ε i) τ (by omega) (fun s => by omega) (dv n p u)]
  by_cases hl : l = i
  · by_cases hu : dv n p u = τ <;> simp [hl, hu, hk]
  · simp [hl]

/-- `[∂_k, x_k ∂_k] = ∂_k`. -/
theorem E_zero_mul_E_eps (hp3 : 3 ≤ p) (k : Fin n) :
    E (F := F) k (tOf 0 zero_valid) * E (F := F) k (tOf (ε k) (eps_valid hp3 k)) =
      E (F := F) k (tOf 0 zero_valid) := by
  have h := E_zero_mul_E (F := F) k k 0 zero_valid (by simpa using eps_valid hp3 k)
  have e1 : (fun s => (0 : Fin n → ℕ) s + ε k s) = ε k := funext fun s => by simp
  have : tOf (fun s => (0 : Fin n → ℕ) s + ε k s) (by simpa using eps_valid hp3 k) =
      tOf (ε k) (eps_valid hp3 k) := by
    apply dv_injective; rw [dv_tOf, dv_tOf, e1]
  rw [this] at h
  rw [h]; simp

/-- The exponent degree `|α|` of the basis element at the index `c`. -/
def deg (c : Fin (n * p ^ n)) : ℕ := ∑ s, Ex n p c s


theorem mul_E_e (x : JacobsonWittAlgebras n p F) (j : Fin n) (t' : Fin (p ^ n)) (l : Fin n)
    (u : Fin (p ^ n)) :
    (x * E (F := F) j t') (e n p (l, u)) = ∑ i : Fin n, ∑ t : Fin (p ^ n),
      ((if l = j then coef F i (dv n p t) (dv n p t') (dv n p u) else 0) -
        (if l = i then coef F j (dv n p t') (dv n p t) (dv n p u) else 0)) * x (e n p (i, t)) := by
  rw [StructAlg.mul_apply, sum_e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (e n p (j, t')) (fun b _ hb => by
    rw [E_apply, ite_eq_right (fun h => hb (DEx_inj (by rw [D_e, h.1]) (by rw [Ex_e, h.2]))),
      mul_zero]) (by simp)]
  rw [E_apply, ite_eq_left ⟨D_e j t', Ex_e j t'⟩, mul_one, tensor_eq]
  simp only [D_e, Ex_e]

/-- `[∂_{i'}, x_i ∂_j] = [i' = i] ∂_j`. -/
theorem E_zero_mul_E_eps' (hp3 : 3 ≤ p) (i' i j : Fin n) :
    E (F := F) i' (tOf 0 zero_valid) * E (F := F) j (tOf (ε i) (eps_valid hp3 i)) =
      if i' = i then E (F := F) j (tOf 0 zero_valid) else 0 := by
  refine StructAlg.ext fun c => ?_
  obtain ⟨⟨l, u⟩, rfl⟩ := (e n p).surjective c
  rw [E_mul_E_e]
  simp only [dv_tOf]
  rw [coef_of_zero j (ε i) 0 _ rfl]
  by_cases hi : i' = i
  · subst hi
    rw [coef_of_add i' 0 (ε i') 0 (by simp [ε]) (fun s => by simp) (dv n p u), ite_eq_left rfl, E_apply,
      D_e, Ex_e, dv_tOf]
    by_cases hl : l = j <;> by_cases hu : dv n p u = 0 <;> simp [hl, hu, ε]
  · rw [coef_of_zero i' 0 (ε i) _ (by simp [ε, hi]), ite_eq_right hi]
    simp

omit hp [CharP F p] in
theorem sum_apply_struct {ι : Type*} {d : ℕ} {T : Tensor d d d F} (s : Finset ι)
    (f : ι → StructAlg F T) (k : Fin d) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, StructAlg.add_apply, ih]

/-- An element whose coordinates vanish outside the degree `0` is a combination of the `∂_i`. -/
theorem eq_sum_of_deg0 (z : JacobsonWittAlgebras n p F) (hsupp : ∀ c, z c ≠ 0 → Ex n p c = 0) :
    z = ∑ i : Fin n, z (e n p (i, tOf 0 zero_valid)) • E (F := F) i (tOf 0 zero_valid) := by
  refine StructAlg.ext fun c => ?_
  obtain ⟨⟨l, u⟩, rfl⟩ := (e n p).surjective c
  rw [sum_apply_struct]
  simp only [smul_E_e, dv_tOf]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases hu : dv n p u = 0
  · have : u = tOf 0 zero_valid := dv_injective (by rw [hu, dv_tOf])
    subst this
    simp [dv_tOf]
  · have : z (e n p (l, u)) = 0 := by
      by_contra h; exact hu (by rw [← Ex_e l u]; exact hsupp _ h)
    simp [hu, this]

section Ideals

attribute [local instance] lieRingW lieAlgebraW

theorem lie_eq_mul (x y : JacobsonWittAlgebras n p F) : ⁅x, y⁆ = x * y := rfl

theorem mem_left (I : LieIdeal F (JacobsonWittAlgebras n p F)) {x : JacobsonWittAlgebras n p F}
    (hx : x ∈ I) (y : JacobsonWittAlgebras n p F) : x * y ∈ I := by
  have := I.neg_mem (I.lie_mem (x := y) hx)
  rwa [lie_skew, lie_eq_mul] at this

theorem mem_right (I : LieIdeal F (JacobsonWittAlgebras n p F)) {x : JacobsonWittAlgebras n p F}
    (hx : x ∈ I) (y : JacobsonWittAlgebras n p F) : y * x ∈ I :=
  I.lie_mem (x := y) hx

/-- A nonzero element of an ideal leads, through brackets with the `∂_k`, to a nonzero element of
the ideal of degree `0`. -/
theorem exists_deg0 (I : LieIdeal F (JacobsonWittAlgebras n p F)) :
    ∀ m (x : JacobsonWittAlgebras n p F), x ∈ I → x ≠ 0 → (∀ c, x c ≠ 0 → deg c ≤ m) →
      ∃ z ∈ I, z ≠ 0 ∧ ∀ c, z c ≠ 0 → Ex n p c = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hx hx0 hdeg
    refine ⟨x, hx, hx0, fun c hc => funext fun s => ?_⟩
    have h := hdeg c hc
    unfold deg at h
    exact (Finset.sum_eq_zero_iff.1 (by omega)) s (Finset.mem_univ s)
  | succ m ih =>
    intro x hx hx0 hdeg
    by_cases hall : ∀ c, x c ≠ 0 → Ex n p c = 0
    · exact ⟨x, hx, hx0, hall⟩
    obtain ⟨a, ha, hEa⟩ : ∃ a, x a ≠ 0 ∧ Ex n p a ≠ 0 := by
      by_contra h; exact hall fun c hc => by by_contra h'; exact h ⟨c, hc, h'⟩
    obtain ⟨k, hk⟩ : ∃ k, Ex n p a k ≠ 0 := by
      by_contra h; exact hEa (funext fun s => by by_contra h'; exact h ⟨s, h'⟩)
    obtain ⟨⟨i, ta⟩, rfl⟩ := (e n p).surjective a
    rw [Ex_e] at hk
    set y := E (F := F) k (tOf 0 zero_valid) * x with hy
    have hyI : y ∈ I := mem_right I hx _
    -- the coordinates of `y`
    have hyc : ∀ l u, y (e n p (l, u)) = ∑ t : Fin (p ^ n),
        (if 1 ≤ dv n p t k ∧ ∀ s, dv n p u s + ε k s = dv n p t s then (dv n p t k : F) else 0) *
          x (e n p (l, t)) := by
      intro l u
      simp only [hy, E, JacobsonWittAlgebras.basis]
      rw [StructAlg.basis_mul_apply, sum_e]
      rw [Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun t _ => by
        rw [tensor_eq]; simp only [D_e, Ex_e, dv_tOf]
        rw [coef_of_zero b _ 0 _ rfl, ite_eq_right (Ne.symm hb)]; simp) (by simp)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [tensor_eq]; simp only [D_e, Ex_e, dv_tOf]
      rw [coef_of_zero l _ 0 _ rfl]
      simp only [ite_true, ite_self, sub_zero]
      unfold coef
      simp
    have hα' : Valid p (fun s => dv n p ta s - ε k s) := fun s => by
      have := dv_valid (n := n) (p := p) ta s; show dv n p ta s - ε k s < p; omega
    refine ih y hyI (fun h0 => ?_) (fun c hc => ?_)
    · have := congrFun h0 (e n p (i, tOf _ hα'))
      rw [hyc, StructAlg.zero_apply, dv_tOf,
        Finset.sum_eq_single ta (fun t _ ht => by
          rw [ite_eq_right (fun h => ht (dv_injective (funext fun s => by
            have h1 := h.2 s; have := dv_valid (n := n) (p := p) ta s
            simp only [ε] at h1 ⊢; split_ifs at h1 with hs
            · subst hs; omega
            · omega)).symm), zero_mul]) (by simp)] at this
      rw [ite_eq_left ⟨by omega, fun s => by simp only [ε]; split_ifs with hs <;> [subst hs; skip] <;> omega⟩] at this
      exact mul_ne_zero (natCast_ne_zero (by omega) (dv_valid ta k)) ha this
    · obtain ⟨⟨l, u⟩, rfl⟩ := (e n p).surjective c
      rw [hyc] at hc
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have hcond : 1 ≤ dv n p t k ∧ ∀ s, dv n p u s + ε k s = dv n p t s := by
        by_contra h; rw [ite_eq_right h, zero_mul] at ht; exact ht rfl
      have hxt : x (e n p (l, t)) ≠ 0 := fun h => ht (by rw [h, mul_zero])
      have hd := hdeg _ hxt
      unfold deg at hd ⊢
      rw [Ex_e] at hd ⊢
      have hsum : ∑ s, dv n p u s + ∑ s, ε k s = ∑ s, dv n p t s := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => hcond.2 s
      have h1 : ∑ s, ε k s = 1 := by simp [ε]
      omega

/-- A nonzero element of an ideal of degree `0` puts every `∂_j` in the ideal. -/
theorem partial_mem (hp3 : 3 ≤ p) (I : LieIdeal F (JacobsonWittAlgebras n p F))
    {z : JacobsonWittAlgebras n p F} (hz : z ∈ I) (hz0 : z ≠ 0)
    (hsupp : ∀ c, z c ≠ 0 → Ex n p c = 0) (j : Fin n) : E (F := F) j (tOf 0 zero_valid) ∈ I := by
  obtain ⟨c, hc⟩ : ∃ c, z c ≠ 0 := by
    by_contra h; exact hz0 (StructAlg.ext fun c => by by_contra h'; exact h ⟨c, h'⟩)
  obtain ⟨⟨i, u⟩, rfl⟩ := (e n p).surjective c
  have hu : u = tOf 0 zero_valid := dv_injective (by rw [← Ex_e i u, hsupp _ hc, dv_tOf])
  subst hu
  have hw := mem_left I hz (E (F := F) j (tOf (ε i) (eps_valid hp3 i)))
  rw [eq_sum_of_deg0 z hsupp, Finset.sum_mul] at hw
  simp only [smul_mul_assoc, E_zero_mul_E_eps' hp3, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hw
  exact lieIdeal_mem_of_smul_mem I hc hw

/-- An ideal that contains every `∂_j` contains every basis element, for `p ≥ 3`. -/
theorem basis_mem (hp3 : 3 ≤ p) (I : LieIdeal F (JacobsonWittAlgebras n p F))
    (hd : ∀ j, E (F := F) j (tOf 0 zero_valid) ∈ I) (i : Fin n) (u : Fin (p ^ n)) :
    E (F := F) i u ∈ I := by
  have case1 : ∀ (i : Fin n) (α : Fin n → ℕ) (hα : Valid p α) (k : Fin n), α k + 1 < p →
      E (F := F) i (tOf α hα) ∈ I := by
    intro i α hα k hk
    have hν : Valid p (fun s => α s + ε k s) := fun s => by
      show α s + ε k s < p
      simp only [ε]; split_ifs with h
      · subst h; omega
      · simpa using hα s
    have := mem_left I (hd k) (E (F := F) i (tOf _ hν))
    rw [E_zero_mul_E k i α hα hν] at this
    exact lieIdeal_mem_of_smul_mem I (natCast_ne_zero (by omega) hk) this
  have hu : tOf (dv n p u) (dv_valid u) = u := dv_injective (dv_tOf _ _)
  rw [← hu]
  by_cases hk : ∃ k, dv n p u k + 1 < p
  · obtain ⟨k, hk⟩ := hk
    exact case1 i _ _ k hk
  · have hall : ∀ k, dv n p u k = p - 1 := fun k => by
      have := dv_valid (n := n) (p := p) u k
      by_contra h; exact hk ⟨k, by omega⟩
    have hε := case1 i (ε i) (eps_valid hp3 i) i (by simp [ε]; omega)
    have := mem_left I hε (E (F := F) i (tOf (dv n p u) (dv_valid u)))
    rw [E_eps_mul_E hp3 i _ (dv_valid u) (by have := hall i; omega)] at this
    refine lieIdeal_mem_of_smul_mem I ?_ this
    rw [hall i]
    have e1 : ((p - 1 : ℕ) : F) - 1 = ((p - 2 : ℕ) : F) := by
      push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 2 ≤ p by omega)]; ring
    rw [e1]
    exact natCast_ne_zero (by omega) (by omega)

/-- For `n ≥ 1` and a prime `p ≥ 3`, the Jacobson-Witt algebra `W(n; 1)` over a field of
characteristic `p` is simple: its bracket is not zero, and every nonzero ideal is the whole
algebra. -/
theorem isSimpleLie (n p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (hp3 : 3 ≤ p) (F : Type*) [Field F]
    [CharP F p] :
    @IsSimpleLie F (JacobsonWittAlgebras n p F) _ (lieRingW n p F) (lieAlgebraW n p F) := by
  set k0 : Fin n := ⟨0, hn⟩
  refine isSimpleLie_of_mem ⟨E (F := F) k0 (tOf 0 zero_valid),
    E (F := F) k0 (tOf (ε k0) (eps_valid hp3 k0)), ?_⟩ fun I x hx hx0 => ?_
  · rw [lie_eq_mul, E_zero_mul_E_eps hp3]
    exact (JacobsonWittAlgebras.basis n p F).ne_zero _
  · obtain ⟨z, hz, hz0, hsupp⟩ := exists_deg0 I (n * p) x hx hx0 (fun c _ => by
      unfold deg
      calc ∑ s, Ex n p c s ≤ ∑ _s : Fin n, p :=
            Finset.sum_le_sum fun s _ => (dv_valid (n := n) (p := p) (c % p ^ n) s).le
        _ = n * p := by simp)
    refine lieIdeal_eq_top_of_basis (JacobsonWittAlgebras.basis n p F) I fun c => ?_
    obtain ⟨⟨i, u⟩, rfl⟩ := (e n p).surjective c
    exact basis_mem hp3 I (partial_mem hp3 I hz hz0 hsupp) i u

end Ideals

end Simple

end Catalogue.Properties.JacobsonWittDerivations
