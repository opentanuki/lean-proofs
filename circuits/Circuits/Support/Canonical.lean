import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Subring.Basic

/-! The canonical enumeration of a finite type through a code of its elements, for the bases of the
algebras of finite groups, loops, and other magmas whose catalogue definition takes an enumeration
`e : G ≃ Fin N` as an argument.

A `LexCode` of a type `α` is an injective map `code : α → ℕ` with values below `bound`, which writes
an element through its representation as a number in mixed radix: the elements of `Fin n` and
`ZMod q` are their values `0, 1, …`, a pair `(a, b)` has the code `code a * bound + code b`, a
function `f` on `Fin n`, such as a row of a matrix, is the word `f 0, f 1, …, f (n - 1)` read as a
number with `f 0` as its most significant digit, and the elements of a subtype, of the units, or of
`Multiplicative α` have the codes of the underlying elements. So the codes of matrices list their
entries row by row, and the order of the codes is the lexicographic order of the entries.

The canonical enumeration `canonical α N h : α ≃ Fin N`, for `N` the number of elements, lists
the elements of `α` in increasing order of their codes. A list of `N` elements whose codes
increase is this enumeration (`canonical_symm_eq`), so that the elements of index `i` are named
explicitly and their codes compared by `decide`.

The fields `GF4` and `GF8`, with `4` and `8` elements, are the polynomials in the companion matrices of
`x^2 + x + 1` and `x^3 + x + 1` over `𝔽_2`, so that `decide` evaluates their operations, and the code
of `c_0 + c_1 x + ⋯` is the number `c_0 + 2 c_1 + ⋯`. They are isomorphic to the catalogue's fields
`𝔽_2[x]/(x^2 + x + 1)` and `𝔽_2[x]/(x^3 + x + 1)`, as every field with `4` or `8` elements is, and
the proofs of circuits over the fields with `4` and `8` elements state their maps at them. -/

namespace Circuits

/-- An injective code of the elements of `α` by the natural numbers below `bound`, which follows
the representation of the elements in mixed radix. -/
class LexCode (α : Type*) where
  /-- The number of codes. -/
  bound : ℕ
  /-- The code of an element. -/
  code : α → ℕ
  code_lt : ∀ a, code a < bound
  injective : Function.Injective code

namespace LexCode

/-- The elements of `Fin n` are their values. -/
instance instFin (n : ℕ) : LexCode (Fin n) where
  bound := n
  code a := a.val
  code_lt a := a.isLt
  injective _ _ h := Fin.ext h

/-- The residues modulo a positive `q` are their values `0, …, q - 1`. -/
instance instZMod (q : ℕ) [NeZero q] : LexCode (ZMod q) where
  bound := q
  code a := a.val
  code_lt a := ZMod.val_lt a
  injective _ _ h := ZMod.val_injective q h

/-- The Booleans `false < true`. -/
instance instBool : LexCode Bool where
  bound := 2
  code b := if b then 1 else 0
  code_lt b := by cases b <;> decide
  injective a b h := by cases a <;> cases b <;> simp_all

/-- A number written with a last digit `c < b` determines that digit and the number before it. -/
theorem mixed_radix_injective {a a' c c' b : ℕ} (hc : c < b) (hc' : c' < b)
    (h : a * b + c = a' * b + c') : a = a' ∧ c = c' := by
  have hb : 0 < b := by omega
  have e1 : (c + a * b) / b = a := by rw [Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, zero_add]
  have e2 : (c' + a' * b) / b = a' := by
    rw [Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc', zero_add]
  have ha : a = a' := by rw [← e1, ← e2, Nat.add_comm c, Nat.add_comm c', h]
  subst ha
  exact ⟨rfl, by omega⟩

/-- A pair is read with its first component as the most significant digit. -/
instance instProd (α β : Type*) [LexCode α] [LexCode β] : LexCode (α × β) where
  bound := bound α * bound β
  code p := code p.1 * bound β + code p.2
  code_lt p := by
    have h1 := code_lt p.1
    have h2 := code_lt p.2
    calc code p.1 * bound β + code p.2 < code p.1 * bound β + bound β := by omega
      _ = (code p.1 + 1) * bound β := by ring
      _ ≤ bound α * bound β := Nat.mul_le_mul_right _ h1
  injective p q h := by
    have e := mixed_radix_injective (code_lt p.2) (code_lt q.2) h
    exact Prod.ext (injective e.1) (injective e.2)

/-- The digits of a word `f 0, …, f (n - 1)`, read from the most significant one. -/
def word {n : ℕ} (b : ℕ) (d : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc * b + d i) 0

/-- A word of `n` digits below `b` is below `b ^ n`. -/
theorem word_lt {n : ℕ} (b : ℕ) (d : Fin n → ℕ) (hd : ∀ i, d i < b) : word b d < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    rw [word, List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [List.foldl_cons, List.foldl_nil]
    have h := ih (fun i => d (Fin.castSucc i)) (fun i => hd _)
    have hl := hd (Fin.last n)
    rw [pow_succ]
    simp only [word] at h
    calc _ < (List.foldl (fun acc i => acc * b + d (Fin.castSucc i)) 0 (List.finRange n)) * b + b := by
          omega
      _ = (List.foldl (fun acc i => acc * b + d (Fin.castSucc i)) 0 (List.finRange n) + 1) * b := by ring
      _ ≤ b ^ n * b := Nat.mul_le_mul_right _ h

/-- Words of `n` digits below `b` with equal values have equal digits. -/
theorem word_injective {n : ℕ} (b : ℕ) (d e : Fin n → ℕ) (hd : ∀ i, d i < b) (he : ∀ i, e i < b)
    (h : word b d = word b e) : d = e := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    simp only [word, List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons,
      List.foldl_nil] at h
    have hm := mixed_radix_injective (hd (Fin.last n)) (he (Fin.last n)) h
    have hinit : (fun i => d (Fin.castSucc i)) = fun i => e (Fin.castSucc i) :=
      ih (fun i => d (Fin.castSucc i)) (fun i => e (Fin.castSucc i)) (fun i => hd _) (fun i => he _) hm.1
    funext i
    induction i using Fin.lastCases with
    | last => exact hm.2
    | cast i => exact congrFun hinit i

/-- A function on `Fin n` is the word of its values, with the value at `0` most significant. -/
instance instPi (n : ℕ) (β : Type*) [LexCode β] : LexCode (Fin n → β) where
  bound := bound β ^ n
  code f := word (bound β) fun i => code (f i)
  code_lt f := word_lt _ _ fun i => code_lt (f i)
  injective f g h := funext fun i =>
    injective (congrFun (word_injective _ _ _ (fun i => code_lt (f i)) (fun i => code_lt (g i)) h) i)

/-- A matrix is the word of its rows, so that its entries are read row by row. -/
instance instMatrix (m n : ℕ) (β : Type*) [LexCode β] : LexCode (Matrix (Fin m) (Fin n) β) :=
  instPi m (Fin n → β)

/-- The elements of a subtype have the codes of the underlying elements. -/
instance instSubtype (α : Type*) [LexCode α] (p : α → Prop) : LexCode {a // p a} where
  bound := bound α
  code a := code a.1
  code_lt a := code_lt a.1
  injective _ _ h := Subtype.ext (injective h)

/-- The units of a monoid have the codes of their values. -/
instance instUnits (α : Type*) [Monoid α] [LexCode α] : LexCode αˣ where
  bound := bound α
  code u := code (u : α)
  code_lt u := code_lt (u : α)
  injective _ _ h := Units.ext (injective h)

/-- The elements of `Multiplicative α` have the codes of the elements of `α`. -/
instance instMultiplicative (α : Type*) [LexCode α] : LexCode (Multiplicative α) where
  bound := bound α
  code a := code (Multiplicative.toAdd a)
  code_lt a := code_lt (Multiplicative.toAdd a)
  injective _ _ h := Multiplicative.toAdd.injective (injective h)

/-- The elements of `Additive α` have the codes of the elements of `α`. -/
instance instAdditive (α : Type*) [LexCode α] : LexCode (Additive α) where
  bound := bound α
  code a := code (Additive.toMul a)
  code_lt a := code_lt (Additive.toMul a)
  injective _ _ h := Additive.toMul.injective (injective h)

/-- A matrix of the special linear group has the code of its entries. -/
instance instSpecialLinearGroup (n : ℕ) (β : Type*) [CommRing β] [LexCode β] :
    LexCode (Matrix.SpecialLinearGroup (Fin n) β) where
  bound := bound (Matrix (Fin n) (Fin n) β)
  code A := code (A : Matrix (Fin n) (Fin n) β)
  code_lt A := code_lt (A : Matrix (Fin n) (Fin n) β)
  injective _ _ h := Subtype.ext (injective h)

/-- A permutation of `Fin n` is the word of its values, its one-line notation. -/
instance instPerm (n : ℕ) : LexCode (Equiv.Perm (Fin n)) where
  bound := n ^ n
  code σ := code (⇑σ : Fin n → Fin n)
  code_lt σ := code_lt (⇑σ : Fin n → Fin n)
  injective _ _ h := Equiv.ext (congrFun (injective h))

/-- An element of a semidirect product is the pair of its components. -/
instance instSemidirectProduct (N G : Type*) [Group N] [Group G] (φ : G →* MulAut N) [LexCode N]
    [LexCode G] : LexCode (N ⋊[φ] G) where
  bound := bound N * bound G
  code x := code (x.left, x.right)
  code_lt x := code_lt (x.left, x.right)
  injective x y h := by
    have := injective h
    exact SemidirectProduct.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

/-- The order of the codes, a linear order on `α`. -/
abbrev linearOrder (α : Type*) [LexCode α] : LinearOrder α :=
  LinearOrder.lift' code injective

end LexCode

open LexCode

/-- The canonical enumeration of a finite type `α` with a code and `N` elements: the elements in
increasing order of their codes. -/
def canonical (α : Type*) [Fintype α] [LexCode α] (N : ℕ) (h : Fintype.card α = N) : α ≃ Fin N :=
  letI := LexCode.linearOrder α
  (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans
    ((Finset.univ.orderIsoOfFin (by rw [Finset.card_univ, h])).symm.toEquiv)

/-- A list `g` of `N` elements of `α` whose codes increase is the canonical enumeration. -/
theorem canonical_symm_eq (α : Type*) [Fintype α] [LexCode α] (N : ℕ) (h : Fintype.card α = N)
    (g : Fin N → α) (hg : ∀ i j : Fin N, i < j → code (g i) < code (g j)) (i : Fin N) :
    (canonical α N h).symm i = g i := by
  let _ := LexCode.linearOrder α
  have hmono : StrictMono g := fun i j hij => hg i j hij
  have hcard : (Finset.univ : Finset α).card = N := by rw [Finset.card_univ, h]
  have hu := Finset.orderEmbOfFin_unique hcard (f := g) (fun x => Finset.mem_univ _) hmono
  rw [Equiv.symm_apply_eq]
  show i = (Finset.univ.orderIsoOfFin hcard).symm ⟨g i, Finset.mem_univ _⟩
  rw [eq_comm, OrderIso.symm_apply_eq]
  apply Subtype.ext
  rw [Finset.coe_orderIsoOfFin_apply]
  exact congrFun hu i

/-- Increasing codes of consecutive elements give increasing codes. -/
theorem code_strictMono_of_succ {α : Type*} [LexCode α] {N : ℕ} (g : Fin (N + 1) → α)
    (h : ∀ i : Fin N, code (g i.castSucc) < code (g i.succ)) :
    ∀ i j : Fin (N + 1), i < j → code (g i) < code (g j) := by
  have : StrictMono fun i => code (g i) := Fin.strictMono_iff_lt_succ.mpr h
  exact fun i j hij => this hij

/-! ### Binary fields

The field with `2^m` elements for an irreducible polynomial `g = x^m + g_{m-1} x^{m-1} + ⋯ + g_0`
over `𝔽_2` is written as the polynomials of degree below `m` in the companion matrix `C` of `g`,
a subring of `Matrix (Fin m) (Fin m) (ZMod 2)` whose operations `decide` evaluates. The element
`c_0 + c_1 x + ⋯ + c_{m-1} x^{m-1}` is the matrix `∑ i, c_i C^i`, whose first column is
`(c_0, …, c_{m-1})`, and its code is the number `c_0 + 2 c_1 + ⋯ + 2^{m-1} c_{m-1}`. -/

/-- The companion matrix of `x^m + g_{m-1} x^{m-1} + ⋯ + g_0` over `𝔽_2`, which sends the basis
vector of `x^j` to that of `x^{j+1}` and the last one to the coefficients `g`. -/
def companion (m : ℕ) (g : Fin m → ZMod 2) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => if (j : ℕ) + 1 < m then (if (i : ℕ) = j + 1 then 1 else 0) else g i

/-- The polynomial with the coefficients `c` at the companion matrix. -/
def companionEval (m : ℕ) (g : Fin m → ZMod 2) (c : Fin m → ZMod 2) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  ∑ i, c i • companion m g ^ (i : ℕ)

/-- The polynomials in the companion matrix of a polynomial `g` for which the facts `hmul` and
`hcomm` hold, closure under products and commutativity, which `decide` checks. -/
def binarySubring (m : ℕ) (g : Fin m → ZMod 2) (h1 : ∃ c, companionEval m g c = 1)
    (hmul : ∀ c d, ∃ e, companionEval m g c * companionEval m g d = companionEval m g e) :
    Subring (Matrix (Fin m) (Fin m) (ZMod 2)) where
  carrier := Set.range (companionEval m g)
  zero_mem' := ⟨0, by simp [companionEval]⟩
  one_mem' := h1
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by simp [companionEval, add_smul, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, by simp only [companionEval, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    obtain ⟨e, he⟩ := hmul c d
    exact ⟨e, he.symm⟩

/-- The polynomial `x^2 + x + 1` has the companion facts that make its polynomials a ring. -/
theorem gf4_one : ∃ c, companionEval 2 ![1, 1] c = 1 := ⟨![1, 0], by decide⟩

theorem gf4_mul (c d : Fin 2 → ZMod 2) :
    ∃ e, companionEval 2 ![1, 1] c * companionEval 2 ![1, 1] d = companionEval 2 ![1, 1] e := by
  revert c d
  decide

/-- The field `GF(4) = 𝔽_2[x]/(x^2 + x + 1)`, as the polynomials in the companion matrix of
`x^2 + x + 1`. -/
abbrev GF4 : Type := ↥(binarySubring 2 ![1, 1] gf4_one gf4_mul)

instance GF4.decidableMem : DecidablePred (· ∈ binarySubring 2 ![1, 1] gf4_one gf4_mul) :=
  fun M => decidable_of_iff (∃ c, companionEval 2 ![1, 1] c = M) Iff.rfl

instance GF4.fintype : Fintype GF4 := Subtype.fintype _

instance GF4.commRing : CommRing GF4 :=
  { (inferInstance : Ring GF4) with mul_comm := by decide }

/-- `GF(4)` is a field: its nonzero elements have inverses, which `decide` finds. -/
noncomputable instance GF4.field : Field GF4 :=
  IsField.toField ⟨⟨0, 1, by decide⟩, mul_comm, by decide⟩

/-- The element `c_0 + c_1 x` of `GF(4)` with the code `k = c_0 + 2 c_1`. -/
def GF4.ofCode (k : ℕ) : GF4 :=
  ⟨companionEval 2 ![1, 1] fun i => ((k >>> (i : ℕ)) % 2 : ℕ), _, rfl⟩

/-- The element `c_0 + c_1 x` of `GF(4)` has the code `c_0 + 2 c_1`. -/
instance GF4.lexCode : LexCode GF4 where
  bound := 4
  code a := (a.1 0 0).val + 2 * (a.1 1 0).val
  code_lt := by decide
  injective := by
    intro a b h
    revert a b
    decide

theorem gf8_one : ∃ c, companionEval 3 ![1, 1, 0] c = 1 := ⟨![1, 0, 0], by decide⟩

theorem gf8_mul (c d : Fin 3 → ZMod 2) :
    ∃ e, companionEval 3 ![1, 1, 0] c * companionEval 3 ![1, 1, 0] d = companionEval 3 ![1, 1, 0] e := by
  revert c d
  decide +kernel

/-- The field `GF(8) = 𝔽_2[x]/(x^3 + x + 1)`, as the polynomials in the companion matrix of
`x^3 + x + 1`. -/
abbrev GF8 : Type := ↥(binarySubring 3 ![1, 1, 0] gf8_one gf8_mul)

instance GF8.decidableMem : DecidablePred (· ∈ binarySubring 3 ![1, 1, 0] gf8_one gf8_mul) :=
  fun M => decidable_of_iff (∃ c, companionEval 3 ![1, 1, 0] c = M) Iff.rfl

instance GF8.fintype : Fintype GF8 := Subtype.fintype _

instance GF8.commRing : CommRing GF8 :=
  { (inferInstance : Ring GF8) with mul_comm := by decide +kernel }

/-- `GF(8)` is a field: its nonzero elements have inverses, which `decide` finds. -/
noncomputable instance GF8.field : Field GF8 :=
  IsField.toField ⟨⟨0, 1, by decide⟩, mul_comm, by decide +kernel⟩

/-- The element `c_0 + c_1 x + c_2 x^2` of `GF(8)` with the code `k = c_0 + 2 c_1 + 4 c_2`. -/
def GF8.ofCode (k : ℕ) : GF8 :=
  ⟨companionEval 3 ![1, 1, 0] fun i => ((k >>> (i : ℕ)) % 2 : ℕ), _, rfl⟩

/-- The element `c_0 + c_1 x + c_2 x^2` of `GF(8)` has the code `c_0 + 2 c_1 + 4 c_2`. -/
instance GF8.lexCode : LexCode GF8 where
  bound := 8
  code a := (a.1 0 0).val + 2 * (a.1 1 0).val + 4 * (a.1 2 0).val
  code_lt := by decide +kernel
  injective := by
    intro a b h
    revert a b
    decide +kernel

end Circuits
