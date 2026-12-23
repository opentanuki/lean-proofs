import Catalogue.Basic
import Catalogue.CliffordAlgebras
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Lie.Killing

/-! Helpers shared by the Clifford-type algebras and the Lie algebras of the catalogue.

A subset `S` of `{1, …, m}` is encoded by the integer `∑ s ∈ S, 2^(s-1)`, so that the generator
`e_{s+1}` stands for the binary digit `s` (from `0`) and the symmetric difference of two subsets
is the exclusive or of their integers.

* `Blade.swaps m a b` is `N(S, T)`, the number of pairs `(s, t) ∈ S × T` with `s > t`, and
  `Blade.grade m a` is the number `|S|` of elements of `S`.
* `Blade.sign ε a b := (-1)^N(S, T) ∏_{s ∈ S ∩ T} ε s` is the sign of `e_S e_T` in the Clifford
  algebra whose generators square to `ε`, and `Blade.tensor ε` holds its structure constants in the
  basis of blades. The signs form a cocycle, so the product is associative with identity `e_∅`.
* `Blade.even m k := 2k + π(k)`, where `π(k)` is the parity of the number of binary digits of `k`,
  lists the integers of the subsets of even size in increasing order (`Blade.even_strictMono`,
  `Blade.parity_even`, `Blade.even_div_two_of_parity`), and `Blade.evenTensor ε` holds the
  structure constants of the even subalgebra, which are again associative.
* `Blade.vector m i` is the integer `2^i` of the generator `e_{i+1}`.
* For the Clifford algebras `Cl_{p,q}(R)` of `Catalogue.CliffordAlgebras`: the coordinates in the
  basis of blades, the coordinates of the reversion, and the images of the structure constants
  under ring homomorphisms.
* `lie_self_of_injective` and `leibniz_of_injective` give the identities of a Lie ring for a
  product that an injective additive map carries to the commutator of a ring, and
  `StructAlg.mul_self_of_commutator` and `StructAlg.leibniz_of_commutator` apply them to structure
  constants that express the commutators of a linearly independent family of elements of an
  algebra. `StructAlg.killingForm_eq` computes the Killing form in the standard basis.
* `inverseRational_eq_of_mulVec` identifies `inverseRational b` with a vector that the matrix of
  left multiplication by the generic element sends to the coordinates of `1`. -/

namespace Catalogue

open OpenTanuki Finset

namespace Blade

/-- `N(S, T)`: the number of pairs `(s, t)` of a binary digit `s` of `a` and a binary digit `t` of
`b`, both below `m`, with `s > t`. -/
def swaps (m a b : ℕ) : ℕ :=
  (univ.filter fun st : Fin m × Fin m => st.2 < st.1 ∧ a.testBit st.1 ∧ b.testBit st.2).card

/-- The grade `|S|` of the blade with integer `a`: the number of binary digits of `a` below `m`. -/
def grade (m a : ℕ) : ℕ :=
  (univ.filter fun s : Fin m => a.testBit s).card

/-- The sign `(-1)^N(S, T) ∏_{s ∈ S ∩ T} ε s` of `e_S e_T` in the Clifford algebra whose generator
`e_{s+1}` squares to `ε s`, where `S` and `T` are the binary digits of `a` and `b`. -/
def sign {R : Type*} [CommRing R] {m : ℕ} (ε : Fin m → R) (a b : ℕ) : R :=
  (-1) ^ swaps m a b * ∏ s : Fin m, if a.testBit s ∧ b.testBit s then ε s else 1

/-- The structure constants `e_S e_T = sign ε S T e_{S △ T}` of the Clifford algebra whose
generators square to `ε`, in the basis of blades. -/
def tensor {R : Type*} [CommRing R] {m : ℕ} (ε : Fin m → R) : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R :=
  fun a b c => if (a : ℕ) ^^^ (b : ℕ) = c then sign ε a b else 0

/-- The integer `2^i` of the generator `e_{i+1}`, as an index of the basis of blades. -/
def vector (m : ℕ) (i : Fin m) : Fin (2 ^ m) :=
  ⟨2 ^ (i : ℕ), Nat.pow_lt_pow_right one_lt_two i.2⟩

/-- The parity, in `ZMod 2`, of the number of binary digits of `k` below `m`. -/
def parity (m k : ℕ) : ZMod 2 :=
  ∑ s : Fin m, if k.testBit s then 1 else 0

/-- The integer of the `k`-th subset of even size in increasing order: `2k` plus the parity of the
number of binary digits of `k`. -/
def even (m k : ℕ) : ℕ :=
  2 * k + if parity m k = 1 then 1 else 0

/-- The structure constants of the even subalgebra of the Clifford algebra whose generators square
to `ε`, in its basis of blades of even grade in increasing order. -/
def evenTensor {R : Type*} [CommRing R] {m : ℕ} (ε : Fin m → R) :
    Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R :=
  fun a b c => if even m a ^^^ even m b = even m c then sign ε (even m a) (even m b) else 0

variable {R : Type*} [CommRing R] {m : ℕ}

theorem neg_one_pow_card_filter {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (-1 : R) ^ (univ.filter P).card = ∏ x, if P x then -1 else 1 := by
  rw [prod_ite]
  simp

/-- The sign of a product with `e_∅` on the left is `1`. -/
theorem sign_zero_left (ε : Fin m → R) (b : ℕ) : sign ε 0 b = 1 := by
  simp [sign, swaps]

/-- The sign of a product with `e_∅` on the right is `1`. -/
theorem sign_zero_right (ε : Fin m → R) (a : ℕ) : sign ε a 0 = 1 := by
  simp [sign, swaps]

private theorem pair_factor (A B B' C' : Bool) (h : Prop) [Decidable h] :
    ((if h ∧ A = true ∧ B' = true then -1 else 1 : R) *
        if h ∧ (A ^^ B) = true ∧ C' = true then -1 else 1) =
      (if h ∧ B = true ∧ C' = true then -1 else 1) *
        if h ∧ A = true ∧ (B' ^^ C') = true then -1 else 1 := by
  by_cases hh : h <;> cases A <;> cases B <;> cases B' <;> cases C' <;> simp [hh]

private theorem square_factor (A B C : Bool) (e : R) :
    ((if A = true ∧ B = true then e else 1) * if (A ^^ B) = true ∧ C = true then e else 1) =
      (if B = true ∧ C = true then e else 1) * if A = true ∧ (B ^^ C) = true then e else 1 := by
  cases A <;> cases B <;> cases C <;> simp

/-- The signs form a cocycle, which makes the product associative. -/
theorem sign_cocycle (ε : Fin m → R) (a b c : ℕ) :
    sign ε a b * sign ε (a ^^^ b) c = sign ε b c * sign ε a (b ^^^ c) := by
  have key : ∀ x y z w x' y' z' w' : R, x * z = x' * z' → y * w = y' * w' →
      x * y * (z * w) = x' * y' * (z' * w') := fun x y z w x' y' z' w' h₁ h₂ => by
    rw [mul_mul_mul_comm, h₁, h₂, mul_mul_mul_comm]
  simp only [sign, swaps, neg_one_pow_card_filter]
  refine key _ _ _ _ _ _ _ _ ?_ ?_ <;> rw [← prod_mul_distrib, ← prod_mul_distrib]
  · refine prod_congr rfl fun st _ => ?_
    simp only [Nat.testBit_xor]
    exact pair_factor _ _ _ _ _
  · refine prod_congr rfl fun s _ => ?_
    simp only [Nat.testBit_xor]
    exact square_factor _ _ _ _

/-- The blade `e_∅` is a left identity. -/
theorem tensor_zero_left (ε : Fin m → R) (j k : Fin (2 ^ m)) :
    tensor ε ⟨0, Nat.two_pow_pos _⟩ j k = if j = k then 1 else 0 := by
  simp [tensor, sign_zero_left, Fin.ext_iff]

/-- The blade `e_∅` is a right identity. -/
theorem tensor_zero_right (ε : Fin m → R) (i k : Fin (2 ^ m)) :
    tensor ε i ⟨0, Nat.two_pow_pos _⟩ k = if i = k then 1 else 0 := by
  simp [tensor, sign_zero_right, Fin.ext_iff]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc (ε : Fin m → R) (i j k l : Fin (2 ^ m)) :
    ∑ n, tensor ε i j n * tensor ε n k l = ∑ n, tensor ε j k n * tensor ε i n l := by
  rw [sum_eq_single ⟨(i : ℕ) ^^^ j, Nat.xor_lt_two_pow i.2 j.2⟩
      (fun n _ hn => by simp [tensor, Ne.symm (Fin.val_ne_of_ne hn)]) (by simp),
    sum_eq_single ⟨(j : ℕ) ^^^ k, Nat.xor_lt_two_pow j.2 k.2⟩
      (fun n _ hn => by simp [tensor, Ne.symm (Fin.val_ne_of_ne hn)]) (by simp)]
  simp only [tensor, ↓reduceIte, Nat.xor_assoc, mul_ite, mul_zero]
  split_ifs
  · exact sign_cocycle _ _ _ _
  · rfl

/-! ### Blades of even grade -/

/-- The parity of the digits of an exclusive or is the sum of the parities. -/
theorem parity_xor (a b : ℕ) : parity m (a ^^^ b) = parity m a + parity m b := by
  simp only [parity, ← sum_add_distrib, Nat.testBit_xor]
  refine sum_congr rfl fun s _ => ?_
  cases a.testBit s <;> cases b.testBit s <;> decide

/-- Splitting off the lowest binary digit. -/
theorem parity_succ (x : ℕ) :
    parity (m + 1) x = (if x.testBit 0 then 1 else 0) + parity m (x / 2) := by
  simp only [parity, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_div_two]
  rfl

/-- A digit at position `m` or above does not occur below `2^m`. -/
theorem parity_succ_of_lt {x : ℕ} (hx : x < 2 ^ m) : parity (m + 1) x = parity m x := by
  simp only [parity, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    Nat.testBit_lt_two_pow hx, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- The indices `even m k` are below `2^m` for `k < 2^(m-1)`. -/
theorem even_lt {k : ℕ} (hk : k < 2 ^ (m - 1)) : even m k < 2 ^ m := by
  rcases m with _ | m
  · simp only [Nat.zero_sub, pow_zero, Nat.lt_one_iff] at hk
    subst hk
    simp [even, parity]
  · simp only [Nat.add_sub_cancel, pow_succ] at hk ⊢
    unfold even
    split_ifs <;> omega

/-- The index `even m k` of the `k`-th blade of even grade among all `2^m` blades. -/
def evenIndex (m : ℕ) (k : Fin (2 ^ (m - 1))) : Fin (2 ^ m) :=
  ⟨even m k, even_lt k.2⟩

/-- Halving `even m k` gives back `k`. -/
theorem even_div_two (k : ℕ) : even m k / 2 = k := by
  unfold even
  split_ifs <;> omega

/-- The map `k ↦ even m k` is injective. -/
theorem even_injective : Function.Injective (even m) := fun a b h => by
  rw [← even_div_two (m := m) a, h, even_div_two]

/-- The map `k ↦ even m k` is strictly increasing. -/
theorem even_strictMono : StrictMono (even m) := fun a b h => by
  unfold even
  split_ifs <;> omega

/-- The blade `even m k` has even grade. -/
theorem parity_even {k : ℕ} (hk : k < 2 ^ (m - 1)) : parity m (even m k) = 0 := by
  rcases m with _ | m
  · simp [parity]
  · simp only [Nat.add_sub_cancel] at hk
    have h2 : even (m + 1) k / 2 = k := even_div_two k
    rw [parity_succ, h2, ← parity_succ_of_lt hk]
    have h0 : (even (m + 1) k).testBit 0 = decide (parity (m + 1) k = 1) := by
      rw [Nat.testBit_zero]
      unfold even
      split_ifs with h <;> simp [h]
    rw [h0]
    generalize parity (m + 1) k = t
    fin_cases t <;> decide

/-- Every integer below `2^m` with an even number of binary digits is `even m` of its half. -/
theorem even_div_two_of_parity {x : ℕ} (hx : x < 2 ^ m) (hp : parity m x = 0) :
    even m (x / 2) = x := by
  rcases m with _ | m
  · simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx
    simp [even, parity]
  · have hx2 : x / 2 < 2 ^ m := by rw [pow_succ] at hx; omega
    rw [parity_succ] at hp
    rw [even, parity_succ_of_lt hx2]
    have hb : (if x.testBit 0 then (1 : ZMod 2) else 0) = parity m (x / 2) := by
      rw [← neg_eq_of_add_eq_zero_left hp, ZMod.neg_eq_self_mod_two]
    rw [← hb, Nat.testBit_zero]
    by_cases h : x % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_ne_one]
      omega

/-- Halving an integer below `2^m` gives an integer below `2^(m-1)`. -/
theorem div_two_lt {x : ℕ} (hx : x < 2 ^ m) : x / 2 < 2 ^ (m - 1) := by
  rcases m with _ | m
  · simp only [pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  · rw [pow_succ] at hx
    simp only [Nat.add_sub_cancel]
    omega

/-- The exclusive or of two blades of even grade is the blade of even grade with the half of its
integer as index. -/
theorem exists_even_eq_xor (i j : Fin (2 ^ (m - 1))) :
    ∃ u : Fin (2 ^ (m - 1)), even m u = even m i ^^^ even m j := by
  have hlt : even m i ^^^ even m j < 2 ^ m := Nat.xor_lt_two_pow (even_lt i.2) (even_lt j.2)
  refine ⟨⟨_, div_two_lt hlt⟩, even_div_two_of_parity hlt ?_⟩
  rw [parity_xor, parity_even i.2, parity_even j.2, add_zero]

/-- The blade `e_∅` has index `0` among the blades of even grade. -/
theorem even_zero : even m 0 = 0 := by
  simp [even, parity]

/-- The blade `e_∅` is a left identity of the even subalgebra. -/
theorem evenTensor_zero_left (ε : Fin m → R) (j k : Fin (2 ^ (m - 1))) :
    evenTensor ε ⟨0, Nat.two_pow_pos _⟩ j k = if j = k then 1 else 0 := by
  simp only [evenTensor, even_zero, Nat.zero_xor, sign_zero_left]
  by_cases h : j = k
  · simp [h]
  · simp [h, even_injective.ne (Fin.val_ne_of_ne h)]

/-- The blade `e_∅` is a right identity of the even subalgebra. -/
theorem evenTensor_zero_right (ε : Fin m → R) (i k : Fin (2 ^ (m - 1))) :
    evenTensor ε i ⟨0, Nat.two_pow_pos _⟩ k = if i = k then 1 else 0 := by
  simp only [evenTensor, even_zero, Nat.xor_zero, sign_zero_right]
  by_cases h : i = k
  · simp [h]
  · simp [h, even_injective.ne (Fin.val_ne_of_ne h)]

/-- The structure constants of the even subalgebra satisfy the associativity equations. -/
theorem evenTensor_assoc (ε : Fin m → R) (i j k l : Fin (2 ^ (m - 1))) :
    ∑ n, evenTensor ε i j n * evenTensor ε n k l =
      ∑ n, evenTensor ε j k n * evenTensor ε i n l := by
  obtain ⟨u, hu⟩ := exists_even_eq_xor i j
  obtain ⟨v, hv⟩ := exists_even_eq_xor j k
  have hne : ∀ {w n : Fin (2 ^ (m - 1))}, n ≠ w → even m w ≠ even m n := fun h =>
    even_injective.ne (Fin.val_ne_of_ne (Ne.symm h))
  rw [sum_eq_single u (fun n _ hn => by simp [evenTensor, ← hu, hne hn]) (by simp),
    sum_eq_single v (fun n _ hn => by simp [evenTensor, ← hv, hne hn]) (by simp)]
  simp only [evenTensor, ← hu, ← hv, ↓reduceIte, mul_ite, mul_zero]
  rw [hu, hv, Nat.xor_assoc]
  split_ifs
  · exact sign_cocycle _ _ _ _
  · rfl

end Blade

/-! ### Changing the coefficient ring -/

/-- A ring homomorphism `f` applied to the coordinates of a product is the product of the images,
when `f` maps the structure constants `T` to `T'`. -/
theorem StructAlg.map_mul_apply {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') {d : ℕ}
    {T : Tensor d d d S} {T' : Tensor d d d S'} (hT : ∀ i j k, f (T i j k) = T' i j k)
    {x y : StructAlg S T} {x' y' : StructAlg S' T'} (hx : ∀ k, f (x k) = x' k)
    (hy : ∀ k, f (y k) = y' k) (k : Fin d) : f ((x * y) k) = (x' * y') k := by
  simp only [StructAlg.mul_apply, map_sum, map_mul, hT, hx, hy]

/-- A ring homomorphism maps the signs of blades to the signs for the image squares. -/
theorem Blade.map_sign {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') {m : ℕ}
    (ε : Fin m → S) (a b : ℕ) : f (Blade.sign ε a b) = Blade.sign (f ∘ ε) a b := by
  simp only [Blade.sign, map_mul, map_pow, map_neg, map_one, map_prod, apply_ite f,
    Function.comp_apply]

/-- The coordinates of a finite sum are the sums of the coordinates. -/
theorem StructAlg.sum_apply {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R} {ι : Type*}
    (s : Finset ι) (f : ι → StructAlg R T) (k : Fin d) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k :=
  congrFun (map_sum (StructAlg.equivFun : StructAlg R T ≃ₗ[R] (Fin d → R)) f s) k |>.trans
    (Finset.sum_apply k s fun i => StructAlg.equivFun (f i))

/-- The linear map that multiplies each basis element `e_a` by `c a` multiplies the coordinate at
`a` by `c a`. -/
theorem StructAlg.constr_smul_basis_apply {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (c : Fin d → R) (x : StructAlg R T) (k : Fin d) :
    (StructAlg.basis.constr R fun a => c a • (StructAlg.basis a : StructAlg R T)) x k =
      c k * x k := by
  rw [Module.Basis.constr_apply_fintype, StructAlg.sum_apply]
  simp only [Module.Basis.equivFun_apply, StructAlg.basis_repr, StructAlg.smul_apply,
    StructAlg.basis_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  ring

/-- The linear map that sends each basis element `e_a` to `c a • e_{σ a}`, for an involution `σ`,
has the coordinate `c (σ k) * x (σ k)` at `k`. -/
theorem StructAlg.constr_smul_basis_involutive_apply {R : Type*} [CommRing R] {d : ℕ}
    {T : Tensor d d d R} (σ : Fin d → Fin d) (hσ : Function.Involutive σ) (c : Fin d → R)
    (x : StructAlg R T) (k : Fin d) :
    (StructAlg.basis.constr R fun a => c a • (StructAlg.basis (σ a) : StructAlg R T)) x k =
      c (σ k) * x (σ k) := by
  rw [Module.Basis.constr_apply_fintype, StructAlg.sum_apply]
  simp only [Module.Basis.equivFun_apply, StructAlg.basis_repr, StructAlg.smul_apply,
    StructAlg.basis_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ k) (fun b _ hb => by
    simp only [show σ b ≠ k from fun h => hb (by rw [← h, hσ]), ↓reduceIte]) (by simp), hσ]
  simp only [↓reduceIte]
  ring

/-- The linear map on `StructAlg R T` that multiplies the coordinate at each index `a` by `c a`. -/
def StructAlg.diagMap {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R} (c : Fin d → R) :
    StructAlg R T →ₗ[R] StructAlg R T where
  toFun x := StructAlg.equivFun.symm fun a => c a * x a
  map_add' x y := StructAlg.ext fun a => by
    change c a * (x a + y a) = c a * x a + c a * y a
    ring
  map_smul' r x := StructAlg.ext fun a => by
    change c a * (r * x a) = r * (c a * x a)
    ring

/-- The coordinates of `StructAlg.diagMap c x`. -/
@[simp] theorem StructAlg.diagMap_apply {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (c : Fin d → R) (x : StructAlg R T) (a : Fin d) : StructAlg.diagMap c x a = c a * x a := rfl

/-- The linear map that multiplies each basis element `e_a` by `c a` is `StructAlg.diagMap c`. -/
theorem StructAlg.constr_eq_diagMap {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (c : Fin d → R) :
    (StructAlg.basis.constr R fun a => c a • (StructAlg.basis a : StructAlg R T)) =
      StructAlg.diagMap c :=
  LinearMap.ext fun x => StructAlg.ext fun k => StructAlg.constr_smul_basis_apply c x k

/-! ### The Clifford algebras `Cl_{p,q}(R)` -/

namespace CliffordAlgebras

variable {p q : ℕ} {R : Type*} [CommRing R]

/-- The coordinates in the basis of blades are the entries. -/
@[simp] theorem basis_repr (x : CliffordAlgebras p q R) (k : Fin (2 ^ (p + q))) :
    (basis p q R).repr x k = x k := rfl

/-- The structure tensor of `Cl_{p,q}(R)` in the basis of blades is `tensor p q R`. -/
theorem structureTensor_basis' : structureTensor (basis p q R) = tensor p q R :=
  StructAlg.structureTensor_basis

/-- The structure constants of `Cl_{p,q}(R)` are those of the Clifford algebra whose generators
`e_{i+1}` square to `1` for `i < p` and to `-1` otherwise. -/
theorem tensor_eq_blade :
    tensor p q R = Blade.tensor fun i : Fin (p + q) => if p ≤ (i : ℕ) then -1 else 1 := by
  funext a b c
  simp only [tensor, Blade.tensor, sign, Blade.sign, Blade.swaps, Blade.neg_one_pow_card_filter]
  congr 2
  refine prod_congr rfl fun s _ => ?_
  by_cases h1 : p ≤ (s : ℕ) <;> by_cases h2 : (a : ℕ).testBit s ∧ (b : ℕ).testBit s <;>
    simp [h1, h2]

/-- A ring homomorphism maps the structure constants over `R` to those over its target. -/
theorem map_tensor {S : Type*} [CommRing S] (f : R →+* S) (a b c : Fin (2 ^ (p + q))) :
    f (tensor p q R a b c) = tensor p q S a b c := by
  simp only [tensor, sign, apply_ite f, map_mul, map_pow, map_neg, map_one, map_zero]

/-- The coordinates of the reversion of `x`: the coordinate at `e_S` is multiplied by
`(-1)^(|S|(|S|-1)/2)`. -/
theorem cliffordReversion_apply (x : CliffordAlgebras p q R) (a : Fin (2 ^ (p + q))) :
    cliffordReversion p q R x a =
      (-1) ^ ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card *
        ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card - 1) / 2) * x a :=
  StructAlg.constr_smul_basis_apply _ x a

end CliffordAlgebras

/-! ### Lie brackets carried to commutators -/

section Lie

variable {L A : Type*} [NonUnitalNonAssocRing L] [Ring A]

/-- A product that an injective additive map carries to the commutator `ab - ba` is alternating. -/
theorem lie_self_of_injective (φ : L →+ A) (hφ : Function.Injective φ)
    (h : ∀ x y, φ (x * y) = φ x * φ y - φ y * φ x) (x : L) : x * x = 0 :=
  hφ (by rw [h, sub_self, map_zero])

/-- A product that an injective additive map carries to the commutator `ab - ba` satisfies the
Jacobi identity in Leibniz form. -/
theorem leibniz_of_injective (φ : L →+ A) (hφ : Function.Injective φ)
    (h : ∀ x y, φ (x * y) = φ x * φ y - φ y * φ x) (x y z : L) :
    x * (y * z) = x * y * z + y * (x * z) :=
  hφ (by simp only [map_add, h]; noncomm_ring)

end Lie

/-- The linear map `x ↦ ∑ a, x a • B a` from `StructAlg R T` to an `R`-module, for a family `B`. -/
noncomputable def StructAlg.sumSMul {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    {A : Type*} [AddCommGroup A] [Module R A] (B : Fin d → A) : StructAlg R T →ₗ[R] A :=
  (Fintype.linearCombination R B).comp (StructAlg.equivFun : StructAlg R T ≃ₗ[R] _).toLinearMap

/-- The value of `StructAlg.sumSMul B` at `x` is `∑ a, x a • B a`. -/
theorem StructAlg.sumSMul_apply {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    {A : Type*} [AddCommGroup A] [Module R A] (B : Fin d → A) (x : StructAlg R T) :
    StructAlg.sumSMul B x = ∑ a, x a • B a :=
  Fintype.linearCombination_apply R B x

/-- If the structure constants `T` express the commutators of a family `B` in an `R`-algebra,
`[B a, B b] = ∑ c, T a b c • B c`, then `x ↦ ∑ a, x a • B a` carries the product of `StructAlg R T`
to the commutator. -/
theorem StructAlg.sumSMul_mul {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    {A : Type*} [Ring A] [Algebra R A] (B : Fin d → A)
    (hB : ∀ a b, ∑ c, T a b c • B c = B a * B b - B b * B a) (x y : StructAlg R T) :
    StructAlg.sumSMul B (x * y) =
      StructAlg.sumSMul B x * StructAlg.sumSMul B y -
        StructAlg.sumSMul B y * StructAlg.sumSMul B x := by
  have hL : StructAlg.sumSMul B (x * y) = ∑ a, ∑ b, (x a * y b) • ∑ c, T a b c • B c := by
    rw [StructAlg.sumSMul_apply]
    simp only [StructAlg.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [show T a b c * x a * y b = x a * y b * T a b c by ring]
  have hR : StructAlg.sumSMul B x * StructAlg.sumSMul B y -
      StructAlg.sumSMul B y * StructAlg.sumSMul B x =
        ∑ a, ∑ b, (x a * y b) • (B a * B b - B b * B a) := by
    simp only [StructAlg.sumSMul_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib, smul_sub, mul_comm (y _) (x _)]
    exact Finset.sum_comm
  rw [hL, hR]
  simp only [hB]

/-- The map `x ↦ ∑ a, x a • B a` is injective for a linearly independent family `B`. -/
theorem StructAlg.sumSMul_injective {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    {A : Type*} [AddCommGroup A] [Module R A] {B : Fin d → A} (hind : LinearIndependent R B) :
    Function.Injective (StructAlg.sumSMul (T := T) B) := fun _ _ h =>
  StructAlg.equivFun.injective
    ((linearIndependent_iff_injective_fintypeLinearCombination.mp hind) h)

/-- Structure constants that express the commutators of a linearly independent family `B` give an
alternating product. -/
theorem StructAlg.mul_self_of_commutator {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    {A : Type*} [Ring A] [Algebra R A] (B : Fin d → A)
    (hB : ∀ a b, ∑ c, T a b c • B c = B a * B b - B b * B a) (hind : LinearIndependent R B)
    (x : StructAlg R T) : x * x = 0 :=
  lie_self_of_injective (StructAlg.sumSMul B).toAddMonoidHom (StructAlg.sumSMul_injective hind)
    (StructAlg.sumSMul_mul B hB) x

/-- Structure constants that express the commutators of a linearly independent family `B` give a
product satisfying the Jacobi identity in Leibniz form. -/
theorem StructAlg.leibniz_of_commutator {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    {A : Type*} [Ring A] [Algebra R A] (B : Fin d → A)
    (hB : ∀ a b, ∑ c, T a b c • B c = B a * B b - B b * B a) (hind : LinearIndependent R B)
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) :=
  leibniz_of_injective (StructAlg.sumSMul B).toAddMonoidHom (StructAlg.sumSMul_injective hind)
    (StructAlg.sumSMul_mul B hB) x y z

/-- The Killing form `tr(ad_x ad_y)` of a Lie algebra given by structure constants, computed in the
standard basis: `∑ c, (x (y e_c))_c`. -/
theorem StructAlg.killingForm_eq {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (h₁ : ∀ x : StructAlg R T, x * x = 0)
    (h₂ : ∀ x y z : StructAlg R T, x * (y * z) = x * y * z + y * (x * z)) (x y : StructAlg R T) :
    @killingForm R (StructAlg R T) _ (StructAlg.lieRing h₁ h₂) (StructAlg.lieAlgebra h₁ h₂) x y =
      ∑ c, (x * (y * (StructAlg.equivFun.symm (Pi.single c 1) : StructAlg R T))) c := by
  let _ := StructAlg.lieRing h₁ h₂
  let _ := StructAlg.lieAlgebra h₁ h₂
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace R StructAlg.basis, Matrix.trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, StructAlg.basis_repr]
  simp only [StructAlg.basis, Module.Basis.coe_ofEquivFun, LinearMap.coe_comp,
    Function.comp_apply, LieAlgebra.ad_apply]
  rfl

/-- Structure constants with `T a a c = 0` and `T a b c = -T b a c` give an alternating product. -/
theorem StructAlg.mul_self_of_tensor {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (hdiag : ∀ a c, T a a c = 0) (hanti : ∀ a b c, T a b c = -T b a c) (x : StructAlg R T) :
    x * x = 0 := by
  refine StructAlg.ext fun c => ?_
  rw [StructAlg.mul_apply, StructAlg.zero_apply, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp => ?_)
    (fun p _ => Finset.mem_univ _) (fun p _ => Prod.swap_swap p)
  · simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hanti p.2 p.1 c]
    ring
  · intro h
    apply hp
    have : p.1 = p.2 := (Prod.ext_iff.mp h).1.symm
    rw [this, hdiag]
    ring

/-- Structure constants satisfying the Jacobi equations
`∑ m, T b c m T a m e = ∑ m, T a b m T m c e + ∑ m, T a c m T b m e` give a product satisfying the
Jacobi identity in Leibniz form. -/
theorem StructAlg.leibniz_of_tensor {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (hjac : ∀ a b c e, ∑ m, T b c m * T a m e =
      ∑ m, T a b m * T m c e + ∑ m, T a c m * T b m e)
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) := by
  refine StructAlg.ext fun e => ?_
  have r1 : ∀ f : Fin d → Fin d → Fin d → R, ∑ m, ∑ b, ∑ c, f b c m = ∑ b, ∑ c, ∑ m, f b c m :=
    fun f => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have r2 : ∀ f : Fin d → Fin d → Fin d → Fin d → R,
      ∑ m, ∑ c, ∑ a, ∑ b, f a b c m = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m := fun f =>
    calc ∑ m, ∑ c, ∑ a, ∑ b, f a b c m = ∑ c, ∑ m, ∑ a, ∑ b, f a b c m := Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ m, ∑ b, f a b c m := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ m, f a b c m :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, ∑ m, f a b c m := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have r3 : ∀ f : Fin d → Fin d → Fin d → Fin d → R,
      ∑ b, ∑ m, ∑ a, ∑ c, f a b c m = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m := fun f =>
    calc ∑ b, ∑ m, ∑ a, ∑ c, f a b c m = ∑ b, ∑ a, ∑ m, ∑ c, f a b c m :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ m, ∑ c, f a b c m := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h1 : (x * (y * z)) e =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, T b c m * T a m e := by
    simp only [StructAlg.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => (r1 _).trans ?_
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun m _ => by ring
  have h2 : (x * y * z) e =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, T a b m * T m c e := by
    simp only [StructAlg.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine (r2 _).trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => by ring
  have h3 : (y * (x * z)) e =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, T a c m * T b m e := by
    simp only [StructAlg.mul_apply, Finset.mul_sum]
    refine (r3 _).trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => by ring
  rw [StructAlg.add_apply, h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hjac, mul_add]

/-- Structure constants `T a b c = κ φ(S a b c)` that are a multiple of the image under a ring
homomorphism `φ` of structure constants `S` which are alternating and satisfy the Jacobi equations
are again alternating and satisfy the Jacobi equations. -/
theorem StructAlg.lie_tensor_of_map {S R : Type*} [CommRing S] [CommRing R] (φ : S →+* R) (κ : R)
    {d : ℕ} {Ts : Tensor d d d S} {T : Tensor d d d R} (hT : ∀ a b c, T a b c = κ * φ (Ts a b c))
    (hdiag : ∀ a c, Ts a a c = 0) (hanti : ∀ a b c, Ts a b c = -Ts b a c)
    (hjac : ∀ a b c e, ∑ m, Ts b c m * Ts a m e =
      ∑ m, Ts a b m * Ts m c e + ∑ m, Ts a c m * Ts b m e) :
    (∀ a c, T a a c = 0) ∧ (∀ a b c, T a b c = -T b a c) ∧
      (∀ a b c e, ∑ m, T b c m * T a m e = ∑ m, T a b m * T m c e + ∑ m, T a c m * T b m e) := by
  refine ⟨fun a c => by rw [hT, hdiag, map_zero, mul_zero],
    fun a b c => by rw [hT, hT, hanti, map_neg, mul_neg], fun a b c e => ?_⟩
  have hκ : ∀ u v : Fin d → S, ∑ m, κ * φ (u m) * (κ * φ (v m)) =
      κ * κ * φ (∑ m, u m * v m) := fun u v => by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul]; ring
  simp only [hT]
  rw [hκ (fun m => Ts b c m) (fun m => Ts a m e), hκ (fun m => Ts a b m) (fun m => Ts m c e),
    hκ (fun m => Ts a c m) (fun m => Ts b m e), ← mul_add, ← map_add, hjac]

/-! ### Inverses as rational functions -/

section Inverse

open StraightLine.Division (vars RatFun)


/-- The matrix of left multiplication by the generic element of a unital algebra, the matrix of
`inverseRational`, has a nonzero determinant: at the coordinates of `1` it is the identity. -/
theorem inverseRational_det_ne_zero {F A : Type*} [Field F] [Ring A] [Algebra F A] {d : ℕ}
    (b : Module.Basis (Fin d) F A) :
    (Matrix.of fun o j => ∑ i, algebraMap F (RatFun d F) (structureTensor b i j o) *
      vars d F i).det ≠ 0 := by
  let P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) F) :=
    Matrix.of fun o j => ∑ i, MvPolynomial.C (structureTensor b i j o) * MvPolynomial.X i
  have hP : (Matrix.of fun o j => ∑ i, algebraMap F (RatFun d F) (structureTensor b i j o) *
      vars d F i) = (algebraMap (MvPolynomial (Fin d) F) (RatFun d F)).mapMatrix P := by
    ext o j
    simp only [P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      vars, MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin d) F)
        (RatFun d F)]
  have h1 : (MvPolynomial.eval (b.repr 1 : Fin d → F)).mapMatrix P = 1 := by
    ext o j
    have key : ∑ i, b.repr (b i * b j) o * b.repr 1 i = b.repr (b j) o := by
      conv_rhs => rw [← one_mul (b j), ← b.sum_repr 1, Finset.sum_mul, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, structureTensor_apply, key, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [hP, ← RingHom.map_det, ne_eq,
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) F) (RatFun d F))]
  intro h
  have := congrArg (MvPolynomial.eval (b.repr 1 : Fin d → F)) h
  rw [RingHom.map_det, h1, Matrix.det_one, map_zero] at this
  exact one_ne_zero this

/-- A vector `y` that the matrix of left multiplication by the generic element sends to the
coordinates of `1` is `inverseRational b`. -/
theorem inverseRational_eq_of_mulVec {F A : Type*} [Field F] [Ring A] [Algebra F A] {d : ℕ}
    (b : Module.Basis (Fin d) F A) (y : Fin d → RatFun d F)
    (hy : (Matrix.of fun o j => ∑ i, algebraMap F (RatFun d F) (structureTensor b i j o) *
      vars d F i).mulVec y = fun o => algebraMap F (RatFun d F) (b.repr 1 o)) :
    inverseRational b = y := by
  rw [inverseRational, ← hy, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (inverseRational_det_ne_zero b)),
    Matrix.one_mulVec]

end Inverse

end Catalogue
