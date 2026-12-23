import Catalogue.Basic

/-! Helpers shared by the definitions of the nilpotent Lie algebras, the Lie algebras of prime
characteristic, the Leibniz, Zinbiel, pre-Lie and Novikov algebras, and the quandle algebras.

* `associatorMap R A` is the trilinear map `(x, y, z) ↦ (xy)z - x(yz)` of an algebra `A`, and
  `commutatorMap R A` is the bilinear map `(x, y) ↦ xy - yx`.
* For an algebra `StructAlg R T` given by a structure tensor `T`, `StructAlg.mul_self_of_tensor`
  derives `x * x = 0` from an alternating tensor, and `StructAlg.leibniz_of_tensor` derives the
  Jacobi identity in the Leibniz form `x(yz) = (xy)z + y(xz)` from the same identity on basis
  elements. `StructAlg.leibniz_of_monomial` specializes it to tensors with at most one nonzero
  output per pair of inputs, `e_a e_b = w a b e_{s a b}`.
* `StructAlg.mul_mul_eq_zero` and `StructAlg.mul_mul_eq_zero'` show that every product of three
  elements vanishes when the products of basis elements lie in the span of basis elements that
  annihilate everything, as in a two-step nilpotent algebra. -/

namespace Catalogue

open OpenTanuki Finset Module

/-! ### Associator and commutator -/

section Maps

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- The associator of an algebra `A`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def associatorMap : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compr₂ (LinearMap.mul R A) -
    (LinearMap.llcomp R A A A ∘ₗ LinearMap.mul R A).compl₂ (LinearMap.mul R A)

/-- The commutator of an algebra `A`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def commutatorMap : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mul R A - (LinearMap.mul R A).flip

variable {R A}

/-- The value of the associator map is `(xy)z - x(yz)`. -/
@[simp] theorem associatorMap_apply (x y z : A) :
    associatorMap R A x y z = x * y * z - x * (y * z) := rfl

/-- The value of the commutator map is `xy - yx`. -/
@[simp] theorem commutatorMap_apply (x y : A) : commutatorMap R A x y = x * y - y * x := rfl

end Maps

/-- The coordinates of a product in a basis `b` are given by the structure tensor of `b`:
`b.repr (x * y) k = ∑ i j, structureTensor b i j k * b.repr x i * b.repr y j`. -/
theorem repr_mul {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {d : ℕ} (b : Basis (Fin d) R A) (x y : A)
    (k : Fin d) :
    b.repr (x * y) k = ∑ i, ∑ j, structureTensor b i j k * b.repr x i * b.repr y j := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    structureTensor_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Sums -/

/-- A double sum of terms `f i j` that change sign when `i` and `j` are exchanged and vanish
when `i = j` is zero, over every commutative ring. -/
theorem sum_sum_eq_zero_of_antisymm {M : Type*} [AddCommGroup M] :
    ∀ {d : ℕ} (f : Fin d → Fin d → M), (∀ i j, f j i = -f i j) → (∀ i, f i i = 0) →
      ∑ i, ∑ j, f i j = 0
  | 0, _, _, _ => by simp
  | d + 1, f, h1, h2 => by
    simp only [Fin.sum_univ_succ, h2, zero_add, sum_add_distrib]
    rw [sum_sum_eq_zero_of_antisymm (fun i j => f i.succ j.succ) (fun i j => h1 _ _)
      (fun i => h2 _), add_zero, ← sum_add_distrib]
    exact sum_eq_zero fun j _ => by rw [h1 0 j.succ, neg_add_cancel]

/-- A sum over `Fin n` of terms that vanish except at the index with value `t`. -/
theorem sum_ite_val_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (t : ℕ) (f : Fin n → M) :
    ∑ m : Fin n, (if (m : ℕ) = t then f m else 0) = if h : t < n then f ⟨t, h⟩ else 0 := by
  split_ifs with h
  · rw [sum_eq_single ⟨t, h⟩ (fun b _ hb => by simp [← Fin.val_inj, ne_eq] at hb ⊢; simp [hb])
      (by simp)]
    simp
  · exact sum_eq_zero fun m _ => by
      have : (m : ℕ) ≠ t := fun e => h (e ▸ m.2)
      simp [this]

/-! ### Digits -/

/-- The base-`b` digits of `t` as a vector of length `len`, most significant first: the entry at
`i` is `⌊t / b^(len - 1 - i)⌋ mod b`. For `t < b^len` this lists the vectors of digits in
lexicographic order as `t` increases. -/
def digitsVec (b len t : ℕ) : Fin len → ℕ := fun i => t / b ^ (len - 1 - i) % b

/-! ### Identities of algebras given by structure constants -/

namespace StructAlg

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The coordinates of `e_i x` are `∑ m, T i m l * x m`. -/
theorem basis_mul_apply (i : Fin d) (x : StructAlg R T) (l : Fin d) :
    ((basis i : StructAlg R T) * x) l = ∑ m, T i m l * x m := by
  rw [mul_apply, sum_eq_single i (fun a _ ha => by simp [basis_apply, Ne.symm ha]) (by simp)]
  simp [basis_apply]

/-- The coordinates of `x e_k` are `∑ m, T m k l * x m`. -/
theorem mul_basis_apply (x : StructAlg R T) (k l : Fin d) :
    (x * (basis k : StructAlg R T)) l = ∑ m, T m k l * x m := by
  rw [mul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single k (fun b _ hb => by simp [basis_apply, Ne.symm hb]) (by simp)]
  simp [basis_apply]

/-- The product of two basis elements is the element whose coordinates are the structure
constants. -/
theorem basis_mul_basis (i j : Fin d) :
    (basis i * basis j : StructAlg R T) = equivFun.symm fun k => T i j k :=
  ext fun k => basis_mul_basis_apply i j k

/-- The coordinates of the element with coordinate vector `f` are the entries of `f`. -/
theorem equivFun_symm_apply' (f : Fin d → R) (k : Fin d) :
    (equivFun.symm f : StructAlg R T) k = f k := rfl

/-- An alternating structure tensor, `T i j k = -T j i k` and `T i i k = 0`, gives `x * x = 0`. -/
theorem mul_self_of_tensor (h1 : ∀ i j k, T j i k = -T i j k) (h2 : ∀ i k, T i i k = 0)
    (x : StructAlg R T) : x * x = 0 :=
  ext fun k => by
    rw [mul_apply, zero_apply]
    exact sum_sum_eq_zero_of_antisymm _ (fun i j => by rw [h1]; ring) (fun i => by rw [h2]; ring)

/-- Two trilinear expressions in the product of `StructAlg R T` agree when they agree on basis
elements. -/
private theorem trilinear_ext {f g : StructAlg R T →ₗ[R] StructAlg R T →ₗ[R] StructAlg R T →ₗ[R]
    StructAlg R T}
    (h : ∀ i j k l, f (basis i) (basis j) (basis k) l = g (basis i) (basis j) (basis k) l)
    (x y z : StructAlg R T) : f x y z = g x y z := by
  have : f = g := basis.ext fun i => basis.ext fun j => basis.ext fun k => ext fun l => h i j k l
  rw [this]

/-- The trilinear map `(x, y, z) ↦ x(yz)` of `StructAlg R T`. -/
private noncomputable def leftNested : StructAlg R T →ₗ[R] StructAlg R T →ₗ[R] StructAlg R T →ₗ[R]
    StructAlg R T :=
  (LinearMap.llcomp R _ _ _ ∘ₗ LinearMap.mul R (StructAlg R T)).compl₂
    (LinearMap.mul R (StructAlg R T))

/-- The value of `leftNested`. -/
private theorem leftNested_apply (x y z : StructAlg R T) : leftNested x y z = x * (y * z) := rfl

/-- The Jacobi identity in the Leibniz form `x(yz) = (xy)z + y(xz)` holds when it holds on basis
elements, that is, when `∑ m, T j k m * T i m l = ∑ m, T i j m * T m k l + ∑ m, T i k m * T j m l`
for all `i, j, k, l`. -/
theorem leibniz_of_tensor
    (h : ∀ i j k l, ∑ m, T j k m * T i m l = ∑ m, T i j m * T m k l + ∑ m, T i k m * T j m l)
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) := by
  have := trilinear_ext (f := leftNested)
    (g := (LinearMap.mul R (StructAlg R T)).compr₂ (LinearMap.mul R (StructAlg R T)) +
      leftNested.flip) (fun i j k l => by
      simp only [leftNested_apply, LinearMap.add_apply, LinearMap.compr₂_apply,
        LinearMap.mul_apply', LinearMap.flip_apply, add_apply, basis_mul_apply,
        mul_basis_apply, basis_mul_basis, equivFun_symm_apply']
      simp only [mul_comm (T _ _ l)]
      exact h i j k l) x y z
  simpa only [leftNested_apply, LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
    LinearMap.flip_apply] using this

/-- For a structure tensor with at most one nonzero output per pair of basis elements,
`e_a e_b = w a b e_{s a b}`, the basis form of the Jacobi identity is an identity between the
three possible outputs. -/
theorem leibniz_of_monomial (s : Fin d → Fin d → Fin d) (w : Fin d → Fin d → R)
    (hT : ∀ a b c, T a b c = if c = s a b then w a b else 0)
    (h : ∀ i j k l, (if l = s i (s j k) then w j k * w i (s j k) else 0) =
      (if l = s (s i j) k then w i j * w (s i j) k else 0) +
        (if l = s j (s i k) then w i k * w j (s i k) else 0))
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) := by
  refine leibniz_of_tensor (fun i j k l => ?_) x y z
  simp only [hT, ite_mul, zero_mul]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  simp only [mul_ite, mul_zero]
  exact h i j k l

/-- For a structure tensor of the form `e_a e_b = w a b e_{s a b}` whose index map `s` is
associative and commutative in the sense `s (s i j) k = s i (s j k) = s j (s i k)`, as the
addition of a group, the Jacobi identity reduces to the identity
`w j k w i (s j k) = w i j w (s i j) k + w i k w j (s i k)` of the weights. -/
theorem leibniz_of_graded (s : Fin d → Fin d → Fin d) (w : Fin d → Fin d → R)
    (hT : ∀ a b c, T a b c = if c = s a b then w a b else 0)
    (hs1 : ∀ i j k, s (s i j) k = s i (s j k)) (hs2 : ∀ i j k, s j (s i k) = s i (s j k))
    (hw : ∀ i j k, w j k * w i (s j k) = w i j * w (s i j) k + w i k * w j (s i k))
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) :=
  leibniz_of_monomial s w hT (fun i j k l => by
    rw [hs1, hs2]
    split_ifs
    · exact hw i j k
    · simp) x y z

/-- For a structure tensor graded by the index plus one, `e_a e_b = w a b e_{a+b+1}` with the
product zero when `a + b + 1 ≥ d`, the Jacobi identity reduces to an identity of the weights
`w : ℕ → ℕ → R` for the triples whose product stays in range. -/
theorem leibniz_of_additive (w : ℕ → ℕ → R)
    (hT : ∀ a b c : Fin d, T a b c = if (c : ℕ) = a + b + 1 then w a b else 0)
    (hw : ∀ i j k : ℕ, i + j + k + 2 < d →
      w j k * w i (j + k + 1) = w i j * w (i + j + 1) k + w i k * w j (i + k + 1))
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) := by
  refine leibniz_of_tensor (fun i j k l => ?_) x y z
  simp only [hT, ite_mul, zero_mul, sum_ite_val_eq]
  by_cases hl : (l : ℕ) = i + j + k + 2
  · have h1 : (j : ℕ) + k + 1 < d := by omega
    have h2 : (i : ℕ) + j + 1 < d := by omega
    have h3 : (i : ℕ) + k + 1 < d := by omega
    simp only [h1, h2, h3, dite_true, hl, show (i : ℕ) + (j + k + 1) + 1 = i + j + k + 2 by omega,
      show (i : ℕ) + j + 1 + k + 1 = i + j + k + 2 by omega,
      show (j : ℕ) + (i + k + 1) + 1 = i + j + k + 2 by omega, ↓reduceIte]
    exact hw i j k (by omega)
  · have e1 : (l : ℕ) ≠ i + (j + k + 1) + 1 := by omega
    have e2 : (l : ℕ) ≠ i + j + 1 + k + 1 := by omega
    have e3 : (l : ℕ) ≠ j + (i + k + 1) + 1 := by omega
    simp [e1, e2, e3]

/-- For a structure tensor graded by a degree `δ` on indices, `e_a e_b = w a b e_{δ a + δ b}` with
the product zero when `δ a + δ b ≥ d`, where every index `δ a + δ b` has degree equal to itself,
the Jacobi identity reduces to an identity of the weights `w : ℕ → ℕ → R`. -/
theorem leibniz_of_degree (δ : ℕ → ℕ) (hδ : ∀ a b, δ (δ a + δ b) = δ a + δ b) (w : ℕ → ℕ → R)
    (hT : ∀ a b c : Fin d, T a b c = if (c : ℕ) = δ a + δ b then w a b else 0)
    (hw : ∀ i j k : ℕ, i < d → j < d → k < d → δ i + δ j + δ k < d →
      w j k * w i (δ j + δ k) = w i j * w (δ i + δ j) k + w i k * w j (δ i + δ k))
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) := by
  refine leibniz_of_tensor (fun i j k l => ?_) x y z
  simp only [hT, ite_mul, zero_mul, sum_ite_val_eq, hδ]
  by_cases hl : (l : ℕ) = δ i + δ j + δ k
  · have h1 : δ j + δ k < d := by omega
    have h2 : δ i + δ j < d := by omega
    have h3 : δ i + δ k < d := by omega
    simp only [h1, h2, h3, dite_true, hl, show δ i + (δ j + δ k) = δ i + δ j + δ k by omega,
      show δ j + (δ i + δ k) = δ i + δ j + δ k by omega, ↓reduceIte]
    exact hw i j k i.2 j.2 k.2 (by omega)
  · have e1 : (l : ℕ) ≠ δ i + (δ j + δ k) := by omega
    have e2 : (l : ℕ) ≠ δ i + δ j + δ k := hl
    have e3 : (l : ℕ) ≠ δ j + (δ i + δ k) := by omega
    simp [e1, e2, e3]

/-- Every product `(xy)z` vanishes when each basis element `e_m` occurring in a product of basis
elements annihilates every basis element from the left. -/
theorem mul_mul_eq_zero (h : ∀ i j m, T i j m ≠ 0 → ∀ k l, T m k l = 0) (x y z : StructAlg R T) :
    x * y * z = 0 := by
  have := trilinear_ext
    (f := (LinearMap.mul R (StructAlg R T)).compr₂ (LinearMap.mul R (StructAlg R T)))
    (g := 0) (fun i j k l => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.zero_apply,
        mul_basis_apply, basis_mul_basis, equivFun_symm_apply', zero_apply]
      exact sum_eq_zero fun m _ => by
        by_cases hm : T i j m = 0
        · rw [hm, mul_zero]
        · rw [h i j m hm k l, zero_mul]) x y z
  simpa using this

/-- Every product `x(yz)` vanishes when each basis element `e_m` occurring in a product of basis
elements annihilates every basis element from the right. -/
theorem mul_mul_eq_zero' (h : ∀ j k m, T j k m ≠ 0 → ∀ i l, T i m l = 0) (x y z : StructAlg R T) :
    x * (y * z) = 0 := by
  have := trilinear_ext (f := leftNested) (g := 0) (fun i j k l => by
      simp only [leftNested_apply, LinearMap.zero_apply, basis_mul_apply, basis_mul_basis,
        equivFun_symm_apply',
        zero_apply]
      exact sum_eq_zero fun m _ => by
        by_cases hm : T j k m = 0
        · rw [hm, mul_zero]
        · rw [h j k m hm i l, zero_mul]) x y z
  simpa [leftNested_apply] using this

/-- The nonunital ring structure on `StructAlg R T` for an associative product. -/
abbrev nonUnitalRing (mul_assoc : ∀ x y z : StructAlg R T, x * y * z = x * (y * z)) :
    NonUnitalRing (StructAlg R T) :=
  { (inferInstance : NonUnitalNonAssocRing (StructAlg R T)) with
    mul_assoc := mul_assoc }

end StructAlg

end Catalogue
