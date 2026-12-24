import Catalogue.Properties.Support.GroupsDiagrams

/-! The reduction that the properties of the diagram algebras share. Each diagram algebra of the
catalogue has the basis of diagrams `d_0, …, d_{N-1}`, listed by a function `D`, and the structure
constants `T a b c = δ^κ(d_a, d_b)` when stacking `d_a` above `d_b` gives `d_c`, and `0`
otherwise. When the stacked diagram of `d_a` and `d_b` is `d_{P(a, b)}` with `κ(d_a, d_b) = K(a, b)`
for tables `P` and `K`, and the diagrams are distinct, then `d_a d_b = δ^{K(a, b)} d_{P(a, b)}`
(`tensor_eq_table`). Associativity, an identity, and commutativity then follow from equations
between the tables (`isAssociative_of_diagramTable`, `isUnital_of_diagramTable`,
`isCommutative_of_diagramTable`), which for small `n` are checked by evaluation. -/

namespace Catalogue.DiagramAlgebras

open OpenTanuki Properties

variable {F : Type*} [Field F] (δ : F) {N : ℕ} {T : Tensor N N N F}
  (D : ℕ → List ℕ) (st : List ℕ → List ℕ → List ℕ) (κ : List ℕ → List ℕ → ℕ) (P K : ℕ → ℕ → ℕ)

/-- If `T a b c = δ^κ(d_a, d_b)` when stacking `d_a` above `d_b` gives `d_c` and `0` otherwise,
stacking `d_a` above `d_b` gives `d_{P(a, b)}` with `κ(d_a, d_b) = K(a, b)`, and the diagrams
`d_0, …, d_{N-1}` are distinct, then `T a b c = δ^{K(a, b)}` when `c = P(a, b)` and `0`
otherwise. -/
theorem tensor_eq_table
    (hT : ∀ a b c : Fin N, T a b c = if st (D a) (D b) = D c then δ ^ κ (D a) (D b) else 0)
    (hP : ∀ a < N, ∀ b < N, st (D a) (D b) = D (P a b) ∧ κ (D a) (D b) = K a b ∧ P a b < N)
    (hinj : ∀ a < N, ∀ b < N, D a = D b → a = b) (a b c : Fin N) :
    T a b c = if P a b = c then δ ^ K a b else 0 := by
  obtain ⟨h1, h2, h3⟩ := hP a a.2 b b.2
  rw [hT, h1, h2]
  exact if_congr ⟨hinj _ h3 _ c.2, fun h => by rw [h]⟩ rfl rfl

/-- If the structure constants of a diagram algebra are given by the tables `P` and `K` as in
`tensor_eq_table`, and `P(P(a, b), c) = P(a, P(b, c))` and
`K(a, b) + K(P(a, b), c) = K(b, c) + K(a, P(b, c))` for all `a`, `b`, and `c`, then the algebra is
associative. -/
theorem isAssociative_of_diagramTable
    (hT : ∀ a b c : Fin N, T a b c = if st (D a) (D b) = D c then δ ^ κ (D a) (D b) else 0)
    (hP : ∀ a < N, ∀ b < N, st (D a) (D b) = D (P a b) ∧ κ (D a) (D b) = K a b ∧ P a b < N)
    (hinj : ∀ a < N, ∀ b < N, D a = D b → a = b)
    (h : ∀ a < N, ∀ b < N, ∀ c < N,
      P (P a b) c = P a (P b c) ∧ K a b + K (P a b) c = K b c + K a (P b c)) :
    IsAssociative (StructAlg F T) :=
  GroupsDiagrams.isAssociative_of_table (fun a b => δ ^ K a b) P
    (tensor_eq_table δ D st κ P K hT hP hinj) (fun a b => (hP a a.2 b b.2).2.2) fun a b c => by
      obtain ⟨h1, h2⟩ := h a a.2 b b.2 c c.2
      exact ⟨h1, by rw [← pow_add, ← pow_add, h2]⟩

/-- If the structure constants of a diagram algebra are given by the tables `P` and `K` as in
`tensor_eq_table`, and for some `i₀ < N`, `P(i₀, a) = P(a, i₀) = a` and `K(i₀, a) = K(a, i₀) = 0`
for every `a`, then `d_{i₀}` is an identity and the algebra is unital. -/
theorem isUnital_of_diagramTable
    (hT : ∀ a b c : Fin N, T a b c = if st (D a) (D b) = D c then δ ^ κ (D a) (D b) else 0)
    (hP : ∀ a < N, ∀ b < N, st (D a) (D b) = D (P a b) ∧ κ (D a) (D b) = K a b ∧ P a b < N)
    (hinj : ∀ a < N, ∀ b < N, D a = D b → a = b) (i₀ : ℕ) (hi₀ : i₀ < N)
    (h : ∀ a < N, P i₀ a = a ∧ P a i₀ = a ∧ K i₀ a = 0 ∧ K a i₀ = 0) :
    Properties.IsUnital (StructAlg F T) :=
  GroupsDiagrams.isUnital_of_table (fun a b => δ ^ K a b) P (tensor_eq_table δ D st κ P K hT hP hinj)
    ⟨i₀, hi₀⟩ fun a => by
      obtain ⟨h1, h2, h3, h4⟩ := h a a.2
      exact ⟨h1, h2, by simp only [h3, pow_zero], by simp only [h4, pow_zero]⟩

/-- If the structure constants of a diagram algebra are given by the tables `P` and `K` as in
`tensor_eq_table`, and `P(a, b) = P(b, a)` and `K(a, b) = K(b, a)` for all `a` and `b`, then the
algebra is commutative. -/
theorem isCommutative_of_diagramTable
    (hT : ∀ a b c : Fin N, T a b c = if st (D a) (D b) = D c then δ ^ κ (D a) (D b) else 0)
    (hP : ∀ a < N, ∀ b < N, st (D a) (D b) = D (P a b) ∧ κ (D a) (D b) = K a b ∧ P a b < N)
    (hinj : ∀ a < N, ∀ b < N, D a = D b → a = b)
    (h : ∀ a < N, ∀ b < N, P a b = P b a ∧ K a b = K b a) :
    IsCommutative (StructAlg F T) :=
  GroupsDiagrams.isCommutative_of_table (fun a b => δ ^ K a b) P
    (tensor_eq_table δ D st κ P K hT hP hinj) fun a b => by
      obtain ⟨h1, h2⟩ := h a a.2 b b.2
      exact ⟨h1, by simp only [h2]⟩

/-- If the structure constants of a diagram algebra are given by the tables `P` and `K` as in
`tensor_eq_table`, and for some `a` and `b`, `P(a, b) ≠ P(b, a)` and `K(a, b) = 0`, then the
algebra is not commutative. -/
theorem not_isCommutative_of_diagramTable
    (hT : ∀ a b c : Fin N, T a b c = if st (D a) (D b) = D c then δ ^ κ (D a) (D b) else 0)
    (hP : ∀ a < N, ∀ b < N, st (D a) (D b) = D (P a b) ∧ κ (D a) (D b) = K a b ∧ P a b < N)
    (hinj : ∀ a < N, ∀ b < N, D a = D b → a = b) (a b : ℕ) (ha : a < N) (hb : b < N)
    (hab : P a b ≠ P b a) (hK : K a b = 0) : ¬IsCommutative (StructAlg F T) :=
  GroupsDiagrams.not_isCommutative_of_table (fun a b => δ ^ K a b) P
    (tensor_eq_table δ D st κ P K hT hP hinj) (fun a b => (hP a a.2 b b.2).2.2) ⟨a, ha⟩ ⟨b, hb⟩
    hab (by simp only [hK, pow_zero]; exact one_ne_zero)

end Catalogue.DiagramAlgebras
