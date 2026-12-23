import Catalogue.Support.LeibnizNilpotent

/-! The Kaplansky type-four Lie algebras and their bracket: O000214 (Kaplansky type-four Lie
algebras) and M000464 (Bracket of the Kaplansky type-four Lie algebras).

For a field `F` of characteristic two, the Lie algebra `Kap_{4,a}(2m)` is given by its structure
constants in the basis `e_u` for the vectors `u ∈ Γ := {u ∈ 𝔽_2^{2m} : Q(u) = 1}`, and its product
is its bracket. As in the record, `Q(u) := ∑_{i=1}^m u_i u_{m+i} + a (u_1^2 + u_{m+1}^2)`, whose Arf
invariant the record gives as `a` (not proved here), and the basis lists `Γ` in lexicographic order
of `(u_1, …, u_{2m})`, that is, in increasing order of the number `t` whose base-2 digits, most
significant first, are `u_1, …, u_{2m}`. The list `KaplanskyTypeFourLieAlgebras.gamma m a` holds
these numbers, so the dimension is its length; the tests check that this is
`2^{2m-1} - (-1)^a 2^{m-1}` for `m ≤ 3`. The bracket is proved alternating, but the Jacobi identity
is not proved, so no Lie ring instance is given; the tests check it on basis elements for `m = 2`
and `a = 0` only. The definitions make sense for every `m` and `a`, and the record takes `m ≥ 1` and
`a ∈ {0, 1}`. -/

namespace Catalogue

open OpenTanuki Module

namespace KaplanskyTypeFourLieAlgebras

/-- The vector `u ∈ 𝔽_2^{2m}` of the number `t`: its base-2 digits, most significant first. -/
def vec (m t : ℕ) : Fin (2 * m) → ZMod 2 := fun i => (digitsVec 2 (2 * m) t i : ZMod 2)

/-- The quadratic form `Q(u) := ∑_{i=1}^m u_i u_{m+i} + a (u_1^2 + u_{m+1}^2)` on `𝔽_2^{2m}`, with
`u_i` at the index `i - 1`, and the second term only for `m ≥ 1`. -/
def quadForm (m a : ℕ) (u : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  (∑ i : Fin m, u ⟨i, by omega⟩ * u ⟨m + i, by omega⟩) +
    if h : 0 < m then (a : ZMod 2) * (u ⟨0, by omega⟩ ^ 2 + u ⟨m, by omega⟩ ^ 2) else 0

/-- The polar form `B(u, v) := Q(u + v) + Q(u) + Q(v)` of `Q`. -/
def polar (m a : ℕ) (u v : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  quadForm m a (u + v) + quadForm m a u + quadForm m a v

/-- The numbers `t < 2^{2m}` whose vectors `u` satisfy `Q(u) = 1`, in increasing order. -/
def gamma (m a : ℕ) : List ℕ :=
  (List.range (2 ^ (2 * m))).filter fun t => quadForm m a (vec m t) = 1

/-- The structure constants of `Kap_{4,a}(2m)`: with `e_u` at the position of `u` in `gamma m a`,
`[e_u, e_v] := B(u, v) e_{u+v}`, read as zero when `B(u, v) = 0`, the value `B(u, v) ∈ 𝔽_2` read in
`R` through its characteristic two. -/
def tensor (m a : ℕ) (R : Type*) [CommRing R] [CharP R 2] :
    Tensor (gamma m a).length (gamma m a).length (gamma m a).length R :=
  fun i j k =>
    let u := vec m ((gamma m a).getD i 0)
    let v := vec m ((gamma m a).getD j 0)
    if vec m ((gamma m a).getD k 0) = u + v then ZMod.castHom (dvd_refl 2) R (polar m a u v)
    else 0

end KaplanskyTypeFourLieAlgebras

/-- The Kaplansky type-four Lie algebra `Kap_{4,a}(2m)` over a field `F` of characteristic two: the
Lie algebra with basis `e_u` for `u ∈ Γ := {u ∈ 𝔽_2^{2m} : Q(u) = 1}` and bracket
`[e_u, e_v] := B(u, v) e_{u+v}`, the product of this type. -/
abbrev KaplanskyTypeFourLieAlgebras (m a : ℕ) (F : Type*) [Field F] [CharP F 2] : Type _ :=
  StructAlg F (KaplanskyTypeFourLieAlgebras.tensor m a F)

/-- The basis `e_u`, `u ∈ Γ`, of `Kap_{4,a}(2m)`, in lexicographic order of `u`. -/
noncomputable def KaplanskyTypeFourLieAlgebras.basis (m a : ℕ) (F : Type*) [Field F] [CharP F 2] :
    Basis (Fin (KaplanskyTypeFourLieAlgebras.gamma m a).length) F
      (KaplanskyTypeFourLieAlgebras m a F) :=
  StructAlg.basis

namespace KaplanskyTypeFourLieAlgebras

/-- The polar form is symmetric. -/
theorem polar_swap (m a : ℕ) (u v : Fin (2 * m) → ZMod 2) : polar m a v u = polar m a u v := by
  simp only [polar, add_comm v u]
  ring

/-- The polar form vanishes on the diagonal, since `2 = 0` in `𝔽_2`. -/
theorem polar_self (m a : ℕ) (u : Fin (2 * m) → ZMod 2) : polar m a u u = 0 := by
  have h : u + u = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero (u i)
  have h0 : quadForm m a 0 = 0 := by simp [quadForm]
  rw [polar, h, h0, zero_add]
  exact CharTwo.add_self_eq_zero _

/-- The bracket of `Kap_{4,a}(2m)` is alternating. -/
theorem mul_self (m a : ℕ) (F : Type*) [Field F] [CharP F 2]
    (x : KaplanskyTypeFourLieAlgebras m a F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor
    (fun i j k => by
      simp only [tensor, add_comm (vec m ((gamma m a).getD j 0))]
      rw [polar_swap]
      split_ifs
      · rw [← map_neg, CharTwo.neg_eq]
      · rw [neg_zero])
    (fun i k => by simp [tensor, polar_self]) x

end KaplanskyTypeFourLieAlgebras

/-- The bracket of `Kap_{4,a}(2m)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`KaplanskyTypeFourLieAlgebras m a F`. -/
noncomputable def kaplanskyTypeFourLieBracket (m a : ℕ) (F : Type*) [Field F] [CharP F 2] :
    KaplanskyTypeFourLieAlgebras m a F →ₗ[F] KaplanskyTypeFourLieAlgebras m a F →ₗ[F]
      KaplanskyTypeFourLieAlgebras m a F :=
  LinearMap.mul F (KaplanskyTypeFourLieAlgebras m a F)

end Catalogue
