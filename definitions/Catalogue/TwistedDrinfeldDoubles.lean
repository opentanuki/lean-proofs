import Catalogue.Support.HopfQuiverLocal

/-! The twisted Drinfeld doubles of finite groups and their maps: O000276 (Twisted Drinfeld doubles
of finite groups), M000526 (Multiplication of the twisted Drinfeld doubles), M000840 (Twisted
Drinfeld double squaring), M000841 (Twisted Drinfeld double commutator), M000842 (Twisted Drinfeld
double comultiplication), and M000843 (Twisted Drinfeld double antipode).

A finite group `G` of order `N` comes with a numbering `e : Fin N ≃ G` of its elements, and
`ω : G → G → G → Fˣ` gives the values of the 3-cocycle. The algebra `D^ω(G)` has the basis
`⟨h, y⟩` for `h, y ∈ G`; as in the record, which takes `G` together with an enumeration of its
elements, `⟨e i, e j⟩` has the index `N i + j` (through `finProdFinEquiv`). The product
is Willerton's `⟨h, y⟩⟨g, x⟩ := δ_{y, gxg⁻¹} ω(h, g, x) ω(hgx(hg)⁻¹, h, g) / ω(h, gxg⁻¹, g) ⟨hg, x⟩`.
The record takes `ω` a normalized 3-cocycle; the definitions are given for every `ω`, and no
`Ring` instance is given, since associativity, which follows from the cocycle identity, is not
proved here. The comultiplication takes values in `D^ω(G) ⊗ D^ω(G)` with the basis
`tensorSquareBasis`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

open scoped TensorProduct

namespace TwistedDrinfeldDoubles

/-- The pair `(h, y)` of the basis element `⟨h, y⟩` with index `N i + j`, where `h = e i` and
`y = e j`. -/
def pairOf {G : Type*} {N : ℕ} (e : Fin N ≃ G) (a : Fin (N * N)) : G × G :=
  (e (finProdFinEquiv.symm a).1, e (finProdFinEquiv.symm a).2)

/-- The structure constants of `D^ω(G)`: the coefficient of `⟨h', x'⟩` in `⟨h, y⟩⟨g, x⟩` is
`ω(h, g, x) ω(hgx(hg)⁻¹, h, g) / ω(h, gxg⁻¹, g)` when `y = gxg⁻¹`, `h' = hg`, and `x' = x`, and `0`
otherwise. -/
def tensor (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G) (F : Type*) [Field F]
    (ω : G → G → G → Fˣ) : Tensor (N * N) (N * N) (N * N) F :=
  fun a b c =>
    let h := (pairOf e a).1
    let y := (pairOf e a).2
    let g := (pairOf e b).1
    let x := (pairOf e b).2
    if y = g * x * g⁻¹ ∧ (pairOf e c).1 = h * g ∧ (pairOf e c).2 = x then
      ((ω h g x * ω (h * g * x * (h * g)⁻¹) h g / ω h (g * x * g⁻¹) g : Fˣ) : F)
    else 0

end TwistedDrinfeldDoubles

/-- The twisted Drinfeld double `D^ω(G)` of a finite group `G` with the numbering `e : Fin N ≃ G`,
for `ω : G → G → G → Fˣ`, over a field `F`: the algebra with basis `⟨h, y⟩` for `h, y ∈ G` and the
product `⟨h, y⟩⟨g, x⟩ := δ_{y, gxg⁻¹} ω(h, g, x) ω(hgx(hg)⁻¹, h, g) / ω(h, gxg⁻¹, g) ⟨hg, x⟩`. For
trivial `ω` it is the Drinfeld double `D(G)`. -/
abbrev TwistedDrinfeldDoubles (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G)
    (F : Type*) [Field F] (ω : G → G → G → Fˣ) : Type _ :=
  StructAlg F (TwistedDrinfeldDoubles.tensor G N e F ω)

/-- The basis `⟨h, y⟩` of `D^ω(G)`: the element with index `N i + j` is `⟨e i, e j⟩`. -/
noncomputable def TwistedDrinfeldDoubles.basis (G : Type*) [Group G] [DecidableEq G] (N : ℕ)
    (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :
    Basis (Fin (N * N)) F (TwistedDrinfeldDoubles G N e F ω) :=
  StructAlg.basis

/-- The multiplication `(x, y) ↦ xy` of `D^ω(G)`. -/
noncomputable def twistedDrinfeldDoubleMultiplication (G : Type*) [Group G] [DecidableEq G] (N : ℕ)
    (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :
    TwistedDrinfeldDoubles G N e F ω →ₗ[F] TwistedDrinfeldDoubles G N e F ω →ₗ[F]
      TwistedDrinfeldDoubles G N e F ω :=
  LinearMap.mul F (TwistedDrinfeldDoubles G N e F ω)

/-- Squaring `u ↦ uu` in `D^ω(G)`: the coordinates of the square in the basis `⟨h, y⟩`, as
polynomials in the coordinates of `u`. -/
noncomputable def twistedDrinfeldDoubleSquaring (G : Type*) [Group G] [DecidableEq G] (N : ℕ)
    (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :
    Fin (N * N) → MvPolynomial (Fin (N * N)) F :=
  diagonalPolynomial (TwistedDrinfeldDoubles.basis G N e F ω) (TwistedDrinfeldDoubles.basis G N e F ω)
    (LinearMap.mul F (TwistedDrinfeldDoubles G N e F ω))

/-- The commutator `(u, v) ↦ uv - vu` of `D^ω(G)`. -/
noncomputable def twistedDrinfeldDoubleCommutator (G : Type*) [Group G] [DecidableEq G] (N : ℕ)
    (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :
    TwistedDrinfeldDoubles G N e F ω →ₗ[F] TwistedDrinfeldDoubles G N e F ω →ₗ[F]
      TwistedDrinfeldDoubles G N e F ω :=
  LinearMap.mul F (TwistedDrinfeldDoubles G N e F ω) -
    (LinearMap.mul F (TwistedDrinfeldDoubles G N e F ω)).flip

/-- The coefficients of the comultiplication of `D^ω(G)`: the coefficient of
`⟨g_1, x_1⟩ ⊗ ⟨g_2, x_2⟩` in `Δ(⟨g, x⟩)` is `ω(g, x_1, x_2) ω(y_1, y_2, g) / ω(y_1, g, x_2)` with
`y_i := g x_i g⁻¹` when `g_1 = g_2 = g` and `x_1 x_2 = x`, and `0` otherwise. -/
def TwistedDrinfeldDoubles.comulCoeff (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G)
    (F : Type*) [Field F] (ω : G → G → G → Fˣ) (a b c : Fin (N * N)) : F :=
  let g := (TwistedDrinfeldDoubles.pairOf e a).1
  let x := (TwistedDrinfeldDoubles.pairOf e a).2
  let x₁ := (TwistedDrinfeldDoubles.pairOf e b).2
  let x₂ := (TwistedDrinfeldDoubles.pairOf e c).2
  if (TwistedDrinfeldDoubles.pairOf e b).1 = g ∧ (TwistedDrinfeldDoubles.pairOf e c).1 = g ∧
      x₁ * x₂ = x then
    ((ω g x₁ x₂ * ω (g * x₁ * g⁻¹) (g * x₂ * g⁻¹) g / ω (g * x₁ * g⁻¹) g x₂ : Fˣ) : F)
  else 0

/-- The comultiplication of the quasi-Hopf algebra `D^ω(G)` of Dijkgraaf, Pasquier, and Roche, the
linear map to `D^ω(G) ⊗ D^ω(G)` with
`Δ(⟨g, x⟩) := ∑_{x_1 x_2 = x} ω(g, x_1, x_2) ω(y_1, y_2, g) / ω(y_1, g, x_2) ⟨g, x_1⟩ ⊗ ⟨g, x_2⟩`,
where `y_i := g x_i g⁻¹`. -/
noncomputable def twistedDrinfeldDoubleComultiplication (G : Type*) [Group G] [DecidableEq G]
    (N : ℕ) (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :
    TwistedDrinfeldDoubles G N e F ω →ₗ[F]
      TwistedDrinfeldDoubles G N e F ω ⊗[F] TwistedDrinfeldDoubles G N e F ω :=
  tensorSquareMap (TwistedDrinfeldDoubles.basis G N e F ω)
    (TwistedDrinfeldDoubles.comulCoeff G N e F ω)

/-- The antipode of the quasi-Hopf algebra `D^ω(G)` of Dijkgraaf, Pasquier, and Roche, the linear map
with `S(⟨g, x⟩) := ω(g, x⁻¹, g⁻¹) ω(y, g, x⁻¹) / (ω(g, x, x⁻¹) ω(y, y⁻¹, g) ω(y⁻¹, g, g⁻¹)
ω(g, g⁻¹, y⁻¹)) ⟨g⁻¹, y⁻¹⟩`, where `y := g x g⁻¹`. -/
noncomputable def twistedDrinfeldDoubleAntipode (G : Type*) [Group G] [DecidableEq G] (N : ℕ)
    (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) :
    TwistedDrinfeldDoubles G N e F ω →ₗ[F] TwistedDrinfeldDoubles G N e F ω :=
  (TwistedDrinfeldDoubles.basis G N e F ω).constr F fun a =>
    let g := (TwistedDrinfeldDoubles.pairOf e a).1
    let x := (TwistedDrinfeldDoubles.pairOf e a).2
    let y := g * x * g⁻¹
    ((ω g x⁻¹ g⁻¹ * ω y g x⁻¹ / (ω g x x⁻¹ * ω y y⁻¹ g * ω y⁻¹ g g⁻¹ * ω g g⁻¹ y⁻¹) : Fˣ) : F) •
      TwistedDrinfeldDoubles.basis G N e F ω (finProdFinEquiv (e.symm g⁻¹, e.symm y⁻¹))

end Catalogue
