import Catalogue.MathieuGroupM11
import Catalogue.MathieuGroupM12
import Catalogue.MathieuGroupM22
import Catalogue.MathieuGroupM23
import Catalogue.MathieuGroupM24
import Catalogue.JankoGroupJ1
import Catalogue.JankoGroupJ2
import Catalogue.JankoGroupJ3
import Catalogue.JankoGroupJ4
import Catalogue.HigmanSimsGroup
import Catalogue.MclaughlinGroup
import Catalogue.HeldGroup
import Catalogue.RudvalisGroup
import Catalogue.SuzukiSporadicGroup
import Catalogue.OnanGroup
import Catalogue.ConwayGroupCo3
import Catalogue.ConwayGroupCo2
import Catalogue.ConwayGroupCo1
import Catalogue.HaradaNortonGroup
import Catalogue.LyonsGroup
import Catalogue.ThompsonGroup
import Catalogue.FischerGroupFi22
import Catalogue.FischerGroupFi23
import Catalogue.FischerGroupFi24
import Catalogue.BabyMonsterGroup
import Catalogue.MonsterGroup
import Catalogue.TitsGroup
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000562 (Group algebras of the sporadic simple groups and the Tits group) and its maps
M002102, M002103, M002104,
M002105, M002106, M002107.

The record's parameter `G`, one of the twenty-six sporadic groups or the Tits group, is an element of
the type `SporadicSimpleGroupAlgebras.Name`, and the group with that name is the group of its record
O000518 to O000544. The group algebra is Mathlib's `MonoidAlgebra R G`, with the basis listed by an
enumeration `e : G ≃ Fin N`, the fixed order of the record. The maps are those of the other group
algebra records of the finite simple groups. -/

namespace Catalogue

open OpenTanuki Module

/-- The names of the twenty-six sporadic simple groups and the Tits group. -/
inductive SporadicSimpleGroupAlgebras.Name
  /-- The group with the name `M11`. -/
  | M11
  /-- The group with the name `M12`. -/
  | M12
  /-- The group with the name `M22`. -/
  | M22
  /-- The group with the name `M23`. -/
  | M23
  /-- The group with the name `M24`. -/
  | M24
  /-- The group with the name `J1`. -/
  | J1
  /-- The group with the name `J2`. -/
  | J2
  /-- The group with the name `J3`. -/
  | J3
  /-- The group with the name `J4`. -/
  | J4
  /-- The group with the name `HS`. -/
  | HS
  /-- The group with the name `McL`. -/
  | McL
  /-- The group with the name `He`. -/
  | He
  /-- The group with the name `Ru`. -/
  | Ru
  /-- The group with the name `Suz`. -/
  | Suz
  /-- The group with the name `ON`. -/
  | ON
  /-- The group with the name `Co3`. -/
  | Co3
  /-- The group with the name `Co2`. -/
  | Co2
  /-- The group with the name `Co1`. -/
  | Co1
  /-- The group with the name `HN`. -/
  | HN
  /-- The group with the name `Ly`. -/
  | Ly
  /-- The group with the name `Th`. -/
  | Th
  /-- The group with the name `Fi22`. -/
  | Fi22
  /-- The group with the name `Fi23`. -/
  | Fi23
  /-- The group with the name `Fi24`. -/
  | Fi24
  /-- The group with the name `B`. -/
  | B
  /-- The group with the name `M`. -/
  | M
  /-- The group with the name `Tits`. -/
  | Tits
  deriving DecidableEq

/-- The group with a given name: the group of the record of that sporadic group or of the Tits group. -/
abbrev SporadicSimpleGroupAlgebras.group : SporadicSimpleGroupAlgebras.Name → Type
  | .M11 => MathieuGroupM11
  | .M12 => MathieuGroupM12
  | .M22 => MathieuGroupM22
  | .M23 => MathieuGroupM23
  | .M24 => MathieuGroupM24
  | .J1 => JankoGroupJ1
  | .J2 => JankoGroupJ2
  | .J3 => JankoGroupJ3
  | .J4 => JankoGroupJ4
  | .HS => HigmanSimsGroup
  | .McL => MclaughlinGroup
  | .He => HeldGroup
  | .Ru => RudvalisGroup
  | .Suz => SuzukiSporadicGroup
  | .ON => OnanGroup
  | .Co3 => ConwayGroupCo3
  | .Co2 => ConwayGroupCo2
  | .Co1 => ConwayGroupCo1
  | .HN => HaradaNortonGroup
  | .Ly => LyonsGroup
  | .Th => ThompsonGroup
  | .Fi22 => FischerGroupFi22
  | .Fi23 => FischerGroupFi23
  | .Fi24 => FischerGroupFi24
  | .B => BabyMonsterGroup
  | .M => MonsterGroup
  | .Tits => TitsGroup

/-- Each named group is a group. -/
instance SporadicSimpleGroupAlgebras.instGroup : (G : SporadicSimpleGroupAlgebras.Name) → Group (SporadicSimpleGroupAlgebras.group G)
  | .M11 => inferInstanceAs (Group MathieuGroupM11)
  | .M12 => inferInstanceAs (Group MathieuGroupM12)
  | .M22 => inferInstanceAs (Group MathieuGroupM22)
  | .M23 => inferInstanceAs (Group MathieuGroupM23)
  | .M24 => inferInstanceAs (Group MathieuGroupM24)
  | .J1 => inferInstanceAs (Group JankoGroupJ1)
  | .J2 => inferInstanceAs (Group JankoGroupJ2)
  | .J3 => inferInstanceAs (Group JankoGroupJ3)
  | .J4 => inferInstanceAs (Group JankoGroupJ4)
  | .HS => inferInstanceAs (Group HigmanSimsGroup)
  | .McL => inferInstanceAs (Group MclaughlinGroup)
  | .He => inferInstanceAs (Group HeldGroup)
  | .Ru => inferInstanceAs (Group RudvalisGroup)
  | .Suz => inferInstanceAs (Group SuzukiSporadicGroup)
  | .ON => inferInstanceAs (Group OnanGroup)
  | .Co3 => inferInstanceAs (Group ConwayGroupCo3)
  | .Co2 => inferInstanceAs (Group ConwayGroupCo2)
  | .Co1 => inferInstanceAs (Group ConwayGroupCo1)
  | .HN => inferInstanceAs (Group HaradaNortonGroup)
  | .Ly => inferInstanceAs (Group LyonsGroup)
  | .Th => inferInstanceAs (Group ThompsonGroup)
  | .Fi22 => inferInstanceAs (Group FischerGroupFi22)
  | .Fi23 => inferInstanceAs (Group FischerGroupFi23)
  | .Fi24 => inferInstanceAs (Group FischerGroupFi24)
  | .B => inferInstanceAs (Group BabyMonsterGroup)
  | .M => inferInstanceAs (Group MonsterGroup)
  | .Tits => inferInstanceAs (Group TitsGroup)

/-- The group algebra `R[G]` of the sporadic simple group or Tits group `G` over a commutative ring `R`:
the free `R`-module with basis `e_g` for `g ∈ G` and product `e_g e_h := e_{gh}`. -/
abbrev SporadicSimpleGroupAlgebras (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (SporadicSimpleGroupAlgebras.group G)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[G]` for the elements of `G` listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def SporadicSimpleGroupAlgebras.basis (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] {N : ℕ}
    (e : SporadicSimpleGroupAlgebras.group G ≃ Fin N) : Basis (Fin N) R (SporadicSimpleGroupAlgebras G R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, with coordinates `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def sporadicSimpleGroupAlgebraMultiplication (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] :
    SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R :=
  LinearMap.mul R (SporadicSimpleGroupAlgebras G R)

/-- Squaring `x ↦ x^2` in `R[G]`: the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` of `x^2` in the basis listed
by `e`, as polynomials in those of `x`. -/
noncomputable def sporadicSimpleGroupAlgebraSquaring (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] {N : ℕ}
    (e : SporadicSimpleGroupAlgebras.group G ≃ Fin N) : Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (SporadicSimpleGroupAlgebras.basis G R e) (SporadicSimpleGroupAlgebras.basis G R e) (LinearMap.mul R (SporadicSimpleGroupAlgebras G R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def sporadicSimpleGroupAlgebraCommutator (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] :
    SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def sporadicSimpleGroupAlgebraInvolution (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] :
    SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def sporadicSimpleGroupAlgebraConjugationAction (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] :
    SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def sporadicSimpleGroupAlgebraGroupCommutator (G : SporadicSimpleGroupAlgebras.Name) (R : Type*) [CommRing R] :
    SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R →ₗ[R] SporadicSimpleGroupAlgebras G R :=
  SimpleGroupAlgebras.groupCommutatorMap (SporadicSimpleGroupAlgebras.group G) R

end Catalogue
