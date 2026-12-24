import Catalogue.CheinLoops
import Catalogue.Properties.Support.LoopsQuasigroups

/-! The properties of the Chein loops `M(G, 2)` that the record O000602 asserts.

* `M(G, 2)` is a Moufang loop for every group `G` (`isMoufangLoop`), by the framework's case check of
  the identity `(xy)(zx) = x((yz)x)`.
* `M(G, 2)` is associative exactly when `G` is abelian (`isAssociative_iff`): the products
  `((1, 1)(g, 0))(h, 0) = (g⁻¹h⁻¹, 1)` and `(1, 1)((g, 0)(h, 0)) = ((gh)⁻¹, 1)` agree exactly when
  `gh = hg`, and for an abelian group the eight cases of the associative law reduce to identities of
  an abelian group. So `M(G, 2)` is not associative when `G` is not abelian (`not_isAssociative`).
* `M(G, 2)` is commutative exactly when `g² = 1` for every `g ∈ G` (`isCommutative_iff`): the
  products `(g, 0)(1, 1) = (g, 1)` and `(1, 1)(g, 0) = (g⁻¹, 1)` agree exactly when `g² = 1`. So
  `M(G, 2)` is not commutative when some element of `G` has order greater than two
  (`not_isCommutative`).
* `M(G, 2)` is diassociative (`isDiassociative`): two elements of `G × {0}` lie in the image of `G`,
  and otherwise the two elements lie in the image of the homomorphism `M(C, 2) → M(G, 2)` with
  `(g, 0) ↦ (g, 0)` and `(g, 1) ↦ (bg, 1)` for a cyclic subgroup `C` and some `b ∈ G`
  (`twistHom`), and `M(C, 2)` is associative because `C` is abelian. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace CheinLoops

variable {G : Type*} [Group G]

/-- The element `(g, b)` of `M(G, 2)`, where `false` stands for `0` and `true` for `1`. -/
def mk (g : G) (b : Bool) : CheinLoops G :=
  (g, b)

/-- Every element of `M(G, 2)` is `(g, b)` for some `g ∈ G` and `b ∈ {0, 1}`. -/
theorem exists_mk (x : CheinLoops G) : ∃ g b, x = mk g b :=
  ⟨Prod.fst (α := G) (β := Bool) x, Prod.snd (α := G) (β := Bool) x, rfl⟩

/-- Two elements `(g, b)` and `(h, c)` of `M(G, 2)` are equal exactly when `g = h` and `b = c`. -/
theorem mk_eq_mk {g h : G} {b c : Bool} : mk g b = mk h c ↔ g = h ∧ b = c :=
  Prod.mk.injEq g b h c ▸ Iff.rfl

/-- The product `(g, 0)(h, 0) = (gh, 0)` in `M(G, 2)`. -/
theorem mul_ff (g h : G) : mk g false * mk h false = mk (g * h) false :=
  rfl

/-- The product `(g, 0)(h, 1) = (hg, 1)` in `M(G, 2)`. -/
theorem mul_ft (g h : G) : mk g false * mk h true = mk (h * g) true :=
  rfl

/-- The product `(g, 1)(h, 0) = (gh⁻¹, 1)` in `M(G, 2)`. -/
theorem mul_tf (g h : G) : mk g true * mk h false = mk (g * h⁻¹) true :=
  rfl

/-- The product `(g, 1)(h, 1) = (h⁻¹g, 0)` in `M(G, 2)`. -/
theorem mul_tt (g h : G) : mk g true * mk h true = mk (h⁻¹ * g) false :=
  rfl

variable (G) in
/-- The Chein loop `M(G, 2)` of every group `G` is a Moufang loop: `(xy)(zx) = x((yz)x)` for all
`x, y, z ∈ M(G, 2)`. -/
theorem isMoufangLoop : IsMoufangLoop (CheinLoops G) :=
  inferInstance

/-- The Chein loop `M(G, 2)` of an abelian group `G` is associative. -/
theorem isAssociative_of_isCommutative (hG : Properties.IsCommutative G) :
    Properties.IsAssociative (CheinLoops G) := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := isCommutative_iff.1 hG }
  rw [isAssociative_iff]
  intro x y z
  obtain ⟨a, u, rfl⟩ := exists_mk x
  obtain ⟨b, v, rfl⟩ := exists_mk y
  obtain ⟨c, w, rfl⟩ := exists_mk z
  cases u <;> cases v <;> cases w <;>
    simp only [mul_ff, mul_ft, mul_tf, mul_tt, mk_eq_mk, and_true, mul_inv, inv_inv] <;>
    simp only [mul_comm, mul_left_comm, mul_assoc]

/-- If the Chein loop `M(G, 2)` is associative, then `G` is abelian, because
`((1, 1)(g, 0))(h, 0) = (g⁻¹h⁻¹, 1)` and `(1, 1)((g, 0)(h, 0)) = ((gh)⁻¹, 1)`. -/
theorem isCommutative_of_isAssociative (h : Properties.IsAssociative (CheinLoops G)) :
    Properties.IsCommutative G := by
  rw [isCommutative_iff]
  intro g k
  have hgk := isAssociative_iff.1 h (mk 1 true) (mk g false) (mk k false)
  simp only [mul_ff, mul_tf, mk_eq_mk, and_true, one_mul] at hgk
  have := congrArg (·⁻¹) hgk
  simpa only [mul_inv_rev, inv_inv] using this.symm

/-- The Chein loop `M(G, 2)` is associative exactly when the group `G` is abelian. -/
theorem isAssociative_iff_isCommutative :
    Properties.IsAssociative (CheinLoops G) ↔ Properties.IsCommutative G :=
  ⟨isCommutative_of_isAssociative, isAssociative_of_isCommutative⟩

/-- The Chein loop `M(G, 2)` of a group `G` that is not abelian is not associative. -/
theorem not_isAssociative (hG : ¬Properties.IsCommutative G) :
    ¬Properties.IsAssociative (CheinLoops G) :=
  fun h => hG (isCommutative_of_isAssociative h)

/-- If the Chein loop `M(G, 2)` is commutative, then `g² = 1` for every `g ∈ G`, because
`(g, 0)(1, 1) = (g, 1)` and `(1, 1)(g, 0) = (g⁻¹, 1)`. -/
theorem mul_self_eq_one_of_isCommutative (h : Properties.IsCommutative (CheinLoops G)) (g : G) :
    g * g = 1 := by
  have hg := isCommutative_iff.1 h (mk g false) (mk 1 true)
  simp only [mul_ft, mul_tf, mk_eq_mk, and_true, one_mul] at hg
  rw [mul_eq_one_iff_eq_inv]
  exact hg

/-- If `g² = 1` for every `g ∈ G`, then the Chein loop `M(G, 2)` is commutative. -/
theorem isCommutative_of_mul_self_eq_one (h : ∀ g : G, g * g = 1) :
    Properties.IsCommutative (CheinLoops G) := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g => (inv_eq_of_mul_eq_one_right (h g))
  have hcomm : ∀ a b : G, a * b = b * a := fun a b => by
    rw [← hinv (a * b), mul_inv_rev, hinv, hinv]
  rw [isCommutative_iff]
  intro x y
  obtain ⟨a, u, rfl⟩ := exists_mk x
  obtain ⟨b, v, rfl⟩ := exists_mk y
  cases u <;> cases v <;>
    simp only [mul_ff, mul_ft, mul_tf, mul_tt, hinv, hcomm a b]

/-- The Chein loop `M(G, 2)` is commutative exactly when `g² = 1` for every `g ∈ G`, that is, when
every element of `G` has order at most two. -/
theorem isCommutative_iff_mul_self_eq_one :
    Properties.IsCommutative (CheinLoops G) ↔ ∀ g : G, g * g = 1 :=
  ⟨mul_self_eq_one_of_isCommutative, isCommutative_of_mul_self_eq_one⟩

/-- The Chein loop `M(G, 2)` is not commutative when some element `g ∈ G` has `g² ≠ 1`, that is,
order greater than two. -/
theorem not_isCommutative (hG : ∃ g : G, g * g ≠ 1) : ¬Properties.IsCommutative (CheinLoops G) :=
  fun h => hG.elim fun g hg => hg (mul_self_eq_one_of_isCommutative h g)

/-- A cyclic subgroup `⟨a⟩` of a group is abelian. -/
theorem zpowers_isCommutative (a : G) : Properties.IsCommutative (Subgroup.zpowers a) := by
  rw [isCommutative_iff]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  apply Subtype.ext
  change a ^ m * a ^ n = a ^ n * a ^ m
  rw [← zpow_add, ← zpow_add, add_comm]

/-- For a subgroup `C` of `G` and `b ∈ G`, the map `M(C, 2) → M(G, 2)` with `(g, 0) ↦ (g, 0)` and
`(g, 1) ↦ (bg, 1)`. -/
def twist (C : Subgroup G) (b : G) (u : CheinLoops C) : CheinLoops G :=
  if Prod.snd (α := C) (β := Bool) u then mk (b * (Prod.fst (α := C) (β := Bool) u : G)) true
  else mk (Prod.fst (α := C) (β := Bool) u : G) false

/-- The map `twist C b` sends `(g, 0)` to `(g, 0)`. -/
theorem twist_mk_false (C : Subgroup G) (b : G) (g : C) : twist C b (mk g false) = mk (g : G) false :=
  rfl

/-- The map `twist C b` sends `(g, 1)` to `(bg, 1)`. -/
theorem twist_mk_true (C : Subgroup G) (b : G) (g : C) : twist C b (mk g true) = mk (b * g) true :=
  rfl

/-- The map `twist C b` is a homomorphism `M(C, 2) → M(G, 2)`. -/
def twistHom (C : Subgroup G) (b : G) : CheinLoops C →ₙ* CheinLoops G where
  toFun := twist C b
  map_mul' u v := by
    obtain ⟨g, s, rfl⟩ := exists_mk u
    obtain ⟨h, t, rfl⟩ := exists_mk v
    cases s <;> cases t <;>
      simp only [mul_ff, mul_ft, mul_tf, mul_tt, twist_mk_false, twist_mk_true, mk_eq_mk, and_true,
        Subgroup.coe_mul, Subgroup.coe_inv] <;> group

variable (G) in
/-- The Chein loop `M(G, 2)` of every group `G` is diassociative: any two elements generate an
associative subloop. -/
theorem isDiassociative : IsDiassociative (CheinLoops G) := by
  apply isDiassociative_of_homs
  intro x y
  obtain ⟨a, s, rfl⟩ := exists_mk x
  obtain ⟨b, t, rfl⟩ := exists_mk y
  cases s <;> cases t
  · exact ⟨G, inferInstance, ⟨fun g => mk g false, fun _ _ => rfl⟩, ⟨mul_assoc⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · refine ⟨CheinLoops (Subgroup.zpowers a), inferInstance, twistHom _ b,
      isAssociative_of_isCommutative (zpowers_isCommutative a),
      ⟨mk ⟨a, Subgroup.mem_zpowers a⟩ false, rfl⟩, ⟨mk 1 true, ?_⟩⟩
    change twist _ b (mk 1 true) = mk b true
    rw [twist_mk_true, OneMemClass.coe_one, mul_one]
  · refine ⟨CheinLoops (Subgroup.zpowers b), inferInstance, twistHom _ a,
      isAssociative_of_isCommutative (zpowers_isCommutative b),
      ⟨mk 1 true, ?_⟩, ⟨mk ⟨b, Subgroup.mem_zpowers b⟩ false, rfl⟩⟩
    change twist _ a (mk 1 true) = mk a true
    rw [twist_mk_true, OneMemClass.coe_one, mul_one]
  · refine ⟨CheinLoops (Subgroup.zpowers (b⁻¹ * a)), inferInstance, twistHom _ b,
      isAssociative_of_isCommutative (zpowers_isCommutative (b⁻¹ * a)),
      ⟨mk ⟨b⁻¹ * a, Subgroup.mem_zpowers _⟩ true, ?_⟩, ⟨mk 1 true, ?_⟩⟩
    · change twist _ b (mk ⟨b⁻¹ * a, Subgroup.mem_zpowers _⟩ true) = mk a true
      rw [twist_mk_true]
      change mk (b * (b⁻¹ * a)) true = mk a true
      rw [mul_inv_cancel_left]
    · change twist _ b (mk 1 true) = mk b true
      rw [twist_mk_true, OneMemClass.coe_one, mul_one]

end CheinLoops

end Catalogue
