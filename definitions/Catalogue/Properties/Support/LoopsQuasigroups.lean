import Catalogue.Properties.Loops
import Catalogue.Properties.Support.Identities
import Catalogue.Support.Loops
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Structures.TableChecks
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! Helpers for the properties of the loops and quasigroups and of their algebras.

* A witness of a failure of associativity or commutativity in a magma refutes the property
  (`not_isAssociative_of_ne`, `not_isCommutative_of_ne`), and a failure in a magma gives a failure
  in its algebra over a nonzero ring (`MagmaAlgebra.not_isAssociative`,
  `MagmaAlgebra.not_isCommutative`).
* The Moufang identity passes to the image of a surjective homomorphism of loops
  (`isMoufangLoop_of_surjective`).
* A commutative Moufang loop with `x(xy) = y` is associative
  (`isAssociative_of_isMoufangLoop_of_cancel`).
* A loop is diassociative when every two elements lie in a subloop whose elements associate
  (`isDiassociative_of_subloop`), so a commutative loop with `x(xy) = y` is diassociative, since
  `x` and `y` lie in its subloop `{1, x, y, xy}`, a Klein four-group or a smaller group
  (`isDiassociative_of_cancel`); likewise a loop is diassociative when every two elements lie in
  the image of a homomorphism from an associative loop (`isDiassociative_of_homs`), since the image
  of a homomorphism of loops is a subloop (`rangeSubloop`).
* A loop with an element `m ≠ 1` such that `(xm)m = x`, `(am)c = (ac)m`, and `a(cm) = (ac)m` for
  all `x, a, c` has the normal subloop `{1, m}`, so it is not simple when it has a third element
  (`not_isSimpleLoop_of_central`).
* A loop of order five in which `(aa)a ≠ a(aa)` (`LoopFive`, `loopFive_witness`), the image of the
  generator in the proof that a free loop is not associative.
* The commutative Moufang loop of exponent three and order `81` on `(ℤ/3)⁴`, with the product
  `x ∘ y := (x₁ + y₁, x₂ + y₂, x₃ + y₃, x₄ + y₄ + (x₃ - y₃)(x₁y₂ - x₂y₁))` (`CML81`), which is not
  associative (`CML81.witness`).
* For a variable `a` sent to the generator `1` of the multiplicative group of the integers, the
  terms `a^n := (⋯(a\a)a⋯)a` and their divisions take every integer as value
  (`FreeTerms.exists_eval_eq`), so that a free quasigroup or a free loop on at least one
  generator is infinite. -/

namespace Catalogue.Properties

open OpenTanuki Structures

/-! ### Witnesses -/

/-- A triple with `(xy)z ≠ x(yz)` shows that a magma is not associative. -/
theorem not_isAssociative_of_ne {A : Type*} [Mul A] {x y z : A} (h : x * y * z ≠ x * (y * z)) :
    ¬IsAssociative A :=
  fun ha => h (isAssociative_iff.1 ha x y z)

/-- A pair with `xy ≠ yx` shows that a magma is not commutative. -/
theorem not_isCommutative_of_ne {A : Type*} [Mul A] {x y : A} (h : x * y ≠ y * x) :
    ¬IsCommutative A :=
  fun hc => h (isCommutative_iff.1 hc x y)

/-- Over a nonzero ring, the algebra of a magma that is not associative is not associative. -/
theorem MagmaAlgebra.not_isAssociative (R : Type*) [CommRing R] [Nontrivial R] {M : Type*} [Mul M]
    (h : ¬IsAssociative M) : ¬IsAssociative (MagmaAlgebra R M) :=
  fun ha => h ((Structures.MagmaAlgebra.isAssociative_iff R).1 ha)

/-- Over a nonzero ring, the algebra of a magma that is not commutative is not commutative. -/
theorem MagmaAlgebra.not_isCommutative (R : Type*) [CommRing R] [Nontrivial R] {M : Type*} [Mul M]
    (h : ¬IsCommutative M) : ¬IsCommutative (MagmaAlgebra R M) :=
  fun hc => h ((Structures.MagmaAlgebra.isCommutative_iff R).1 hc)

/-- A loop is unital, with its identity as the identity. -/
theorem isUnital_of_loop (L : Type*) [Loop L] : IsUnital L :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-! ### Moufang loops -/

/-- The image of a Moufang loop under a surjective homomorphism of loops is a Moufang loop. -/
theorem isMoufangLoop_of_surjective {L M : Type*} [Loop L] [Loop M] [IsMoufangLoop L]
    (f : L →ₙ* M) (hf : Function.Surjective f) : IsMoufangLoop M where
  moufang x y z := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    obtain ⟨c, rfl⟩ := hf z
    simp only [← map_mul, IsMoufangLoop.moufang a b c]

/-- A commutative Moufang loop with `x(xy) = y` for all `x, y` is associative: the Moufang
identity becomes `(xy)(xz) = yz`, and replacing `y` by `xy` gives `y(xz) = (xy)z`. -/
theorem isAssociative_of_isMoufangLoop_of_cancel {L : Type*} [Loop L] [IsMoufangLoop L]
    (hc : IsCommutative L) (hinv : ∀ x y : L, x * (x * y) = y) : IsAssociative L := by
  have comm := isCommutative_iff.1 hc
  have key : ∀ x y z : L, (x * y) * (x * z) = y * z := by
    intro x y z
    have h := IsMoufangLoop.moufang x y z
    rwa [comm z x, comm (y * z) x, hinv] at h
  rw [isAssociative_iff]
  intro a b c
  have h := key b (b * a) c
  rw [hinv] at h
  rw [comm a b]
  exact h.symm

/-! ### Diassociativity -/

/-- A loop is diassociative when every two elements `x, y` lie in a subloop `S` whose elements
satisfy `(ab)c = a(bc)`. -/
theorem isDiassociative_of_subloop {L : Type*} [Loop L]
    (h : ∀ x y : L, ∃ S : Subloop L, x ∈ S ∧ y ∈ S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b * c = a * (b * c)) :
    IsDiassociative L where
  associative x y := by
    obtain ⟨S, hx, hy, hS⟩ := h x y
    have hsub : (Subloop.closure ({x, y} : Set L) : Set L) ⊆ S := Subloop.closure_le (by
      intro z hz
      rcases hz with rfl | rfl
      exacts [hx, hy])
    rw [isAssociative_iff]
    intro a b c
    apply Subtype.ext
    exact hS a.val (hsub a.prop) b.val (hsub b.prop) c.val (hsub c.prop)

/-- The image of a homomorphism `ψ : Q → L` of loops is a subloop of `L`, because
`ψ(u \ v) = ψ(u) \ ψ(v)`, `ψ(u / v) = ψ(u) / ψ(v)`, and `ψ(1) = 1`. -/
def rangeSubloop {Q L : Type*} [Loop Q] [Loop L] (ψ : Q →ₙ* L) : Subloop L where
  carrier := Set.range ψ
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, map_mul ψ u v⟩
  ldiv_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨Quasigroup.ldiv u v, ?_⟩
    calc ψ (Quasigroup.ldiv u v) = Quasigroup.ldiv (ψ u) (ψ u * ψ (Quasigroup.ldiv u v)) :=
          (Quasigroup.ldiv_mul _ _).symm
      _ = Quasigroup.ldiv (ψ u) (ψ v) := by rw [← map_mul, Quasigroup.mul_ldiv]
  rdiv_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨Quasigroup.rdiv u v, ?_⟩
    calc ψ (Quasigroup.rdiv u v) = Quasigroup.rdiv (ψ (Quasigroup.rdiv u v) * ψ v) (ψ v) :=
          (Quasigroup.mul_rdiv _ _).symm
      _ = Quasigroup.rdiv (ψ u) (ψ v) := by rw [← map_mul, Quasigroup.rdiv_mul]
  one_mem' := by
    refine ⟨1, ?_⟩
    calc ψ 1 = Quasigroup.rdiv (ψ 1 * ψ 1) (ψ 1) := (Quasigroup.mul_rdiv _ _).symm
      _ = Quasigroup.rdiv (1 * ψ 1) (ψ 1) := by rw [← map_mul, mul_one, one_mul]
      _ = 1 := Quasigroup.mul_rdiv _ _

universe u in
/-- A loop `L` is diassociative when every two elements lie in the image of a homomorphism from an
associative loop. -/
theorem isDiassociative_of_homs {L : Type u} [Loop L]
    (h : ∀ x y : L, ∃ (Q : Type u) (_ : Loop Q) (ψ : Q →ₙ* L),
      IsAssociative Q ∧ x ∈ Set.range ψ ∧ y ∈ Set.range ψ) : IsDiassociative L := by
  refine isDiassociative_of_subloop fun x y => ?_
  obtain ⟨Q, _, ψ, hQ, hx, hy⟩ := h x y
  refine ⟨rangeSubloop ψ, hx, hy, ?_⟩
  intro a ha b hb c hc
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  obtain ⟨w, rfl⟩ := hc
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, isAssociative_iff.1 hQ]

/-- In a commutative loop with `x(xy) = y`, the elements `1, x, y, xy` form a subloop whose elements
associate, so the loop is diassociative. -/
theorem isDiassociative_of_cancel {L : Type*} [Loop L] (hc : IsCommutative L)
    (hinv : ∀ x y : L, x * (x * y) = y) : IsDiassociative L := by
  have comm := isCommutative_iff.1 hc
  have hself : ∀ a : L, a * a = 1 := fun a => by simpa only [mul_one] using hinv a 1
  have hdiv : ∀ a b : L, Quasigroup.ldiv a b = a * b := fun a b => by
    rw [← hinv a (Quasigroup.ldiv a b), Quasigroup.mul_ldiv]
  have hdiv' : ∀ a b : L, Quasigroup.rdiv a b = a * b := fun a b => by
    rw [← hinv b (Quasigroup.rdiv a b), comm b (Quasigroup.rdiv a b), Quasigroup.rdiv_mul,
      comm b a]
  refine isDiassociative_of_subloop fun x y => ?_
  obtain ⟨z, hz⟩ : ∃ z, x * y = z := ⟨_, rfl⟩
  have hxz : x * z = y := by rw [← hz, hinv]
  have hzx : z * x = y := by rw [comm, hxz]
  have hyz : y * z = x := by rw [← hz, comm x y, hinv]
  have hzy : z * y = x := by rw [comm, hyz]
  have hyx : y * x = z := by rw [comm, hz]
  have hS : ∀ a ∈ ({1, x, y, z} : Set L), ∀ b ∈ ({1, x, y, z} : Set L),
      a * b ∈ ({1, x, y, z} : Set L) := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, hself, hz, hxz, hzx, hyz, hzy, hyx, true_or, or_true]
  refine ⟨{ carrier := {1, x, y, z}
            mul_mem' := fun ha hb => hS _ ha _ hb
            ldiv_mem' := fun ha hb => by rw [hdiv]; exact hS _ ha _ hb
            rdiv_mem' := fun ha hb => by rw [hdiv']; exact hS _ ha _ hb
            one_mem' := Set.mem_insert _ _ }, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
  intro a ha b hb c hc
  change a ∈ ({1, x, y, z} : Set L) at ha
  change b ∈ ({1, x, y, z} : Set L) at hb
  change c ∈ ({1, x, y, z} : Set L) at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, hself, hz, hxz, hzx, hyz, hzy, hyx]

/-! ### Central elements of order two -/

section Central

variable {L : Type*} [Loop L] (m : L) (hmm : ∀ x : L, x * m * m = x)
  (hl : ∀ a c : L, a * m * c = a * c * m) (hr : ∀ a c : L, a * (c * m) = a * c * m)

include hmm hl hr in
/-- For a central element `m` of order two, `(am)(cm) = ac`. -/
private theorem central_mul_mul (a c : L) : a * m * (c * m) = a * c := by
  rw [hr, hl, hmm]

/-- The congruence `x ~ y` when `y = x` or `y = xm`, for a central element `m` of order two. -/
def centralCon : LoopCon L where
  r x y := y = x ∨ y = x * m
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hmm x).symm
    · rintro x y z (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (hmm x)
  mul := by
    rintro a b c d (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (hr _ _)
    · exact Or.inr (hl _ _)
    · exact Or.inl (central_mul_mul m hmm hl hr _ _)
  ldiv := by
    have h1 : ∀ a c : L, Quasigroup.ldiv (a * m) c = Quasigroup.ldiv a c * m := fun a c => by
      rw [← Quasigroup.ldiv_mul (a * m) (Quasigroup.ldiv a c * m), central_mul_mul m hmm hl hr,
        Quasigroup.mul_ldiv]
    have h2 : ∀ a c : L, Quasigroup.ldiv a (c * m) = Quasigroup.ldiv a c * m := fun a c => by
      rw [← Quasigroup.ldiv_mul a (Quasigroup.ldiv a c * m), hr, Quasigroup.mul_ldiv]
    rintro a b c d (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (h2 _ _)
    · exact Or.inr (h1 _ _)
    · exact Or.inl (by rw [h1, h2, hmm])
  rdiv := by
    have h1 : ∀ a c : L, Quasigroup.rdiv (a * m) c = Quasigroup.rdiv a c * m := fun a c => by
      rw [← Quasigroup.mul_rdiv (Quasigroup.rdiv a c * m) c, hl, Quasigroup.rdiv_mul]
    have h2 : ∀ a c : L, Quasigroup.rdiv a (c * m) = Quasigroup.rdiv a c * m := fun a c => by
      rw [← Quasigroup.mul_rdiv (Quasigroup.rdiv a c * m) (c * m), central_mul_mul m hmm hl hr,
        Quasigroup.rdiv_mul]
    rintro a b c d (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (h2 _ _)
    · exact Or.inr (h1 _ _)
    · exact Or.inl (by rw [h1, h2, hmm])

include hmm hl hr in
/-- A loop with an element `m ≠ 1` such that `(xm)m = x`, `(am)c = (ac)m`, and `a(cm) = (ac)m` for
all `x, a, c`, and with an element `x₀ ∉ {1, m}`, is not simple: `{1, m}` is a normal subloop. -/
theorem not_isSimpleLoop_of_central (hm : m ≠ 1) (x₀ : L) (h1 : x₀ ≠ 1) (h2 : x₀ ≠ m) :
    ¬IsSimpleLoop L := by
  rintro ⟨-, hs⟩
  let c := centralCon m hmm hl hr
  have hmem : ∀ x : L, x ∈ c.kernel ↔ 1 = x ∨ 1 = x * m := fun x => Iff.rfl
  rcases hs c.kernel c.kernel_normal with h | h
  · have : m ∈ (c.kernel : Set L) := (hmem m).2 (Or.inr (by simpa only [one_mul] using (hmm 1).symm))
    rw [h] at this
    exact hm this
  · have : x₀ ∈ (c.kernel : Set L) := by rw [h]; trivial
    rcases (hmem x₀).1 this with h' | h'
    · exact h1 h'.symm
    · apply h2
      have := hmm x₀
      rw [← h', one_mul] at this
      exact this.symm

end Central

/-! ### A loop of order five -/

/-- The loop of order five with the rows `01234`, `12043`, `23401`, `34120`, `40312` and the
identity `0`. -/
def loopFiveTable : OpTable 5 :=
  OpTable.ofFn fun i j =>
    ![![0, 1, 2, 3, 4], ![1, 2, 0, 4, 3], ![2, 3, 4, 0, 1], ![3, 4, 1, 2, 0], ![4, 0, 3, 1, 2]] i j

/-- The elements `0, …, 4` of the loop of order five. -/
abbrev LoopFive : Type := loopFiveTable.Carrier

/-- The loop of order five: its table is a Latin square with the identity `0`. -/
instance : Loop LoopFive := loopFiveTable.loop (by decide +kernel) (0 : Fin 5) (by decide +kernel)

/-- The element `1` of the loop of order five. -/
def loopFiveGen : LoopFive := (1 : Fin 5)

/-- In the loop of order five, `a := 1` has `aa = 2`, `(aa)a = 3`, and `a(aa) = 0`. -/
theorem loopFive_witness : loopFiveGen * loopFiveGen * loopFiveGen ≠ loopFiveGen * (loopFiveGen * loopFiveGen) := by
  decide +kernel

/-! ### The commutative Moufang loop of order 81 -/

/-- The elements `(x₁, x₂, x₃, x₄)` of `(ℤ/3)⁴`, the carrier of the commutative Moufang loop of
order `81`. -/
structure CML81 where
  /-- The first coordinate. -/
  x₁ : ZMod 3
  /-- The second coordinate. -/
  x₂ : ZMod 3
  /-- The third coordinate. -/
  x₃ : ZMod 3
  /-- The fourth coordinate. -/
  x₄ : ZMod 3
  deriving DecidableEq

namespace CML81

/-- The product `x ∘ y := (x₁ + y₁, x₂ + y₂, x₃ + y₃, x₄ + y₄ + (x₃ - y₃)(x₁y₂ - x₂y₁))`. -/
def mul (x y : CML81) : CML81 :=
  ⟨x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃, x.x₄ + y.x₄ + (x.x₃ - y.x₃) * (x.x₁ * y.x₂ - x.x₂ * y.x₁)⟩

/-- The left division: `x \ y` is the `z` with `x ∘ z = y`. -/
def ldiv (x y : CML81) : CML81 :=
  ⟨y.x₁ - x.x₁, y.x₂ - x.x₂, y.x₃ - x.x₃,
    y.x₄ - x.x₄ - (x.x₃ - (y.x₃ - x.x₃)) * (x.x₁ * (y.x₂ - x.x₂) - x.x₂ * (y.x₁ - x.x₁))⟩

/-- The right division: `x / y` is the `z` with `z ∘ y = x`. -/
def rdiv (x y : CML81) : CML81 :=
  ⟨x.x₁ - y.x₁, x.x₂ - y.x₂, x.x₃ - y.x₃,
    x.x₄ - y.x₄ - ((x.x₃ - y.x₃) - y.x₃) * ((x.x₁ - y.x₁) * y.x₂ - (x.x₂ - y.x₂) * y.x₁)⟩

/-- The loop on `(ℤ/3)⁴` with the product `mul`, the divisions `ldiv` and `rdiv`, and the identity
`0`. -/
instance : Loop CML81 where
  mul := mul
  ldiv := ldiv
  rdiv := rdiv
  one := ⟨0, 0, 0, 0⟩
  mul_ldiv x y := by
    change mul x (ldiv x y) = y
    cases x; cases y; simp only [mul, ldiv, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  ldiv_mul x y := by
    change ldiv x (mul x y) = y
    cases x; cases y; simp only [mul, ldiv, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rdiv_mul x y := by
    change mul (rdiv x y) y = x
    cases x; cases y; simp only [mul, rdiv, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_rdiv x y := by
    change rdiv (mul x y) y = x
    cases x; cases y; simp only [mul, rdiv, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  one_mul x := by
    change mul ⟨0, 0, 0, 0⟩ x = x
    cases x; simp only [mul, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_one x := by
    change mul x ⟨0, 0, 0, 0⟩ = x
    cases x; simp only [mul, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- In `ℤ/3`, `3 = 0`. -/
private theorem three_eq_zero : (3 : ZMod 3) = 0 := rfl

/-- The loop `CML81` is commutative, since `(x₃ - y₃)(x₁y₂ - x₂y₁)` is symmetric in `x` and `y`. -/
theorem isCommutative : IsCommutative CML81 := by
  rw [isCommutative_iff]
  intro x y
  change mul x y = mul y x
  cases x; cases y; simp only [mul, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The loop `CML81` satisfies the Moufang identity `(xy)(zx) = x((yz)x)`: the fourth coordinates of
the two sides differ by `3(x₁y₂z₃ + x₁y₃z₂ - x₂y₁z₃ - x₂y₃z₁)`, which is `0` in `ℤ/3`. -/
instance isMoufangLoop : IsMoufangLoop CML81 where
  moufang x y z := by
    change mul (mul x y) (mul z x) = mul x (mul (mul y z) x)
    cases x; cases y; cases z
    simp only [mul, mk.injEq]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rename_i x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄
    linear_combination (x₁ * y₂ * z₃ + x₁ * y₃ * z₂ - x₂ * y₁ * z₃ - x₂ * y₃ * z₁) * three_eq_zero

/-- Every element `x` of `CML81` has `x(xx) = 1`, since `3x = 0` in `(ℤ/3)⁴`. -/
theorem mul_mul_self (x : CML81) : x * (x * x) = 1 := by
  change mul x (mul x x) = ⟨0, 0, 0, 0⟩
  cases x
  simp only [mul, mk.injEq]
  rename_i x₁ x₂ x₃ x₄
  exact ⟨by linear_combination x₁ * three_eq_zero, by linear_combination x₂ * three_eq_zero,
    by linear_combination x₃ * three_eq_zero, by linear_combination x₄ * three_eq_zero⟩

/-- The first unit vector `e₁ := (1, 0, 0, 0)`. -/
def e₁ : CML81 := ⟨1, 0, 0, 0⟩

/-- The second unit vector `e₂ := (0, 1, 0, 0)`. -/
def e₂ : CML81 := ⟨0, 1, 0, 0⟩

/-- The third unit vector `e₃ := (0, 0, 1, 0)`. -/
def e₃ : CML81 := ⟨0, 0, 1, 0⟩

/-- The unit vectors satisfy `(e₁e₂)e₃ = (1, 1, 1, 0)` and `e₁(e₂e₃) = (1, 1, 1, 2)`. -/
theorem witness : e₁ * e₂ * e₃ ≠ e₁ * (e₂ * e₃) := by
  decide +kernel

end CML81

/-! ### Terms with every integer as value -/

namespace FreeTerms

open Multiplicative Catalogue.QuasigroupTerm

/-- The term `a^n` in a variable `a`: `a^0 := a \ a` and `a^(n+1) := a^n · a`. -/
def powTerm {α : Type*} (a : α) : ℕ → QuasigroupTerm α
  | 0 => ldiv (var a) (var a)
  | n + 1 => mul (powTerm a n) (var a)

/-- If the variable `a` has the value `1` in the multiplicative group of the integers, the term
`a^n` has the value `n`. -/
theorem eval_powTerm {α : Type*} (g : α → Multiplicative ℤ) (a : α) (ha : g a = ofAdd 1) (n : ℕ) :
    eval g (powTerm a n) = ofAdd (n : ℤ) := by
  induction n with
  | zero =>
    change Quasigroup.ldiv (g a) (g a) = _
    rw [Loop.ldiv_eq_inv_mul, inv_mul_cancel]
    rfl
  | succ n ih =>
    change eval g (powTerm a n) * g a = _
    rw [ih, ha, ← ofAdd_add]
    push_cast
    rfl

/-- If the variable `a` has the value `1` in the multiplicative group of the integers, every
integer is the value of some term. -/
theorem exists_eval_eq {α : Type*} (g : α → Multiplicative ℤ) (a : α) (ha : g a = ofAdd 1)
    (m : Multiplicative ℤ) : ∃ t : QuasigroupTerm α, eval g t = m := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (toAdd m)
  · exact ⟨powTerm a n, by rw [eval_powTerm g a ha, ← hn]; rfl⟩
  · refine ⟨ldiv (powTerm a n) (powTerm a 0), ?_⟩
    change Quasigroup.ldiv (eval g (powTerm a n)) (eval g (powTerm a 0)) = m
    rw [eval_powTerm g a ha, eval_powTerm g a ha, Loop.ldiv_eq_inv_mul, ← ofAdd_neg, ← ofAdd_add]
    push_cast
    rw [add_zero, ← hn]
    rfl

end FreeTerms

end Catalogue.Properties
