import OpenTanuki.Structures.Loop
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Structures.TableChecks

/-! Definitions shared by the records of loops, quasigroups, magmas, semigroups, and quandles.

* `bilinearExtension R f` extends a binary operation `f` of a set `M` bilinearly to the magma
  algebra `MagmaAlgebra R M`, so that `[a] ⋆ [b] := [f a b]` on basis elements; the left and right
  divisions of the algebra of a quasigroup are `quasigroupLeftDivision` and
  `quasigroupRightDivision`.
* `QuasigroupTerm α` are the terms in the product and the two divisions over the variables `α`, and
  `PresentedQuasigroup α E` is the quasigroup of terms modulo the smallest congruence that contains
  the quasigroup axioms and the pairs of terms `E`. With `Option β` as variables and `none` as an
  identity, `PresentedLoop β E` is the loop presented by the generators `β` and the identities `E`;
  free quasigroups, free loops, and free loops in varieties are of this form.
* `OpTable.ofBytes n W` is the operation table on `Fin n` whose entries are the bytes of the number
  `W`, row by row, and `OpTable.loopOfDivisions` makes a table a loop from tables of its two
  divisions, checked in `n²` steps by `OpTable.checkDivisions`. -/

namespace Catalogue

open OpenTanuki Structures

universe u

/-! ### Bilinear extensions of operations -/

section Bilinear

variable (R : Type*) [CommRing R] {M : Type*} [Mul M]

/-- The bilinear extension of a binary operation `f` of a magma `M` to its magma algebra over `R`:
the bilinear map with `[a] ⋆ [b] := [f a b]` on the basis elements `[a] = MonoidAlgebra.single a 1`. -/
noncomputable def bilinearExtension (f : M → M → M) :
    MagmaAlgebra R M →ₗ[R] MagmaAlgebra R M →ₗ[R] MagmaAlgebra R M :=
  (MonoidAlgebra.basis M R).constr R fun a =>
    (MonoidAlgebra.basis M R).constr R fun b => MonoidAlgebra.single (f a b) 1

/-- On basis elements the bilinear extension of `f` is `[a] ⋆ [b] = [f a b]`. -/
@[simp] theorem bilinearExtension_single (f : M → M → M) (a b : M) :
    bilinearExtension R f (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1) =
      MonoidAlgebra.single (f a b) 1 := by
  rw [← MonoidAlgebra.basis_apply R a, ← MonoidAlgebra.basis_apply R b]
  simp only [bilinearExtension, Module.Basis.constr_basis]

/-- On the basis numbered by `e`, the bilinear extension of `f` sends the basis elements `i` and `j`
to the basis element numbered by `f (e.symm i) (e.symm j)`. -/
theorem bilinearExtension_basis (f : M → M → M) {n : ℕ} (e : M ≃ Fin n) (i j : Fin n) :
    bilinearExtension R f (MagmaAlgebra.basis R M e i) (MagmaAlgebra.basis R M e j) =
      MagmaAlgebra.basis R M e (e (f (e.symm i) (e.symm j))) := by
  simp only [MagmaAlgebra.basis_apply, bilinearExtension_single, Equiv.symm_apply_apply]

/-- Evaluating the squaring polynomials of a magma algebra at a coordinate vector `v`: the
coordinate `k` of the square is the sum of `v i * v j` over the pairs `(i, j)` of basis elements
whose product is the basis element `k`. -/
theorem MagmaAlgebra.eval_squaring {n : ℕ} (e : M ≃ Fin n) (v : Fin n → R) (k : Fin n) :
    MvPolynomial.eval v (MagmaAlgebra.squaring R e k) =
      ∑ i, ∑ j, (if e (e.symm i * e.symm j) = k then 1 else 0) * v i * v j := by
  simp only [MagmaAlgebra.squaring, diagonalPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  change structureTensor (MagmaAlgebra.basis R M e) i j k = _
  rw [structureTensor_magmaAlgebra_basis]
  rfl

/-- The left division of the algebra `R[Q]` of a quasigroup `Q`: the bilinear map with
`[a] \ [b] := [a \ b]`, where `a \ b` is the unique `c` with `a c = b`. -/
noncomputable def quasigroupLeftDivision (Q : Type*) [Quasigroup Q] :
    MagmaAlgebra R Q →ₗ[R] MagmaAlgebra R Q →ₗ[R] MagmaAlgebra R Q :=
  bilinearExtension R (Quasigroup.ldiv (Q := Q))

/-- The right division of the algebra `R[Q]` of a quasigroup `Q`: the bilinear map with
`[a] / [b] := [a / b]`, where `a / b` is the unique `c` with `c b = a`. -/
noncomputable def quasigroupRightDivision (Q : Type*) [Quasigroup Q] :
    MagmaAlgebra R Q →ₗ[R] MagmaAlgebra R Q →ₗ[R] MagmaAlgebra R Q :=
  bilinearExtension R (Quasigroup.rdiv (Q := Q))

end Bilinear

/-! ### Quasigroups and loops presented by generators and identities -/

/-- The terms in a binary product and two binary divisions over the variables `α`. -/
inductive QuasigroupTerm (α : Type u) : Type u
  /-- A variable. -/
  | var : α → QuasigroupTerm α
  /-- The product `s · t`. -/
  | mul : QuasigroupTerm α → QuasigroupTerm α → QuasigroupTerm α
  /-- The left division `s \ t`. -/
  | ldiv : QuasigroupTerm α → QuasigroupTerm α → QuasigroupTerm α
  /-- The right division `s / t`. -/
  | rdiv : QuasigroupTerm α → QuasigroupTerm α → QuasigroupTerm α
  deriving DecidableEq

namespace QuasigroupTerm

variable {α : Type u}

/-- The smallest equivalence relation on terms that is compatible with the three operations and
contains the quasigroup axioms `s(s\t) ~ t`, `s\(st) ~ t`, `(s/t)t ~ s`, `(st)/t ~ s` and the pairs
of `E`. -/
inductive Rel (E : QuasigroupTerm α → QuasigroupTerm α → Prop) :
    QuasigroupTerm α → QuasigroupTerm α → Prop
  | refl (a) : Rel E a a
  | symm {a b} : Rel E a b → Rel E b a
  | trans {a b c} : Rel E a b → Rel E b c → Rel E a c
  | mul {a b c d} : Rel E a b → Rel E c d → Rel E (mul a c) (mul b d)
  | ldiv {a b c d} : Rel E a b → Rel E c d → Rel E (ldiv a c) (ldiv b d)
  | rdiv {a b c d} : Rel E a b → Rel E c d → Rel E (rdiv a c) (rdiv b d)
  | mul_ldiv (a b) : Rel E (mul a (ldiv a b)) b
  | ldiv_mul (a b) : Rel E (ldiv a (mul a b)) b
  | rdiv_mul (a b) : Rel E (mul (rdiv a b) b) a
  | mul_rdiv (a b) : Rel E (rdiv (mul a b) b) a
  | of {a b} : E a b → Rel E a b

/-- The equivalence relation `Rel E` as a setoid. -/
def setoid (E : QuasigroupTerm α → QuasigroupTerm α → Prop) : Setoid (QuasigroupTerm α) :=
  ⟨Rel E, ⟨Rel.refl, Rel.symm, Rel.trans⟩⟩

/-- The value of a term in a quasigroup `Q` for an assignment `f` of the variables. -/
def eval {Q : Type*} [Quasigroup Q] (f : α → Q) : QuasigroupTerm α → Q
  | var a => f a
  | mul s t => eval f s * eval f t
  | ldiv s t => Quasigroup.ldiv (eval f s) (eval f t)
  | rdiv s t => Quasigroup.rdiv (eval f s) (eval f t)

/-- Evaluation identifies related terms when it identifies the pairs of `E`. -/
theorem eval_eq_of_rel {Q : Type*} [Quasigroup Q] (f : α → Q)
    {E : QuasigroupTerm α → QuasigroupTerm α → Prop} (hE : ∀ a b, E a b → eval f a = eval f b)
    {a b : QuasigroupTerm α} (h : Rel E a b) : eval f a = eval f b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | ldiv _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | rdiv _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | mul_ldiv => exact Quasigroup.mul_ldiv _ _
  | ldiv_mul => exact Quasigroup.ldiv_mul _ _
  | rdiv_mul => exact Quasigroup.rdiv_mul _ _
  | mul_rdiv => exact Quasigroup.mul_rdiv _ _
  | of h => exact hE _ _ h

end QuasigroupTerm

open QuasigroupTerm

/-- The quasigroup presented by the generators `α` and the identities `E`: the terms over `α` modulo
the smallest congruence containing the quasigroup axioms and the pairs of `E`. -/
def PresentedQuasigroup (α : Type u) (E : QuasigroupTerm α → QuasigroupTerm α → Prop) : Type u :=
  Quotient (QuasigroupTerm.setoid E)

namespace PresentedQuasigroup

variable {α : Type u} {E : QuasigroupTerm α → QuasigroupTerm α → Prop}

/-- The class of a term. -/
def mk (E : QuasigroupTerm α → QuasigroupTerm α → Prop) (t : QuasigroupTerm α) :
    PresentedQuasigroup α E :=
  Quotient.mk (QuasigroupTerm.setoid E) t

/-- The generator given by a variable. -/
def of (E : QuasigroupTerm α → QuasigroupTerm α → Prop) (a : α) : PresentedQuasigroup α E :=
  mk E (var a)

/-- The product, left division, and right division of classes of terms. -/
instance : Quasigroup (PresentedQuasigroup α E) where
  mul := Quotient.map₂ QuasigroupTerm.mul fun _ _ h₁ _ _ h₂ => Rel.mul h₁ h₂
  ldiv := Quotient.map₂ QuasigroupTerm.ldiv fun _ _ h₁ _ _ h₂ => Rel.ldiv h₁ h₂
  rdiv := Quotient.map₂ QuasigroupTerm.rdiv fun _ _ h₁ _ _ h₂ => Rel.rdiv h₁ h₂
  mul_ldiv := Quotient.ind₂ fun a b => Quotient.sound (Rel.mul_ldiv a b)
  ldiv_mul := Quotient.ind₂ fun a b => Quotient.sound (Rel.ldiv_mul a b)
  rdiv_mul := Quotient.ind₂ fun a b => Quotient.sound (Rel.rdiv_mul a b)
  mul_rdiv := Quotient.ind₂ fun a b => Quotient.sound (Rel.mul_rdiv a b)

/-- The class of a product of terms is the product of their classes. -/
theorem mk_mul (s t : QuasigroupTerm α) : mk E (QuasigroupTerm.mul s t) = mk E s * mk E t := rfl

/-- The class of a left division of terms is the left division of their classes. -/
theorem mk_ldiv (s t : QuasigroupTerm α) :
    mk E (QuasigroupTerm.ldiv s t) = Quasigroup.ldiv (mk E s) (mk E t) := rfl

/-- The class of a right division of terms is the right division of their classes. -/
theorem mk_rdiv (s t : QuasigroupTerm α) :
    mk E (QuasigroupTerm.rdiv s t) = Quasigroup.rdiv (mk E s) (mk E t) := rfl

/-- Two pairs of `E` have the same class. -/
theorem mk_eq_of_mem (s t : QuasigroupTerm α) (h : E s t) : mk E s = mk E t :=
  Quotient.sound (Rel.of h)

/-- The homomorphism to a quasigroup `Q` that sends each generator `a` to `f a`, for an assignment
`f` under which the pairs of `E` have equal values. -/
def lift {Q : Type*} [Quasigroup Q] (f : α → Q) (hE : ∀ a b, E a b → eval f a = eval f b) :
    PresentedQuasigroup α E →ₙ* Q where
  toFun := Quotient.lift (eval f) fun _ _ h => eval_eq_of_rel f hE h
  map_mul' := Quotient.ind₂ fun _ _ => rfl

/-- The homomorphism `lift f hE` evaluates the term of a class. -/
theorem lift_mk {Q : Type*} [Quasigroup Q] (f : α → Q) (hE : ∀ a b, E a b → eval f a = eval f b)
    (t : QuasigroupTerm α) : lift f hE (mk E t) = eval f t := rfl

end PresentedQuasigroup

/-- The identity laws `1 · t ~ t` and `t · 1 ~ t` for the variable `none`, which plays the role of
the identity among the variables `Option β`. -/
def QuasigroupTerm.UnitLaws {β : Type u} (s t : QuasigroupTerm (Option β)) : Prop :=
  s = QuasigroupTerm.mul (QuasigroupTerm.var none) t ∨ s = QuasigroupTerm.mul t (QuasigroupTerm.var none)

/-- The loop presented by the generators `β` and the identities `E`: the quasigroup of terms over
`Option β` modulo the quasigroup axioms, the identity laws for the variable `none`, and `E`. -/
def PresentedLoop (β : Type u) (E : QuasigroupTerm (Option β) → QuasigroupTerm (Option β) → Prop) :
    Type u :=
  PresentedQuasigroup (Option β) fun s t => QuasigroupTerm.UnitLaws s t ∨ E s t

namespace PresentedLoop

variable {β : Type u} {E : QuasigroupTerm (Option β) → QuasigroupTerm (Option β) → Prop}

/-- The quasigroup operations of the presented loop are those of its terms. -/
instance : Quasigroup (PresentedLoop β E) :=
  inferInstanceAs (Quasigroup (PresentedQuasigroup (Option β) _))

/-- The class of the variable `none` is a two-sided identity. -/
instance : Loop (PresentedLoop β E) where
  toQuasigroup := inferInstance
  one := PresentedQuasigroup.mk _ (QuasigroupTerm.var none)
  one_mul := Quotient.ind fun _ => Quotient.sound (Rel.of (Or.inl (Or.inl rfl)))
  mul_one := Quotient.ind fun _ => Quotient.sound (Rel.of (Or.inl (Or.inr rfl)))

/-- The class of a term. -/
def mk (E : QuasigroupTerm (Option β) → QuasigroupTerm (Option β) → Prop)
    (t : QuasigroupTerm (Option β)) : PresentedLoop β E :=
  PresentedQuasigroup.mk _ t

/-- The generator `b`. -/
def of (E : QuasigroupTerm (Option β) → QuasigroupTerm (Option β) → Prop) (b : β) :
    PresentedLoop β E :=
  mk E (QuasigroupTerm.var (some b))

/-- The class of a product of terms is the product of their classes. -/
theorem mk_mul (s t : QuasigroupTerm (Option β)) :
    mk E (QuasigroupTerm.mul s t) = mk E s * mk E t := rfl

/-- The class of `none` is the identity. -/
theorem mk_none : mk E (QuasigroupTerm.var none) = 1 := rfl

/-- The assignment of the variables `Option β` that sends `none` to the identity. -/
def assign {L : Type*} [Loop L] (f : β → L) : Option β → L
  | none => 1
  | some b => f b

/-- The homomorphism to a loop `L` that sends each generator `b` to `f b`, for an assignment `f`
under which the pairs of `E` have equal values. -/
def lift {L : Type*} [Loop L] (f : β → L)
    (hE : ∀ s t, E s t → QuasigroupTerm.eval (assign f) s = QuasigroupTerm.eval (assign f) t) :
    PresentedLoop β E →ₙ* L :=
  PresentedQuasigroup.lift (assign f) fun s t h => by
    rcases h with (rfl | rfl) | h
    · exact one_mul _
    · exact mul_one _
    · exact hE s t h

/-- The homomorphism `lift f hE` evaluates the term of a class. -/
theorem lift_mk {L : Type*} [Loop L] (f : β → L)
    (hE : ∀ s t, E s t → QuasigroupTerm.eval (assign f) s = QuasigroupTerm.eval (assign f) t)
    (t : QuasigroupTerm (Option β)) : lift f hE (mk E t) = QuasigroupTerm.eval (assign f) t := rfl

end PresentedLoop

/-! ### Finite loops from tables of the product and the divisions -/

namespace OpTable

variable {n : ℕ}

/-- The table on `Fin n` whose entry in row `i` and column `j` is the byte of `W` at the position
`n i + j`, counted from the least significant byte, reduced modulo `n`:
`(W >>> 8(n i + j)) % 256 % n`. -/
def ofBytes (n : ℕ) [NeZero n] (W : ℕ) : OpTable n :=
  Structures.OpTable.ofIndexed fun k => ⟨(W >>> (8 * k.val)) % 256 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- The table on `Fin n` whose row `i` is given by the bytes of the number `row i`, counted from the
least significant byte, each reduced modulo `n`: the entry in row `i` and column `j` is
`(row i >>> 8j) % 256 % n`. Looking up a row by `row` keeps each entry cheap to compute for large
tables. -/
def ofRows (n : ℕ) [NeZero n] (row : ℕ → ℕ) : OpTable n :=
  Structures.OpTable.ofIndexed fun k =>
    ⟨(row (k.val / n) >>> (8 * (k.val % n))) % 256 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Check the division identities of `checkDivisions` in the row `a`. -/
def checkDivisionsRow (t l r : OpTable n) (a : Fin n) : Bool :=
  Structures.OpTable.all fun b => decide (t.get a (l.get a b) = b ∧ l.get a (t.get a b) = b ∧
    t.get (r.get a b) b = a ∧ r.get (t.get a b) b = a)

/-- Check that the tables `l` and `r` are the left and right divisions of the table `t`:
`t(a, l(a, b)) = b`, `l(a, t(a, b)) = b`, `t(r(a, b), b) = a`, and `r(t(a, b), b) = a`. -/
def checkDivisions (t l r : OpTable n) : Bool :=
  Structures.OpTable.all fun a => checkDivisionsRow t l r a

/-- The division check passes when it passes in every row. -/
theorem checkDivisions_of_rows {t l r : OpTable n} (h : ∀ a, checkDivisionsRow t l r a = true) :
    checkDivisions t l r = true :=
  Structures.OpTable.all_eq_true.mpr h

/-- The division check gives the four quasigroup axioms. -/
theorem checkDivisions_spec {t l r : OpTable n} (h : checkDivisions t l r = true) (a b : Fin n) :
    t.get a (l.get a b) = b ∧ l.get a (t.get a b) = b ∧ t.get (r.get a b) b = a ∧
      r.get (t.get a b) b = a :=
  of_decide_eq_true (Structures.OpTable.all_eq_true.mp (Structures.OpTable.all_eq_true.mp h a) b)

/-- The quasigroup on the carrier of a table `t` whose divisions are the tables `l` and `r`. -/
@[instance_reducible] def quasigroupOfDivisions (t l r : OpTable n) (h : checkDivisions t l r = true) :
    Quasigroup t.Carrier where
  toMul := inferInstance
  ldiv := l.get
  rdiv := r.get
  mul_ldiv a b := (checkDivisions_spec h a b).1
  ldiv_mul a b := (checkDivisions_spec h a b).2.1
  rdiv_mul a b := (checkDivisions_spec h a b).2.2.1
  mul_rdiv a b := (checkDivisions_spec h a b).2.2.2

/-- The loop on the carrier of a table `t` with divisions `l` and `r` and the identity `e`. -/
@[instance_reducible] def loopOfDivisions (t l r : OpTable n) (h : checkDivisions t l r = true)
    (e : t.Carrier) (he : t.checkIdentity e = true) : Loop t.Carrier :=
  @Loop.mk t.Carrier (quasigroupOfDivisions t l r h) ⟨e⟩
    (fun x => (t.checkIdentity_iff e |>.mp he x).1)
    (fun x => (t.checkIdentity_iff e |>.mp he x).2)

end OpTable

end Catalogue
