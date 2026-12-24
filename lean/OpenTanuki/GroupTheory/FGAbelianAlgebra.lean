import OpenTanuki.GroupTheory.FGAbelian
import OpenTanuki.Structures.MagmaAlgebra
import Catalogue.FiniteAbelianGroupAlgebras
import Catalogue.Maps.MultivariatePolynomialMultiplication
import OpenTanuki.Tensor.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Group algebras of finitely generated abelian groups and their finite product tensors.
For finite choices of input monomials, the product tensor uses addition in the exponent group,
which is the product of the magma algebra of the multiplicative exponent group.
The torsion coordinates give multidimensional cyclic convolution and correspond to
Laurent variables modulo their period relations. -/

namespace OpenTanuki.GroupTheory

open Finset

/-- The group algebra of the free and cyclic coordinates of a finitely generated abelian group. -/
abbrev FGAbAlgebra (R : Type*) [CommRing R] {k : ℕ} (r : ℕ) (d : Fin k → ℕ) :=
  Structures.MagmaAlgebra R (Multiplicative (FGAb r d))

variable {G R : Type*} [AddMonoid G] [CommRing R] {a b c : ℕ}

/-- The element with the given coefficients on a finite list of group monomials. -/
noncomputable def supportElement (basis : Fin a → G) (x : Fin a → R) : AddMonoidAlgebra R G :=
  ∑ i, AddMonoidAlgebra.single (basis i) (x i)

/-- The finite-support product records which pairs of input exponents sum to an output exponent. -/
noncomputable def supportProductTensor [DecidableEq G] (left : Fin a → G) (right : Fin b → G)
    (out : Fin c → G) : Tensor a b c R :=
  fun i j k => if left i + right j = out k then 1 else 0

/-- Every output of the finite-support tensor is the corresponding coefficient of the product
in the group algebra. -/
theorem eval_supportProductTensor [DecidableEq G] (left : Fin a → G) (right : Fin b → G)
    (out : Fin c → G) (x : Fin a → R) (y : Fin b → R) (k : Fin c) :
    (supportProductTensor left right out).eval x y k =
      (supportElement left x * supportElement right y).coeff (out k) := by
  simp only [supportElement, sum_mul, mul_sum, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,
    Tensor.eval, supportProductTensor]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp_all

/-- In an enumeration of the torsion coordinates, the product tensor of the group algebra is
multidimensional cyclic convolution, with each component taken modulo its own modulus. -/
noncomputable def torsionConvolution {R : Type*} [CommRing R] {k N : ℕ} (d : Fin k → ℕ)
    (e : ((i : Fin k) → ZMod (d i)) ≃ Fin N) : Tensor N N N R :=
  supportProductTensor e.symm e.symm e.symm

/-- Finite-support scalar inputs evaluate in the cyclic group algebra with the coordinates
ordered by the specified enumeration. -/
theorem eval_torsionConvolution {R : Type*} [CommRing R] {k N : ℕ} (d : Fin k → ℕ)
    (e : ((i : Fin k) → ZMod (d i)) ≃ Fin N) (x y : Fin N → R) (o : Fin N) :
    (torsionConvolution d e).eval x y o =
      (supportElement e.symm x * supportElement e.symm y).coeff (e.symm o) :=
  eval_supportProductTensor e.symm e.symm e.symm x y o

section Magma

variable {M : Type*} [Mul M]

/-- The element of a magma algebra with the given coefficients on a finite list of basis labels. -/
noncomputable def magmaSupportElement (basis : Fin a → M) (x : Fin a → R) :
    Structures.MagmaAlgebra R M :=
  ∑ i, MonoidAlgebra.single (basis i) (x i)

/-- The finite-support product tensor of a magma records which pairs of input labels multiply to
an output label. -/
def magmaSupportProductTensor [DecidableEq M] (left : Fin a → M) (right : Fin b → M)
    (out : Fin c → M) : Tensor a b c R :=
  fun i j k => if left i * right j = out k then 1 else 0

/-- Every output of the finite-support magma tensor is the corresponding coefficient of the
product in the magma algebra. -/
theorem eval_magmaSupportProductTensor [DecidableEq M] (left : Fin a → M) (right : Fin b → M)
    (out : Fin c → M) (x : Fin a → R) (y : Fin b → R) (k : Fin c) :
    (magmaSupportProductTensor left right out).eval x y k =
      (magmaSupportElement left x * magmaSupportElement right y).coeff (out k) := by
  simp only [magmaSupportElement, sum_mul, mul_sum, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Tensor.eval, magmaSupportProductTensor]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp_all

end Magma

/-- The additive support element corresponds to the multiplicative support element. -/
theorem toMultiplicativeAlgEquiv_supportElement (basis : Fin a → G) (x : Fin a → R) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R R G (supportElement basis x) =
      magmaSupportElement (fun i => Multiplicative.ofAdd (basis i)) x := by
  simp only [supportElement, magmaSupportElement, map_sum,
    AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

/-- The additive support tensor is the magma support tensor of the multiplicative labels. -/
theorem supportProductTensor_eq_magmaSupportProductTensor [DecidableEq G] (left : Fin a → G)
    (right : Fin b → G) (out : Fin c → G) :
    supportProductTensor (R := R) left right out =
      magmaSupportProductTensor (fun i => Multiplicative.ofAdd (left i))
        (fun j => Multiplicative.ofAdd (right j)) (fun k => Multiplicative.ofAdd (out k)) :=
  rfl

/-- Finite-support scalar inputs evaluate in the magma algebra of the multiplicative torsion
group, with the coordinates ordered by the specified enumeration. -/
theorem eval_torsionConvolution_magmaAlgebra {R : Type*} [CommRing R] {k N : ℕ} (d : Fin k → ℕ)
    (e : ((i : Fin k) → ZMod (d i)) ≃ Fin N) (x y : Fin N → R) (o : Fin N) :
    (torsionConvolution d e).eval x y o =
      (magmaSupportElement (fun i => Multiplicative.ofAdd (e.symm i)) x *
        magmaSupportElement (fun i => Multiplicative.ofAdd (e.symm i)) y).coeff
          (Multiplicative.ofAdd (e.symm o)) := by
  rw [torsionConvolution, supportProductTensor_eq_magmaSupportProductTensor,
    eval_magmaSupportProductTensor]

/-- In the catalogue's lexicographic order the torsion tensor is the tensor of
multidimensional cyclic convolution. -/
theorem torsionConvolution_eq_catalogue {R : Type*} [CommRing R] {k : ℕ} (d : Fin k → ℕ)
    [∀ i, NeZero (d i)] :
    let p := AddEquiv.piCongrRight fun i => (ZMod.finEquiv (d i)).toAddEquiv
    let e := Catalogue.FiniteAbelianGroupAlgebras.index k d
    let b := Catalogue.FiniteAbelianGroupAlgebras.basis k d R
    torsionConvolution d (p.symm.toEquiv.trans e) =
      bilinearTensor b b b (Catalogue.multidimensionalCyclicConvolution k d R) := by
  let p := AddEquiv.piCongrRight fun i => (ZMod.finEquiv (d i)).toAddEquiv
  let e := Catalogue.FiniteAbelianGroupAlgebras.index k d
  let g := Multiplicative.toAdd.trans e
  change torsionConvolution d (p.symm.toEquiv.trans e) =
    structureTensor ((MonoidAlgebra.basis _ R).reindex g)
  rw [structureTensor_monoidAlgebra R g]
  funext i j o
  change (if p (e.symm i) + p (e.symm j) = p (e.symm o) then 1 else 0 : R) =
    (if e.symm i + e.symm j = e.symm o then 1 else 0 : R)
  have hp : p (e.symm i) + p (e.symm j) = p (e.symm o) ↔ e.symm i + e.symm j = e.symm o := by
    rw [← map_add, p.injective.eq_iff]
  by_cases h : e.symm i + e.symm j = e.symm o
  · simp only [ite_eq_left h, ite_eq_left (hp.mpr h)]
  · simp only [ite_eq_right h, ite_eq_right (h ∘ hp.mp)]

private abbrev LaurentExponents (r k : ℕ) := (Fin r → ℤ) × (Fin k → ℤ)

private def reducePeriods (r : ℕ) {k : ℕ} (d : Fin k → ℕ) : LaurentExponents r k →+ FGAb r d where
  toFun x := (x.1, fun i => (x.2 i : ZMod (d i)))
  map_zero' := by
    apply Prod.ext
    · rfl
    · funext i
      exact Int.cast_zero
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext i
      exact Int.cast_add _ _

private theorem reducePeriods_surjective (r : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    Function.Surjective (reducePeriods r d) := by
  intro x
  choose y hy using fun i => ZMod.intCast_surjective (x.2 i)
  exact ⟨(x.1, y), Prod.ext rfl (funext hy)⟩

private def periodExponent (r : ℕ) {k : ℕ} (d : Fin k → ℕ) (i : Fin k) : LaurentExponents r k :=
  (0, Pi.single i (d i : ℤ))

private theorem reducePeriods_period (r : ℕ) {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    reducePeriods r d (periodExponent r d i) = 0 := by
  apply Prod.ext
  · rfl
  · funext j
    change (((Pi.single i (d i : ℤ) : Fin k → ℤ) j : ℤ) : ZMod (d j)) = 0
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, ZMod.intCast_zmod_eq_zero_iff_dvd]
    · rw [Pi.single_eq_of_ne hj, Int.cast_zero]

private theorem periodKernel_expansion (r : ℕ) {k : ℕ} (d : Fin k → ℕ) (x : LaurentExponents r k)
    (hx : reducePeriods r d x = 0) : ∃ z : Fin k → ℤ, x = ∑ i, z i • periodExponent r d i := by
  have hfree : x.1 = 0 := congrArg Prod.fst hx
  have hdiv (i : Fin k) : (d i : ℤ) ∣ x.2 i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Prod.snd hx) i)
  choose z hz using hdiv
  refine ⟨z, Prod.ext ?_ ?_⟩
  · rw [hfree, Prod.fst_sum]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact smul_zero (z j)
  · funext i
    rw [Prod.snd_sum, Finset.sum_apply]
    change x.2 i = ∑ j, z j • (Pi.single j (d j : ℤ) : Fin k → ℤ) i
    simp only [zsmul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_comm]
      exact hz i
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj.symm, mul_zero]
    · simp

/-- The Laurent relations `yᵢ ^ (d i) - 1` in the additive group algebra on the free coordinates
and the additional Laurent variables `yᵢ`. -/
noncomputable def periodicLaurentIdeal (R : Type*) [CommRing R] (r : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    Ideal (AddMonoidAlgebra R (LaurentExponents r k)) :=
  Ideal.span (Set.range fun i => AddMonoidAlgebra.single (periodExponent r d i) (1 : R) - 1)

private noncomputable def periodicLaurentAddEquiv (R : Type*) [CommRing R] (r : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    (AddMonoidAlgebra R (LaurentExponents r k) ⧸ periodicLaurentIdeal R r d) ≃ₐ[R] AddMonoidAlgebra R (FGAb r d) := by
  let I := periodicLaurentIdeal R r d
  let A := AddMonoidAlgebra R (LaurentExponents r k)
  let Q := A ⧸ I
  let reduce := reducePeriods r d
  let phi : A →ₐ[R] AddMonoidAlgebra R (FGAb r d) := AddMonoidAlgebra.mapDomainAlgHom R R reduce
  have phiSingle (x : LaurentExponents r k) :
      phi (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single (reduce x) 1 :=
    AddMonoidAlgebra.mapDomain_single
  have annihilate : I ≤ RingHom.ker phi := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change phi (AddMonoidAlgebra.single (periodExponent r d i) 1 - 1) = 0
    rw [map_sub, phiSingle, show reduce (periodExponent r d i) = 0 from reducePeriods_period r d i,
      ← AddMonoidAlgebra.one_def, map_one, sub_self]
  let q : A →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  let forward : Q →ₐ[R] AddMonoidAlgebra R (FGAb r d) := Ideal.Quotient.liftₐ I phi (fun _ hx => annihilate hx)
  have forwardQuot (x : A) : forward (q x) = phi x :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I phi (fun _ hx => annihilate hx)) x
  let monomial : Multiplicative (LaurentExponents r k) →* Q :=
    q.toMonoidHom.comp (AddMonoidAlgebra.of R _)
  let u : LaurentExponents r k →+ Additive Qˣ := monomial.toHomUnits.toAdditive
  have uPeriod (i : Fin k) : u (periodExponent r d i) = 0 := by
    apply Units.ext
    change q (AddMonoidAlgebra.single (periodExponent r d i) 1) = 1
    apply sub_eq_zero.mp
    rw [← map_one q, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have contained : reduce.ker ≤ u.ker := by
    intro x hx
    obtain ⟨z, rfl⟩ := periodKernel_expansion r d x hx
    change u (∑ i, z i • periodExponent r d i) = 0
    simp only [map_sum, map_zsmul, uPeriod, zsmul_zero, sum_const_zero]
  let redQuot := QuotientAddGroup.quotientKerEquivOfSurjective reduce (reducePeriods_surjective r d)
  let backUnits := (QuotientAddGroup.lift reduce.ker u contained).comp redQuot.symm.toAddMonoidHom
  have backReduce (x : LaurentExponents r k) : backUnits (reduce x) = u x := by
    have hx : redQuot (QuotientAddGroup.mk x) = reduce x := rfl
    change (QuotientAddGroup.lift reduce.ker u contained) (redQuot.symm (reduce x)) = u x
    rw [← hx, redQuot.symm_apply_apply]
    rfl
  let backMonomial : Multiplicative (FGAb r d) →* Q := (Units.coeHom Q).comp backUnits.toMultiplicative
  let back := AddMonoidAlgebra.lift R Q (FGAb r d) backMonomial
  have backSingle (x : LaurentExponents r k) :
      back (AddMonoidAlgebra.single (reduce x) 1) = q (AddMonoidAlgebra.single x 1) := by
    change AddMonoidAlgebra.lift R Q (FGAb r d) backMonomial (AddMonoidAlgebra.single (reduce x) 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    change (backUnits (reduce x) : Qˣ).val = _
    rw [backReduce]
    rfl
  have backComp : back.comp phi = q := by
    apply (AddMonoidAlgebra.lift R Q (LaurentExponents r k)).symm.injective
    apply MonoidHom.ext
    intro x
    change back (phi (AddMonoidAlgebra.single x.toAdd 1)) = q (AddMonoidAlgebra.single x.toAdd 1)
    exact (congrArg back (phiSingle x.toAdd)).trans (backSingle x.toAdd)
  have left_inv : Function.LeftInverse back forward := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I x
    change back (forward (q y)) = q y
    rw [forwardQuot]
    exact DFunLike.congr_fun backComp y
  have forwardComp : forward.comp back = AlgHom.id R (AddMonoidAlgebra R (FGAb r d)) := by
    apply (AddMonoidAlgebra.lift R (AddMonoidAlgebra R (FGAb r d)) (FGAb r d)).symm.injective
    apply MonoidHom.ext
    intro x
    obtain ⟨y, hy⟩ := reducePeriods_surjective r d x.toAdd
    change forward (back (AddMonoidAlgebra.single x.toAdd 1)) = AddMonoidAlgebra.single x.toAdd 1
    rw [← hy, backSingle, forwardQuot, phiSingle]
  exact AlgEquiv.ofBijective forward ⟨left_inv.injective, fun x => ⟨back x, DFunLike.congr_fun forwardComp x⟩⟩

private theorem periodicLaurentAddEquiv_mk_single (R : Type*) [CommRing R] (r : ℕ) {k : ℕ}
    (d : Fin k → ℕ) (a : Fin r → ℤ) (b : Fin k → ℤ) (x : R) :
    periodicLaurentAddEquiv R r d
      (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (a, b) x)) =
        AddMonoidAlgebra.single (a, fun i => (b i : ZMod (d i))) x :=
  AddMonoidAlgebra.mapDomain_single

/-- Reducing the last exponents modulo their periods identifies the Laurent quotient with
the magma algebra of the corresponding finitely generated abelian group. -/
noncomputable def periodicLaurentEquiv (R : Type*) [CommRing R] (r : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    (AddMonoidAlgebra R (LaurentExponents r k) ⧸ periodicLaurentIdeal R r d) ≃ₐ[R] FGAbAlgebra R r d :=
  (periodicLaurentAddEquiv R r d).trans (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (FGAb r d))

/-- A Laurent monomial maps to the group monomial whose last exponents are reduced modulo
their periods. -/
@[simp] theorem periodicLaurentEquiv_mk_single (R : Type*) [CommRing R] (r : ℕ) {k : ℕ}
    (d : Fin k → ℕ) (a : Fin r → ℤ) (b : Fin k → ℤ) (x : R) :
    periodicLaurentEquiv R r d
      (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (a, b) x)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (a, fun i => (b i : ZMod (d i)))) x := by
  rw [periodicLaurentEquiv, AlgEquiv.trans_apply, periodicLaurentAddEquiv_mk_single,
    AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

/-- The box-support product tensor is the finite Laurent product tensor in lexicographic
exponent order. -/
theorem multivariatePolynomialTensor_eq_supportProductTensor (r m n : ℕ)
    (R : Type*) [CommRing R] :
    Catalogue.MultivariatePolynomialMultiplication.tensor r m n R = supportProductTensor
      (fun (a : Fin (m ^ r)) t => (Catalogue.lexDigit r m a t : ℤ))
      (fun (b : Fin (n ^ r)) t => (Catalogue.lexDigit r n b t : ℤ))
      (fun (c : Fin ((m + n - 1) ^ r)) t => (Catalogue.lexDigit r (m + n - 1) c t : ℤ)) := by
  funext a b c
  have h : (∀ t, Catalogue.lexDigit r m a t + Catalogue.lexDigit r n b t = Catalogue.lexDigit r (m + n - 1) c t) ↔
      (fun t => (Catalogue.lexDigit r m a t : ℤ)) + (fun t => (Catalogue.lexDigit r n b t : ℤ)) =
        fun t => (Catalogue.lexDigit r (m + n - 1) c t : ℤ) := by
    constructor
    · intro h
      funext t
      simp only [Pi.add_apply, ← Int.natCast_add, h t]
    · intro h t
      simpa only [Pi.add_apply, ← Int.natCast_add, Int.natCast_inj] using congrFun h t
  simp only [Catalogue.MultivariatePolynomialMultiplication.tensor, supportProductTensor, h]

end OpenTanuki.GroupTheory
