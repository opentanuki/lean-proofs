import Catalogue.LinearizedPolynomialAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.AdjoinRoot

/-! The properties of the algebras `L[x; σ]/(x^m - 1)` of linearized polynomials over a finite
field `K` with `q` elements that the record O000385 asserts, where `L := K[y]/(g)` for a monic
irreducible polynomial `g` of degree `m`, as the record requires. The element with the
coordinates `A` is `∑_i a_i z^{q^i}` with `a_i := ∑_a A_{m i + a} y^a ∈ L`.

* For `g` monic of degree `m ≥ 1`, the basis element `y^0 z^{q^0}`, the polynomial `z`, is a
  two-sided identity (`isUnital`).
* `L[x; σ]/(x^m - 1)` is commutative for `m ≤ 1`, when it has dimension at most `1`
  (`isCommutative`), and not commutative for `m ≥ 2`, since `z^q ∘ (yz) = y^q z^q` differs from
  `(yz) ∘ z^q = y z^q`: `y^q = y` would put `y` in the field `K` fixed by `σ` and make `g` split
  over `K` (`not_isCommutative`).
* For `g` monic irreducible of degree `m ≥ 1`, the evaluation `A ↦ (β ↦ A(β))` is a
  multiplicative map to the `K`-linear endomorphisms of `L`, since `β^{q^m} = β` in the field `L`
  with `q^m` elements (`evaluation_mul`). It is injective, by Dedekind's independence of the
  characters `β ↦ β^{q^i}`, `i < m`, which are distinct (`evaluation_injective`), and hence
  bijective, both sides having dimension `m^2` (`evaluation_bijective`). So the algebra is
  associative (`isAssociative`) and isomorphic to `End_K(L) ≅ M_m(K)`, which is simple
  (`isSimple`) and semisimple (`isSemisimple`, for the ring structure `ring`). -/

namespace Catalogue

open OpenTanuki Properties Polynomial Module

namespace LinearizedPolynomialAlgebras

variable {m : ℕ} {K : Type*} [Field K] [Fintype K] {g : K[X]}

/-! ### The identity and commutativity -/

omit [Fintype K] in
/-- For `g` monic of degree `m` and `c < m`, the remainder of `y^c` modulo `g` is `y^c`. -/
theorem X_pow_modByMonic {c : ℕ} (hmon : g.Monic) (hdeg : g.natDegree = m) (hc : c < m) :
    (X ^ c : K[X]) %ₘ g = X ^ c := by
  rw [modByMonic_eq_self_iff hmon, degree_X_pow, degree_eq_natDegree hmon.ne_zero, hdeg]
  exact_mod_cast hc

/-- The structure constants of the basis element `y^0 z^{q^0}` on either side are those of an
identity. -/
theorem tensor_identity {m : ℕ} (hm : 0 < m) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (y z : Fin (m * m)) :
    tensor m K g (finProdFinEquiv (⟨0, hm⟩, ⟨0, hm⟩)) y z = (if y = z then 1 else 0) ∧
      tensor m K g y (finProdFinEquiv (⟨0, hm⟩, ⟨0, hm⟩)) z = (if y = z then 1 else 0) := by
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective z
  constructor <;>
  · simp only [tensor, Equiv.symm_apply_apply, Nat.zero_add, Nat.add_zero, pow_zero, mul_one,
      Nat.zero_mul, Nat.mod_eq_of_lt j.2, X_pow_modByMonic hmon hdeg c.2, coeff_X_pow,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

/-- The basis element `y^0 z^{q^0}`, the linearized polynomial `z`. -/
noncomputable def one (hm : 0 < m) (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    LinearizedPolynomialAlgebras m K g :=
  StructAlg.basis (finProdFinEquiv (⟨0, hm⟩, ⟨0, hm⟩))

/-- `z` is a left identity. -/
theorem one_mul (hm : 0 < m) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (x : LinearizedPolynomialAlgebras m K g) : one hm K g * x = x :=
  StructAlg.basis_mul_of_tensor (fun y z => (tensor_identity hm hmon hdeg y z).1) x

/-- `z` is a right identity. -/
theorem mul_one (hm : 0 < m) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (x : LinearizedPolynomialAlgebras m K g) : x * one hm K g = x :=
  StructAlg.mul_basis_of_tensor (fun y z => (tensor_identity hm hmon hdeg y z).2) x

/-- `L[x; σ]/(x^m - 1)` is unital for every monic `g` of degree `m ≥ 1`, with the basis element
`y^0 z^{q^0}`, the linearized polynomial `z`, as its identity. -/
theorem isUnital (hm : 0 < m) (K : Type*) [Field K] [Fintype K] {g : K[X]} (hmon : g.Monic)
    (hdeg : g.natDegree = m) : Properties.IsUnital (LinearizedPolynomialAlgebras m K g) :=
  ⟨⟨one hm K g, fun x => ⟨one_mul hm hmon hdeg x, mul_one hm hmon hdeg x⟩⟩⟩

/-- `L[x; σ]/(x^m - 1)` is commutative for `m ≤ 1`, since it has dimension at most `1`. -/
theorem isCommutative {m : ℕ} (hm : m ≤ 1) (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    IsCommutative (LinearizedPolynomialAlgebras m K g) := by
  have : Subsingleton (Fin (m * m)) := Fin.subsingleton_iff_le_one.2 (by nlinarith)
  exact StructAlg.isCommutative_iff_tensor.2 fun i j k => by rw [Subsingleton.elim i j]

/-- For `g` irreducible of degree `m ≥ 2` over a finite field `K` with `q` elements, `y^q ≠ y` in
`L := K[y]/(g)`: otherwise `g` would divide `X^q - X`, which splits over `K`. -/
theorem X_pow_card_modByMonic_ne (hm : 2 ≤ m) (hg : Irreducible g) (hmon : g.Monic)
    (hdeg : g.natDegree = m) : (X ^ Fintype.card K : K[X]) %ₘ g ≠ X := by
  intro h
  have hX : (X : K[X]) %ₘ g = X := by
    rw [modByMonic_eq_self_iff hmon, degree_X, degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast (show 1 < m by omega)
  have hdvd : g ∣ X ^ Fintype.card K - X := by
    rw [← modByMonic_eq_zero_iff_dvd hmon, sub_modByMonic, h, hX, sub_self]
  have hsplit : Splits (X ^ Fintype.card K - X : K[X]) := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X K,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    rfl
  have := (hsplit.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)
    hdvd).natDegree_eq_one_of_irreducible hg
  omega

/-- `L[x; σ]/(x^m - 1)` is not commutative for `m ≥ 2` and `g` monic irreducible of degree `m`:
`z^q ∘ (yz) = y^q z^q` differs from `(yz) ∘ z^q = y z^q`, since `y^q ≠ y`. -/
theorem not_isCommutative (hm : 2 ≤ m) (K : Type*) [Field K] [Fintype K] {g : K[X]}
    (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m) :
    ¬IsCommutative (LinearizedPolynomialAlgebras m K g) := by
  intro h
  have hT := StructAlg.isCommutative_iff_tensor.1 h
  apply X_pow_card_modByMonic_ne hm hg hmon hdeg
  refine Polynomial.ext fun e => ?_
  by_cases he : e < m
  · have := hT (finProdFinEquiv (⟨1, by omega⟩, ⟨0, by omega⟩))
      (finProdFinEquiv (⟨0, by omega⟩, ⟨1, by omega⟩)) (finProdFinEquiv (⟨1, by omega⟩, ⟨e, he⟩))
    simp only [tensor, Equiv.symm_apply_apply, Nat.zero_add, Nat.add_zero, pow_one,
      zero_mul, Nat.mod_eq_of_lt (show 1 < m by omega), ↓reduceIte] at this
    rw [Nat.one_mul] at this
    rw [this, show (X : K[X]) = X ^ 1 from (pow_one X).symm, X_pow_modByMonic hmon hdeg (by omega)]
  · have h1 := natDegree_modByMonic_lt (X ^ Fintype.card K : K[X]) hmon
      (by rintro rfl; simp at hdeg; omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_X, ite_eq_right (by omega)]

/-! ### The evaluation map -/

/-- The evaluation `A ↦ (β ↦ A(β))` of linearized polynomials, as a `K`-linear map to the
`K`-linear endomorphisms of `L = K[y]/(g)`. -/
noncomputable abbrev evaluation (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    LinearizedPolynomialAlgebras m K g →ₗ[K] Module.End K (AdjoinRoot g) :=
  linearizedPolynomialEvaluation m K g

/-- The evaluation of `A` at `β` is `∑_i a_i β^{q^i}`. -/
theorem evaluation_apply (x : LinearizedPolynomialAlgebras m K g) (β : AdjoinRoot g) :
    evaluation m K g x β = ∑ i : Fin m, coeff m K g i x * β ^ (Fintype.card K ^ (i : ℕ)) := by
  rw [evaluation, linearizedPolynomialEvaluation, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', frobenius_pow_apply]

/-- The coefficient of `z^{q^i}` in the basis element `y^a z^{q^j}` is `y^a` for `i = j` and `0`
otherwise. -/
theorem coeff_basis (i j a : Fin m) :
    coeff m K g i (StructAlg.basis (finProdFinEquiv (j, a)) : LinearizedPolynomialAlgebras m K g) =
      if i = j then AdjoinRoot.root g ^ (a : ℕ) else 0 := by
  simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, StructAlg.basis_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_smul, one_smul, zero_smul]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The evaluation of `y^a z^{q^i}` at `β` is `y^a β^{q^i}`. -/
theorem evaluation_basis (i a : Fin m) (β : AdjoinRoot g) :
    evaluation m K g (StructAlg.basis (finProdFinEquiv (i, a))) β =
      AdjoinRoot.root g ^ (a : ℕ) * β ^ (Fintype.card K ^ (i : ℕ)) := by
  rw [evaluation_apply, Finset.sum_eq_single i (fun b _ hb => by rw [coeff_basis, ite_eq_right hb,
    zero_mul]) (by simp), coeff_basis, ite_eq_left rfl]

omit [Fintype K] in
/-- For `g` monic of degree `m` with `g ≠ 1`, the coordinates of a remainder `r` modulo `g` in the
basis `1, y, …, y^(m-1)` of `L` give back `r(y)`, the class of `p`. -/
theorem sum_coeff_modByMonic (hmon : g.Monic) (hdeg : g.natDegree = m) (hm : 0 < m) (p : K[X]) :
    ∑ e : Fin m, (p %ₘ g).coeff e • AdjoinRoot.root g ^ (e : ℕ) = aeval (AdjoinRoot.root g) p := by
  have hg1 : g ≠ 1 := by rintro rfl; simp at hdeg; omega
  rw [Fin.sum_univ_eq_sum_range (fun e => (p %ₘ g).coeff e • AdjoinRoot.root g ^ e), ←
    aeval_eq_sum_range' (by rw [← hdeg]; exact natDegree_modByMonic_lt p hmon hg1),
    aeval_modByMonic_eq_self_of_root (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])]

/-- The coefficients of a product of basis elements:
`(y^a z^{q^i}) ∘ (y^c z^{q^j}) = y^{a + c q^i} z^{q^{(i+j) mod m}}`. -/
theorem coeff_basis_mul_basis (hmon : g.Monic) (hdeg : g.natDegree = m) (i j a c k : Fin m) :
    coeff m K g k (StructAlg.basis (finProdFinEquiv (i, a)) *
        StructAlg.basis (finProdFinEquiv (j, c)) : LinearizedPolynomialAlgebras m K g) =
      if (k : ℕ) = ((i : ℕ) + j) % m then
        AdjoinRoot.root g ^ ((a : ℕ) + c * Fintype.card K ^ (i : ℕ)) else 0 := by
  have hm : 0 < m := Fin.pos i
  simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, StructAlg.basis_mul_basis_apply, tensor,
    Equiv.symm_apply_apply]
  split_ifs
  · rw [sum_coeff_modByMonic hmon hdeg hm, aeval_X_pow]
  · simp

/-- For `g` irreducible of degree `m`, every `β ∈ L` satisfies `β^{q^m} = β`, since `L` is a
field with `q^m` elements. -/
theorem pow_card_pow_self (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (β : AdjoinRoot g) : β ^ (Fintype.card K ^ m) = β := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Module.Finite K (AdjoinRoot g) := hmon.finite_adjoinRoot
  have : Finite (AdjoinRoot g) := Module.finite_of_finite K
  let _ := Fintype.ofFinite (AdjoinRoot g)
  have hfin : finrank K (AdjoinRoot g) = m := by
    rw [(AdjoinRoot.powerBasis' hmon).finrank]
    exact hdeg
  rw [← hfin, ← Module.card_eq_pow_finrank, FiniteField.pow_card]

/-- For `g` irreducible of degree `m`, the power `β^{q^k}` depends only on `k mod m`. -/
theorem pow_card_pow_mod (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (β : AdjoinRoot g) (k : ℕ) : β ^ (Fintype.card K ^ (k % m)) = β ^ (Fintype.card K ^ k) := by
  have key : ∀ s r, β ^ (Fintype.card K ^ (r + m * s)) = β ^ (Fintype.card K ^ r) := by
    intro s r
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, pow_mul, pow_card_pow_self hg hmon hdeg, ih]
  conv_rhs => rw [← Nat.mod_add_div k m, key]

/-- The evaluation is multiplicative on basis elements: both sides send `β` to
`y^{a + c q^i} β^{q^{i+j}}`. -/
theorem evaluation_basis_mul_basis (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (i j a c : Fin m) :
    evaluation m K g (StructAlg.basis (finProdFinEquiv (i, a)) *
        StructAlg.basis (finProdFinEquiv (j, c))) =
      evaluation m K g (StructAlg.basis (finProdFinEquiv (i, a))) *
        evaluation m K g (StructAlg.basis (finProdFinEquiv (j, c))) := by
  have hm : 0 < m := Fin.pos i
  refine LinearMap.ext fun β => ?_
  rw [Module.End.mul_apply, evaluation_basis, evaluation_basis, evaluation_apply,
    Finset.sum_eq_single ⟨((i : ℕ) + j) % m, Nat.mod_lt _ hm⟩
      (fun b _ hb => by
        rw [coeff_basis_mul_basis hmon hdeg, ite_eq_right (fun h => hb (Fin.ext h)), zero_mul])
      (by simp),
    coeff_basis_mul_basis hmon hdeg, ite_eq_left rfl, pow_card_pow_mod hg hmon hdeg, mul_pow,
    ← pow_mul, ← pow_mul, pow_add, mul_assoc, ← pow_add, Nat.add_comm (j : ℕ), pow_add]

/-- For `g` monic irreducible of degree `m`, the evaluation is multiplicative:
`(A ∘ B)(β) = A(B(β))`. -/
theorem evaluation_mul (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (x y : LinearizedPolynomialAlgebras m K g) :
    evaluation m K g (x * y) = evaluation m K g x * evaluation m K g y := by
  have h := LinearMap.ext_basis (b₁ := (StructAlg.basis : Basis _ K (LinearizedPolynomialAlgebras m K g)))
    (b₂ := StructAlg.basis)
    (B := (LinearMap.mul K (LinearizedPolynomialAlgebras m K g)).compr₂ (evaluation m K g))
    (B' := (LinearMap.mul K (Module.End K (AdjoinRoot g))).compl₁₂ (evaluation m K g)
      (evaluation m K g)) fun u v => by
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective v
    exact evaluation_basis_mul_basis hg hmon hdeg i j a c
  exact LinearMap.congr_fun₂ h x y

/-- For `g` monic irreducible of degree `m`, the evaluation is injective: by Dedekind's
independence of the distinct characters `β ↦ β^{q^i}`, `i < m`, a linearized polynomial that
vanishes on `L` has zero coefficients. -/
theorem evaluation_injective (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m) :
    Function.Injective (evaluation m K g) := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Module.Finite K (AdjoinRoot g) := hmon.finite_adjoinRoot
  have : Finite (AdjoinRoot g) := Module.finite_of_finite K
  have hfin : finrank K (AdjoinRoot g) = m := by
    rw [(AdjoinRoot.powerBasis' hmon).finrank]
    exact hdeg
  -- the characters `β ↦ β^{q^i}` are distinct and hence independent over `L`
  let χ : Fin m → (AdjoinRoot g →* AdjoinRoot g) := fun i =>
    (FiniteField.frobeniusAlgHom K (AdjoinRoot g) ^ (i : ℕ) : AdjoinRoot g →ₐ[K] AdjoinRoot g)
  have hχ : ∀ i β, χ i β = β ^ (Fintype.card K ^ (i : ℕ)) := fun i β => by
    show (FiniteField.frobeniusAlgHom K (AdjoinRoot g) ^ (i : ℕ)) β = _
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have hχinj : Function.Injective χ := fun i j hij => by
    have h := (FiniteField.bijective_frobeniusAlgHom_pow K (AdjoinRoot g)).1
      (a₁ := Fin.cast hfin.symm i) (a₂ := Fin.cast hfin.symm j) (AlgHom.ext fun β => by
        have := congrArg (fun f : AdjoinRoot g →* AdjoinRoot g => f β) hij
        simpa [χ] using this)
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hli := (linearIndependent_monoidHom (AdjoinRoot g) (AdjoinRoot g)).comp χ hχinj
  -- the powers `y^a`, `a < m`, are independent over `K`
  have hpow : LinearIndependent K fun a : Fin m => AdjoinRoot.root g ^ (a : ℕ) := by
    have := (AdjoinRoot.powerBasis' hmon).basis.linearIndependent
    rw [PowerBasis.coe_basis] at this
    exact this.comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hc : ∀ i, coeff m K g i x = 0 := fun i => by
    refine Fintype.linearIndependent_iff.1 hli (fun i => coeff m K g i x) (funext fun β => ?_) i
    have := congrArg (fun f : Module.End K (AdjoinRoot g) => f β) hx
    simp only [LinearMap.zero_apply, evaluation_apply] at this
    simpa [Finset.sum_apply, Function.comp_def, hχ] using this
  refine StructAlg.ext fun k => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective k
  exact Fintype.linearIndependent_iff.1 hpow (fun a => x (finProdFinEquiv (i, a))) (hc i) a

/-- For `g` monic irreducible of degree `m`, the evaluation is bijective, since both sides have
dimension `m^2` over `K`. -/
theorem evaluation_bijective (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m) :
    Function.Bijective (evaluation m K g) := by
  have : Module.Finite K (AdjoinRoot g) := hmon.finite_adjoinRoot
  have : Module.Free K (AdjoinRoot g) := hmon.free_adjoinRoot
  have hfin : finrank K (AdjoinRoot g) = m := by
    rw [(AdjoinRoot.powerBasis' hmon).finrank]
    exact hdeg
  refine ⟨evaluation_injective hg hmon hdeg,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      (evaluation_injective hg hmon hdeg)⟩
  rw [Module.finrank_linearMap, hfin, Module.finrank_eq_card_basis StructAlg.basis,
    Fintype.card_fin]

/-- For `g` monic irreducible of degree `m`, the evaluation as a ring isomorphism from
`L[x; σ]/(x^m - 1)` to the `K`-linear endomorphisms of `L`. -/
noncomputable def evaluationRingEquiv (hg : Irreducible g) (hmon : g.Monic)
    (hdeg : g.natDegree = m) : LinearizedPolynomialAlgebras m K g ≃+* Module.End K (AdjoinRoot g) :=
  { Equiv.ofBijective _ (evaluation_bijective hg hmon hdeg) with
    map_mul' := evaluation_mul hg hmon hdeg
    map_add' := map_add _ }

/-- `L[x; σ]/(x^m - 1)` is associative for every monic irreducible `g` of degree `m`, since the
evaluation embeds it multiplicatively in the associative algebra of endomorphisms of `L`. -/
theorem isAssociative (m : ℕ) (K : Type*) [Field K] [Fintype K] {g : K[X]} (hg : Irreducible g)
    (hmon : g.Monic) (hdeg : g.natDegree = m) :
    IsAssociative (LinearizedPolynomialAlgebras m K g) :=
  (isAssociative_of_semigroup (Module.End K (AdjoinRoot g))).of_injective
    (evaluation_injective hg hmon hdeg) (evaluation_mul hg hmon hdeg)

/-- The ring structure of `L[x; σ]/(x^m - 1)` for `g` monic irreducible of degree `m ≥ 1`, with
identity `z` and the product of the algebra. -/
noncomputable abbrev ring (hm : 0 < m) (K : Type*) [Field K] [Fintype K] {g : K[X]}
    (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m) :
    Ring (LinearizedPolynomialAlgebras m K g) :=
  StructAlg.ring (one hm K g) (one_mul hm hmon hdeg) (mul_one hm hmon hdeg)
    (isAssociative_iff.1 (isAssociative m K hg hmon hdeg))

/-- The endomorphisms of `L` as matrices in the basis `1, y, …, y^(m-1)`. -/
noncomputable def endRingEquiv (hmon : g.Monic) (hdeg : g.natDegree = m) :
    Module.End K (AdjoinRoot g) ≃+* Matrix (Fin m) (Fin m) K :=
  (LinearMap.toMatrixAlgEquiv ((AdjoinRoot.powerBasis' hmon).basis.reindex
    (finCongr hdeg))).toRingEquiv

/-- `L[x; σ]/(x^m - 1)` is simple for every monic irreducible `g` of degree `m ≥ 1`, being
isomorphic to `End_K(L) ≅ M_m(K)`. -/
theorem isSimple (hm : 0 < m) (K : Type*) [Field K] [Fintype K] {g : K[X]} (hg : Irreducible g)
    (hmon : g.Monic) (hdeg : g.natDegree = m) : IsSimple (LinearizedPolynomialAlgebras m K g) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [isSimple_congr (evaluationRingEquiv hg hmon hdeg), isSimple_congr (endRingEquiv hmon hdeg)]
  exact IsSimpleRing.matrix (Fin m) K

/-- `L[x; σ]/(x^m - 1)` is semisimple for every monic irreducible `g` of degree `m ≥ 1`, being
isomorphic to `End_K(L) ≅ M_m(K)`. -/
theorem isSemisimple (hm : 0 < m) (K : Type*) [Field K] [Fintype K] {g : K[X]}
    (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m) :
    letI := ring hm K hg hmon hdeg
    IsSemisimple (LinearizedPolynomialAlgebras m K g) := by
  let _ := ring hm K hg hmon hdeg
  rw [isSemisimple_congr (evaluationRingEquiv hg hmon hdeg),
    isSemisimple_congr (endRingEquiv hmon hdeg)]
  exact inferInstanceAs (IsSemisimpleRing (Matrix (Fin m) (Fin m) K))

end LinearizedPolynomialAlgebras

end Catalogue
