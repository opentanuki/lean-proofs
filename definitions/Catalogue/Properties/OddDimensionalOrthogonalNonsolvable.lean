import Catalogue.Properties.OddDimensionalOrthogonalGroups
import Catalogue.Properties.Support.GroupFamiliesClassical
import Catalogue.Properties.Support.GroupFamiliesLinear
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The groups `B_n(K) = Ω_{2n+1}(K)` are not solvable and not nilpotent for `n ≥ 2` and every field
`K`.

* For `n ≥ 3` the coordinates `(x_i, y_i)`, `i ≤ 3`, are three hyperbolic pairs, and the Siegel
  transformations of their basis vectors form a set of commutators (`Siegel.ThreePairs`).
* For `n = 2` and a field in which `2 ≠ 0` and `3 ≠ 0`, the group `SL_2(K)`, acting on
  `x_1, x_2` by `A` and on `y_1, y_2` by `(A^{-1})ᵀ`, lies in `B_2(K)`: the transvection
  `1 + c e_{ij}` acts as the Siegel transformation `ρ_{e_{y_j}, c e_{x_i}}`. Since `2 ≠ 0` and
  `2^2 ≠ 1`, the group `SL_2(K)` is perfect, hence `B_2(K)` is not solvable.
* For `n = 2` and characteristic `2` or `3`, two products `A`, `B` of Siegel transformations of basis
  vectors with entries in the prime field satisfy `A^2 = B^3 = (AB)^5 = 1` and `A ≠ 1`, so they
  generate a perfect nontrivial subgroup. -/

namespace Catalogue.Properties.OddDimensionalOrthogonalNonsolvable

open Catalogue.Properties Catalogue.SimpleGroupsLieType Matrix
open Catalogue.OddDimensionalOrthogonalGroups Catalogue.Properties.UnprovedSimpleGroups GenWord
open Catalogue.Properties.GroupFamilies

/-! ### `n ≥ 3` -/

section Three

variable {n : ℕ} {K : Type*} [Field K]

/-- The three hyperbolic pairs of coordinates `(x_1, y_1)`, `(x_2, y_2)`, `(x_3, y_3)`. -/
theorem threePairs (hn : 3 ≤ n) : Siegel.ThreePairs (form n K)
    (fun i s => if s then Sum.inr (Sum.inl (Fin.castLE hn i)) else Sum.inr (Sum.inr (Fin.castLE hn i))) where
  inj := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    cases s <;> cases t <;> simp_all [Fin.ext_iff]
  polar i s j := by
    cases s
    · simpa using (isHyperbolicPair (K := K) (Fin.castLE hn i)).polar_q j
    · simpa using (isHyperbolicPair (K := K) (Fin.castLE hn i)).polar_p j
  sq i s := by
    cases s
    · simpa using (isHyperbolicPair (K := K) (Fin.castLE hn i)).sq_q
    · simpa using (isHyperbolicPair (K := K) (Fin.castLE hn i)).sq_p

end Three

/-! ### Siegel transformations of `B_2` -/

/-- The coordinates `Unit ⊕ (Fin 2 ⊕ Fin 2)` of `B_2`: `x_0`, `x_1`, `x_2`, `y_1`, `y_2`. -/
abbrev ι5 : Type := Unit ⊕ (Fin 2 ⊕ Fin 2)

/-- The partner of a coordinate: `x_i ↔ y_i`, and `x_0` is its own partner. -/
def partner : ι5 → ι5
  | Sum.inl () => Sum.inl ()
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr i)
  | Sum.inr (Sum.inr i) => Sum.inr (Sum.inl i)

/-- The matrix `1 + e_{b a'} - e_{a b'}` of the Siegel transformation `ρ_{e_a, e_b}`. -/
def hyp {R : Type*} [CommRing R] (a b : ι5) : Matrix ι5 ι5 R :=
  1 + Matrix.single b (partner a) 1 - Matrix.single a (partner b) 1

/-- The inverse `1 - e_{b a'} + e_{a b'}` of `ρ_{e_a, e_b}`. -/
def hypInv {R : Type*} [CommRing R] (a b : ι5) : Matrix ι5 ι5 R :=
  1 - Matrix.single b (partner a) 1 + Matrix.single a (partner b) 1

/-- The matrix `1 + e_{0 a'} - e_{a a'} - 2 e_{a 0}` of the Siegel transformation `ρ_{e_a, e_0}`. -/
def short {R : Type*} [CommRing R] (a : ι5) : Matrix ι5 ι5 R :=
  1 + Matrix.single (Sum.inl ()) (partner a) 1 - Matrix.single a (partner a) 1 -
    Matrix.single a (Sum.inl ()) 2

/-- The inverse `1 - e_{0 a'} - e_{a a'} + 2 e_{a 0}` of `ρ_{e_a, e_0}`. -/
def shortInv {R : Type*} [CommRing R] (a : ι5) : Matrix ι5 ι5 R :=
  1 - Matrix.single (Sum.inl ()) (partner a) 1 - Matrix.single a (partner a) 1 +
    Matrix.single a (Sum.inl ()) 2

section Formulas

variable {K : Type*} [Field K]

theorem polar_single (a : Fin 2 ⊕ Fin 2) (j : ι5) :
    polar (form 2 K) (Pi.single j 1) (Pi.single (Sum.inr a) 1) =
      if j = partner (Sum.inr a) then 1 else 0 := by
  rcases a with i | i
  · exact (isHyperbolicPair (K := K) i).polar_p j
  · exact (isHyperbolicPair (K := K) i).polar_q j

theorem sq_single (a : Fin 2 ⊕ Fin 2) : form 2 K (Pi.single (Sum.inr a) 1) = 0 := by
  rcases a with i | i
  · exact (isHyperbolicPair (K := K) i).sq_p
  · exact (isHyperbolicPair (K := K) i).sq_q

theorem polar_comm (u v : ι5 → K) : polar (form 2 K) u v = polar (form 2 K) v u := by
  simp only [polar, add_comm u v]; ring

theorem siegelMatrix_hyp (a b : Fin 2 ⊕ Fin 2) (hab : a ≠ b) :
    siegelMatrix (form 2 K) (Pi.single (Sum.inr a) 1) (Pi.single (Sum.inr b) 1) =
      hyp (Sum.inr a) (Sum.inr b) :=
  Siegel.siegelMatrix_single _ (fun h => hab (Sum.inr_injective h)) (polar_single a) (polar_single b)
    (sq_single b)

theorem polar_hyp (a b : Fin 2 ⊕ Fin 2) (hab : Sum.inr b ≠ partner (Sum.inr a)) :
    polar (form 2 K) (Pi.single (Sum.inr a) 1) (Pi.single (Sum.inr b) 1) = 0 := by
  rw [polar_comm, polar_single]; simp [hab]

set_option linter.unusedSimpArgs false in
theorem siegelMatrix_short (a : Fin 2 ⊕ Fin 2) :
    siegelMatrix (form 2 K) (Pi.single (Sum.inr a) 1) (Pi.single (Sum.inl ()) 1) =
      short (Sum.inr a) := by
  ext i j
  rcases a with a | a <;> rcases i with _ | i | i <;> rcases j with _ | j | j <;>
    (try fin_cases a) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [siegelMatrix, polar_form, form, short, partner, Pi.single_apply, Matrix.single_apply,
      Matrix.one_apply, Fin.sum_univ_two]

theorem polar_short (a : Fin 2 ⊕ Fin 2) :
    polar (form 2 K) (Pi.single (Sum.inr a) 1) (Pi.single (Sum.inl ()) 1) = 0 := by
  rw [polar_form]; simp

theorem mapMatrix_single {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j : ι5) (c : R) :
    f.mapMatrix (Matrix.single i j c) = Matrix.single i j (f c) := by
  ext a b; simp [RingHom.mapMatrix_apply, Matrix.single_apply]; split_ifs <;> simp

end Formulas

/-! ### Characteristic `2` and `3` -/

section Small

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The embedding `𝔽_p → K`. -/
abbrev φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K

/-- The element of `B_2(K)` given by a matrix `g` over `𝔽_p` with inverse `g'` whose image is the
Siegel transformation `ρ_{u,v}`. -/
noncomputable def mkElem (g g' : Matrix ι5 ι5 (ZMod p)) (h1 : g * g' = 1) (h2 : g' * g = 1)
    (u v : ι5 → K) (hQ : form 2 K u = 0) (hB : polar (form 2 K) u v = 0)
    (hval : (φ p).mapMatrix g = siegelMatrix (form 2 K) u v) : OddDimensionalOrthogonalGroups 2 K :=
  ⟨⟨(φ p).mapMatrix g, (φ p).mapMatrix g', by rw [← map_mul, h1, map_one],
      by rw [← map_mul, h2, map_one]⟩, Subgroup.subset_closure ⟨u, v, hQ, hB, hval⟩⟩

theorem mkElem_val (g g' h1 h2 u v hQ hB hval) :
    (mkElem (K := K) p g g' h1 h2 u v hQ hB hval).val.val = (φ p).mapMatrix g := rfl

theorem mapMatrix_hyp (a b : ι5) : (φ (K := K) p).mapMatrix (hyp a b) = hyp a b := by
  simp only [hyp, map_add, map_sub, map_one, mapMatrix_single]

theorem mapMatrix_short (a : ι5) : (φ (K := K) p).mapMatrix (short a) = short a := by
  simp only [short, map_add, map_sub, map_one, mapMatrix_single, map_ofNat]

/-- The Siegel transformation `ρ_{e_a, e_b}` as an element of `B_2(K)`. -/
noncomputable def genHyp (a b : Fin 2 ⊕ Fin 2) (hab : a ≠ b) (hab' : Sum.inr b ≠ partner (Sum.inr a))
    (h1 : (hyp (Sum.inr a) (Sum.inr b) : Matrix ι5 ι5 (ZMod p)) * hypInv (Sum.inr a) (Sum.inr b) = 1)
    (h2 : (hypInv (Sum.inr a) (Sum.inr b) : Matrix ι5 ι5 (ZMod p)) * hyp (Sum.inr a) (Sum.inr b) = 1) :
    OddDimensionalOrthogonalGroups 2 K :=
  mkElem p _ _ h1 h2 (Pi.single (Sum.inr a) 1) (Pi.single (Sum.inr b) 1) (sq_single a) (polar_hyp a b hab')
    (by rw [mapMatrix_hyp, siegelMatrix_hyp a b hab])

/-- The Siegel transformation `ρ_{e_a, e_0}` as an element of `B_2(K)`. -/
noncomputable def genShort (a : Fin 2 ⊕ Fin 2)
    (h1 : (short (Sum.inr a) : Matrix ι5 ι5 (ZMod p)) * shortInv (Sum.inr a) = 1)
    (h2 : (shortInv (Sum.inr a) : Matrix ι5 ι5 (ZMod p)) * short (Sum.inr a) = 1) :
    OddDimensionalOrthogonalGroups 2 K :=
  mkElem p _ _ h1 h2 (Pi.single (Sum.inr a) 1) (Pi.single (Sum.inl ()) 1) (sq_single a) (polar_short a)
    (by rw [mapMatrix_short, siegelMatrix_short a])

/-- The relations `A^2`, `B^3`, `(AB)^5`. -/
def rels5 : List (GenWord 2) := [pow (gen 0) 2, pow (gen 1) 3, pow (mul (gen 0) (gen 1)) 5]

/-- The exponent sums of `A^2`, `B^3`, `(AB)^5` span `ℤ^2`. -/
theorem rels5_span : SpansUnitVectors rels5 ![[-7, -5, 3], [-5, -3, 2]] := by decide

/-- Let `x, y` be elements of a group with `x^2 = y^3 = (xy)^5 = 1` and `x ≠ 1`. Then the group is
not solvable: `x` and `y` generate a perfect nontrivial subgroup. -/
theorem not_isSolvableGroup_of_235 {G : Type*} [Group G] {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 3 = 1)
    (hxy : (x * y) ^ 5 = 1) (hx1 : x ≠ 1) : ¬ IsSolvableGroup G := by
  have hrel : ∀ r ∈ rels5, r.eval ![x, y] = 1 := by
    intro r hr
    simp only [rels5, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simpa [GenWord.eval]
  have hperf := isPerfect_closure_of_relations ![x, y] rels5 hrel _ rels5_span
  have hne : (⟨x, Subgroup.subset_closure ⟨0, rfl⟩⟩ : ↥(Subgroup.closure (Set.range ![x, y]))) ≠ 1 :=
    fun e => hx1 (congrArg Subtype.val e)
  have : Nontrivial ↥(Subgroup.closure (Set.range ![x, y])) := ⟨⟨_, 1, hne⟩⟩
  intro hs
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup hperf
    (IsSolvableGroup.of_injective (Subgroup.subtype _) Subtype.val_injective hs)

end Small

section Witnesses

variable {K : Type} [Field K]

/-- The coordinates `x_1, x_2, y_1, y_2` as elements of `Fin 2 ⊕ Fin 2`. -/
abbrev X1 : Fin 2 ⊕ Fin 2 := Sum.inl 0
abbrev X2 : Fin 2 ⊕ Fin 2 := Sum.inl 1
abbrev Y1 : Fin 2 ⊕ Fin 2 := Sum.inr 0
abbrev Y2 : Fin 2 ⊕ Fin 2 := Sum.inr 1

theorem val_mul (g h : OddDimensionalOrthogonalGroups 2 K) : (g * h).val.val = g.val.val * h.val.val :=
  rfl

theorem val_pow (g : OddDimensionalOrthogonalGroups 2 K) (k : ℕ) : (g ^ k).val.val = g.val.val ^ k := by
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]

/-- An element whose matrix is the image of `M = 1` is `1`. -/
theorem eq_one_of_val (p : ℕ) [Fact p.Prime] [CharP K p] {g : OddDimensionalOrthogonalGroups 2 K} {M : Matrix ι5 ι5 (ZMod p)}
    (hg : g.val.val = (φ p).mapMatrix M) (hM : M = 1) : g = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [hg, hM, map_one]; rfl

/-- An element whose matrix is the image of `M ≠ 1` is not `1`. -/
theorem ne_one_of_val (p : ℕ) [Fact p.Prime] [CharP K p] {g : OddDimensionalOrthogonalGroups 2 K} {M : Matrix ι5 ι5 (ZMod p)}
    (hg : g.val.val = (φ p).mapMatrix M) (hM : M ≠ 1) : g ≠ 1 := by
  intro e
  apply hM
  have h1 : (φ (K := K) p).mapMatrix M = (φ p).mapMatrix 1 := by
    rw [← hg, e, map_one]; rfl
  ext i j
  exact (ZMod.castHom_injective K) (congrFun (congrFun h1 i) j)

section Two

variable [CharP K 2]

/-- The witness `A` in characteristic `2`: `ρ_{e_{y_2}, e_{x_1}} ρ_{e_{x_2}, e_{x_1}}`. -/
noncomputable def A2 : OddDimensionalOrthogonalGroups 2 K :=
  genHyp 2 Y2 X1 (by decide) (by decide) (by decide) (by decide) *
    genHyp 2 X2 X1 (by decide) (by decide) (by decide) (by decide)

/-- The matrix of `A` in characteristic `2`, over `𝔽_2`. -/
def matA2 : Matrix ι5 ι5 (ZMod 2) := hyp (Sum.inr Y2) (Sum.inr X1) * hyp (Sum.inr X2) (Sum.inr X1)

/-- The witness `B` in characteristic `2`. -/
noncomputable def B2 : OddDimensionalOrthogonalGroups 2 K :=
  genShort 2 X1 (by decide) (by decide) * genHyp 2 X1 X2 (by decide) (by decide) (by decide) (by decide) *
    genShort 2 X2 (by decide) (by decide) * genHyp 2 Y2 X1 (by decide) (by decide) (by decide) (by decide) *
    genHyp 2 Y1 X2 (by decide) (by decide) (by decide) (by decide) *
    genHyp 2 X2 X1 (by decide) (by decide) (by decide) (by decide) *
    genHyp 2 X1 Y2 (by decide) (by decide) (by decide) (by decide) *
    genHyp 2 Y2 Y1 (by decide) (by decide) (by decide) (by decide)

/-- The matrix of `B` in characteristic `2`, over `𝔽_2`. -/
def matB2 : Matrix ι5 ι5 (ZMod 2) :=
  short (Sum.inr X1) * hyp (Sum.inr X1) (Sum.inr X2) * short (Sum.inr X2) * hyp (Sum.inr Y2) (Sum.inr X1) *
    hyp (Sum.inr Y1) (Sum.inr X2) * hyp (Sum.inr X2) (Sum.inr X1) * hyp (Sum.inr X1) (Sum.inr Y2) *
    hyp (Sum.inr Y2) (Sum.inr Y1)

theorem A2_val : (A2 (K := K)).val.val = (φ 2).mapMatrix matA2 := by
  simp only [A2, matA2, val_mul, genHyp, mkElem_val, map_mul]

theorem B2_val : (B2 (K := K)).val.val = (φ 2).mapMatrix matB2 := by
  simp only [B2, matB2, val_mul, genHyp, genShort, mkElem_val, map_mul]

theorem matA2_sq : matA2 ^ 2 = 1 := by decide
theorem matB2_cube : matB2 ^ 3 = 1 := by decide
theorem matA2B2_pow : (matA2 * matB2) ^ 5 = 1 := by decide
theorem matA2_ne_one : matA2 ≠ 1 := by decide

/-- Let `K` have characteristic `2`. Then `B_2(K)` is not solvable. -/
theorem not_isSolvableGroup_char_two : ¬ IsSolvableGroup (OddDimensionalOrthogonalGroups 2 K) :=
  not_isSolvableGroup_of_235
    (eq_one_of_val 2 (by rw [val_pow, A2_val, ← map_pow]) matA2_sq)
    (eq_one_of_val 2 (by rw [val_pow, B2_val, ← map_pow]) matB2_cube)
    (eq_one_of_val 2 (by rw [val_pow, val_mul, A2_val, B2_val, ← map_mul, ← map_pow]) matA2B2_pow)
    (ne_one_of_val 2 A2_val matA2_ne_one)

end Two

section ThreeChar

variable [CharP K 3]

/-- The witness `A` in characteristic `3`. -/
noncomputable def A3 : OddDimensionalOrthogonalGroups 2 K :=
  genHyp 3 X1 Y2 (by decide) (by decide) (by decide) (by decide) *
    genHyp 3 Y2 X1 (by decide) (by decide) (by decide) (by decide) *
    genHyp 3 X2 Y1 (by decide) (by decide) (by decide) (by decide) *
    genHyp 3 X1 Y2 (by decide) (by decide) (by decide) (by decide) *
    genHyp 3 Y1 Y2 (by decide) (by decide) (by decide) (by decide) *
    genHyp 3 X1 Y2 (by decide) (by decide) (by decide) (by decide) *
    genHyp 3 X2 X1 (by decide) (by decide) (by decide) (by decide) *
    genHyp 3 Y2 X1 (by decide) (by decide) (by decide) (by decide)

/-- The matrix of `A` in characteristic `3`, over `𝔽_3`. -/
def matA3 : Matrix ι5 ι5 (ZMod 3) :=
  hyp (Sum.inr X1) (Sum.inr Y2) * hyp (Sum.inr Y2) (Sum.inr X1) * hyp (Sum.inr X2) (Sum.inr Y1) *
    hyp (Sum.inr X1) (Sum.inr Y2) * hyp (Sum.inr Y1) (Sum.inr Y2) * hyp (Sum.inr X1) (Sum.inr Y2) *
    hyp (Sum.inr X2) (Sum.inr X1) * hyp (Sum.inr Y2) (Sum.inr X1)

/-- The witness `B` in characteristic `3`. -/
noncomputable def B3 : OddDimensionalOrthogonalGroups 2 K :=
  genHyp 3 X1 Y2 (by decide) (by decide) (by decide) (by decide) * genShort 3 Y2 (by decide) (by decide) *
    genShort 3 Y1 (by decide) (by decide) * genHyp 3 Y2 X1 (by decide) (by decide) (by decide) (by decide)

/-- The matrix of `B` in characteristic `3`, over `𝔽_3`. -/
def matB3 : Matrix ι5 ι5 (ZMod 3) :=
  hyp (Sum.inr X1) (Sum.inr Y2) * short (Sum.inr Y2) * short (Sum.inr Y1) * hyp (Sum.inr Y2) (Sum.inr X1)

theorem A3_val : (A3 (K := K)).val.val = (φ 3).mapMatrix matA3 := by
  simp only [A3, matA3, val_mul, genHyp, mkElem_val, map_mul]

theorem B3_val : (B3 (K := K)).val.val = (φ 3).mapMatrix matB3 := by
  simp only [B3, matB3, val_mul, genHyp, genShort, mkElem_val, map_mul]

theorem matA3_sq : matA3 ^ 2 = 1 := by decide
theorem matB3_cube : matB3 ^ 3 = 1 := by decide
theorem matA3B3_pow : (matA3 * matB3) ^ 5 = 1 := by decide
theorem matA3_ne_one : matA3 ≠ 1 := by decide

/-- Let `K` have characteristic `3`. Then `B_2(K)` is not solvable. -/
theorem not_isSolvableGroup_char_three :
    ¬ IsSolvableGroup (OddDimensionalOrthogonalGroups 2 K) :=
  not_isSolvableGroup_of_235
    (eq_one_of_val 3 (by rw [val_pow, A3_val, ← map_pow]) matA3_sq)
    (eq_one_of_val 3 (by rw [val_pow, B3_val, ← map_pow]) matB3_cube)
    (eq_one_of_val 3 (by rw [val_pow, val_mul, A3_val, B3_val, ← map_mul, ← map_pow]) matA3B3_pow)
    (ne_one_of_val 3 A3_val matA3_ne_one)

end ThreeChar

end Witnesses

/-! ### `SL_2(K)` in `B_2(K)` -/

section SL2

variable {K : Type*} [Field K]

open GroupFamiliesClassical Matrix.SpecialLinearGroup

/-- The matrix `diag(1, A, (A^{-1})ᵀ)` on `x_0`, `(x_1, x_2)`, `(y_1, y_2)`. -/
def oddBlock (g : GL (Fin 2) K) : Matrix ι5 ι5 K := fromBlocks 1 0 0 (blockMatrix g)

theorem oddBlock_mul (g h : GL (Fin 2) K) : oddBlock (g * h) = oddBlock g * oddBlock h := by
  simp [oddBlock, fromBlocks_multiply, blockMatrix_mul]

theorem oddBlock_one : oddBlock (1 : GL (Fin 2) K) = 1 := by
  simp [oddBlock, blockMatrix_one, fromBlocks_one]

/-- The matrices `diag(1, A, (A^{-1})ᵀ)` as a homomorphism into `GL_5(K)`. -/
def oddHom : GL (Fin 2) K →* GL ι5 K where
  toFun g := ⟨oddBlock g, oddBlock g⁻¹, by rw [← oddBlock_mul, mul_inv_cancel, oddBlock_one],
    by rw [← oddBlock_mul, inv_mul_cancel, oddBlock_one]⟩
  map_one' := Units.ext oddBlock_one
  map_mul' g h := Units.ext (oddBlock_mul g h)

set_option linter.unusedSimpArgs false in
/-- The transvection `1 + c e_{ij}` acts as the Siegel transformation `ρ_{e_{y_j}, c e_{x_i}}`. -/
theorem oddHom_transvection {i j : Fin 2} (hij : i ≠ j) (c : K) :
    ((oddHom (toGL (transvection hij c)) : GL ι5 K) : Matrix ι5 ι5 K) =
      siegelMatrix (form 2 K) (Pi.single (Sum.inr (Sum.inr j)) 1)
        (c • Pi.single (Sum.inr (Sum.inl i)) 1) := by
  have hinv : (toGL (transvection hij c))⁻¹ = toGL (transvection hij (-c)) := by
    rw [← map_inv, transvection_inv]
  change oddBlock _ = _
  rw [oddBlock, blockMatrix, hinv]
  ext a b
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    rcases a with _ | a | a <;> rcases b with _ | b | b <;> (try fin_cases a) <;> (try fin_cases b) <;>
    simp [siegelMatrix, polar_form, form, Pi.single_apply, Matrix.single_apply, Matrix.one_apply,
      transvection_coe, Fin.sum_univ_two, toGL]

/-- The image of `SL_2(K)` lies in `B_2(K)`. -/
theorem oddHom_mem (A : SpecialLinearGroup (Fin 2) K) :
    oddHom (toGL A) ∈ siegelGroup (form 2 K) := by
  refine SL2.transvection_induction (fun A => oddHom (toGL A) ∈ siegelGroup (form 2 K))
    (fun i j hij c => ?_) (fun A B hA hB => by rw [map_mul, map_mul]; exact Subgroup.mul_mem _ hA hB) A
  apply Subgroup.subset_closure
  refine ⟨_, _, sq_single (Sum.inr j), ?_, oddHom_transvection hij c⟩
  rw [polar_form]
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Pi.single_apply]

/-- The embedding of `SL_2(K)` into `B_2(K)`. -/
def slEmb : SpecialLinearGroup (Fin 2) K →* OddDimensionalOrthogonalGroups 2 K :=
  (oddHom.comp toGL).codRestrict _ oddHom_mem

theorem slEmb_injective : Function.Injective (slEmb (K := K)) := by
  intro A B e
  have := congrArg (fun g : OddDimensionalOrthogonalGroups 2 K =>
    ((g.val : Matrix ι5 ι5 K).toBlocks₂₂).toBlocks₁₁) e
  apply Subtype.ext
  simpa [slEmb, oddHom, oddBlock, blockMatrix, toGL] using this

/-- Let `2 ≠ 0` and `3 ≠ 0` in `K`. Then `B_2(K)` is not solvable, since it contains the perfect
group `SL_2(K)`. -/
theorem not_isSolvableGroup_of_two_three (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ¬ IsSolvableGroup (OddDimensionalOrthogonalGroups 2 K) := by
  have hsq : (2 : K) ^ 2 ≠ 1 := fun h => h3 (by linear_combination h)
  have : Group.IsPerfect (SpecialLinearGroup (Fin 2) K) := ⟨SL2.commutator_eq_top h2 hsq⟩
  have : Nontrivial (SpecialLinearGroup (Fin 2) K) := GroupFamiliesLinear.nontrivial_SL le_rfl
  intro hs
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup (G := SpecialLinearGroup (Fin 2) K)
    (by assumption) (IsSolvableGroup.of_injective slEmb slEmb_injective hs)

end SL2

/-! ### The claims -/

/-- Let `n ≥ 2` and let `K` be a field. Then `B_n(K)` is not solvable. -/
theorem not_isSolvableGroup (n : ℕ) (K : Type) [Field K] (hn : 2 ≤ n) :
    ¬ IsSolvableGroup (OddDimensionalOrthogonalGroups n K) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    by_cases hc2 : ringChar K = 2
    · have : CharP K 2 := ringChar.of_eq hc2
      exact not_isSolvableGroup_char_two
    by_cases hc3 : ringChar K = 3
    · have : CharP K 3 := ringChar.of_eq hc3
      exact not_isSolvableGroup_char_three
    refine not_isSolvableGroup_of_two_three (fun h => ?_) (fun h => ?_)
    · have := ringChar.dvd (show ((2 : ℕ) : K) = 0 by exact_mod_cast h)
      rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
      · exact CharP.ringChar_ne_one h1
      · exact hc2 h1
    · have := ringChar.dvd (show ((3 : ℕ) : K) = 0 by exact_mod_cast h)
      rcases (Nat.dvd_prime Nat.prime_three).mp this with h1 | h1
      · exact CharP.ringChar_ne_one h1
      · exact hc3 h1
  · exact (threePairs h).not_isSolvable

/-- Let `n ≥ 2` and let `K` be a field. Then `B_n(K)` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup (n : ℕ) (K : Type) [Field K] (hn : 2 ≤ n) :
    ¬ IsNilpotentGroup (OddDimensionalOrthogonalGroups n K) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup n K hn)

end Catalogue.Properties.OddDimensionalOrthogonalNonsolvable
