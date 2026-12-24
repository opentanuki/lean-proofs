import Catalogue.Properties.Families.EuclideanAndAffineGroups
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Tower

/-! Reductive affine matrix groups, and the general lemmas behind the proofs that some groups are
reductive and others are not.

* `MatrixAlgGroup.baseChange G K`: the base change of an affine matrix group `G` over `R` to an
  `R`-algebra `K`, the group over `K` with the equations of `G`; its points over a `K`-algebra
  are the points of `G` (`mem_points_baseChange`).
* `IsNormalAlgSubgroup H G`: over every commutative algebra, the points of `H` form a normal
  subgroup of the points of `G`.
* `IsReductiveAlgGroup G`, for a group over a field `F`: for every algebraically closed field `K`
  containing `F`, every smooth (reduced coordinate ring), connected, unipotent, normal closed
  subgroup of `G_K` has only the identity as a point over `K`, so that the unipotent radical of
  `G_K` is trivial.
* `not_isReductiveAlgGroup_of_witness`: a group is not reductive when some algebraically closed
  extension carries a normal unipotent subgroup with an integral coordinate ring and a point
  other than the identity.
* `isDomain_of_retraction`, `isDomain_of_unitriangular_pattern`: the coordinate ring is an
  integral domain when a point over a domain has a retraction onto the universal point, for
  instance for the groups of unitriangular matrices with a prescribed pattern.
* `translations K n`: the translations `[[1, v], [0, 1]]`, a normal unipotent subgroup of every
  affine extension, with an integral coordinate ring; so no affine extension of degree `n ≥ 1`
  over a field is reductive (`not_isReductiveAlgGroup_affine`).
* `not_isReductiveAlgGroup_of_unipotent_le`: a group between the unitriangular group `UT_n` and
  the Borel subgroup `B_n` is not reductive for `n ≥ 2`. -/

namespace Catalogue.Properties

open OpenTanuki.AlgebraicGroups Matrix MvPolynomial

universe u v w

/-! ### Base change -/

namespace MatrixAlgGroup'

variable {R : Type u} [CommRing R] {n : ℕ}

theorem satisfies_map_iff {m : ℕ} (K : Type*) [CommRing K] [Algebra R K] {S : Type*} [CommRing S]
    [Algebra K S] [Algebra R S] [IsScalarTower R K S]
    (eqs : Fin m → MvPolynomial (Fin (n * n + 1)) R) (g : GL (Fin n) S) :
    MatrixAlgGroup.Satisfies (fun i => MvPolynomial.map (algebraMap R K) (eqs i)) g ↔
      MatrixAlgGroup.Satisfies eqs g := by
  simp only [MatrixAlgGroup.Satisfies, MvPolynomial.aeval_map_algebraMap]

end MatrixAlgGroup'

namespace MatrixAlgGroup'

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The base change `G_K` of an affine matrix group `G` over `R` to a commutative `R`-algebra
`K`: the affine matrix group over `K` whose equations are those of `G` with their coefficients
mapped to `K`. -/
noncomputable def _root_.OpenTanuki.AlgebraicGroups.MatrixAlgGroup.baseChange (G : MatrixAlgGroup.{u, v} R n) (K : Type w) [CommRing K]
    [Algebra R K] : MatrixAlgGroup.{w, v} K n where
  equationCount := G.equationCount
  equations i := MvPolynomial.map (algebraMap R K) (G.equations i)
  one_mem {S} _ _ := by
    let : Algebra R S := ((algebraMap K S).comp (algebraMap R K)).toAlgebra
    have : IsScalarTower R K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (satisfies_map_iff K G.equations _).mpr G.one_mem
  mul_mem {S} _ _ g h hg hh := by
    let : Algebra R S := ((algebraMap K S).comp (algebraMap R K)).toAlgebra
    have : IsScalarTower R K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (satisfies_map_iff K G.equations _).mpr
      (G.mul_mem ((satisfies_map_iff K G.equations _).mp hg)
        ((satisfies_map_iff K G.equations _).mp hh))
  inv_mem {S} _ _ g hg := by
    let : Algebra R S := ((algebraMap K S).comp (algebraMap R K)).toAlgebra
    have : IsScalarTower R K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (satisfies_map_iff K G.equations _).mpr
      (G.inv_mem ((satisfies_map_iff K G.equations _).mp hg))

/-- Let `G` be an affine matrix group over `R`, let `K` be a commutative `R`-algebra, and let
`S` be a commutative `K`-algebra, an `R`-algebra through `K`. Then the points of the base change
`G_K` over `S` are the points of `G` over `S`. -/
theorem _root_.OpenTanuki.AlgebraicGroups.MatrixAlgGroup.mem_points_baseChange (G : MatrixAlgGroup.{u, v} R n) (K : Type w) [CommRing K]
    [Algebra R K] {S : Type v} [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower R K S]
    (g : GL (Fin n) S) : g ∈ (G.baseChange K).points S ↔ g ∈ G.points S :=
  satisfies_map_iff K G.equations g

end MatrixAlgGroup'

/-! ### Reductive groups -/

section Reductive

variable {R : Type u} [CommRing R] {n : ℕ}

/-- An affine matrix group `H` over `R` is a normal closed subgroup of an affine matrix group `G`
of the same degree when over every commutative `R`-algebra `S` the points of `H` are points of
`G` and `g h g⁻¹` is a point of `H` for every point `g` of `G` and every point `h` of `H`. -/
def IsNormalAlgSubgroup (H G : MatrixAlgGroup.{u, v} R n) : Prop :=
  ∀ (S : Type v) [CommRing S] [Algebra R S], H.points S ≤ G.points S ∧
    ∀ g ∈ G.points S, ∀ h ∈ H.points S, g * h * g⁻¹ ∈ H.points S

/-- An affine matrix group `G` over a field `F` is reductive when the unipotent radical of `G_K`
is trivial for every algebraically closed field `K` containing `F`: every normal closed subgroup
`H` of the base change `G_K` that is smooth (its coordinate ring is reduced), connected, and
unipotent has only the identity as a point over `K`. -/
def IsReductiveAlgGroup {F : Type u} [Field F] (G : MatrixAlgGroup.{u, u} F n) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra F K] (H : MatrixAlgGroup.{u, u} K n),
    IsNormalAlgSubgroup H (G.baseChange K) → IsReduced H.coordinateRing →
      IsConnectedAlgGroup H → IsUnipotentAlgGroup H → H.points K = ⊥

/-- Let `G` be an affine matrix group over a field `F`, let `K` be an algebraically closed field
containing `F`, and let `H` be a unipotent normal closed subgroup of `G_K` whose coordinate ring is
an integral domain and which has a point over `K` other than the identity. Then `G` is not
reductive. -/
theorem not_isReductiveAlgGroup_of_witness {F : Type u} [Field F] {G : MatrixAlgGroup.{u, u} F n}
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra F K] (H : MatrixAlgGroup.{u, u} K n)
    (hN : IsNormalAlgSubgroup H (G.baseChange K)) [IsDomain H.coordinateRing]
    (hU : IsUnipotentAlgGroup H) (hne : H.points K ≠ ⊥) : ¬ IsReductiveAlgGroup G := fun hG =>
  hne (hG K H hN inferInstance (isConnectedAlgGroup_of_isDomain H) hU)

end Reductive

/-! ### Integral coordinate rings -/

section Domain

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Let `G` be an affine matrix group over `R`, let `A` be an integral domain that is an
`R`-algebra, let `g` be a point of `G` over `A`, and let `ψ : A → R[G]` be a homomorphism of
`R`-algebras that sends the entries of `g` to the entries of the universal point. Then the
coordinate ring of `G` is an integral domain, since `ψ` is a left inverse of the evaluation of
`R[G]` at `g`. -/
theorem isDomain_of_retraction (G : MatrixAlgGroup.{u, u} R n) {A : Type u}
    [CommRing A] [IsDomain A] [Algebra R A] (g : G.points A) (ψ : A →ₐ[R] G.coordinateRing)
    (hψ : ψ.toRingHom.mapMatrix (g : GL (Fin n) A).val = universalMatrix G) :
    IsDomain G.coordinateRing := by
  have hdet : ψ (g : GL (Fin n) A).val.det = (universalMatrix G).det := by
    rw [← hψ, AlgHom.toRingHom_eq_coe, ← RingHom.map_det]
    rfl
  have hcomp : ψ.comp (G.evalPoint g) = AlgHom.id R G.coordinateRing := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    change ψ (G.evalPoint g (algGroupCoord G k)) = algGroupCoord G k
    rw [evalPoint_algGroupCoord]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [MatrixAlgGroup.coordinates_last]
      have h1 : ψ (↑((g : GL (Fin n) A).det⁻¹) : A) *
          ψ (g : GL (Fin n) A).val.det = 1 := by
        rw [← map_mul, ← GeneralLinearGroup.val_det_apply, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, map_one]
      rw [hdet] at h1
      calc ψ (↑((g : GL (Fin n) A).det⁻¹) : A)
          = ψ (↑((g : GL (Fin n) A).det⁻¹) : A) *
              ((universalMatrix G).det * algGroupCoord G (Fin.last (n * n))) := by
            rw [det_universalMatrix_mul_coord_last, mul_one]
        _ = algGroupCoord G (Fin.last (n * n)) := by rw [← mul_assoc, h1, one_mul]
    · rw [MatrixAlgGroup.coordinates_castSucc]
      have := congrFun (congrFun hψ (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, universalMatrix, Matrix.of_apply, Prod.mk.eta,
        Equiv.apply_symm_apply] at this
      exact this
  have hinj : Function.Injective (G.evalPoint g) := fun a b hab => by
    have := congrArg ψ hab
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp, AlgHom.id_apply, AlgHom.id_apply] at this
  exact hinj.isDomain (G.evalPoint g).toRingHom

variable [IsDomain R]

/-- Let `R` be an integral domain, and let `G` be an affine matrix group over `R` whose points over
every commutative `R`-algebra are the invertible matrices that agree with the identity at the
positions `(i, j)` where `P i j` holds, every other position lying above the diagonal. Then the
coordinate ring of `G` is an integral domain: it is a polynomial ring in the entries at the other
positions. -/
theorem isDomain_of_unitriangular_pattern (G : MatrixAlgGroup.{u, u} R n)
    (P : Fin n → Fin n → Prop) [DecidableRel P] (hP : ∀ i j, ¬ P i j → i < j)
    (hG : ∀ (S : Type u) [CommRing S] [Algebra R S] (g : GL (Fin n) S),
      g ∈ G.points S ↔ ∀ i j, P i j → g.val i j = (1 : Matrix (Fin n) (Fin n) S) i j) :
    IsDomain G.coordinateRing := by
  let A := MvPolynomial (Fin (n * n + 1)) R
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j =>
    if P i j then (1 : Matrix (Fin n) (Fin n) A) i j else X (finProdFinEquiv (i, j)).castSucc
  have hupper : M.BlockTriangular id := fun i j hij => by
    have hp : P i j := by
      by_contra h
      exact absurd ((hP i j h).trans hij) (lt_irrefl _)
    simp only [M, Matrix.of_apply, hp, ite_true]
    exact Matrix.one_apply_ne (ne_of_gt (show j < i from hij))
  have hdiag : ∀ i, M i i = 1 := fun i => by
    have hp : P i i := by
      by_contra h
      exact absurd (hP i i h) (lt_irrefl _)
    simp only [M, Matrix.of_apply, hp, ite_true, Matrix.one_apply_eq]
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [hdiag]
  let g : GL (Fin n) A := Matrix.nonsingInvUnit M (by rw [hdet]; exact isUnit_one)
  have hg : g ∈ G.points A := (hG A g).mpr fun i j hp => by
    change M i j = _
    simp only [M, Matrix.of_apply, hp, ite_true]
  have hU := (hG G.coordinateRing (universalPoint G : G.points G.coordinateRing)).mp
    (universalPoint G).property
  refine isDomain_of_retraction G ⟨g, hg⟩ (aeval (algGroupCoord G)) ?_
  ext i j
  change aeval (algGroupCoord G) (M i j) = universalMatrix G i j
  by_cases hp : P i j
  · have := hU i j hp
    simp only [universalPoint_val] at this
    rw [this]
    simp only [M, Matrix.of_apply, hp, ite_true, Matrix.one_apply]
    split_ifs <;> simp
  · simp only [M, Matrix.of_apply, hp, ite_false, aeval_X, universalMatrix]

end Domain

/-! ### Translations -/

section Translations

variable {n : ℕ}

private theorem trivial_mul (S : Type*) [CommRing S] (A B : Matrix (Fin n) (Fin n) S)
    (hA : MatrixAlgGroup.AgreesWithOne (fun _ _ : Fin n => True) A)
    (hB : MatrixAlgGroup.AgreesWithOne (fun _ _ : Fin n => True) B) :
    MatrixAlgGroup.AgreesWithOne (fun _ _ : Fin n => True) (A * B) := by
  have eA : A = 1 := Matrix.ext fun i j => hA i j trivial
  have eB : B = 1 := Matrix.ext fun i j => hB i j trivial
  intro i j _
  rw [eA, eB, Matrix.one_mul]

private theorem trivial_inv (S : Type*) [CommRing S] (g : GL (Fin n) S)
    (hg : MatrixAlgGroup.AgreesWithOne (fun _ _ : Fin n => True) g.val) :
    MatrixAlgGroup.AgreesWithOne (fun _ _ : Fin n => True) (g⁻¹).val := by
  have e : g = 1 := Units.ext (Matrix.ext fun i j => hg i j trivial)
  intro i j _
  rw [e, inv_one, Units.val_one]

/-- The trivial affine matrix group of degree `n` over `R`, whose only point over every commutative
`R`-algebra is the identity matrix. -/
noncomputable def trivialAlgGroup (R : Type u) [CommRing R] (n : ℕ) : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.patternGroup (fun _ _ : Fin n => True) (fun S _ => trivial_mul S)
    (fun S _ => trivial_inv S)

theorem mem_points_trivialAlgGroup {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    [Algebra R S] (g : GL (Fin n) S) : g ∈ (trivialAlgGroup.{u, v} R n).points S ↔ g = 1 := by
  rw [trivialAlgGroup, MatrixAlgGroup.mem_points_patternGroup]
  exact ⟨fun h => Units.ext (Matrix.ext fun i j => h i j trivial),
    fun h i j _ => by rw [h, Units.val_one]⟩

/-- The translations of degree `n` over `R`, the affine extension of the trivial group: their
points over a commutative `R`-algebra `S` are the matrices `[[1, v], [0, 1]]` with `v ∈ Sⁿ`. -/
noncomputable def translations (R : Type u) [CommRing R] (n : ℕ) :
    MatrixAlgGroup.{u, v} R (n + 1) :=
  (trivialAlgGroup.{u, v} R n).affine

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

theorem mem_points_translations (g : GL (Fin (n + 1)) S) :
    g ∈ (translations.{u, v} R n).points S ↔ ∃ v, g.val = MatrixAlgGroup.affineMatrix 1 v := by
  rw [translations, MatrixAlgGroup.points_affine]
  constructor
  · rintro ⟨h, hh, v, hv⟩
    rw [mem_points_trivialAlgGroup] at hh
    exact ⟨v, by rw [hv, hh, Units.val_one]⟩
  · rintro ⟨v, hv⟩
    exact ⟨1, (mem_points_trivialAlgGroup 1).mpr rfl, v, by rw [hv, Units.val_one]⟩

/-- The points of the translations are those agreeing with the identity outside the first `n`
entries of the last column. -/
theorem mem_points_translations_iff_agrees (g : GL (Fin (n + 1)) S) :
    g ∈ (translations.{u, v} R n).points S ↔
      ∀ i j : Fin (n + 1), (j ≠ Fin.last n ∨ i = Fin.last n) →
        g.val i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) S) i j := by
  rw [mem_points_translations]
  have hl : ∀ i : Fin n, Fin.last n ≠ i.castSucc := fun i h => Fin.castSucc_ne_last i h.symm
  constructor
  · rintro ⟨v, hv⟩ i j hij
    rw [hv]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · simp [hl]
    · simp at hij
    · simp [Matrix.one_apply, Fin.castSucc_inj]
  · intro h
    refine ⟨fun i => g.val i.castSucc (Fin.last n), ?_⟩
    refine (MatrixAlgGroup.eq_affineMatrix g.val (fun j => by
      rw [h _ _ (Or.inr rfl), Matrix.one_apply_ne (hl j)])
      (by rw [h _ _ (Or.inr rfl), Matrix.one_apply_eq])).trans ?_
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [h _ _ (Or.inl (Fin.castSucc_ne_last j))]
    simp [Matrix.one_apply, Fin.castSucc_inj]

/-- Let `G` be an affine matrix group of degree `n` over `R`. Then over every commutative
`R`-algebra the translations are a normal subgroup of the points of the affine extension of
`G`. -/
theorem translations_isNormal (G : MatrixAlgGroup.{u, v} R n) :
    IsNormalAlgSubgroup (translations.{u, v} R n) G.affine := by
  intro S _ _
  refine ⟨fun h hh => ?_, fun g hg h hh => ?_⟩
  · obtain ⟨v, hv⟩ := (mem_points_translations h).mp hh
    rw [MatrixAlgGroup.points_affine]
    exact ⟨1, G.points S |>.one_mem, v, by rw [hv, Units.val_one]⟩
  · rw [MatrixAlgGroup.points_affine] at hg
    obtain ⟨a, -, b, hb⟩ := hg
    obtain ⟨v, hv⟩ := (mem_points_translations h).mp hh
    refine (mem_points_translations _).mpr ⟨a.val *ᵥ v, ?_⟩
    have key : g.val * h.val = MatrixAlgGroup.affineMatrix 1 (a.val *ᵥ v) * g.val := by
      rw [hb, hv, MatrixAlgGroup.affineMatrix_mul, MatrixAlgGroup.affineMatrix_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.one_mulVec, add_comm (a.val *ᵥ v) b]
    calc (g * h * g⁻¹).val = g.val * h.val * (g⁻¹).val := by simp only [Units.val_mul]
      _ = MatrixAlgGroup.affineMatrix 1 (a.val *ᵥ v) * (g.val * (g⁻¹).val) := by
          rw [key, Matrix.mul_assoc]
      _ = _ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- The translations are unipotent: `[[1, v], [0, 1]] - 1` squares to zero. -/
theorem translations_isUnipotent : IsUnipotentAlgGroup (translations.{u, v} R n) := by
  intro S _ _ g hg
  obtain ⟨v, hv⟩ := (mem_points_translations g).mp hg
  refine ⟨2, ?_⟩
  have h2 : MatrixAlgGroup.affineMatrix (1 : Matrix (Fin n) (Fin n) S) v *
      MatrixAlgGroup.affineMatrix 1 v = MatrixAlgGroup.affineMatrix 1 (v + v) := by
    rw [MatrixAlgGroup.affineMatrix_mul, Matrix.mul_one, Matrix.one_mulVec]
  rw [hv, sq, sub_mul, mul_sub, mul_sub, h2, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have hl : ∀ i : Fin n, Fin.last n ≠ i.castSucc := fun i h => Fin.castSucc_ne_last i h.symm
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, hl, Fin.castSucc_inj]

variable [IsDomain R]

/-- Let `R` be an integral domain. Then the coordinate ring of the translations over `R` is an
integral domain. -/
theorem translations_isDomain : IsDomain (translations.{u, u} R n).coordinateRing :=
  isDomain_of_unitriangular_pattern _ (fun i j : Fin (n + 1) => j ≠ Fin.last n ∨ i = Fin.last n)
    (fun i j h => by
      simp only [not_or, not_not] at h
      rw [h.1]
      exact Fin.lt_last_iff_ne_last.mpr h.2)
    (fun S _ _ g => mem_points_translations_iff_agrees g)

end Translations

/-! ### Groups that are not reductive -/

section NotReductive

variable {F : Type u} [Field F] {n : ℕ}

/-- Let `F` be a field, let `n ≥ 1`, and let `G` be an affine matrix group of degree `n` over `F`.
Then the affine extension of `G` is not reductive, since over an algebraic closure the
translations form a connected unipotent normal subgroup with a point other than the identity. -/
theorem not_isReductiveAlgGroup_affine (hn : 1 ≤ n) (G : MatrixAlgGroup.{u, u} F n) :
    ¬ IsReductiveAlgGroup G.affine := by
  let K := AlgebraicClosure F
  have := translations_isDomain (R := K) (n := n)
  refine not_isReductiveAlgGroup_of_witness K (translations.{u, u} K n) ?_ translations_isUnipotent ?_
  · intro S _ _
    let : Algebra F S := ((algebraMap K S).comp (algebraMap F K)).toAlgebra
    have : IsScalarTower F K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨hle, hnorm⟩ := translations_isNormal (R := K) (G.baseChange K) S
    have hpts : ∀ g : GL (Fin (n + 1)) S, g ∈ (G.affine.baseChange K).points S ↔
        g ∈ (G.baseChange K).affine.points S := fun g => by
      rw [MatrixAlgGroup.mem_points_baseChange, MatrixAlgGroup.points_affine,
        MatrixAlgGroup.points_affine]
      constructor
      · rintro ⟨a, ha, v, hv⟩
        exact ⟨a, (MatrixAlgGroup.mem_points_baseChange G K a).mpr ha, v, hv⟩
      · rintro ⟨a, ha, v, hv⟩
        exact ⟨a, (MatrixAlgGroup.mem_points_baseChange G K a).mp ha, v, hv⟩
    exact ⟨fun h hh => (hpts h).mpr (hle hh), fun g hg h hh => hnorm g ((hpts g).mp hg) h hh⟩
  · intro hbot
    let v : Fin n → K := Pi.single ⟨0, hn⟩ 1
    have hmem : affineGL (1 : GL (Fin n) K) v ∈ (translations.{u, u} K n).points K :=
      (mem_points_translations _).mpr ⟨v, by rw [affineGL_val, Units.val_one]⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have := congrArg (fun g : GL (Fin (n + 1)) K => g.val (Fin.castSucc ⟨0, hn⟩) (Fin.last n)) hmem
    rw [affineGL_val, MatrixAlgGroup.affineMatrix_castSucc_last, Units.val_one,
      Matrix.one_apply_ne (Fin.castSucc_ne_last _)] at this
    simp [v] at this

/-- Let `F` be a field, let `n ≥ 2`, and let `G` be an affine matrix group of degree `n` over `F`
whose points over every commutative `F`-algebra contain the unitriangular matrices and consist of
upper triangular matrices. Then `G` is not reductive, since over an algebraic closure the
unitriangular group `UT_n` is a connected unipotent normal subgroup with a point other than the
identity. -/
theorem not_isReductiveAlgGroup_of_unipotent_le (hn : 2 ≤ n) (G : MatrixAlgGroup.{u, u} F n)
    (hUT : ∀ (S : Type u) [CommRing S] [Algebra F S],
      (MatrixAlgGroup.unipotent.{u, u} F n).points S ≤ G.points S)
    (hB : ∀ (S : Type u) [CommRing S] [Algebra F S],
      G.points S ≤ (MatrixAlgGroup.borel.{u, u} F n).points S) :
    ¬ IsReductiveAlgGroup G := by
  let K := AlgebraicClosure F
  have hdom : IsDomain (MatrixAlgGroup.unipotent.{u, u} K n).coordinateRing :=
    isDomain_of_unitriangular_pattern _ (fun i j : Fin n => j ≤ i) (fun i j h => not_le.mp h)
      (fun S _ _ g => by rw [MatrixAlgGroup.unipotent, MatrixAlgGroup.mem_points_patternGroup]; rfl)
  refine not_isReductiveAlgGroup_of_witness K (MatrixAlgGroup.unipotent.{u, u} K n) ?_
    (fun S _ _ g hg => unipotent_isNilpotent_sub_one K n S hg) ?_
  · intro S _ _
    let : Algebra F S := ((algebraMap K S).comp (algebraMap F K)).toAlgebra
    have : IsScalarTower F K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hUT' : ∀ g : GL (Fin n) S, g ∈ (MatrixAlgGroup.unipotent.{u, u} K n).points S →
        g ∈ (MatrixAlgGroup.unipotent.{u, u} F n).points S := fun g hg => by
      rw [MatrixAlgGroup.mem_points_unipotent] at hg ⊢
      exact hg
    refine ⟨fun h hh => (MatrixAlgGroup.mem_points_baseChange G K h).mpr (hUT S (hUT' h hh)),
      fun g hg h hh => ?_⟩
    have hgB := (MatrixAlgGroup.mem_points_borel F S g).mp
      (hB S ((MatrixAlgGroup.mem_points_baseChange G K g).mp hg))
    have hgB' : (g⁻¹ : GL (Fin n) S).val.BlockTriangular id := by
      have := g.invertible
      rw [coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular hgB
    rw [MatrixAlgGroup.mem_points_unipotent] at hh ⊢
    have hghB : (g * h).val.BlockTriangular id := by
      rw [Units.val_mul]
      exact hgB.mul hh.1
    refine ⟨by rw [Units.val_mul]; exact hghB.mul hgB', fun i => ?_⟩
    rw [Units.val_mul, mul_apply_self_of_blockTriangular hghB hgB', Units.val_mul,
      mul_apply_self_of_blockTriangular hgB hh.1, hh.2, mul_one,
      ← mul_apply_self_of_blockTriangular hgB hgB', ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_apply_eq]
  · intro hbot
    have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    have hmem' : transvectionGL _ _ (ne_of_lt h01) (1 : K) ∈
        (MatrixAlgGroup.unipotent.{u, u} K n).points K :=
      (MatrixAlgGroup.mem_points_unipotent K K _).mpr (transvection_unitriangular h01 (1 : K))
    rw [hbot, Subgroup.mem_bot] at hmem'
    have := congrArg (fun g : GL (Fin n) K => g.val ⟨0, by omega⟩ ⟨1, by omega⟩) hmem'
    simp only [transvectionGL_val] at this
    simp [Matrix.transvection, Matrix.one_apply_ne (ne_of_lt h01)] at this

end NotReductive

/-! ### Kolchin's theorem -/

section Kolchin

open Module

variable {K : Type u} [Field K]

/-- Burnside's theorem. Let `K` be an algebraically closed field, let `V` be a nonzero vector space
of finite dimension over `K`, and let `A` be a subalgebra of `End_K(V)` that leaves no subspace
invariant other than `0` and `V`. Then `A = End_K(V)`. -/
theorem subalgebra_eq_top_of_irreducible [IsAlgClosed K] {V : Type v} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] (A : Subalgebra K (Module.End K V))
    (hirr : ∀ W : Submodule K V, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤) : A = ⊤ := by
  classical
  have hsimple : IsSimpleModule A V := by
    have : IsSimpleOrder (Submodule A V) :=
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun N => by
          rcases hirr (N.restrictScalars K) (fun a ha w hw => N.smul_mem (⟨a, ha⟩ : A) hw) with
            h | h
          · exact Or.inl (by simpa using h)
          · exact Or.inr (by simpa using h) }
    exact {}
  have hschur : ∀ φ : Module.End A V, ∃ c : K, ∀ v, φ v = c • v := by
    intro φ
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (φ.restrictScalars K)
    obtain ⟨v₀, hv₀⟩ := hc.exists_hasEigenvector
    let N : Submodule A V :=
      { carrier := {v | φ v = c • v}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_add, ha, hb, smul_add]
        zero_mem' := by simp
        smul_mem' := fun a v hv => by
          simp only [Set.mem_ofPred_eq] at hv ⊢
          rw [φ.map_smul, hv, Subalgebra.smul_def, Subalgebra.smul_def, Module.End.smul_def,
            Module.End.smul_def, LinearMap.map_smul] }
    have hN : N ≠ ⊥ := by
      intro h0
      have hmem : v₀ ∈ N := by
        have := hv₀.apply_eq_smul
        simpa [N] using this
      rw [h0, Submodule.mem_bot] at hmem
      exact hv₀.2 hmem
    rcases hsimple.eq_bot_or_eq_top N with h | h
    · exact absurd h hN
    · exact ⟨c, fun v => by
        have : v ∈ N := h ▸ Submodule.mem_top
        exact this⟩
  refine eq_top_iff.mpr fun f _ => ?_
  let f' : Module.End (Module.End A V) V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun φ v => by
        obtain ⟨c, hc⟩ := hschur φ
        change f (φ v) = φ (f v)
        rw [hc, hc, f.map_smul] }
  let b := Module.finBasis K V
  obtain ⟨r, hr⟩ := jacobson_density (R := A) (M := V) f' (Finset.univ.image b)
  have hfr : f = (r : Module.End K V) := b.ext fun i => by
    have := hr (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact this
  rw [hfr]
  exact r.2

/-- Kolchin's theorem, for a fixed dimension `d`. -/
theorem exists_fixed_of_isNilpotent_sub_one_aux [IsAlgClosed K] (d : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V], finrank K V = d →
      Nontrivial V → ∀ S : Set (Module.End K V), (∀ s ∈ S, IsNilpotent (s - 1)) →
        (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → ∃ v : V, v ≠ 0 ∧ ∀ s ∈ S, s v = v := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ hd _ S hS hmul
  by_cases hirr : ∀ W : Submodule K V, (∀ s ∈ S, ∀ w ∈ W, s w ∈ W) → W = ⊥ ∨ W = ⊤
  · let P : Submodule K (Module.End K V) := Submodule.span K (insert 1 S)
    have hgen : ∀ a ∈ insert (1 : Module.End K V) S, ∀ b ∈ insert (1 : Module.End K V) S,
        a * b ∈ insert (1 : Module.End K V) S := by
      rintro a (rfl | ha) b (rfl | hb)
      · exact Or.inl (one_mul 1)
      · exact Or.inr (by rwa [one_mul])
      · exact Or.inr (by rwa [mul_one])
      · exact Or.inr (hmul a ha b hb)
    have hmulP : ∀ x y, x ∈ P → y ∈ P → x * y ∈ P := by
      intro x y hx hy
      induction hx using Submodule.span_induction with
      | mem a ha =>
        induction hy using Submodule.span_induction with
        | mem b hb => exact Submodule.subset_span (hgen a ha b hb)
        | zero => rw [mul_zero]; exact P.zero_mem
        | add b c _ _ hb hc => rw [mul_add]; exact P.add_mem hb hc
        | smul k b _ hb => rw [mul_smul_comm]; exact P.smul_mem k hb
      | zero => rw [zero_mul]; exact P.zero_mem
      | add a c _ _ ha hc => rw [add_mul]; exact P.add_mem ha hc
      | smul k a _ ha => rw [smul_mul_assoc]; exact P.smul_mem k ha
    let A := P.toSubalgebra (Submodule.subset_span (Set.mem_insert _ _)) hmulP
    have hinv : ∀ W : Submodule K V, (∀ s ∈ S, ∀ w ∈ W, s w ∈ W) →
        ∀ a ∈ A, ∀ w ∈ W, a w ∈ W := by
      intro W hW a ha w hw
      change a ∈ P at ha
      induction ha using Submodule.span_induction with
      | mem t ht =>
        rcases ht with rfl | ht
        · exact hw
        · exact hW t ht w hw
      | zero => simp
      | add a c _ _ ha hc => rw [LinearMap.add_apply]; exact W.add_mem ha hc
      | smul k a _ ha => rw [LinearMap.smul_apply]; exact W.smul_mem k ha
    have hA : A = ⊤ := subalgebra_eq_top_of_irreducible A fun W hW =>
      hirr W fun s hs w hw => hW s (Submodule.subset_span (Set.mem_insert_of_mem _ hs)) w hw
    have htr : ∀ s ∈ S, LinearMap.trace K V s = LinearMap.trace K V 1 := fun s hs => by
      have := (LinearMap.isNilpotent_trace_of_isNilpotent (hS s hs)).eq_zero
      rw [map_sub] at this
      exact sub_eq_zero.mp this
    have hs1 : ∀ s ∈ S, s = 1 := by
      intro s hs
      have hzero : ∀ X ∈ P, LinearMap.trace K V ((s - 1) * X) = 0 := by
        intro X hX
        induction hX using Submodule.span_induction with
        | mem t ht =>
          rcases ht with rfl | ht
          · rw [mul_one, map_sub, htr s hs, sub_self]
          · rw [sub_mul, one_mul, map_sub, htr _ (hmul s hs t ht), htr t ht, sub_self]
        | zero => simp
        | add a c _ _ ha hc => rw [mul_add, map_add, ha, hc, add_zero]
        | smul k a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
      rw [← sub_eq_zero]
      ext v
      rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff K]
      intro φ
      have hX : φ.smulRight v ∈ P := by
        have : φ.smulRight v ∈ A := hA ▸ Algebra.mem_top
        exact this
      have := hzero _ hX
      rwa [show (s - 1) * φ.smulRight v = φ.smulRight ((s - 1) v) from
        LinearMap.ext fun x => by simp, LinearMap.trace_smulRight] at this
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, fun s hs => by rw [hs1 s hs, Module.End.one_apply]⟩
  · simp only [not_forall, not_or] at hirr
    obtain ⟨W, hW, hWb, hWt⟩ := hirr
    have hlt : finrank K W < d := hd ▸ Submodule.finrank_lt hWt
    have hnt : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWb
    let SW : Set (Module.End K W) :=
      {g | ∃ s, ∃ hs : s ∈ S, g = s.restrict (hW s hs)}
    obtain ⟨w, hw, hfix⟩ := ih (finrank K W) hlt rfl hnt SW
      (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨k, hk⟩ := hS s hs
        refine ⟨k, ?_⟩
        have e : s.restrict (hW s hs) - 1 =
            (s - 1).restrict (fun w hw => W.sub_mem (hW s hs w hw) hw) :=
          LinearMap.ext fun x => Subtype.ext (by simp)
        rw [e, Module.End.pow_restrict]
        exact LinearMap.ext fun x => Subtype.ext (by simp [hk]))
      (by
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
        refine ⟨s * t, hmul s hs t ht, LinearMap.ext fun x => Subtype.ext ?_⟩
        simp)
    refine ⟨w, fun h0 => hw (Subtype.ext h0), fun s hs => ?_⟩
    have := hfix (s.restrict (hW s hs)) ⟨s, hs, rfl⟩
    exact congrArg Subtype.val this

/-- Kolchin's theorem. Let `K` be an algebraically closed field, let `V` be a nonzero vector space
of finite dimension over `K`, and let `S` be a set of endomorphisms of `V`, closed under products,
such that `s - 1` is nilpotent for every `s ∈ S`. Then some nonzero vector of `V` is fixed by every
element of `S`. -/
theorem exists_fixed_of_isNilpotent_sub_one [IsAlgClosed K] {V : Type v} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] (S : Set (Module.End K V))
    (hS : ∀ s ∈ S, IsNilpotent (s - 1)) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    ∃ v : V, v ≠ 0 ∧ ∀ s ∈ S, s v = v :=
  exists_fixed_of_isNilpotent_sub_one_aux (finrank K V) rfl inferInstance S hS hmul

/-- Kolchin's theorem for matrices. Let `K` be an algebraically closed field, let `n ≥ 1`, and let
`H` be a group of invertible `n × n` matrices over `K` such that `h - 1` is nilpotent for every
`h ∈ H`. Then some nonzero vector `v ∈ Kⁿ` satisfies `hv = v` for every `h ∈ H`. -/
theorem exists_mulVec_eq_of_unipotent [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    (H : Subgroup (GL (Fin n) K))
    (hH : ∀ h ∈ H, IsNilpotent ((h : Matrix (Fin n) (Fin n) K) - 1)) :
    ∃ v : Fin n → K, v ≠ 0 ∧ ∀ h ∈ H, (h : Matrix (Fin n) (Fin n) K) *ᵥ v = v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv, hfix⟩ := exists_fixed_of_isNilpotent_sub_one
    {f | ∃ h ∈ H, f = Matrix.toLin' (h : Matrix (Fin n) (Fin n) K)}
    (by
      rintro _ ⟨h, hh, rfl⟩
      have := (hH h hh).map (Matrix.toLinAlgEquiv' (R := K) (n := Fin n))
      rwa [map_sub, map_one] at this)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, H.mul_mem ha hb, by rw [Units.val_mul, Matrix.toLin'_mul]; rfl⟩)
  exact ⟨v, hv, fun h hh => hfix _ ⟨h, hh, rfl⟩⟩

end Kolchin

/-! ### Reductive groups from irreducible representations -/

section Irreducible

variable {F : Type u} [Field F] {n : ℕ}

/-- Let `G` be an affine matrix group of degree `n` over a field `F` such that, for every
algebraically closed field `K` containing `F`, the points of `G` over `K` leave no subspace of
`Kⁿ` invariant other than `0` and `Kⁿ`. Then `G` is reductive: by Kolchin's theorem the vectors
fixed by a unipotent normal subgroup form a nonzero invariant subspace, hence all of `Kⁿ`. -/
theorem isReductiveAlgGroup_of_irreducible (G : MatrixAlgGroup.{u, u} F n)
    (hirr : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra F K] (W : Submodule K (Fin n → K)),
      (∀ g ∈ G.points K, ∀ w ∈ W, (g : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) :
    IsReductiveAlgGroup G := by
  intro K _ _ _ H hN _ _ hU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact eq_bot_iff.mpr fun h _ => Subgroup.mem_bot.mpr (Subsingleton.elim h 1)
  have hnil : ∀ h ∈ H.points K, IsNilpotent ((h : Matrix (Fin n) (Fin n) K) - 1) :=
    fun h hh => hU K h hh
  have hG : ∀ g ∈ G.points K, g ∈ (G.baseChange K).points K := fun g hg =>
    (MatrixAlgGroup.mem_points_baseChange G K g).mpr hg
  let W : Submodule K (Fin n → K) :=
    { carrier := {v | ∀ h ∈ H.points K, (h : Matrix (Fin n) (Fin n) K) *ᵥ v = v}
      add_mem' := fun {a b} ha hb h hh => by rw [Matrix.mulVec_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => Matrix.mulVec_zero _
      smul_mem' := fun c v hv h hh => by rw [Matrix.mulVec_smul, hv h hh] }
  have hWinv : ∀ g ∈ G.points K, ∀ w ∈ W, (g : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W := by
    intro g hg w hw h hh
    have hc : g⁻¹ * h * g⁻¹⁻¹ ∈ H.points K :=
      ((hN K).2 g⁻¹ (hG _ ((G.points K).inv_mem hg)) h hh)
    rw [inv_inv] at hc
    have := hw _ hc
    have e : (h : Matrix (Fin n) (Fin n) K) * g = g * ((g⁻¹ * h * g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
      rw [← Units.val_mul, ← Units.val_mul, show g * (g⁻¹ * h * g) = h * g by group]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, this]
  obtain ⟨v, hv, hfix⟩ := exists_mulVec_eq_of_unipotent hn (H.points K) hnil
  rcases hirr K W hWinv with h | h
  · exact absurd ((Submodule.eq_bot_iff W).mp h v hfix) hv
  · refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (Units.ext ?_)
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have hx : x ∈ W := h ▸ Submodule.mem_top
    rw [Matrix.toLin'_apply, hx g hg, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]

/-- Let `G` be an affine matrix group over a field `F` such that, for every algebraically closed
field `K` containing `F`, the only point `g` of `G` over `K` with `g - 1` nilpotent is the
identity. Then `G` is reductive. -/
theorem isReductiveAlgGroup_of_unipotent_eq_one (G : MatrixAlgGroup.{u, u} F n)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra F K], ∀ g ∈ G.points K,
      IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1) → g = 1) :
    IsReductiveAlgGroup G := by
  intro K _ _ _ H hN _ _ hU
  refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (h K g ?_ (hU K g hg))
  exact (MatrixAlgGroup.mem_points_baseChange G K g).mp ((hN K).1 hg)

/-- Let `F` be a field and `K` a field containing `F`, and let `2 ≠ 0` in `F`. Then `2 ≠ 0` in
`K`. -/
theorem two_ne_zero_of_algebra {K : Type*} [Field K] [Algebra F K] (h2 : (2 : F) ≠ 0) :
    (2 : K) ≠ 0 := by
  have := (algebraMap F K).injective.ne h2
  rwa [map_ofNat, map_zero] at this

end Irreducible

/-! ### Irreducible matrix groups -/

section Irreducibility

variable {K : Type*} [Field K] {n : ℕ}

theorem smul_single_one (i : Fin n) (c : K) : c • Pi.single i (1 : K) = Pi.single i c := by
  ext k
  simp [Pi.single_apply]

/-- Let `W` be a subspace of `Kⁿ` containing a nonzero multiple of the basis vector `e_i`. Then `W`
contains `e_i`. -/
theorem single_one_mem_of_single_mem {W : Submodule K (Fin n → K)} {i : Fin n} {c : K}
    (hc : c ≠ 0) (h : Pi.single i c ∈ W) : Pi.single i (1 : K) ∈ W := by
  have := W.smul_mem c⁻¹ h
  rwa [← smul_single_one, smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Let `W` be a subspace of `Kⁿ` containing every basis vector. Then `W = Kⁿ`. -/
theorem eq_top_of_single_mem {W : Submodule K (Fin n → K)}
    (h : ∀ k, Pi.single k (1 : K) ∈ W) : W = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = ∑ k, x k • Pi.single k (1 : K) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  exact W.sum_mem fun k _ => W.smul_mem _ (h k)

theorem exists_coord_ne_zero {v : Fin n → K} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hv (funext h)

theorem transvection_mulVec (i j : Fin n) (c : K) (v : Fin n → K) :
    transvection i j c *ᵥ v = v + Pi.single i (c * v j) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  rfl

/-- Let `W` be a subspace of `Kⁿ` invariant under the transvections `1 + E_ij` for `i ≠ j`. Then
`W = 0` or `W = Kⁿ`. -/
theorem eq_bot_or_eq_top_of_transvections (W : Submodule K (Fin n → K))
    (hW : ∀ i j, i ≠ j → ∀ v ∈ W, transvection i j (1 : K) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hv0
  have hi : ∀ i, i ≠ j → Pi.single i (1 : K) ∈ W := fun i hij => by
    have h1 := W.sub_mem (hW i j hij v hvW) hvW
    rw [transvection_mulVec, add_sub_cancel_left, one_mul] at h1
    exact single_one_mem_of_single_mem hj h1
  have hj1 : Pi.single j (1 : K) ∈ W := by
    by_cases hother : ∃ i, i ≠ j
    · obtain ⟨i, hij⟩ := hother
      have h1 := W.sub_mem (hW j i (Ne.symm hij) _ (hi i hij)) (hi i hij)
      rw [transvection_mulVec, add_sub_cancel_left, one_mul, Pi.single_eq_same] at h1
      exact h1
    · simp only [not_exists, not_not] at hother
      have hv : v = Pi.single j (v j) := by
        ext k
        rw [hother k, Pi.single_eq_same]
      exact single_one_mem_of_single_mem hj (hv ▸ hvW)
  exact eq_top_of_single_mem fun k => if hk : k = j then hk ▸ hj1 else hi k hk

/-- The diagonal matrix with `-1` at the position `i` and `1` elsewhere, the reflection in the
hyperplane orthogonal to `e_i`. -/
def reflDiag {S : Type*} [CommRing S] (i : Fin n) : Matrix (Fin n) (Fin n) S :=
  Matrix.diagonal fun k => if k = i then -1 else 1

section ReflDiag

variable {S : Type*} [CommRing S]

theorem reflDiag_mul_self (i : Fin n) : (reflDiag i : Matrix (Fin n) (Fin n) S) * reflDiag i = 1 := by
  rw [reflDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  split_ifs <;> simp

theorem transpose_reflDiag (i : Fin n) : (reflDiag i : Matrix (Fin n) (Fin n) S)ᵀ = reflDiag i :=
  Matrix.diagonal_transpose _

theorem det_reflDiag (i : Fin n) : (reflDiag i : Matrix (Fin n) (Fin n) S).det = -1 := by
  rw [reflDiag, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

theorem reflDiag_mulVec (i : Fin n) (v : Fin n → S) :
    (reflDiag i : Matrix (Fin n) (Fin n) S) *ᵥ v = fun k => if k = i then -v k else v k := by
  ext k
  rw [reflDiag, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The reflection `reflDiag i` as an invertible matrix, its own inverse. -/
def reflDiagGL (i : Fin n) : GL (Fin n) S :=
  ⟨reflDiag i, reflDiag i, reflDiag_mul_self i, reflDiag_mul_self i⟩

@[simp] theorem reflDiagGL_val (i : Fin n) :
    ((reflDiagGL i : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = reflDiag i := rfl

theorem quarterTurn_mulVec_single_eq {i j : Fin n} (hij : i ≠ j) :
    (quarterTurn i j : Matrix (Fin n) (Fin n) S) *ᵥ Pi.single i 1 = Pi.single j 1 := by
  rw [quarterTurn, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  ext k
  rw [Function.comp_apply, Matrix.mulVec_diagonal]
  by_cases hk : k = j
  · subst hk
    simp [Equiv.swap_apply_right, hij]
  · by_cases hki : k = i
    · subst hki
      simp [Equiv.swap_apply_left, hk, Ne.symm hij]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hk, hki, hk]

end ReflDiag

/-- Let `K` be a field in which `2 ≠ 0`, and let `W` be a subspace of `Kⁿ` invariant under the
reflections `reflDiag i` and the quarter turns `Q_ij`. Then `W = 0` or `W = Kⁿ`. -/
theorem eq_bot_or_eq_top_of_reflections (h2 : (2 : K) ≠ 0) (W : Submodule K (Fin n → K))
    (hD : ∀ i, ∀ v ∈ W, (reflDiag i : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W)
    (hQ : ∀ i j, i ≠ j → ∀ v ∈ W, (quarterTurn i j : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hv0
  have h1 : Pi.single i (2 * v i) ∈ W := by
    have := W.sub_mem hvW (hD i v hvW)
    convert this using 1
    ext k
    rw [reflDiag_mulVec]
    by_cases hk : k = i
    · subst hk
      simp only [Pi.single_eq_same, Pi.sub_apply, ite_true]
      ring
    · simp [hk]
  have hei := single_one_mem_of_single_mem (mul_ne_zero h2 hi) h1
  refine eq_top_of_single_mem fun k => ?_
  by_cases hk : k = i
  · exact hk ▸ hei
  · have := hQ i k (Ne.symm hk) _ hei
    rwa [quarterTurn_mulVec_single_eq (Ne.symm hk)] at this

/-- Let `K` be a field in which `2 ≠ 0`, let `n ≥ 3`, and let `W` be a subspace of `Kⁿ` invariant
under the products `reflDiag i * reflDiag j` of two reflections and the quarter turns `Q_ij`. Then
`W = 0` or `W = Kⁿ`. -/
theorem eq_bot_or_eq_top_of_rotations (h2 : (2 : K) ≠ 0) (hn : 3 ≤ n)
    (W : Submodule K (Fin n → K))
    (hD : ∀ i j, i ≠ j → ∀ v ∈ W, (reflDiag i * reflDiag j : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W)
    (hQ : ∀ i j, i ≠ j → ∀ v ∈ W, (quarterTurn i j : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hv0
  have hc1 : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hc1
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hc2 : 0 < ((Finset.univ.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hc2
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hw1 := W.sub_mem hvW (hD i j hji.symm v hvW)
  have hw2 := W.add_mem hw1 (hD j k hkj.symm _ hw1)
  have h1 : Pi.single i (4 * v i) ∈ W := by
    convert hw2 using 1
    ext m
    simp only [← Matrix.mulVec_mulVec, reflDiag_mulVec, Pi.sub_apply, Pi.add_apply]
    by_cases hmi : m = i
    · subst hmi
      simp only [Pi.single_eq_same, hji.symm, hki.symm, ite_true, ite_false]
      ring
    · by_cases hmj : m = j
      · subst hmj
        simp only [Pi.single_apply, hmi, hkj.symm, ite_true, ite_false]
        ring
      · simp only [Pi.single_apply, hmi, hmj, ite_false]
        split_ifs <;> ring
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hei := single_one_mem_of_single_mem (mul_ne_zero h4 hi) h1
  refine eq_top_of_single_mem fun m => ?_
  by_cases hm : m = i
  · exact hm ▸ hei
  · have := hQ i m (Ne.symm hm) _ hei
    rwa [quarterTurn_mulVec_single_eq (Ne.symm hm)] at this

/-- Let `A` be a square matrix. Then `x ⬝ (A - Aᵀ) x = 0` for every vector `x`. -/
theorem dotProduct_sub_transpose_mulVec_self {m : Type*} [Fintype m] (A : Matrix m m K)
    (x : m → K) : x ⬝ᵥ ((A - Aᵀ) *ᵥ x) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_transpose, dotProduct_comm x (x ᵥ* A),
    ← Matrix.dotProduct_mulVec, sub_self]

/-- The symplectic form is `A - Aᵀ` for the matrix `A` with the identity block in the lower left
corner. -/
theorem symplecticForm_eq_sub_transpose (n : ℕ) :
    ∃ A : Matrix (Fin (n + n)) (Fin (n + n)) K,
      OpenTanuki.GroupTheory.Coordinates.symplecticForm n K = A - Aᵀ := by
  refine ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 0 1 0), ?_⟩
  rw [Matrix.transpose_reindex, Matrix.fromBlocks_transpose,
    OpenTanuki.GroupTheory.Coordinates.symplecticForm, Matrix.coe_reindexRingEquiv, Matrix.J]
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
  rcases (finSumFinEquiv.symm a) with a | a <;> rcases (finSumFinEquiv.symm b) with b | b <;>
    simp [Matrix.one_apply]

/-- The symplectic transvection `T_u = 1 + u (uᵀ J)` for a matrix `J` and a vector `u`, with
`T_u x = x + (uᵀ J x) u`. -/
def sympTransvection {m : Type*} [Fintype m] [DecidableEq m] (J : Matrix m m K) (u : m → K) :
    Matrix m m K :=
  1 + Matrix.vecMulVec u (u ᵥ* J)

theorem sympTransvection_mulVec {m : Type*} [Fintype m] [DecidableEq m] (J : Matrix m m K)
    (u x : m → K) : sympTransvection J u *ᵥ x = x + (u ⬝ᵥ (J *ᵥ x)) • u := by
  rw [sympTransvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.dotProduct_mulVec, op_smul_eq_smul]

/-- Let `J = A - Aᵀ`. Then the symplectic transvections preserve the form `J`, `T_uᵀ J T_u = J`,
and `T_u` is invertible with inverse `1 - u (uᵀ J)`. -/
theorem sympTransvection_spec {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K)
    (u : m → K) :
    (sympTransvection (A - Aᵀ) u)ᵀ * (A - Aᵀ) * sympTransvection (A - Aᵀ) u = A - Aᵀ ∧
      sympTransvection (A - Aᵀ) u * (1 - Matrix.vecMulVec u (u ᵥ* (A - Aᵀ))) = 1 ∧
      (1 - Matrix.vecMulVec u (u ᵥ* (A - Aᵀ))) * sympTransvection (A - Aᵀ) u = 1 := by
  set J := A - Aᵀ
  set w := u ᵥ* J
  have hJt : Jᵀ = -J := by simp [J, Matrix.transpose_sub]
  have hJu : J *ᵥ u = -w := by
    rw [show w = Jᵀ *ᵥ u from (Matrix.mulVec_transpose J u).symm, hJt, Matrix.neg_mulVec, neg_neg]
  have hwu : w ⬝ᵥ u = 0 := by
    rw [← Matrix.dotProduct_mulVec]
    exact dotProduct_sub_transpose_mulVec_self A u
  have hsq : Matrix.vecMulVec u w * Matrix.vecMulVec u w = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hwu, zero_smul, Matrix.vecMulVec_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [sympTransvection, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec,
      Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_vecMulVec, hJu, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_mul_vecMulVec, hwu, zero_smul, Matrix.vecMulVec_zero, add_zero,
      Matrix.neg_vecMulVec, Matrix.vecMul_one]
    simp only [w]
    abel
  · rw [sympTransvection, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq]
    abel
  · rw [sympTransvection, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq]
    abel

/-- Let `J` be an invertible matrix of the form `A - Aᵀ`, and let `W` be a subspace invariant under
the symplectic transvections `T_u`. Then `W = 0` or `W` is everything. -/
theorem eq_bot_or_eq_top_of_sympTransvections {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (hJ : IsUnit (A - Aᵀ).det) (W : Submodule K (m → K))
    (hW : ∀ u, ∀ v ∈ W, sympTransvection (A - Aᵀ) u *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  set J := A - Aᵀ
  have hmem : ∀ u, u ⬝ᵥ (J *ᵥ v) ≠ 0 → u ∈ W := fun u hu => by
    have h1 := W.sub_mem (hW u v hvW) hvW
    rw [sympTransvection_mulVec, add_sub_cancel_left] at h1
    have := W.smul_mem (u ⬝ᵥ (J *ᵥ v))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu, one_smul] at this
  have hJv : J *ᵥ v ≠ 0 := fun h0 =>
    hv0 (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det J).mpr hJ)
      (h0.trans (Matrix.mulVec_zero J).symm))
  obtain ⟨k, hk⟩ : ∃ k, (J *ᵥ v) k ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hJv (funext h)
  have hu0 : Pi.single k (1 : K) ⬝ᵥ (J *ᵥ v) ≠ 0 := by
    rwa [single_one_dotProduct]
  refine eq_top_iff.mpr fun x _ => ?_
  by_cases hx : x ⬝ᵥ (J *ᵥ v) = 0
  · have h1 := hmem (x + Pi.single k 1) (by rwa [add_dotProduct, hx, zero_add])
    have := W.sub_mem h1 (hmem _ hu0)
    rwa [add_sub_cancel_right] at this
  · exact hmem x hx

/-- Let `K` be a field in which `2 ≠ 0`, and let `g` be a `2 × 2` matrix over `K` with `gᵀ g = 1`,
`det g = 1`, and `g - 1` nilpotent. Then `g = 1`. -/
theorem eq_one_of_specialOrthogonal_two (h2 : (2 : K) ≠ 0) (g : Matrix (Fin 2) (Fin 2) K)
    (ho : gᵀ * g = 1) (hd : g.det = 1) (hu : IsNilpotent (g - 1)) : g = 1 := by
  have htr : g 0 0 + g 1 1 = 2 := by
    have := (Matrix.isNilpotent_trace_of_isNilpotent hu).eq_zero
    simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq] at this
    linear_combination this
  have h00 : g 0 0 * g 0 0 + g 1 0 * g 1 0 = 1 := by
    have := congrFun (congrFun ho 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : g 0 0 * g 0 1 + g 1 0 * g 1 1 = 0 := by
    have := congrFun (congrFun ho 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  rw [Matrix.det_fin_two] at hd
  have had : g 0 0 = g 1 1 := by
    linear_combination (g 1 1) * h00 - (g 1 0) * h01 - (g 1 1) * hd - (g 0 0 - g 1 1) * hd
  have hbc : g 0 1 = -g 1 0 := by
    linear_combination -(g 0 1) * h00 + (g 0 0) * h01 + (g 0 1) * hd - (g 0 1 + g 1 0) * hd
  have ha : g 0 0 = 1 := by
    have : (2 : K) * (g 0 0 - 1) = 0 := by linear_combination htr + had
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h2
    · exact sub_eq_zero.mp h
  have hc : g 1 0 = 0 := by
    have : g 1 0 * g 1 0 = 0 := by rw [ha] at h00; linear_combination h00
    exact mul_self_eq_zero.mp this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hc, hbc, ← had]

end Irreducibility

end Catalogue.Properties
