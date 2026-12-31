import Catalogue.FaceSemigroupAlgebrasLineArrangements
import Catalogue.Properties.FaceSemigroupAlgebrasLineArrangements
import Catalogue.Properties.Support.StructAlgRings
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the face semigroup algebra of an arrangement of
`c ≥ 3` lines through the origin of the plane has tensor rank at least `7c`. The algebra is
associative and unital of dimension `4c + 1`. Modulo commutators, opposite rays agree
(`R_j R_{j+c} = R_j`, `R_{j+c} R_j = R_{j+c}`) and all sectors agree (`S S' = S`), so the origin,
one ray on each line, and one sector span the algebra together with the commutators; hence it has
at most `c + 2` maximal two-sided ideals, and the Alder–Strassen bound gives
`2(4c + 1) - (c + 2) = 7c`. -/

namespace FaceSemigroupAlgebrasLineArrangements.R004389
open OpenTanuki Catalogue Module Catalogue.FaceSemigroupAlgebrasLineArrangements

/-- The ray `R_j` is the face of index `j + 1`. -/
theorem get_ray (c j : ℕ) (hj : j < 2 * c) (h : j + 1 < (faces c).length) :
    (faces c).get ⟨j + 1, h⟩ = face c (raySign c j) := by
  simp [faces, face, List.getElem_append_left, hj]

/-- The sector `S_j` is the face of index `2c + j + 1`. -/
theorem get_sector (c j : ℕ) (h : 2 * c + j + 1 < (faces c).length) :
    (faces c).get ⟨2 * c + j + 1, h⟩ = face c (sectorSign c j) := by
  simp [faces, face, List.getElem_append_right]

/-- Two rays on the same line multiply to the first. -/
theorem ray_mul_ray {c j j' : ℕ} (hj : j < 2 * c) (hj' : j' < 2 * c)
    (hl : rayLine c j = rayLine c j') :
    mul (face c (raySign c j)) (face c (raySign c j')) = face c (raySign c j) := by
  rw [mul_face]
  refine face_eq_face fun k hk => ?_
  split_ifs with hz
  · have hk0 := (raySign_eq_zero_iff hj hk).1 hz
    rw [hz, raySign_eq_zero_iff hj' hk, hk0, hl]
  · rfl

/-- A sector times any face is the sector. -/
theorem sector_mul {c j : ℕ} (g : ℕ → ℤ) :
    mul (face c (sectorSign c j)) (face c g) = face c (sectorSign c j) := by
  rw [mul_face]
  exact face_eq_face fun k _ => by
    rcases sectorSign_cases c j k with h1 | h1 <;> simp [h1]

/-- The basis vector of index `m`. -/
noncomputable def bv (c : ℕ) (hc : 2 ≤ c) (m : ℕ) (hm : m < 4 * c + 1) :
    FaceSemigroupAlgebrasLineArrangements c hc ℂ :=
  StructAlg.basis ⟨m, by rw [length_faces]; exact hm⟩

/-- Products of basis vectors follow the products of faces. -/
theorem bv_mul {c : ℕ} (hc : 2 ≤ c) {a b d : ℕ} (ha : a < 4 * c + 1) (hb : b < 4 * c + 1)
    (hd : d < 4 * c + 1)
    (h : mul ((faces c).get ⟨a, by rw [length_faces]; exact ha⟩)
      ((faces c).get ⟨b, by rw [length_faces]; exact hb⟩) =
      (faces c).get ⟨d, by rw [length_faces]; exact hd⟩) :
    bv c hc a ha * bv c hc b hb = bv c hc d hd :=
  listMonoidTensor_basis_mul (nodup_faces hc) h

/-- The origin, the rays `R_0, …, R_{c-1}` (one on each line), and the sector `S_0`. -/
noncomputable def gens (c : ℕ) (hc : 2 ≤ c) (i : Fin (c + 2)) :
    FaceSemigroupAlgebrasLineArrangements c hc ℂ :=
  if h : (i : ℕ) ≤ c then bv c hc i (by omega) else bv c hc (2 * c + 1) (by omega)

/-- The origin, one ray on each line, and one sector span the algebra modulo commutators. -/
theorem span_gens (c : ℕ) (hc : 2 ≤ c) :
    Submodule.span ℂ (Set.range (gens c hc)) ⊔
      Submodule.span ℂ {z : FaceSemigroupAlgebrasLineArrangements c hc ℂ |
        ∃ x y : FaceSemigroupAlgebrasLineArrangements c hc ℂ, z = x * y - y * x} = ⊤ := by
  set S := Submodule.span ℂ (Set.range (gens c hc)) ⊔
      Submodule.span ℂ {z : FaceSemigroupAlgebrasLineArrangements c hc ℂ |
        ∃ x y : FaceSemigroupAlgebrasLineArrangements c hc ℂ, z = x * y - y * x} with hS
  have hgen : ∀ i, gens c hc i ∈ S := fun i =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have hcomm : ∀ x y : FaceSemigroupAlgebrasLineArrangements c hc ℂ, x * y - y * x ∈ S :=
    fun x y => Submodule.mem_sup_right (Submodule.subset_span ⟨x, y, rfl⟩)
  have hbv : ∀ m (hm : m < 4 * c + 1), bv c hc m hm ∈ S := by
    intro m hm
    by_cases h1 : m ≤ c
    · have := hgen ⟨m, by omega⟩
      simpa [gens, h1] using this
    by_cases h2 : m ≤ 2 * c
    · -- the ray `R_{m-1}`, on the same line as `R_{m-1-c}`
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hj : j < 2 * c := by omega
      have hj' : j - c < 2 * c := by omega
      have hl : rayLine c j = rayLine c (j - c) := by
        rcases rayLine_cases c j with ⟨h, hl⟩ | ⟨h, hl⟩ <;>
          rcases rayLine_cases c (j - c) with ⟨h', hl'⟩ | ⟨h', hl'⟩ <;> omega
      have e1 : bv c hc (j + 1) hm * bv c hc (j - c + 1) (by omega) = bv c hc (j + 1) hm :=
        bv_mul hc _ _ _ (by rw [get_ray c j hj, get_ray c (j - c) hj', ray_mul_ray hj hj' hl])
      have e2 : bv c hc (j - c + 1) (by omega) * bv c hc (j + 1) hm =
          bv c hc (j - c + 1) (by omega) :=
        bv_mul hc _ _ _ (by rw [get_ray c j hj, get_ray c (j - c) hj', ray_mul_ray hj' hj hl.symm])
      have hg : bv c hc (j - c + 1) (by omega) ∈ S := by
        have := hgen ⟨j - c + 1, by omega⟩
        have hle : j - c + 1 ≤ c := by omega
        simpa [gens, hle] using this
      have := S.add_mem hg (hcomm (bv c hc (j + 1) hm) (bv c hc (j - c + 1) (by omega)))
      rwa [e1, e2, add_sub_cancel] at this
    · -- the sector `S_{m-2c-1}`
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * c + j + 1 := ⟨m - 2 * c - 1, by omega⟩
      have e1 : bv c hc (2 * c + j + 1) hm * bv c hc (2 * c + 0 + 1) (by omega) =
          bv c hc (2 * c + j + 1) hm :=
        bv_mul hc _ _ _ (by rw [get_sector c j, get_sector c 0, sector_mul])
      have e2 : bv c hc (2 * c + 0 + 1) (by omega) * bv c hc (2 * c + j + 1) hm =
          bv c hc (2 * c + 0 + 1) (by omega) :=
        bv_mul hc _ _ _ (by rw [get_sector c j, get_sector c 0, sector_mul])
      have hg : bv c hc (2 * c + 0 + 1) (by omega) ∈ S := by
        have := hgen ⟨c + 1, by omega⟩
        have hle : ¬ (c + 1 ≤ c) := by omega
        simpa [gens, hle] using this
      have := S.add_mem hg (hcomm (bv c hc (2 * c + j + 1) hm) (bv c hc (2 * c + 0 + 1) (by omega)))
      rwa [e1, e2, add_sub_cancel] at this
  rw [eq_top_iff, ← (StructAlg.basis : Basis _ ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ)).span_eq,
    Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi : (i : ℕ) < 4 * c + 1 := by
    have h1 := i.2
    have h2 := length_faces c
    omega
  exact hbv i hi

/-- The face semigroup algebra has at most `c + 2` maximal two-sided ideals. -/
theorem card_max_le (c : ℕ) (hc : 2 ≤ c) :
    Nat.card (MaximalTwoSidedIdeal (FaceSemigroupAlgebrasLineArrangements c hc ℂ)) ≤ c + 2 := by
  have h := card_maximalTwoSidedIdeal_le_of_span ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ)
    (gens c hc) (span_gens c hc)
  simpa using h

/-- The face semigroup algebra has dimension `4c + 1`. -/
theorem finrank_face (c : ℕ) (hc : 2 ≤ c) :
    finrank ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ) = 4 * c + 1 := by
  rw [Module.finrank_eq_card_basis (FaceSemigroupAlgebrasLineArrangements.basis c hc ℂ),
    Fintype.card_fin, length_faces]

theorem main (c : ℕ) (hc : 2 ≤ c) (h_c : 3 ≤ c) :
    (7 * c) ≤ OpenTanuki.bilinearRank (Catalogue.lineArrangementFaceMultiplication c hc ℂ) := by
  have _hc3 := h_c
  have h : 2 * finrank ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ) -
      Nat.card (MaximalTwoSidedIdeal (FaceSemigroupAlgebrasLineArrangements c hc ℂ)) ≤
      OpenTanuki.bilinearRank (Catalogue.lineArrangementFaceMultiplication c hc ℂ) :=
    algebraRank_alderStrassen ℂ _
  have h1 := card_max_le c hc
  have h2 := finrank_face c hc
  omega

end FaceSemigroupAlgebrasLineArrangements.R004389