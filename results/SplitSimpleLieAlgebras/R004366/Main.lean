import Catalogue.SplitSimpleLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Data.Complex.Basic

namespace SplitSimpleLieAlgebras.R004366
open OpenTanuki Catalogue

/-- The entry at `z` of a sparse vector given by index-value pairs. -/
def spLookup (L : List (ℕ × ℤ)) (z : ℕ) : ℤ := (L.map fun p => if p.1 = z then p.2 else 0).sum

/-- A sum against a sparse vector is the sum over its pairs. -/
theorem sum_spLookup_mul {q : ℕ} (G : ℕ → ℤ) : ∀ L : List (ℕ × ℤ), (∀ p ∈ L, p.1 < q) →
    ∑ z : Fin q, spLookup L z.val * G z.val = (L.map fun p => p.2 * G p.1).sum := by
  intro L
  induction L with
  | nil => intro _; simp [spLookup]
  | cons p L ih =>
    intro hL
    have hp : p.1 < q := hL p (List.mem_cons_self ..)
    have hrest := ih fun r hr => hL r (List.mem_cons_of_mem _ hr)
    simp only [spLookup, List.map_cons, List.sum_cons] at hrest ⊢
    simp only [add_mul, Finset.sum_add_distrib, hrest]
    congr 1
    rw [Finset.sum_eq_single ⟨p.1, hp⟩]
    · simp
    · intro b _ hb
      have : p.1 ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp

/-- Coordinatewise sum of two vectors. -/
def addV (u v : List ℤ) : List ℤ := List.zipWith (· + ·) u v

theorem getD_addV (u v : List ℤ) (y : ℕ) (hu : y < u.length) (hv : y < v.length) :
    (addV u v).getD y 0 = u.getD y 0 + v.getD y 0 := by
  simp [addV, List.getD_eq_getElem?_getD, hu, hv]

theorem length_addV (u v : List ℤ) : (addV u v).length = min u.length v.length := by
  simp [addV]

theorem getD_map_mul (c : ℤ) (u : List ℤ) (y : ℕ) (hu : y < u.length) :
    (u.map (c * ·)).getD y 0 = c * u.getD y 0 := by
  simp [List.getD_eq_getElem?_getD, hu]

/-- The dense vector of length `q` of a sparse vector. -/
def denseOf (q : ℕ) (S : List (ℕ × ℤ)) : List ℤ := (List.range q).map fun y => spLookup S y

theorem length_denseOf (q : ℕ) (S : List (ℕ × ℤ)) : (denseOf q S).length = q := by
  simp [denseOf]

theorem getD_denseOf (q : ℕ) (S : List (ℕ × ℤ)) (y : ℕ) (hy : y < q) :
    (denseOf q S).getD y 0 = spLookup S y := by
  simp [denseOf, List.getD_eq_getElem?_getD, hy]

/-- The combination `∑ (z, a) ∈ L, a • rowOf z` of vectors of length `q`. -/
def combo (q : ℕ) (rowOf : ℕ → List ℤ) (L : List (ℕ × ℤ)) : List ℤ :=
  L.foldr (fun p acc => addV ((rowOf p.1).map (p.2 * ·)) acc) (List.replicate q 0)

theorem combo_spec (q : ℕ) (rowOf : ℕ → List ℤ) (hlen : ∀ k, (rowOf k).length = q)
    (y : ℕ) (hy : y < q) : ∀ L : List (ℕ × ℤ),
    (combo q rowOf L).length = q ∧
      (combo q rowOf L).getD y 0 = (L.map fun p => p.2 * (rowOf p.1).getD y 0).sum := by
  intro L
  induction L with
  | nil => simp [combo, List.getD_eq_getElem?_getD, hy]
  | cons p L ih =>
    have hp := hlen p.1
    obtain ⟨hl, hv⟩ := ih
    have hc : combo q rowOf (p :: L) = addV ((rowOf p.1).map (p.2 * ·)) (combo q rowOf L) := rfl
    rw [hc]
    refine ⟨?_, ?_⟩
    · rw [length_addV, List.length_map, hp, hl, min_self]
    · rw [getD_addV _ _ _ (by rw [List.length_map, hp]; exact hy) (by rw [hl]; exact hy),
        getD_map_mul _ _ _ (by rw [hp]; exact hy), hv, List.map_cons, List.sum_cons]

theorem getD_dRow (q : ℕ) (d : ℤ) (x y : ℕ) (hy : y < q) :
    ((List.range q).map fun y => if x = y then d else 0).getD y 0 = if x = y then d else 0 := by
  simp [List.getD_eq_getElem?_getD, hy]

theorem hdim : (133 : ℕ) = SplitSimpleLieAlgebras.dim Catalogue.SplitSimpleLieAlgebras.CartanType.E7 := by
  decide +kernel

/-- The integer structure constants in the Chevalley basis. -/
def cT (a b c : Fin 133) : ℤ := SplitSimpleLieAlgebras.structureConstant Catalogue.SplitSimpleLieAlgebras.CartanType.E7 a b c

/-- A tensor read through an identification of the index sets has the same border rank. -/
theorem borderRank_cast {m d : ℕ} (T : Tensor m m m ℂ) (Tz : Fin d → Fin d → Fin d → ℤ) (h : d = m)
    (hT : ∀ a b c : Fin d, T (Fin.cast h a) (Fin.cast h b) (Fin.cast h c) = ((Tz a b c : ℤ) : ℂ)) :
    borderRank T = borderRank (fun i j o => ((Tz i j o : ℤ) : ℂ)) := by
  subst h
  congr 1
  funext a b c
  exact hT a b c

/-- Three integer linear forms, supported on the simple root vectors, the Cartan elements, and the
negative simple root vectors. -/
def formL : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -1, 3, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 2, 2, 3, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 1, -2, 3, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The forms as a matrix. -/
def form (c : Fin 3) (x : Fin 133) : ℤ := (formL.getD c.val []).getD x.val 0

/-- Row 0 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_0 : List (ℕ × ℤ) := [(7, -4), (9, 2)]

/-- Row 1 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_1 : List (ℕ × ℤ) := [(8, -4), (10, -1)]

/-- Row 2 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_2 : List (ℕ × ℤ) := [(7, 2), (9, -4), (10, -1)]

/-- Row 3 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_3 : List (ℕ × ℤ) := [(8, 2), (9, 2), (10, 2), (11, 3)]

/-- Row 4 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_4 : List (ℕ × ℤ) := [(10, -1), (11, -6), (12, 1)]

/-- Row 5 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_5 : List (ℕ × ℤ) := [(11, 3), (12, -2), (13, 3)]

/-- Row 6 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_6 : List (ℕ × ℤ) := [(12, 1), (13, -6)]

/-- Row 7 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_7 : List (ℕ × ℤ) := [(14, -2)]

/-- Row 8 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_8 : List (ℕ × ℤ) := [(15, 1)]

/-- Row 9 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_9 : List (ℕ × ℤ) := [(14, 2), (16, 1)]

/-- Row 10 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_10 : List (ℕ × ℤ) := [(15, 2), (16, 2), (17, -3)]

/-- Row 11 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_11 : List (ℕ × ℤ) := [(17, -1), (18, -1)]

/-- Row 12 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_12 : List (ℕ × ℤ) := [(18, 3), (19, -3)]

/-- Row 13 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_13 : List (ℕ × ℤ) := [(19, 1)]

/-- Row 14 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_14 : List (ℕ × ℤ) := [(20, 1)]

/-- Row 15 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_15 : List (ℕ × ℤ) := [(21, 2), (22, -3)]

/-- Row 16 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_16 : List (ℕ × ℤ) := [(20, 2), (21, 2), (23, -3)]

/-- Row 17 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_17 : List (ℕ × ℤ) := [(22, 2), (23, 2), (24, -1)]

/-- Row 18 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_18 : List (ℕ × ℤ) := [(24, -1), (25, -3)]

/-- Row 19 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_19 : List (ℕ × ℤ) := [(25, 3)]

/-- Row 20 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_20 : List (ℕ × ℤ) := [(26, 2), (27, -3)]

/-- Row 21 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_21 : List (ℕ × ℤ) := [(26, 2), (28, -3)]

/-- Row 22 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_22 : List (ℕ × ℤ) := [(28, 2), (29, -1)]

/-- Row 23 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_23 : List (ℕ × ℤ) := [(27, 2), (28, 2), (30, -1)]

/-- Row 24 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_24 : List (ℕ × ℤ) := [(29, 2), (30, 2), (31, -3)]

/-- Row 25 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_25 : List (ℕ × ℤ) := [(31, -1)]

/-- Row 26 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_26 : List (ℕ × ℤ) := [(32, -3)]

/-- Row 27 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_27 : List (ℕ × ℤ) := [(32, 2), (33, -1)]

/-- Row 28 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_28 : List (ℕ × ℤ) := [(32, 2), (34, -1), (35, -1)]

/-- Row 29 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_29 : List (ℕ × ℤ) := [(35, 2), (36, -3)]

/-- Row 30 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_30 : List (ℕ × ℤ) := [(33, 2), (35, 2), (37, -3)]

/-- Row 31 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_31 : List (ℕ × ℤ) := [(36, 2), (37, 2)]

/-- Row 32 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_32 : List (ℕ × ℤ) := [(38, -1), (39, -1)]

/-- Row 33 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_33 : List (ℕ × ℤ) := [(39, 2), (40, -3)]

/-- Row 34 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_34 : List (ℕ × ℤ) := [(38, 2), (41, -1)]

/-- Row 35 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_35 : List (ℕ × ℤ) := [(39, 2), (41, -1), (42, -3)]

/-- Row 36 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_36 : List (ℕ × ℤ) := [(42, 2)]

/-- Row 37 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_37 : List (ℕ × ℤ) := [(40, 2), (42, 2)]

/-- Row 38 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_38 : List (ℕ × ℤ) := [(43, 2), (44, -1)]

/-- Row 39 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_39 : List (ℕ × ℤ) := [(44, -1), (45, -3)]

/-- Row 40 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_40 : List (ℕ × ℤ) := [(45, 2)]

/-- Row 41 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_41 : List (ℕ × ℤ) := [(44, 2), (46, 3), (47, -3)]

/-- Row 42 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_42 : List (ℕ × ℤ) := [(45, 2), (47, -1)]

/-- Row 43 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_43 : List (ℕ × ℤ) := [(48, -1)]

/-- Row 44 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_44 : List (ℕ × ℤ) := [(48, 2), (49, 3), (50, -3)]

/-- Row 45 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_45 : List (ℕ × ℤ) := [(50, -1)]

/-- Row 46 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_46 : List (ℕ × ℤ) := [(49, 2), (51, -3)]

/-- Row 47 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_47 : List (ℕ × ℤ) := [(50, 2), (51, 3)]

/-- Row 48 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_48 : List (ℕ × ℤ) := [(52, 3), (53, -3)]

/-- Row 49 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_49 : List (ℕ × ℤ) := [(52, 2), (54, -3)]

/-- Row 50 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_50 : List (ℕ × ℤ) := [(53, 2), (54, 3)]

/-- Row 51 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_51 : List (ℕ × ℤ) := [(54, 2), (55, 1)]

/-- Row 52 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_52 : List (ℕ × ℤ) := [(56, -1), (57, -3)]

/-- Row 53 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_53 : List (ℕ × ℤ) := [(57, 3)]

/-- Row 54 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_54 : List (ℕ × ℤ) := [(57, 2), (58, 1)]

/-- Row 55 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_55 : List (ℕ × ℤ) := [(58, 2)]

/-- Row 56 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_56 : List (ℕ × ℤ) := [(59, 2), (60, -3)]

/-- Row 57 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_57 : List (ℕ × ℤ) := [(60, -1), (61, 1)]

/-- Row 58 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_58 : List (ℕ × ℤ) := [(61, 2)]

/-- Row 59 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_59 : List (ℕ × ℤ) := [(62, -3)]

/-- Row 60 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_60 : List (ℕ × ℤ) := [(62, 2), (63, 1)]

/-- Row 61 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_61 : List (ℕ × ℤ) := [(63, -1)]

/-- Row 62 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_62 : List (ℕ × ℤ) := [(64, 1)]

/-- Row 63 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_63 : List (ℕ × ℤ) := [(64, 2), (65, 3)]

/-- Row 64 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_64 : List (ℕ × ℤ) := [(66, 3)]

/-- Row 65 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_65 : List (ℕ × ℤ) := [(66, 2)]

/-- Row 66 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_66 : List (ℕ × ℤ) := [(67, -1)]

/-- Row 67 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_67 : List (ℕ × ℤ) := [(68, 2)]

/-- Row 68 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_68 : List (ℕ × ℤ) := [(69, 2)]

/-- Row 69 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_69 : List (ℕ × ℤ) := []

/-- Row 70 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_70 : List (ℕ × ℤ) := [(0, 2)]

/-- Row 71 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_71 : List (ℕ × ℤ) := [(1, 2)]

/-- Row 72 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_72 : List (ℕ × ℤ) := [(2, 2)]

/-- Row 73 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_73 : List (ℕ × ℤ) := [(3, -1)]

/-- Row 74 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_74 : List (ℕ × ℤ) := [(4, 3)]

/-- Row 75 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_75 : List (ℕ × ℤ) := [(5, 1)]

/-- Row 76 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_76 : List (ℕ × ℤ) := [(6, 3)]

/-- Row 77 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_77 : List (ℕ × ℤ) := [(70, 2), (72, -2)]

/-- Row 78 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_78 : List (ℕ × ℤ) := [(71, -1), (73, -2)]

/-- Row 79 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_79 : List (ℕ × ℤ) := [(72, -1), (73, -2)]

/-- Row 80 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_80 : List (ℕ × ℤ) := [(73, 3), (74, 1)]

/-- Row 81 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_81 : List (ℕ × ℤ) := [(74, 1), (75, -3)]

/-- Row 82 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_82 : List (ℕ × ℤ) := [(75, 3), (76, -1)]

/-- Row 83 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_83 : List (ℕ × ℤ) := [(77, -1), (79, -2)]

/-- Row 84 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_84 : List (ℕ × ℤ) := [(78, -2), (79, -2)]

/-- Row 85 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_85 : List (ℕ × ℤ) := [(78, 3), (80, -2)]

/-- Row 86 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_86 : List (ℕ × ℤ) := [(79, 3), (80, -2)]

/-- Row 87 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_87 : List (ℕ × ℤ) := [(80, 1), (81, 1)]

/-- Row 88 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_88 : List (ℕ × ℤ) := [(81, 3), (82, -3)]

/-- Row 89 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_89 : List (ℕ × ℤ) := [(83, -2), (84, -2)]

/-- Row 90 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_90 : List (ℕ × ℤ) := [(83, 3), (86, -2)]

/-- Row 91 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_91 : List (ℕ × ℤ) := [(84, 3), (85, -2), (86, -2)]

/-- Row 92 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_92 : List (ℕ × ℤ) := [(85, 1), (87, -2)]

/-- Row 93 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_93 : List (ℕ × ℤ) := [(86, 1), (87, -2)]

/-- Row 94 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_94 : List (ℕ × ℤ) := [(87, 3), (88, 1)]

/-- Row 95 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_95 : List (ℕ × ℤ) := [(89, 3), (90, -2), (91, -2)]

/-- Row 96 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_96 : List (ℕ × ℤ) := [(90, 1), (93, -2)]

/-- Row 97 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_97 : List (ℕ × ℤ) := [(91, 1)]

/-- Row 98 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_98 : List (ℕ × ℤ) := [(91, 1), (92, -2), (93, -2)]

/-- Row 99 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_99 : List (ℕ × ℤ) := [(92, 3), (94, -2)]

/-- Row 100 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_100 : List (ℕ × ℤ) := [(93, 3), (94, -2)]

/-- Row 101 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_101 : List (ℕ × ℤ) := [(95, 1), (97, -2)]

/-- Row 102 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_102 : List (ℕ × ℤ) := [(95, 1), (96, -2), (98, -2)]

/-- Row 103 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_103 : List (ℕ × ℤ) := [(96, 3), (100, -2)]

/-- Row 104 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_104 : List (ℕ × ℤ) := [(97, 1), (98, 1)]

/-- Row 105 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_105 : List (ℕ × ℤ) := [(98, 3), (99, -2), (100, -2)]

/-- Row 106 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_106 : List (ℕ × ℤ) := [(101, -2)]

/-- Row 107 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_107 : List (ℕ × ℤ) := [(101, 1), (102, 1), (104, -2)]

/-- Row 108 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_108 : List (ℕ × ℤ) := [(102, 3), (103, -2), (105, -2)]

/-- Row 109 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_109 : List (ℕ × ℤ) := [(104, -3)]

/-- Row 110 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_110 : List (ℕ × ℤ) := [(104, 3), (105, 1)]

/-- Row 111 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_111 : List (ℕ × ℤ) := [(106, 1), (107, -2)]

/-- Row 112 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_112 : List (ℕ × ℤ) := [(107, -3), (109, -2)]

/-- Row 113 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_113 : List (ℕ × ℤ) := [(107, 3), (108, 1), (110, -2)]

/-- Row 114 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_114 : List (ℕ × ℤ) := [(109, 3), (110, -3)]

/-- Row 115 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_115 : List (ℕ × ℤ) := [(111, -3), (112, -2)]

/-- Row 116 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_116 : List (ℕ × ℤ) := [(111, 3), (113, -2)]

/-- Row 117 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_117 : List (ℕ × ℤ) := [(112, 3), (113, -3), (114, -2)]

/-- Row 118 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_118 : List (ℕ × ℤ) := [(114, -1)]

/-- Row 119 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_119 : List (ℕ × ℤ) := [(115, 1)]

/-- Row 120 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_120 : List (ℕ × ℤ) := [(115, 3), (116, -3), (117, -2)]

/-- Row 121 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_121 : List (ℕ × ℤ) := [(117, -1), (118, -2)]

/-- Row 122 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_122 : List (ℕ × ℤ) := [(119, -2)]

/-- Row 123 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_123 : List (ℕ × ℤ) := [(119, 3), (120, 1)]

/-- Row 124 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_124 : List (ℕ × ℤ) := [(120, -1), (121, -2)]

/-- Row 125 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_125 : List (ℕ × ℤ) := [(122, 3), (123, -2)]

/-- Row 126 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_126 : List (ℕ × ℤ) := [(123, -1), (124, 1)]

/-- Row 127 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_127 : List (ℕ × ℤ) := [(125, -1), (126, -2)]

/-- Row 128 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_128 : List (ℕ × ℤ) := [(126, -3)]

/-- Row 129 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_129 : List (ℕ × ℤ) := [(127, -3), (128, -2)]

/-- Row 130 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_130 : List (ℕ × ℤ) := [(129, 1)]

/-- Row 131 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_131 : List (ℕ × ℤ) := [(130, -2)]

/-- Row 132 of slice 0 of the restricted tensor, sparse. -/
noncomputable def resRow0_132 : List (ℕ × ℤ) := [(131, -2)]

/-- Row 0 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_0 : List (ℕ × ℤ) := []

/-- Row 1 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_1 : List (ℕ × ℤ) := []

/-- Row 2 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_2 : List (ℕ × ℤ) := []

/-- Row 3 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_3 : List (ℕ × ℤ) := []

/-- Row 4 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_4 : List (ℕ × ℤ) := []

/-- Row 5 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_5 : List (ℕ × ℤ) := []

/-- Row 6 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_6 : List (ℕ × ℤ) := []

/-- Row 7 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_7 : List (ℕ × ℤ) := [(7, -4)]

/-- Row 8 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_8 : List (ℕ × ℤ) := [(8, 1)]

/-- Row 9 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_9 : List (ℕ × ℤ) := [(9, 2)]

/-- Row 10 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_10 : List (ℕ × ℤ) := [(10, 1)]

/-- Row 11 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_11 : List (ℕ × ℤ) := [(11, -4)]

/-- Row 12 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_12 : List (ℕ × ℤ) := [(12, 2)]

/-- Row 13 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_13 : List (ℕ × ℤ) := [(13, 3)]

/-- Row 14 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_14 : List (ℕ × ℤ) := [(14, -2)]

/-- Row 15 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_15 : List (ℕ × ℤ) := [(15, 2)]

/-- Row 16 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_16 : List (ℕ × ℤ) := [(16, 3)]

/-- Row 17 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_17 : List (ℕ × ℤ) := [(17, -3)]

/-- Row 18 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_18 : List (ℕ × ℤ) := [(18, -2)]

/-- Row 19 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_19 : List (ℕ × ℤ) := [(19, 5)]

/-- Row 20 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_20 : List (ℕ × ℤ) := [(20, -1)]

/-- Row 21 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_21 : List (ℕ × ℤ) := [(21, 4)]

/-- Row 22 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_22 : List (ℕ × ℤ) := [(22, -2)]

/-- Row 23 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_23 : List (ℕ × ℤ) := [(23, -1)]

/-- Row 24 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_24 : List (ℕ × ℤ) := [(24, -1)]

/-- Row 25 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_25 : List (ℕ × ℤ) := [(25, 1)]

/-- Row 26 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_26 : List (ℕ × ℤ) := []

/-- Row 27 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_27 : List (ℕ × ℤ) := [(27, -5)]

/-- Row 28 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_28 : List (ℕ × ℤ) := []

/-- Row 29 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_29 : List (ℕ × ℤ) := []

/-- Row 30 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_30 : List (ℕ × ℤ) := [(30, 1)]

/-- Row 31 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_31 : List (ℕ × ℤ) := [(31, 2)]

/-- Row 32 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_32 : List (ℕ × ℤ) := [(32, -4)]

/-- Row 33 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_33 : List (ℕ × ℤ) := [(33, -3)]

/-- Row 34 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_34 : List (ℕ × ℤ) := [(34, 1)]

/-- Row 35 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_35 : List (ℕ × ℤ) := [(35, 2)]

/-- Row 36 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_36 : List (ℕ × ℤ) := [(36, 3)]

/-- Row 37 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_37 : List (ℕ × ℤ) := [(37, 4)]

/-- Row 38 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_38 : List (ℕ × ℤ) := [(38, -3)]

/-- Row 39 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_39 : List (ℕ × ℤ) := [(39, -2)]

/-- Row 40 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_40 : List (ℕ × ℤ) := []

/-- Row 41 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_41 : List (ℕ × ℤ) := [(41, 3)]

/-- Row 42 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_42 : List (ℕ × ℤ) := [(42, 5)]

/-- Row 43 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_43 : List (ℕ × ℤ) := [(43, -1)]

/-- Row 44 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_44 : List (ℕ × ℤ) := [(44, -1)]

/-- Row 45 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_45 : List (ℕ × ℤ) := [(45, 1)]

/-- Row 46 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_46 : List (ℕ × ℤ) := [(46, -1)]

/-- Row 47 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_47 : List (ℕ × ℤ) := [(47, 6)]

/-- Row 48 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_48 : List (ℕ × ℤ) := [(48, 1)]

/-- Row 49 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_49 : List (ℕ × ℤ) := [(49, -5)]

/-- Row 50 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_50 : List (ℕ × ℤ) := [(50, 2)]

/-- Row 51 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_51 : List (ℕ × ℤ) := [(51, 2)]

/-- Row 52 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_52 : List (ℕ × ℤ) := [(52, -3)]

/-- Row 53 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_53 : List (ℕ × ℤ) := [(53, 4)]

/-- Row 54 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_54 : List (ℕ × ℤ) := [(54, -2)]

/-- Row 55 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_55 : List (ℕ × ℤ) := [(55, 4)]

/-- Row 56 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_56 : List (ℕ × ℤ) := [(56, -2)]

/-- Row 57 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_57 : List (ℕ × ℤ) := []

/-- Row 58 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_58 : List (ℕ × ℤ) := []

/-- Row 59 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_59 : List (ℕ × ℤ) := [(59, -1)]

/-- Row 60 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_60 : List (ℕ × ℤ) := [(60, 1)]

/-- Row 61 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_61 : List (ℕ × ℤ) := [(61, 2)]

/-- Row 62 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_62 : List (ℕ × ℤ) := [(62, 2)]

/-- Row 63 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_63 : List (ℕ × ℤ) := [(63, 3)]

/-- Row 64 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_64 : List (ℕ × ℤ) := [(64, 4)]

/-- Row 65 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_65 : List (ℕ × ℤ) := [(65, -1)]

/-- Row 66 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_66 : List (ℕ × ℤ) := []

/-- Row 67 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_67 : List (ℕ × ℤ) := [(67, 1)]

/-- Row 68 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_68 : List (ℕ × ℤ) := [(68, 3)]

/-- Row 69 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_69 : List (ℕ × ℤ) := [(69, -1)]

/-- Row 70 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_70 : List (ℕ × ℤ) := [(70, 4)]

/-- Row 71 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_71 : List (ℕ × ℤ) := [(71, -1)]

/-- Row 72 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_72 : List (ℕ × ℤ) := [(72, -2)]

/-- Row 73 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_73 : List (ℕ × ℤ) := [(73, -1)]

/-- Row 74 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_74 : List (ℕ × ℤ) := [(74, 4)]

/-- Row 75 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_75 : List (ℕ × ℤ) := [(75, -2)]

/-- Row 76 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_76 : List (ℕ × ℤ) := [(76, -3)]

/-- Row 77 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_77 : List (ℕ × ℤ) := [(77, 2)]

/-- Row 78 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_78 : List (ℕ × ℤ) := [(78, -2)]

/-- Row 79 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_79 : List (ℕ × ℤ) := [(79, -3)]

/-- Row 80 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_80 : List (ℕ × ℤ) := [(80, 3)]

/-- Row 81 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_81 : List (ℕ × ℤ) := [(81, 2)]

/-- Row 82 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_82 : List (ℕ × ℤ) := [(82, -5)]

/-- Row 83 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_83 : List (ℕ × ℤ) := [(83, 1)]

/-- Row 84 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_84 : List (ℕ × ℤ) := [(84, -4)]

/-- Row 85 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_85 : List (ℕ × ℤ) := [(85, 2)]

/-- Row 86 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_86 : List (ℕ × ℤ) := [(86, 1)]

/-- Row 87 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_87 : List (ℕ × ℤ) := [(87, 1)]

/-- Row 88 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_88 : List (ℕ × ℤ) := [(88, -1)]

/-- Row 89 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_89 : List (ℕ × ℤ) := []

/-- Row 90 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_90 : List (ℕ × ℤ) := [(90, 5)]

/-- Row 91 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_91 : List (ℕ × ℤ) := []

/-- Row 92 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_92 : List (ℕ × ℤ) := []

/-- Row 93 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_93 : List (ℕ × ℤ) := [(93, -1)]

/-- Row 94 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_94 : List (ℕ × ℤ) := [(94, -2)]

/-- Row 95 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_95 : List (ℕ × ℤ) := [(95, 4)]

/-- Row 96 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_96 : List (ℕ × ℤ) := [(96, 3)]

/-- Row 97 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_97 : List (ℕ × ℤ) := [(97, -1)]

/-- Row 98 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_98 : List (ℕ × ℤ) := [(98, -2)]

/-- Row 99 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_99 : List (ℕ × ℤ) := [(99, -3)]

/-- Row 100 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_100 : List (ℕ × ℤ) := [(100, -4)]

/-- Row 101 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_101 : List (ℕ × ℤ) := [(101, 3)]

/-- Row 102 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_102 : List (ℕ × ℤ) := [(102, 2)]

/-- Row 103 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_103 : List (ℕ × ℤ) := []

/-- Row 104 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_104 : List (ℕ × ℤ) := [(104, -3)]

/-- Row 105 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_105 : List (ℕ × ℤ) := [(105, -5)]

/-- Row 106 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_106 : List (ℕ × ℤ) := [(106, 1)]

/-- Row 107 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_107 : List (ℕ × ℤ) := [(107, 1)]

/-- Row 108 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_108 : List (ℕ × ℤ) := [(108, -1)]

/-- Row 109 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_109 : List (ℕ × ℤ) := [(109, 1)]

/-- Row 110 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_110 : List (ℕ × ℤ) := [(110, -6)]

/-- Row 111 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_111 : List (ℕ × ℤ) := [(111, -1)]

/-- Row 112 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_112 : List (ℕ × ℤ) := [(112, 5)]

/-- Row 113 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_113 : List (ℕ × ℤ) := [(113, -2)]

/-- Row 114 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_114 : List (ℕ × ℤ) := [(114, -2)]

/-- Row 115 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_115 : List (ℕ × ℤ) := [(115, 3)]

/-- Row 116 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_116 : List (ℕ × ℤ) := [(116, -4)]

/-- Row 117 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_117 : List (ℕ × ℤ) := [(117, 2)]

/-- Row 118 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_118 : List (ℕ × ℤ) := [(118, -4)]

/-- Row 119 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_119 : List (ℕ × ℤ) := [(119, 2)]

/-- Row 120 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_120 : List (ℕ × ℤ) := []

/-- Row 121 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_121 : List (ℕ × ℤ) := []

/-- Row 122 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_122 : List (ℕ × ℤ) := [(122, 1)]

/-- Row 123 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_123 : List (ℕ × ℤ) := [(123, -1)]

/-- Row 124 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_124 : List (ℕ × ℤ) := [(124, -2)]

/-- Row 125 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_125 : List (ℕ × ℤ) := [(125, -2)]

/-- Row 126 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_126 : List (ℕ × ℤ) := [(126, -3)]

/-- Row 127 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_127 : List (ℕ × ℤ) := [(127, -4)]

/-- Row 128 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_128 : List (ℕ × ℤ) := [(128, 1)]

/-- Row 129 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_129 : List (ℕ × ℤ) := []

/-- Row 130 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_130 : List (ℕ × ℤ) := [(130, -1)]

/-- Row 131 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_131 : List (ℕ × ℤ) := [(131, -3)]

/-- Row 132 of slice 1 of the restricted tensor, sparse. -/
noncomputable def resRow1_132 : List (ℕ × ℤ) := [(132, 1)]

/-- Row 0 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_0 : List (ℕ × ℤ) := [(70, -4), (72, -1)]

/-- Row 1 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_1 : List (ℕ × ℤ) := [(71, -4), (73, 2)]

/-- Row 2 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_2 : List (ℕ × ℤ) := [(70, 2), (72, 2), (73, 2)]

/-- Row 3 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_3 : List (ℕ × ℤ) := [(71, 2), (72, -1), (73, -4), (74, -3)]

/-- Row 4 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_4 : List (ℕ × ℤ) := [(73, 2), (74, 6), (75, -1)]

/-- Row 5 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_5 : List (ℕ × ℤ) := [(74, -3), (75, 2), (76, -3)]

/-- Row 6 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_6 : List (ℕ × ℤ) := [(75, -1), (76, 6)]

/-- Row 7 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_7 : List (ℕ × ℤ) := [(0, 2)]

/-- Row 8 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_8 : List (ℕ × ℤ) := [(1, 2)]

/-- Row 9 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_9 : List (ℕ × ℤ) := [(2, -1)]

/-- Row 10 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_10 : List (ℕ × ℤ) := [(3, 2)]

/-- Row 11 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_11 : List (ℕ × ℤ) := [(4, -3)]

/-- Row 12 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_12 : List (ℕ × ℤ) := [(5, -1)]

/-- Row 13 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_13 : List (ℕ × ℤ) := [(6, -3)]

/-- Row 14 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_14 : List (ℕ × ℤ) := [(7, -1), (9, -2)]

/-- Row 15 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_15 : List (ℕ × ℤ) := [(8, 2), (10, -2)]

/-- Row 16 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_16 : List (ℕ × ℤ) := [(9, 2), (10, 1)]

/-- Row 17 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_17 : List (ℕ × ℤ) := [(10, -3), (11, -2)]

/-- Row 18 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_18 : List (ℕ × ℤ) := [(11, -1), (12, 3)]

/-- Row 19 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_19 : List (ℕ × ℤ) := [(12, -3), (13, 1)]

/-- Row 20 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_20 : List (ℕ × ℤ) := [(14, 2), (16, -2)]

/-- Row 21 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_21 : List (ℕ × ℤ) := [(15, 1), (16, -2)]

/-- Row 22 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_22 : List (ℕ × ℤ) := [(15, -3), (17, -2)]

/-- Row 23 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_23 : List (ℕ × ℤ) := [(16, -3), (17, 1)]

/-- Row 24 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_24 : List (ℕ × ℤ) := [(17, -1), (18, -2)]

/-- Row 25 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_25 : List (ℕ × ℤ) := [(18, -3), (19, 3)]

/-- Row 26 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_26 : List (ℕ × ℤ) := [(20, -2), (21, -2)]

/-- Row 27 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_27 : List (ℕ × ℤ) := [(20, -3), (23, -2)]

/-- Row 28 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_28 : List (ℕ × ℤ) := [(21, -3), (22, 1), (23, -2)]

/-- Row 29 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_29 : List (ℕ × ℤ) := [(22, -1), (24, -2)]

/-- Row 30 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_30 : List (ℕ × ℤ) := [(23, -1), (24, 1)]

/-- Row 31 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_31 : List (ℕ × ℤ) := [(24, -3), (25, -2)]

/-- Row 32 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_32 : List (ℕ × ℤ) := [(26, -3), (27, -2), (28, -2)]

/-- Row 33 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_33 : List (ℕ × ℤ) := [(27, -1), (30, -2)]

/-- Row 34 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_34 : List (ℕ × ℤ) := [(28, -2)]

/-- Row 35 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_35 : List (ℕ × ℤ) := [(28, -1), (29, 1), (30, -2)]

/-- Row 36 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_36 : List (ℕ × ℤ) := [(29, -3), (31, -2)]

/-- Row 37 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_37 : List (ℕ × ℤ) := [(30, -3), (31, 1)]

/-- Row 38 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_38 : List (ℕ × ℤ) := [(32, -2), (34, -2)]

/-- Row 39 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_39 : List (ℕ × ℤ) := [(32, -1), (33, -2), (35, -2)]

/-- Row 40 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_40 : List (ℕ × ℤ) := [(33, -3), (37, -2)]

/-- Row 41 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_41 : List (ℕ × ℤ) := [(34, -1), (35, -2)]

/-- Row 42 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_42 : List (ℕ × ℤ) := [(35, -3), (36, 1), (37, -2)]

/-- Row 43 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_43 : List (ℕ × ℤ) := [(38, 1)]

/-- Row 44 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_44 : List (ℕ × ℤ) := [(38, -1), (39, -2), (41, -2)]

/-- Row 45 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_45 : List (ℕ × ℤ) := [(39, -3), (40, -2), (42, -2)]

/-- Row 46 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_46 : List (ℕ × ℤ) := [(41, 3)]

/-- Row 47 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_47 : List (ℕ × ℤ) := [(41, -3), (42, -2)]

/-- Row 48 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_48 : List (ℕ × ℤ) := [(43, -1), (44, 1)]

/-- Row 49 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_49 : List (ℕ × ℤ) := [(44, 3), (46, -2)]

/-- Row 50 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_50 : List (ℕ × ℤ) := [(44, -3), (45, -2), (47, -2)]

/-- Row 51 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_51 : List (ℕ × ℤ) := [(46, -3), (47, 3)]

/-- Row 52 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_52 : List (ℕ × ℤ) := [(48, 3), (49, 1)]

/-- Row 53 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_53 : List (ℕ × ℤ) := [(48, -3), (50, 1)]

/-- Row 54 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_54 : List (ℕ × ℤ) := [(49, -3), (50, 3), (51, -2)]

/-- Row 55 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_55 : List (ℕ × ℤ) := [(51, 1)]

/-- Row 56 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_56 : List (ℕ × ℤ) := [(52, -2)]

/-- Row 57 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_57 : List (ℕ × ℤ) := [(52, -3), (53, 3), (54, 1)]

/-- Row 58 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_58 : List (ℕ × ℤ) := [(54, 1), (55, -2)]

/-- Row 59 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_59 : List (ℕ × ℤ) := [(56, -2)]

/-- Row 60 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_60 : List (ℕ × ℤ) := [(56, -3), (57, -2)]

/-- Row 61 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_61 : List (ℕ × ℤ) := [(57, 1), (58, 1)]

/-- Row 62 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_62 : List (ℕ × ℤ) := [(59, -3), (60, -2)]

/-- Row 63 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_63 : List (ℕ × ℤ) := [(60, 1), (61, -2)]

/-- Row 64 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_64 : List (ℕ × ℤ) := [(62, 1), (63, -2)]

/-- Row 65 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_65 : List (ℕ × ℤ) := [(63, 3)]

/-- Row 66 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_66 : List (ℕ × ℤ) := [(64, 3), (65, -2)]

/-- Row 67 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_67 : List (ℕ × ℤ) := [(66, -2)]

/-- Row 68 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_68 : List (ℕ × ℤ) := [(67, 1)]

/-- Row 69 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_69 : List (ℕ × ℤ) := [(68, -2)]

/-- Row 70 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_70 : List (ℕ × ℤ) := [(77, 1)]

/-- Row 71 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_71 : List (ℕ × ℤ) := [(78, -2)]

/-- Row 72 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_72 : List (ℕ × ℤ) := [(77, 2), (79, -2)]

/-- Row 73 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_73 : List (ℕ × ℤ) := [(78, 2), (79, -1), (80, 3)]

/-- Row 74 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_74 : List (ℕ × ℤ) := [(80, 2), (81, 1)]

/-- Row 75 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_75 : List (ℕ × ℤ) := [(81, -3), (82, 3)]

/-- Row 76 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_76 : List (ℕ × ℤ) := [(82, -1)]

/-- Row 77 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_77 : List (ℕ × ℤ) := [(83, -2)]

/-- Row 78 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_78 : List (ℕ × ℤ) := [(84, -1), (85, 3)]

/-- Row 79 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_79 : List (ℕ × ℤ) := [(83, 2), (84, 2), (86, 3)]

/-- Row 80 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_80 : List (ℕ × ℤ) := [(85, 2), (86, -1), (87, 1)]

/-- Row 81 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_81 : List (ℕ × ℤ) := [(87, 2), (88, 3)]

/-- Row 82 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_82 : List (ℕ × ℤ) := [(88, -3)]

/-- Row 83 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_83 : List (ℕ × ℤ) := [(89, 2), (90, 3)]

/-- Row 84 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_84 : List (ℕ × ℤ) := [(89, 2), (91, 3)]

/-- Row 85 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_85 : List (ℕ × ℤ) := [(91, -1), (92, 1)]

/-- Row 86 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_86 : List (ℕ × ℤ) := [(90, 2), (91, 2), (93, 1)]

/-- Row 87 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_87 : List (ℕ × ℤ) := [(92, 2), (93, -1), (94, 3)]

/-- Row 88 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_88 : List (ℕ × ℤ) := [(94, 2)]

/-- Row 89 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_89 : List (ℕ × ℤ) := [(95, 3)]

/-- Row 90 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_90 : List (ℕ × ℤ) := [(95, 2), (96, 1)]

/-- Row 91 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_91 : List (ℕ × ℤ) := [(95, 2), (97, 2), (98, 1)]

/-- Row 92 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_92 : List (ℕ × ℤ) := [(98, -1), (99, 3)]

/-- Row 93 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_93 : List (ℕ × ℤ) := [(96, 2), (98, 2), (100, 3)]

/-- Row 94 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_94 : List (ℕ × ℤ) := [(99, 2), (100, -1)]

/-- Row 95 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_95 : List (ℕ × ℤ) := [(101, 2), (102, 1)]

/-- Row 96 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_96 : List (ℕ × ℤ) := [(102, 2), (103, 3)]

/-- Row 97 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_97 : List (ℕ × ℤ) := [(101, 2), (104, 1)]

/-- Row 98 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_98 : List (ℕ × ℤ) := [(102, 2), (104, 2), (105, 3)]

/-- Row 99 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_99 : List (ℕ × ℤ) := [(105, -1)]

/-- Row 100 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_100 : List (ℕ × ℤ) := [(103, 2), (105, 2)]

/-- Row 101 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_101 : List (ℕ × ℤ) := [(106, -1), (107, 1)]

/-- Row 102 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_102 : List (ℕ × ℤ) := [(107, 2), (108, 3)]

/-- Row 103 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_103 : List (ℕ × ℤ) := [(108, 2)]

/-- Row 104 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_104 : List (ℕ × ℤ) := [(107, 2), (109, -3), (110, 3)]

/-- Row 105 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_105 : List (ℕ × ℤ) := [(108, 2), (110, 2)]

/-- Row 106 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_106 : List (ℕ × ℤ) := [(111, 1)]

/-- Row 107 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_107 : List (ℕ × ℤ) := [(111, -1), (112, -3), (113, 3)]

/-- Row 108 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_108 : List (ℕ × ℤ) := [(113, 2)]

/-- Row 109 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_109 : List (ℕ × ℤ) := [(112, 2), (114, 3)]

/-- Row 110 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_110 : List (ℕ × ℤ) := [(113, 2), (114, -3)]

/-- Row 111 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_111 : List (ℕ × ℤ) := [(115, -3), (116, 3)]

/-- Row 112 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_112 : List (ℕ × ℤ) := [(115, -1), (117, 3)]

/-- Row 113 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_113 : List (ℕ × ℤ) := [(116, -1), (117, -3)]

/-- Row 114 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_114 : List (ℕ × ℤ) := [(117, 2), (118, -1)]

/-- Row 115 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_115 : List (ℕ × ℤ) := [(119, 2), (120, 3)]

/-- Row 116 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_116 : List (ℕ × ℤ) := [(120, -3)]

/-- Row 117 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_117 : List (ℕ × ℤ) := [(120, -1), (121, -1)]

/-- Row 118 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_118 : List (ℕ × ℤ) := [(121, 2)]

/-- Row 119 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_119 : List (ℕ × ℤ) := [(122, 2), (123, 3)]

/-- Row 120 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_120 : List (ℕ × ℤ) := [(123, 2), (124, -1)]

/-- Row 121 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_121 : List (ℕ × ℤ) := [(124, -1)]

/-- Row 122 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_122 : List (ℕ × ℤ) := [(125, 3)]

/-- Row 123 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_123 : List (ℕ × ℤ) := [(125, 2), (126, -1)]

/-- Row 124 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_124 : List (ℕ × ℤ) := [(126, 2)]

/-- Row 125 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_125 : List (ℕ × ℤ) := [(127, -1)]

/-- Row 126 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_126 : List (ℕ × ℤ) := [(127, 2), (128, -3)]

/-- Row 127 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_127 : List (ℕ × ℤ) := [(129, -3)]

/-- Row 128 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_128 : List (ℕ × ℤ) := [(129, 2)]

/-- Row 129 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_129 : List (ℕ × ℤ) := [(130, 2)]

/-- Row 130 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_130 : List (ℕ × ℤ) := [(131, -1)]

/-- Row 131 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_131 : List (ℕ × ℤ) := [(132, 2)]

/-- Row 132 of slice 2 of the restricted tensor, sparse. -/
noncomputable def resRow2_132 : List (ℕ × ℤ) := []

/-- The restricted tensor `res c j o = ∑ x, form c x * cT x j o`. -/
noncomputable def resL : List (List (List (ℕ × ℤ))) := [
    [resRow0_0, resRow0_1, resRow0_2, resRow0_3, resRow0_4, resRow0_5, resRow0_6, resRow0_7, resRow0_8, resRow0_9, resRow0_10, resRow0_11, resRow0_12, resRow0_13, resRow0_14, resRow0_15, resRow0_16, resRow0_17, resRow0_18, resRow0_19, resRow0_20, resRow0_21, resRow0_22, resRow0_23, resRow0_24, resRow0_25, resRow0_26, resRow0_27, resRow0_28, resRow0_29, resRow0_30, resRow0_31, resRow0_32, resRow0_33, resRow0_34, resRow0_35, resRow0_36, resRow0_37, resRow0_38, resRow0_39, resRow0_40, resRow0_41, resRow0_42, resRow0_43, resRow0_44, resRow0_45, resRow0_46, resRow0_47, resRow0_48, resRow0_49, resRow0_50, resRow0_51, resRow0_52, resRow0_53, resRow0_54, resRow0_55, resRow0_56, resRow0_57, resRow0_58, resRow0_59, resRow0_60, resRow0_61, resRow0_62, resRow0_63, resRow0_64, resRow0_65, resRow0_66, resRow0_67, resRow0_68, resRow0_69, resRow0_70, resRow0_71, resRow0_72, resRow0_73, resRow0_74, resRow0_75, resRow0_76, resRow0_77, resRow0_78, resRow0_79, resRow0_80, resRow0_81, resRow0_82, resRow0_83, resRow0_84, resRow0_85, resRow0_86, resRow0_87, resRow0_88, resRow0_89, resRow0_90, resRow0_91, resRow0_92, resRow0_93, resRow0_94, resRow0_95, resRow0_96, resRow0_97, resRow0_98, resRow0_99, resRow0_100, resRow0_101, resRow0_102, resRow0_103, resRow0_104, resRow0_105, resRow0_106, resRow0_107, resRow0_108, resRow0_109, resRow0_110, resRow0_111, resRow0_112, resRow0_113, resRow0_114, resRow0_115, resRow0_116, resRow0_117, resRow0_118, resRow0_119, resRow0_120, resRow0_121, resRow0_122, resRow0_123, resRow0_124, resRow0_125, resRow0_126, resRow0_127, resRow0_128, resRow0_129, resRow0_130, resRow0_131, resRow0_132],
    [resRow1_0, resRow1_1, resRow1_2, resRow1_3, resRow1_4, resRow1_5, resRow1_6, resRow1_7, resRow1_8, resRow1_9, resRow1_10, resRow1_11, resRow1_12, resRow1_13, resRow1_14, resRow1_15, resRow1_16, resRow1_17, resRow1_18, resRow1_19, resRow1_20, resRow1_21, resRow1_22, resRow1_23, resRow1_24, resRow1_25, resRow1_26, resRow1_27, resRow1_28, resRow1_29, resRow1_30, resRow1_31, resRow1_32, resRow1_33, resRow1_34, resRow1_35, resRow1_36, resRow1_37, resRow1_38, resRow1_39, resRow1_40, resRow1_41, resRow1_42, resRow1_43, resRow1_44, resRow1_45, resRow1_46, resRow1_47, resRow1_48, resRow1_49, resRow1_50, resRow1_51, resRow1_52, resRow1_53, resRow1_54, resRow1_55, resRow1_56, resRow1_57, resRow1_58, resRow1_59, resRow1_60, resRow1_61, resRow1_62, resRow1_63, resRow1_64, resRow1_65, resRow1_66, resRow1_67, resRow1_68, resRow1_69, resRow1_70, resRow1_71, resRow1_72, resRow1_73, resRow1_74, resRow1_75, resRow1_76, resRow1_77, resRow1_78, resRow1_79, resRow1_80, resRow1_81, resRow1_82, resRow1_83, resRow1_84, resRow1_85, resRow1_86, resRow1_87, resRow1_88, resRow1_89, resRow1_90, resRow1_91, resRow1_92, resRow1_93, resRow1_94, resRow1_95, resRow1_96, resRow1_97, resRow1_98, resRow1_99, resRow1_100, resRow1_101, resRow1_102, resRow1_103, resRow1_104, resRow1_105, resRow1_106, resRow1_107, resRow1_108, resRow1_109, resRow1_110, resRow1_111, resRow1_112, resRow1_113, resRow1_114, resRow1_115, resRow1_116, resRow1_117, resRow1_118, resRow1_119, resRow1_120, resRow1_121, resRow1_122, resRow1_123, resRow1_124, resRow1_125, resRow1_126, resRow1_127, resRow1_128, resRow1_129, resRow1_130, resRow1_131, resRow1_132],
    [resRow2_0, resRow2_1, resRow2_2, resRow2_3, resRow2_4, resRow2_5, resRow2_6, resRow2_7, resRow2_8, resRow2_9, resRow2_10, resRow2_11, resRow2_12, resRow2_13, resRow2_14, resRow2_15, resRow2_16, resRow2_17, resRow2_18, resRow2_19, resRow2_20, resRow2_21, resRow2_22, resRow2_23, resRow2_24, resRow2_25, resRow2_26, resRow2_27, resRow2_28, resRow2_29, resRow2_30, resRow2_31, resRow2_32, resRow2_33, resRow2_34, resRow2_35, resRow2_36, resRow2_37, resRow2_38, resRow2_39, resRow2_40, resRow2_41, resRow2_42, resRow2_43, resRow2_44, resRow2_45, resRow2_46, resRow2_47, resRow2_48, resRow2_49, resRow2_50, resRow2_51, resRow2_52, resRow2_53, resRow2_54, resRow2_55, resRow2_56, resRow2_57, resRow2_58, resRow2_59, resRow2_60, resRow2_61, resRow2_62, resRow2_63, resRow2_64, resRow2_65, resRow2_66, resRow2_67, resRow2_68, resRow2_69, resRow2_70, resRow2_71, resRow2_72, resRow2_73, resRow2_74, resRow2_75, resRow2_76, resRow2_77, resRow2_78, resRow2_79, resRow2_80, resRow2_81, resRow2_82, resRow2_83, resRow2_84, resRow2_85, resRow2_86, resRow2_87, resRow2_88, resRow2_89, resRow2_90, resRow2_91, resRow2_92, resRow2_93, resRow2_94, resRow2_95, resRow2_96, resRow2_97, resRow2_98, resRow2_99, resRow2_100, resRow2_101, resRow2_102, resRow2_103, resRow2_104, resRow2_105, resRow2_106, resRow2_107, resRow2_108, resRow2_109, resRow2_110, resRow2_111, resRow2_112, resRow2_113, resRow2_114, resRow2_115, resRow2_116, resRow2_117, resRow2_118, resRow2_119, resRow2_120, resRow2_121, resRow2_122, resRow2_123, resRow2_124, resRow2_125, resRow2_126, resRow2_127, resRow2_128, resRow2_129, resRow2_130, resRow2_131, resRow2_132]]

/-- An entry of the restricted tensor. -/
noncomputable def res (c : Fin 3) (j o : Fin 133) : ℤ := spLookup ((resL.getD c.val []).getD j.val []) o.val

theorem res_eq0_0 : ∀ j : Fin 133, 0 ≤ j.val → j.val < 6 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_6 : ∀ j : Fin 133, 6 ≤ j.val → j.val < 12 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_12 : ∀ j : Fin 133, 12 ≤ j.val → j.val < 18 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_18 : ∀ j : Fin 133, 18 ≤ j.val → j.val < 24 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_24 : ∀ j : Fin 133, 24 ≤ j.val → j.val < 30 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_30 : ∀ j : Fin 133, 30 ≤ j.val → j.val < 36 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_36 : ∀ j : Fin 133, 36 ≤ j.val → j.val < 42 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_42 : ∀ j : Fin 133, 42 ≤ j.val → j.val < 48 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_48 : ∀ j : Fin 133, 48 ≤ j.val → j.val < 54 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_54 : ∀ j : Fin 133, 54 ≤ j.val → j.val < 60 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_60 : ∀ j : Fin 133, 60 ≤ j.val → j.val < 66 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_66 : ∀ j : Fin 133, 66 ≤ j.val → j.val < 72 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_72 : ∀ j : Fin 133, 72 ≤ j.val → j.val < 78 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_78 : ∀ j : Fin 133, 78 ≤ j.val → j.val < 84 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_84 : ∀ j : Fin 133, 84 ≤ j.val → j.val < 90 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_90 : ∀ j : Fin 133, 90 ≤ j.val → j.val < 96 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_96 : ∀ j : Fin 133, 96 ≤ j.val → j.val < 102 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_102 : ∀ j : Fin 133, 102 ≤ j.val → j.val < 108 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_108 : ∀ j : Fin 133, 108 ≤ j.val → j.val < 114 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_114 : ∀ j : Fin 133, 114 ≤ j.val → j.val < 120 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_120 : ∀ j : Fin 133, 120 ≤ j.val → j.val < 126 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_126 : ∀ j : Fin 133, 126 ≤ j.val → j.val < 132 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0_132 : ∀ j : Fin 133, 132 ≤ j.val → j.val < 133 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o := by
  decide +kernel

theorem res_eq0 (j o : Fin 133) :
    ∑ x ∈ Finset.univ.filter (fun x => form 0 x ≠ 0), form 0 x * cT x j o = res 0 j o :=
  if h0 : j.val < 6 then res_eq0_0 j (Nat.zero_le _) h0 o else
      if h1 : j.val < 12 then res_eq0_6 j (Nat.le_of_not_lt h0) h1 o else
      if h2 : j.val < 18 then res_eq0_12 j (Nat.le_of_not_lt h1) h2 o else
      if h3 : j.val < 24 then res_eq0_18 j (Nat.le_of_not_lt h2) h3 o else
      if h4 : j.val < 30 then res_eq0_24 j (Nat.le_of_not_lt h3) h4 o else
      if h5 : j.val < 36 then res_eq0_30 j (Nat.le_of_not_lt h4) h5 o else
      if h6 : j.val < 42 then res_eq0_36 j (Nat.le_of_not_lt h5) h6 o else
      if h7 : j.val < 48 then res_eq0_42 j (Nat.le_of_not_lt h6) h7 o else
      if h8 : j.val < 54 then res_eq0_48 j (Nat.le_of_not_lt h7) h8 o else
      if h9 : j.val < 60 then res_eq0_54 j (Nat.le_of_not_lt h8) h9 o else
      if h10 : j.val < 66 then res_eq0_60 j (Nat.le_of_not_lt h9) h10 o else
      if h11 : j.val < 72 then res_eq0_66 j (Nat.le_of_not_lt h10) h11 o else
      if h12 : j.val < 78 then res_eq0_72 j (Nat.le_of_not_lt h11) h12 o else
      if h13 : j.val < 84 then res_eq0_78 j (Nat.le_of_not_lt h12) h13 o else
      if h14 : j.val < 90 then res_eq0_84 j (Nat.le_of_not_lt h13) h14 o else
      if h15 : j.val < 96 then res_eq0_90 j (Nat.le_of_not_lt h14) h15 o else
      if h16 : j.val < 102 then res_eq0_96 j (Nat.le_of_not_lt h15) h16 o else
      if h17 : j.val < 108 then res_eq0_102 j (Nat.le_of_not_lt h16) h17 o else
      if h18 : j.val < 114 then res_eq0_108 j (Nat.le_of_not_lt h17) h18 o else
      if h19 : j.val < 120 then res_eq0_114 j (Nat.le_of_not_lt h18) h19 o else
      if h20 : j.val < 126 then res_eq0_120 j (Nat.le_of_not_lt h19) h20 o else
      if h21 : j.val < 132 then res_eq0_126 j (Nat.le_of_not_lt h20) h21 o else
      res_eq0_132 j (Nat.le_of_not_lt h21) j.isLt o

theorem res_eq1_0 : ∀ j : Fin 133, 0 ≤ j.val → j.val < 6 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_6 : ∀ j : Fin 133, 6 ≤ j.val → j.val < 12 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_12 : ∀ j : Fin 133, 12 ≤ j.val → j.val < 18 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_18 : ∀ j : Fin 133, 18 ≤ j.val → j.val < 24 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_24 : ∀ j : Fin 133, 24 ≤ j.val → j.val < 30 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_30 : ∀ j : Fin 133, 30 ≤ j.val → j.val < 36 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_36 : ∀ j : Fin 133, 36 ≤ j.val → j.val < 42 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_42 : ∀ j : Fin 133, 42 ≤ j.val → j.val < 48 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_48 : ∀ j : Fin 133, 48 ≤ j.val → j.val < 54 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_54 : ∀ j : Fin 133, 54 ≤ j.val → j.val < 60 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_60 : ∀ j : Fin 133, 60 ≤ j.val → j.val < 66 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_66 : ∀ j : Fin 133, 66 ≤ j.val → j.val < 72 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_72 : ∀ j : Fin 133, 72 ≤ j.val → j.val < 78 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_78 : ∀ j : Fin 133, 78 ≤ j.val → j.val < 84 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_84 : ∀ j : Fin 133, 84 ≤ j.val → j.val < 90 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_90 : ∀ j : Fin 133, 90 ≤ j.val → j.val < 96 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_96 : ∀ j : Fin 133, 96 ≤ j.val → j.val < 102 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_102 : ∀ j : Fin 133, 102 ≤ j.val → j.val < 108 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_108 : ∀ j : Fin 133, 108 ≤ j.val → j.val < 114 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_114 : ∀ j : Fin 133, 114 ≤ j.val → j.val < 120 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_120 : ∀ j : Fin 133, 120 ≤ j.val → j.val < 126 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_126 : ∀ j : Fin 133, 126 ≤ j.val → j.val < 132 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1_132 : ∀ j : Fin 133, 132 ≤ j.val → j.val < 133 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o := by
  decide +kernel

theorem res_eq1 (j o : Fin 133) :
    ∑ x ∈ Finset.univ.filter (fun x => form 1 x ≠ 0), form 1 x * cT x j o = res 1 j o :=
  if h0 : j.val < 6 then res_eq1_0 j (Nat.zero_le _) h0 o else
      if h1 : j.val < 12 then res_eq1_6 j (Nat.le_of_not_lt h0) h1 o else
      if h2 : j.val < 18 then res_eq1_12 j (Nat.le_of_not_lt h1) h2 o else
      if h3 : j.val < 24 then res_eq1_18 j (Nat.le_of_not_lt h2) h3 o else
      if h4 : j.val < 30 then res_eq1_24 j (Nat.le_of_not_lt h3) h4 o else
      if h5 : j.val < 36 then res_eq1_30 j (Nat.le_of_not_lt h4) h5 o else
      if h6 : j.val < 42 then res_eq1_36 j (Nat.le_of_not_lt h5) h6 o else
      if h7 : j.val < 48 then res_eq1_42 j (Nat.le_of_not_lt h6) h7 o else
      if h8 : j.val < 54 then res_eq1_48 j (Nat.le_of_not_lt h7) h8 o else
      if h9 : j.val < 60 then res_eq1_54 j (Nat.le_of_not_lt h8) h9 o else
      if h10 : j.val < 66 then res_eq1_60 j (Nat.le_of_not_lt h9) h10 o else
      if h11 : j.val < 72 then res_eq1_66 j (Nat.le_of_not_lt h10) h11 o else
      if h12 : j.val < 78 then res_eq1_72 j (Nat.le_of_not_lt h11) h12 o else
      if h13 : j.val < 84 then res_eq1_78 j (Nat.le_of_not_lt h12) h13 o else
      if h14 : j.val < 90 then res_eq1_84 j (Nat.le_of_not_lt h13) h14 o else
      if h15 : j.val < 96 then res_eq1_90 j (Nat.le_of_not_lt h14) h15 o else
      if h16 : j.val < 102 then res_eq1_96 j (Nat.le_of_not_lt h15) h16 o else
      if h17 : j.val < 108 then res_eq1_102 j (Nat.le_of_not_lt h16) h17 o else
      if h18 : j.val < 114 then res_eq1_108 j (Nat.le_of_not_lt h17) h18 o else
      if h19 : j.val < 120 then res_eq1_114 j (Nat.le_of_not_lt h18) h19 o else
      if h20 : j.val < 126 then res_eq1_120 j (Nat.le_of_not_lt h19) h20 o else
      if h21 : j.val < 132 then res_eq1_126 j (Nat.le_of_not_lt h20) h21 o else
      res_eq1_132 j (Nat.le_of_not_lt h21) j.isLt o

theorem res_eq2_0 : ∀ j : Fin 133, 0 ≤ j.val → j.val < 6 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_6 : ∀ j : Fin 133, 6 ≤ j.val → j.val < 12 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_12 : ∀ j : Fin 133, 12 ≤ j.val → j.val < 18 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_18 : ∀ j : Fin 133, 18 ≤ j.val → j.val < 24 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_24 : ∀ j : Fin 133, 24 ≤ j.val → j.val < 30 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_30 : ∀ j : Fin 133, 30 ≤ j.val → j.val < 36 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_36 : ∀ j : Fin 133, 36 ≤ j.val → j.val < 42 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_42 : ∀ j : Fin 133, 42 ≤ j.val → j.val < 48 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_48 : ∀ j : Fin 133, 48 ≤ j.val → j.val < 54 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_54 : ∀ j : Fin 133, 54 ≤ j.val → j.val < 60 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_60 : ∀ j : Fin 133, 60 ≤ j.val → j.val < 66 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_66 : ∀ j : Fin 133, 66 ≤ j.val → j.val < 72 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_72 : ∀ j : Fin 133, 72 ≤ j.val → j.val < 78 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_78 : ∀ j : Fin 133, 78 ≤ j.val → j.val < 84 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_84 : ∀ j : Fin 133, 84 ≤ j.val → j.val < 90 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_90 : ∀ j : Fin 133, 90 ≤ j.val → j.val < 96 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_96 : ∀ j : Fin 133, 96 ≤ j.val → j.val < 102 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_102 : ∀ j : Fin 133, 102 ≤ j.val → j.val < 108 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_108 : ∀ j : Fin 133, 108 ≤ j.val → j.val < 114 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_114 : ∀ j : Fin 133, 114 ≤ j.val → j.val < 120 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_120 : ∀ j : Fin 133, 120 ≤ j.val → j.val < 126 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_126 : ∀ j : Fin 133, 126 ≤ j.val → j.val < 132 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2_132 : ∀ j : Fin 133, 132 ≤ j.val → j.val < 133 → ∀ o : Fin 133,
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o := by
  decide +kernel

theorem res_eq2 (j o : Fin 133) :
    ∑ x ∈ Finset.univ.filter (fun x => form 2 x ≠ 0), form 2 x * cT x j o = res 2 j o :=
  if h0 : j.val < 6 then res_eq2_0 j (Nat.zero_le _) h0 o else
      if h1 : j.val < 12 then res_eq2_6 j (Nat.le_of_not_lt h0) h1 o else
      if h2 : j.val < 18 then res_eq2_12 j (Nat.le_of_not_lt h1) h2 o else
      if h3 : j.val < 24 then res_eq2_18 j (Nat.le_of_not_lt h2) h3 o else
      if h4 : j.val < 30 then res_eq2_24 j (Nat.le_of_not_lt h3) h4 o else
      if h5 : j.val < 36 then res_eq2_30 j (Nat.le_of_not_lt h4) h5 o else
      if h6 : j.val < 42 then res_eq2_36 j (Nat.le_of_not_lt h5) h6 o else
      if h7 : j.val < 48 then res_eq2_42 j (Nat.le_of_not_lt h6) h7 o else
      if h8 : j.val < 54 then res_eq2_48 j (Nat.le_of_not_lt h7) h8 o else
      if h9 : j.val < 60 then res_eq2_54 j (Nat.le_of_not_lt h8) h9 o else
      if h10 : j.val < 66 then res_eq2_60 j (Nat.le_of_not_lt h9) h10 o else
      if h11 : j.val < 72 then res_eq2_66 j (Nat.le_of_not_lt h10) h11 o else
      if h12 : j.val < 78 then res_eq2_72 j (Nat.le_of_not_lt h11) h12 o else
      if h13 : j.val < 84 then res_eq2_78 j (Nat.le_of_not_lt h12) h13 o else
      if h14 : j.val < 90 then res_eq2_84 j (Nat.le_of_not_lt h13) h14 o else
      if h15 : j.val < 96 then res_eq2_90 j (Nat.le_of_not_lt h14) h15 o else
      if h16 : j.val < 102 then res_eq2_96 j (Nat.le_of_not_lt h15) h16 o else
      if h17 : j.val < 108 then res_eq2_102 j (Nat.le_of_not_lt h16) h17 o else
      if h18 : j.val < 114 then res_eq2_108 j (Nat.le_of_not_lt h17) h18 o else
      if h19 : j.val < 120 then res_eq2_114 j (Nat.le_of_not_lt h18) h19 o else
      if h20 : j.val < 126 then res_eq2_120 j (Nat.le_of_not_lt h19) h20 o else
      if h21 : j.val < 132 then res_eq2_126 j (Nat.le_of_not_lt h20) h21 o else
      res_eq2_132 j (Nat.le_of_not_lt h21) j.isLt o

theorem res_eq (c : Fin 3) (j o : Fin 133) : ∑ x, form c x * cT x j o = res c j o := by
  refine (Finset.sum_filter_of_ne (p := fun x => form c x ≠ 0) (f := fun x => form c x * cT x j o)
    (fun x _ hx => left_ne_zero_of_mul hx)).symm.trans ?_
  fin_cases c
  · exact res_eq0 j o
  · exact res_eq1 j o
  · exact res_eq2 j o

/-- The row `(i, j)` of the flattening with index `133 i + j`. -/
def rows (x : Fin 399) : Fin 3 × Fin 133 :=
  (⟨x.val / 133, by have := x.isLt; omega⟩, ⟨x.val % 133, Nat.mod_lt _ (by decide)⟩)

/-- The pairs `i < j` of forms in order. -/
def pairOf (k : ℕ) : Fin 3 × Fin 3 := if k = 0 then (0, 1) else if k = 1 then (0, 2) else (1, 2)

/-- The column `(p, o)` of the flattening with index `133 p + o`. -/
def cols (z : Fin 399) : (Fin 3 × Fin 3) × Fin 133 := (pairOf (z.val / 133), ⟨z.val % 133, Nat.mod_lt _ (by decide)⟩)

/-- An entry of the Koszul flattening, read from the restricted tensor. -/
noncomputable def ent (ij : Fin 3 × Fin 133) (col : (Fin 3 × Fin 3) × Fin 133) : ℤ :=
  if col.1.1 < col.1.2 then
    (if ij.1 = col.1.1 then res col.1.2 ij.2 col.2 else 0) -
      (if ij.1 = col.1.2 then res col.1.1 ij.2 col.2 else 0)
  else 0

theorem kre_eq (ij : Fin 3 × Fin 133) (col : (Fin 3 × Fin 3) × Fin 133) :
    koszulRestrictedEntry cT form ij col = ent ij col := by
  unfold koszulRestrictedEntry ent
  simp only [res_eq]

/-- The nonzero entries of row 0 of the flattening. -/
noncomputable def aSp0 : List (ℕ × ℤ) := [(203, -4), (205, -1)]

/-- The nonzero entries of row 1 of the flattening. -/
noncomputable def aSp1 : List (ℕ × ℤ) := [(204, -4), (206, 2)]

/-- The nonzero entries of row 2 of the flattening. -/
noncomputable def aSp2 : List (ℕ × ℤ) := [(203, 2), (205, 2), (206, 2)]

/-- The nonzero entries of row 3 of the flattening. -/
noncomputable def aSp3 : List (ℕ × ℤ) := [(204, 2), (205, -1), (206, -4), (207, -3)]

/-- The nonzero entries of row 4 of the flattening. -/
noncomputable def aSp4 : List (ℕ × ℤ) := [(206, 2), (207, 6), (208, -1)]

/-- The nonzero entries of row 5 of the flattening. -/
noncomputable def aSp5 : List (ℕ × ℤ) := [(207, -3), (208, 2), (209, -3)]

/-- The nonzero entries of row 6 of the flattening. -/
noncomputable def aSp6 : List (ℕ × ℤ) := [(208, -1), (209, 6)]

/-- The nonzero entries of row 7 of the flattening. -/
noncomputable def aSp7 : List (ℕ × ℤ) := [(7, -4), (133, 2)]

/-- The nonzero entries of row 8 of the flattening. -/
noncomputable def aSp8 : List (ℕ × ℤ) := [(8, 1), (134, 2)]

/-- The nonzero entries of row 9 of the flattening. -/
noncomputable def aSp9 : List (ℕ × ℤ) := [(9, 2), (135, -1)]

/-- The nonzero entries of row 10 of the flattening. -/
noncomputable def aSp10 : List (ℕ × ℤ) := [(10, 1), (136, 2)]

/-- The nonzero entries of row 11 of the flattening. -/
noncomputable def aSp11 : List (ℕ × ℤ) := [(11, -4), (137, -3)]

/-- The nonzero entries of row 12 of the flattening. -/
noncomputable def aSp12 : List (ℕ × ℤ) := [(12, 2), (138, -1)]

/-- The nonzero entries of row 13 of the flattening. -/
noncomputable def aSp13 : List (ℕ × ℤ) := [(13, 3), (139, -3)]

/-- The nonzero entries of row 14 of the flattening. -/
noncomputable def aSp14 : List (ℕ × ℤ) := [(14, -2), (140, -1), (142, -2)]

/-- The nonzero entries of row 15 of the flattening. -/
noncomputable def aSp15 : List (ℕ × ℤ) := [(15, 2), (141, 2), (143, -2)]

/-- The nonzero entries of row 16 of the flattening. -/
noncomputable def aSp16 : List (ℕ × ℤ) := [(16, 3), (142, 2), (143, 1)]

/-- The nonzero entries of row 17 of the flattening. -/
noncomputable def aSp17 : List (ℕ × ℤ) := [(17, -3), (143, -3), (144, -2)]

/-- The nonzero entries of row 18 of the flattening. -/
noncomputable def aSp18 : List (ℕ × ℤ) := [(18, -2), (144, -1), (145, 3)]

/-- The nonzero entries of row 19 of the flattening. -/
noncomputable def aSp19 : List (ℕ × ℤ) := [(19, 5), (145, -3), (146, 1)]

/-- The nonzero entries of row 20 of the flattening. -/
noncomputable def aSp20 : List (ℕ × ℤ) := [(20, -1), (147, 2), (149, -2)]

/-- The nonzero entries of row 21 of the flattening. -/
noncomputable def aSp21 : List (ℕ × ℤ) := [(21, 4), (148, 1), (149, -2)]

/-- The nonzero entries of row 22 of the flattening. -/
noncomputable def aSp22 : List (ℕ × ℤ) := [(22, -2), (148, -3), (150, -2)]

/-- The nonzero entries of row 23 of the flattening. -/
noncomputable def aSp23 : List (ℕ × ℤ) := [(23, -1), (149, -3), (150, 1)]

/-- The nonzero entries of row 24 of the flattening. -/
noncomputable def aSp24 : List (ℕ × ℤ) := [(24, -1), (150, -1), (151, -2)]

/-- The nonzero entries of row 25 of the flattening. -/
noncomputable def aSp25 : List (ℕ × ℤ) := [(25, 1), (151, -3), (152, 3)]

/-- The nonzero entries of row 26 of the flattening. -/
noncomputable def aSp26 : List (ℕ × ℤ) := [(153, -2), (154, -2)]

/-- The nonzero entries of row 27 of the flattening. -/
noncomputable def aSp27 : List (ℕ × ℤ) := [(27, -5), (153, -3), (156, -2)]

/-- The nonzero entries of row 28 of the flattening. -/
noncomputable def aSp28 : List (ℕ × ℤ) := [(154, -3), (155, 1), (156, -2)]

/-- The nonzero entries of row 29 of the flattening. -/
noncomputable def aSp29 : List (ℕ × ℤ) := [(155, -1), (157, -2)]

/-- The nonzero entries of row 30 of the flattening. -/
noncomputable def aSp30 : List (ℕ × ℤ) := [(30, 1), (156, -1), (157, 1)]

/-- The nonzero entries of row 31 of the flattening. -/
noncomputable def aSp31 : List (ℕ × ℤ) := [(31, 2), (157, -3), (158, -2)]

/-- The nonzero entries of row 32 of the flattening. -/
noncomputable def aSp32 : List (ℕ × ℤ) := [(32, -4), (159, -3), (160, -2), (161, -2)]

/-- The nonzero entries of row 33 of the flattening. -/
noncomputable def aSp33 : List (ℕ × ℤ) := [(33, -3), (160, -1), (163, -2)]

/-- The nonzero entries of row 34 of the flattening. -/
noncomputable def aSp34 : List (ℕ × ℤ) := [(34, 1), (161, -2)]

/-- The nonzero entries of row 35 of the flattening. -/
noncomputable def aSp35 : List (ℕ × ℤ) := [(35, 2), (161, -1), (162, 1), (163, -2)]

/-- The nonzero entries of row 36 of the flattening. -/
noncomputable def aSp36 : List (ℕ × ℤ) := [(36, 3), (162, -3), (164, -2)]

/-- The nonzero entries of row 37 of the flattening. -/
noncomputable def aSp37 : List (ℕ × ℤ) := [(37, 4), (163, -3), (164, 1)]

/-- The nonzero entries of row 38 of the flattening. -/
noncomputable def aSp38 : List (ℕ × ℤ) := [(38, -3), (165, -2), (167, -2)]

/-- The nonzero entries of row 39 of the flattening. -/
noncomputable def aSp39 : List (ℕ × ℤ) := [(39, -2), (165, -1), (166, -2), (168, -2)]

/-- The nonzero entries of row 40 of the flattening. -/
noncomputable def aSp40 : List (ℕ × ℤ) := [(166, -3), (170, -2)]

/-- The nonzero entries of row 41 of the flattening. -/
noncomputable def aSp41 : List (ℕ × ℤ) := [(41, 3), (167, -1), (168, -2)]

/-- The nonzero entries of row 42 of the flattening. -/
noncomputable def aSp42 : List (ℕ × ℤ) := [(42, 5), (168, -3), (169, 1), (170, -2)]

/-- The nonzero entries of row 43 of the flattening. -/
noncomputable def aSp43 : List (ℕ × ℤ) := [(43, -1), (171, 1)]

/-- The nonzero entries of row 44 of the flattening. -/
noncomputable def aSp44 : List (ℕ × ℤ) := [(44, -1), (171, -1), (172, -2), (174, -2)]

/-- The nonzero entries of row 45 of the flattening. -/
noncomputable def aSp45 : List (ℕ × ℤ) := [(45, 1), (172, -3), (173, -2), (175, -2)]

/-- The nonzero entries of row 46 of the flattening. -/
noncomputable def aSp46 : List (ℕ × ℤ) := [(46, -1), (174, 3)]

/-- The nonzero entries of row 47 of the flattening. -/
noncomputable def aSp47 : List (ℕ × ℤ) := [(47, 6), (174, -3), (175, -2)]

/-- The nonzero entries of row 48 of the flattening. -/
noncomputable def aSp48 : List (ℕ × ℤ) := [(48, 1), (176, -1), (177, 1)]

/-- The nonzero entries of row 49 of the flattening. -/
noncomputable def aSp49 : List (ℕ × ℤ) := [(49, -5), (177, 3), (179, -2)]

/-- The nonzero entries of row 50 of the flattening. -/
noncomputable def aSp50 : List (ℕ × ℤ) := [(50, 2), (177, -3), (178, -2), (180, -2)]

/-- The nonzero entries of row 51 of the flattening. -/
noncomputable def aSp51 : List (ℕ × ℤ) := [(51, 2), (179, -3), (180, 3)]

/-- The nonzero entries of row 52 of the flattening. -/
noncomputable def aSp52 : List (ℕ × ℤ) := [(52, -3), (181, 3), (182, 1)]

/-- The nonzero entries of row 53 of the flattening. -/
noncomputable def aSp53 : List (ℕ × ℤ) := [(53, 4), (181, -3), (183, 1)]

/-- The nonzero entries of row 54 of the flattening. -/
noncomputable def aSp54 : List (ℕ × ℤ) := [(54, -2), (182, -3), (183, 3), (184, -2)]

/-- The nonzero entries of row 55 of the flattening. -/
noncomputable def aSp55 : List (ℕ × ℤ) := [(55, 4), (184, 1)]

/-- The nonzero entries of row 56 of the flattening. -/
noncomputable def aSp56 : List (ℕ × ℤ) := [(56, -2), (185, -2)]

/-- The nonzero entries of row 57 of the flattening. -/
noncomputable def aSp57 : List (ℕ × ℤ) := [(185, -3), (186, 3), (187, 1)]

/-- The nonzero entries of row 58 of the flattening. -/
noncomputable def aSp58 : List (ℕ × ℤ) := [(187, 1), (188, -2)]

/-- The nonzero entries of row 59 of the flattening. -/
noncomputable def aSp59 : List (ℕ × ℤ) := [(59, -1), (189, -2)]

/-- The nonzero entries of row 60 of the flattening. -/
noncomputable def aSp60 : List (ℕ × ℤ) := [(60, 1), (189, -3), (190, -2)]

/-- The nonzero entries of row 61 of the flattening. -/
noncomputable def aSp61 : List (ℕ × ℤ) := [(61, 2), (190, 1), (191, 1)]

/-- The nonzero entries of row 62 of the flattening. -/
noncomputable def aSp62 : List (ℕ × ℤ) := [(62, 2), (192, -3), (193, -2)]

/-- The nonzero entries of row 63 of the flattening. -/
noncomputable def aSp63 : List (ℕ × ℤ) := [(63, 3), (193, 1), (194, -2)]

/-- The nonzero entries of row 64 of the flattening. -/
noncomputable def aSp64 : List (ℕ × ℤ) := [(64, 4), (195, 1), (196, -2)]

/-- The nonzero entries of row 65 of the flattening. -/
noncomputable def aSp65 : List (ℕ × ℤ) := [(65, -1), (196, 3)]

/-- The nonzero entries of row 66 of the flattening. -/
noncomputable def aSp66 : List (ℕ × ℤ) := [(197, 3), (198, -2)]

/-- The nonzero entries of row 67 of the flattening. -/
noncomputable def aSp67 : List (ℕ × ℤ) := [(67, 1), (199, -2)]

/-- The nonzero entries of row 68 of the flattening. -/
noncomputable def aSp68 : List (ℕ × ℤ) := [(68, 3), (200, 1)]

/-- The nonzero entries of row 69 of the flattening. -/
noncomputable def aSp69 : List (ℕ × ℤ) := [(69, -1), (201, -2)]

/-- The nonzero entries of row 70 of the flattening. -/
noncomputable def aSp70 : List (ℕ × ℤ) := [(70, 4), (210, 1)]

/-- The nonzero entries of row 71 of the flattening. -/
noncomputable def aSp71 : List (ℕ × ℤ) := [(71, -1), (211, -2)]

/-- The nonzero entries of row 72 of the flattening. -/
noncomputable def aSp72 : List (ℕ × ℤ) := [(72, -2), (210, 2), (212, -2)]

/-- The nonzero entries of row 73 of the flattening. -/
noncomputable def aSp73 : List (ℕ × ℤ) := [(73, -1), (211, 2), (212, -1), (213, 3)]

/-- The nonzero entries of row 74 of the flattening. -/
noncomputable def aSp74 : List (ℕ × ℤ) := [(74, 4), (213, 2), (214, 1)]

/-- The nonzero entries of row 75 of the flattening. -/
noncomputable def aSp75 : List (ℕ × ℤ) := [(75, -2), (214, -3), (215, 3)]

/-- The nonzero entries of row 76 of the flattening. -/
noncomputable def aSp76 : List (ℕ × ℤ) := [(76, -3), (215, -1)]

/-- The nonzero entries of row 77 of the flattening. -/
noncomputable def aSp77 : List (ℕ × ℤ) := [(77, 2), (216, -2)]

/-- The nonzero entries of row 78 of the flattening. -/
noncomputable def aSp78 : List (ℕ × ℤ) := [(78, -2), (217, -1), (218, 3)]

/-- The nonzero entries of row 79 of the flattening. -/
noncomputable def aSp79 : List (ℕ × ℤ) := [(79, -3), (216, 2), (217, 2), (219, 3)]

/-- The nonzero entries of row 80 of the flattening. -/
noncomputable def aSp80 : List (ℕ × ℤ) := [(80, 3), (218, 2), (219, -1), (220, 1)]

/-- The nonzero entries of row 81 of the flattening. -/
noncomputable def aSp81 : List (ℕ × ℤ) := [(81, 2), (220, 2), (221, 3)]

/-- The nonzero entries of row 82 of the flattening. -/
noncomputable def aSp82 : List (ℕ × ℤ) := [(82, -5), (221, -3)]

/-- The nonzero entries of row 83 of the flattening. -/
noncomputable def aSp83 : List (ℕ × ℤ) := [(83, 1), (222, 2), (223, 3)]

/-- The nonzero entries of row 84 of the flattening. -/
noncomputable def aSp84 : List (ℕ × ℤ) := [(84, -4), (222, 2), (224, 3)]

/-- The nonzero entries of row 85 of the flattening. -/
noncomputable def aSp85 : List (ℕ × ℤ) := [(85, 2), (224, -1), (225, 1)]

/-- The nonzero entries of row 86 of the flattening. -/
noncomputable def aSp86 : List (ℕ × ℤ) := [(86, 1), (223, 2), (224, 2), (226, 1)]

/-- The nonzero entries of row 87 of the flattening. -/
noncomputable def aSp87 : List (ℕ × ℤ) := [(87, 1), (225, 2), (226, -1), (227, 3)]

/-- The nonzero entries of row 88 of the flattening. -/
noncomputable def aSp88 : List (ℕ × ℤ) := [(88, -1), (227, 2)]

/-- The nonzero entries of row 89 of the flattening. -/
noncomputable def aSp89 : List (ℕ × ℤ) := [(228, 3)]

/-- The nonzero entries of row 90 of the flattening. -/
noncomputable def aSp90 : List (ℕ × ℤ) := [(90, 5), (228, 2), (229, 1)]

/-- The nonzero entries of row 91 of the flattening. -/
noncomputable def aSp91 : List (ℕ × ℤ) := [(228, 2), (230, 2), (231, 1)]

/-- The nonzero entries of row 92 of the flattening. -/
noncomputable def aSp92 : List (ℕ × ℤ) := [(231, -1), (232, 3)]

/-- The nonzero entries of row 93 of the flattening. -/
noncomputable def aSp93 : List (ℕ × ℤ) := [(93, -1), (229, 2), (231, 2), (233, 3)]

/-- The nonzero entries of row 94 of the flattening. -/
noncomputable def aSp94 : List (ℕ × ℤ) := [(94, -2), (232, 2), (233, -1)]

/-- The nonzero entries of row 95 of the flattening. -/
noncomputable def aSp95 : List (ℕ × ℤ) := [(95, 4), (234, 2), (235, 1)]

/-- The nonzero entries of row 96 of the flattening. -/
noncomputable def aSp96 : List (ℕ × ℤ) := [(96, 3), (235, 2), (236, 3)]

/-- The nonzero entries of row 97 of the flattening. -/
noncomputable def aSp97 : List (ℕ × ℤ) := [(97, -1), (234, 2), (237, 1)]

/-- The nonzero entries of row 98 of the flattening. -/
noncomputable def aSp98 : List (ℕ × ℤ) := [(98, -2), (235, 2), (237, 2), (238, 3)]

/-- The nonzero entries of row 99 of the flattening. -/
noncomputable def aSp99 : List (ℕ × ℤ) := [(99, -3), (238, -1)]

/-- The nonzero entries of row 100 of the flattening. -/
noncomputable def aSp100 : List (ℕ × ℤ) := [(100, -4), (236, 2), (238, 2)]

/-- The nonzero entries of row 101 of the flattening. -/
noncomputable def aSp101 : List (ℕ × ℤ) := [(101, 3), (239, -1), (240, 1)]

/-- The nonzero entries of row 102 of the flattening. -/
noncomputable def aSp102 : List (ℕ × ℤ) := [(102, 2), (240, 2), (241, 3)]

/-- The nonzero entries of row 103 of the flattening. -/
noncomputable def aSp103 : List (ℕ × ℤ) := [(241, 2)]

/-- The nonzero entries of row 104 of the flattening. -/
noncomputable def aSp104 : List (ℕ × ℤ) := [(104, -3), (240, 2), (242, -3), (243, 3)]

/-- The nonzero entries of row 105 of the flattening. -/
noncomputable def aSp105 : List (ℕ × ℤ) := [(105, -5), (241, 2), (243, 2)]

/-- The nonzero entries of row 106 of the flattening. -/
noncomputable def aSp106 : List (ℕ × ℤ) := [(106, 1), (244, 1)]

/-- The nonzero entries of row 107 of the flattening. -/
noncomputable def aSp107 : List (ℕ × ℤ) := [(107, 1), (244, -1), (245, -3), (246, 3)]

/-- The nonzero entries of row 108 of the flattening. -/
noncomputable def aSp108 : List (ℕ × ℤ) := [(108, -1), (246, 2)]

/-- The nonzero entries of row 109 of the flattening. -/
noncomputable def aSp109 : List (ℕ × ℤ) := [(109, 1), (245, 2), (247, 3)]

/-- The nonzero entries of row 110 of the flattening. -/
noncomputable def aSp110 : List (ℕ × ℤ) := [(110, -6), (246, 2), (247, -3)]

/-- The nonzero entries of row 111 of the flattening. -/
noncomputable def aSp111 : List (ℕ × ℤ) := [(111, -1), (248, -3), (249, 3)]

/-- The nonzero entries of row 112 of the flattening. -/
noncomputable def aSp112 : List (ℕ × ℤ) := [(112, 5), (248, -1), (250, 3)]

/-- The nonzero entries of row 113 of the flattening. -/
noncomputable def aSp113 : List (ℕ × ℤ) := [(113, -2), (249, -1), (250, -3)]

/-- The nonzero entries of row 114 of the flattening. -/
noncomputable def aSp114 : List (ℕ × ℤ) := [(114, -2), (250, 2), (251, -1)]

/-- The nonzero entries of row 115 of the flattening. -/
noncomputable def aSp115 : List (ℕ × ℤ) := [(115, 3), (252, 2), (253, 3)]

/-- The nonzero entries of row 116 of the flattening. -/
noncomputable def aSp116 : List (ℕ × ℤ) := [(116, -4), (253, -3)]

/-- The nonzero entries of row 117 of the flattening. -/
noncomputable def aSp117 : List (ℕ × ℤ) := [(117, 2), (253, -1), (254, -1)]

/-- The nonzero entries of row 118 of the flattening. -/
noncomputable def aSp118 : List (ℕ × ℤ) := [(118, -4), (254, 2)]

/-- The nonzero entries of row 119 of the flattening. -/
noncomputable def aSp119 : List (ℕ × ℤ) := [(119, 2), (255, 2), (256, 3)]

/-- The nonzero entries of row 120 of the flattening. -/
noncomputable def aSp120 : List (ℕ × ℤ) := [(256, 2), (257, -1)]

/-- The nonzero entries of row 121 of the flattening. -/
noncomputable def aSp121 : List (ℕ × ℤ) := [(257, -1)]

/-- The nonzero entries of row 122 of the flattening. -/
noncomputable def aSp122 : List (ℕ × ℤ) := [(122, 1), (258, 3)]

/-- The nonzero entries of row 123 of the flattening. -/
noncomputable def aSp123 : List (ℕ × ℤ) := [(123, -1), (258, 2), (259, -1)]

/-- The nonzero entries of row 124 of the flattening. -/
noncomputable def aSp124 : List (ℕ × ℤ) := [(124, -2), (259, 2)]

/-- The nonzero entries of row 125 of the flattening. -/
noncomputable def aSp125 : List (ℕ × ℤ) := [(125, -2), (260, -1)]

/-- The nonzero entries of row 126 of the flattening. -/
noncomputable def aSp126 : List (ℕ × ℤ) := [(126, -3), (260, 2), (261, -3)]

/-- The nonzero entries of row 127 of the flattening. -/
noncomputable def aSp127 : List (ℕ × ℤ) := [(127, -4), (262, -3)]

/-- The nonzero entries of row 128 of the flattening. -/
noncomputable def aSp128 : List (ℕ × ℤ) := [(128, 1), (262, 2)]

/-- The nonzero entries of row 129 of the flattening. -/
noncomputable def aSp129 : List (ℕ × ℤ) := [(263, 2)]

/-- The nonzero entries of row 130 of the flattening. -/
noncomputable def aSp130 : List (ℕ × ℤ) := [(130, -1), (264, -1)]

/-- The nonzero entries of row 131 of the flattening. -/
noncomputable def aSp131 : List (ℕ × ℤ) := [(131, -3), (265, 2)]

/-- The nonzero entries of row 132 of the flattening. -/
noncomputable def aSp132 : List (ℕ × ℤ) := [(132, 1)]

/-- The nonzero entries of row 133 of the flattening. -/
noncomputable def aSp133 : List (ℕ × ℤ) := [(7, 4), (9, -2), (336, -4), (338, -1)]

/-- The nonzero entries of row 134 of the flattening. -/
noncomputable def aSp134 : List (ℕ × ℤ) := [(8, 4), (10, 1), (337, -4), (339, 2)]

/-- The nonzero entries of row 135 of the flattening. -/
noncomputable def aSp135 : List (ℕ × ℤ) := [(7, -2), (9, 4), (10, 1), (336, 2), (338, 2), (339, 2)]

/-- The nonzero entries of row 136 of the flattening. -/
noncomputable def aSp136 : List (ℕ × ℤ) := [(8, -2), (9, -2), (10, -2), (11, -3), (337, 2), (338, -1), (339, -4), (340, -3)]

/-- The nonzero entries of row 137 of the flattening. -/
noncomputable def aSp137 : List (ℕ × ℤ) := [(10, 1), (11, 6), (12, -1), (339, 2), (340, 6), (341, -1)]

/-- The nonzero entries of row 138 of the flattening. -/
noncomputable def aSp138 : List (ℕ × ℤ) := [(11, -3), (12, 2), (13, -3), (340, -3), (341, 2), (342, -3)]

/-- The nonzero entries of row 139 of the flattening. -/
noncomputable def aSp139 : List (ℕ × ℤ) := [(12, -1), (13, 6), (341, -1), (342, 6)]

/-- The nonzero entries of row 140 of the flattening. -/
noncomputable def aSp140 : List (ℕ × ℤ) := [(14, 2), (266, 2)]

/-- The nonzero entries of row 141 of the flattening. -/
noncomputable def aSp141 : List (ℕ × ℤ) := [(15, -1), (267, 2)]

/-- The nonzero entries of row 142 of the flattening. -/
noncomputable def aSp142 : List (ℕ × ℤ) := [(14, -2), (16, -1), (268, -1)]

/-- The nonzero entries of row 143 of the flattening. -/
noncomputable def aSp143 : List (ℕ × ℤ) := [(15, -2), (16, -2), (17, 3), (269, 2)]

/-- The nonzero entries of row 144 of the flattening. -/
noncomputable def aSp144 : List (ℕ × ℤ) := [(17, 1), (18, 1), (270, -3)]

/-- The nonzero entries of row 145 of the flattening. -/
noncomputable def aSp145 : List (ℕ × ℤ) := [(18, -3), (19, 3), (271, -1)]

/-- The nonzero entries of row 146 of the flattening. -/
noncomputable def aSp146 : List (ℕ × ℤ) := [(19, -1), (272, -3)]

/-- The nonzero entries of row 147 of the flattening. -/
noncomputable def aSp147 : List (ℕ × ℤ) := [(20, -1), (273, -1), (275, -2)]

/-- The nonzero entries of row 148 of the flattening. -/
noncomputable def aSp148 : List (ℕ × ℤ) := [(21, -2), (22, 3), (274, 2), (276, -2)]

/-- The nonzero entries of row 149 of the flattening. -/
noncomputable def aSp149 : List (ℕ × ℤ) := [(20, -2), (21, -2), (23, 3), (275, 2), (276, 1)]

/-- The nonzero entries of row 150 of the flattening. -/
noncomputable def aSp150 : List (ℕ × ℤ) := [(22, -2), (23, -2), (24, 1), (276, -3), (277, -2)]

/-- The nonzero entries of row 151 of the flattening. -/
noncomputable def aSp151 : List (ℕ × ℤ) := [(24, 1), (25, 3), (277, -1), (278, 3)]

/-- The nonzero entries of row 152 of the flattening. -/
noncomputable def aSp152 : List (ℕ × ℤ) := [(25, -3), (278, -3), (279, 1)]

/-- The nonzero entries of row 153 of the flattening. -/
noncomputable def aSp153 : List (ℕ × ℤ) := [(26, -2), (27, 3), (280, 2), (282, -2)]

/-- The nonzero entries of row 154 of the flattening. -/
noncomputable def aSp154 : List (ℕ × ℤ) := [(26, -2), (28, 3), (281, 1), (282, -2)]

/-- The nonzero entries of row 155 of the flattening. -/
noncomputable def aSp155 : List (ℕ × ℤ) := [(28, -2), (29, 1), (281, -3), (283, -2)]

/-- The nonzero entries of row 156 of the flattening. -/
noncomputable def aSp156 : List (ℕ × ℤ) := [(27, -2), (28, -2), (30, 1), (282, -3), (283, 1)]

/-- The nonzero entries of row 157 of the flattening. -/
noncomputable def aSp157 : List (ℕ × ℤ) := [(29, -2), (30, -2), (31, 3), (283, -1), (284, -2)]

/-- The nonzero entries of row 158 of the flattening. -/
noncomputable def aSp158 : List (ℕ × ℤ) := [(31, 1), (284, -3), (285, 3)]

/-- The nonzero entries of row 159 of the flattening. -/
noncomputable def aSp159 : List (ℕ × ℤ) := [(32, 3), (286, -2), (287, -2)]

/-- The nonzero entries of row 160 of the flattening. -/
noncomputable def aSp160 : List (ℕ × ℤ) := [(32, -2), (33, 1), (286, -3), (289, -2)]

/-- The nonzero entries of row 161 of the flattening. -/
noncomputable def aSp161 : List (ℕ × ℤ) := [(32, -2), (34, 1), (35, 1), (287, -3), (288, 1), (289, -2)]

/-- The nonzero entries of row 162 of the flattening. -/
noncomputable def aSp162 : List (ℕ × ℤ) := [(35, -2), (36, 3), (288, -1), (290, -2)]

/-- The nonzero entries of row 163 of the flattening. -/
noncomputable def aSp163 : List (ℕ × ℤ) := [(33, -2), (35, -2), (37, 3), (289, -1), (290, 1)]

/-- The nonzero entries of row 164 of the flattening. -/
noncomputable def aSp164 : List (ℕ × ℤ) := [(36, -2), (37, -2), (290, -3), (291, -2)]

/-- The nonzero entries of row 165 of the flattening. -/
noncomputable def aSp165 : List (ℕ × ℤ) := [(38, 1), (39, 1), (292, -3), (293, -2), (294, -2)]

/-- The nonzero entries of row 166 of the flattening. -/
noncomputable def aSp166 : List (ℕ × ℤ) := [(39, -2), (40, 3), (293, -1), (296, -2)]

/-- The nonzero entries of row 167 of the flattening. -/
noncomputable def aSp167 : List (ℕ × ℤ) := [(38, -2), (41, 1), (294, -2)]

/-- The nonzero entries of row 168 of the flattening. -/
noncomputable def aSp168 : List (ℕ × ℤ) := [(39, -2), (41, 1), (42, 3), (294, -1), (295, 1), (296, -2)]

/-- The nonzero entries of row 169 of the flattening. -/
noncomputable def aSp169 : List (ℕ × ℤ) := [(42, -2), (295, -3), (297, -2)]

/-- The nonzero entries of row 170 of the flattening. -/
noncomputable def aSp170 : List (ℕ × ℤ) := [(40, -2), (42, -2), (296, -3), (297, 1)]

/-- The nonzero entries of row 171 of the flattening. -/
noncomputable def aSp171 : List (ℕ × ℤ) := [(43, -2), (44, 1), (298, -2), (300, -2)]

/-- The nonzero entries of row 172 of the flattening. -/
noncomputable def aSp172 : List (ℕ × ℤ) := [(44, 1), (45, 3), (298, -1), (299, -2), (301, -2)]

/-- The nonzero entries of row 173 of the flattening. -/
noncomputable def aSp173 : List (ℕ × ℤ) := [(45, -2), (299, -3), (303, -2)]

/-- The nonzero entries of row 174 of the flattening. -/
noncomputable def aSp174 : List (ℕ × ℤ) := [(44, -2), (46, -3), (47, 3), (300, -1), (301, -2)]

/-- The nonzero entries of row 175 of the flattening. -/
noncomputable def aSp175 : List (ℕ × ℤ) := [(45, -2), (47, 1), (301, -3), (302, 1), (303, -2)]

/-- The nonzero entries of row 176 of the flattening. -/
noncomputable def aSp176 : List (ℕ × ℤ) := [(48, 1), (304, 1)]

/-- The nonzero entries of row 177 of the flattening. -/
noncomputable def aSp177 : List (ℕ × ℤ) := [(48, -2), (49, -3), (50, 3), (304, -1), (305, -2), (307, -2)]

/-- The nonzero entries of row 178 of the flattening. -/
noncomputable def aSp178 : List (ℕ × ℤ) := [(50, 1), (305, -3), (306, -2), (308, -2)]

/-- The nonzero entries of row 179 of the flattening. -/
noncomputable def aSp179 : List (ℕ × ℤ) := [(49, -2), (51, 3), (307, 3)]

/-- The nonzero entries of row 180 of the flattening. -/
noncomputable def aSp180 : List (ℕ × ℤ) := [(50, -2), (51, -3), (307, -3), (308, -2)]

/-- The nonzero entries of row 181 of the flattening. -/
noncomputable def aSp181 : List (ℕ × ℤ) := [(52, -3), (53, 3), (309, -1), (310, 1)]

/-- The nonzero entries of row 182 of the flattening. -/
noncomputable def aSp182 : List (ℕ × ℤ) := [(52, -2), (54, 3), (310, 3), (312, -2)]

/-- The nonzero entries of row 183 of the flattening. -/
noncomputable def aSp183 : List (ℕ × ℤ) := [(53, -2), (54, -3), (310, -3), (311, -2), (313, -2)]

/-- The nonzero entries of row 184 of the flattening. -/
noncomputable def aSp184 : List (ℕ × ℤ) := [(54, -2), (55, -1), (312, -3), (313, 3)]

/-- The nonzero entries of row 185 of the flattening. -/
noncomputable def aSp185 : List (ℕ × ℤ) := [(56, 1), (57, 3), (314, 3), (315, 1)]

/-- The nonzero entries of row 186 of the flattening. -/
noncomputable def aSp186 : List (ℕ × ℤ) := [(57, -3), (314, -3), (316, 1)]

/-- The nonzero entries of row 187 of the flattening. -/
noncomputable def aSp187 : List (ℕ × ℤ) := [(57, -2), (58, -1), (315, -3), (316, 3), (317, -2)]

/-- The nonzero entries of row 188 of the flattening. -/
noncomputable def aSp188 : List (ℕ × ℤ) := [(58, -2), (317, 1)]

/-- The nonzero entries of row 189 of the flattening. -/
noncomputable def aSp189 : List (ℕ × ℤ) := [(59, -2), (60, 3), (318, -2)]

/-- The nonzero entries of row 190 of the flattening. -/
noncomputable def aSp190 : List (ℕ × ℤ) := [(60, 1), (61, -1), (318, -3), (319, 3), (320, 1)]

/-- The nonzero entries of row 191 of the flattening. -/
noncomputable def aSp191 : List (ℕ × ℤ) := [(61, -2), (320, 1), (321, -2)]

/-- The nonzero entries of row 192 of the flattening. -/
noncomputable def aSp192 : List (ℕ × ℤ) := [(62, 3), (322, -2)]

/-- The nonzero entries of row 193 of the flattening. -/
noncomputable def aSp193 : List (ℕ × ℤ) := [(62, -2), (63, -1), (322, -3), (323, -2)]

/-- The nonzero entries of row 194 of the flattening. -/
noncomputable def aSp194 : List (ℕ × ℤ) := [(63, 1), (323, 1), (324, 1)]

/-- The nonzero entries of row 195 of the flattening. -/
noncomputable def aSp195 : List (ℕ × ℤ) := [(64, -1), (325, -3), (326, -2)]

/-- The nonzero entries of row 196 of the flattening. -/
noncomputable def aSp196 : List (ℕ × ℤ) := [(64, -2), (65, -3), (326, 1), (327, -2)]

/-- The nonzero entries of row 197 of the flattening. -/
noncomputable def aSp197 : List (ℕ × ℤ) := [(66, -3), (328, 1), (329, -2)]

/-- The nonzero entries of row 198 of the flattening. -/
noncomputable def aSp198 : List (ℕ × ℤ) := [(66, -2), (329, 3)]

/-- The nonzero entries of row 199 of the flattening. -/
noncomputable def aSp199 : List (ℕ × ℤ) := [(67, 1), (330, 3), (331, -2)]

/-- The nonzero entries of row 200 of the flattening. -/
noncomputable def aSp200 : List (ℕ × ℤ) := [(68, -2), (332, -2)]

/-- The nonzero entries of row 201 of the flattening. -/
noncomputable def aSp201 : List (ℕ × ℤ) := [(69, -2), (333, 1)]

/-- The nonzero entries of row 202 of the flattening. -/
noncomputable def aSp202 : List (ℕ × ℤ) := [(334, -2)]

/-- The nonzero entries of row 203 of the flattening. -/
noncomputable def aSp203 : List (ℕ × ℤ) := [(0, -2), (343, 1)]

/-- The nonzero entries of row 204 of the flattening. -/
noncomputable def aSp204 : List (ℕ × ℤ) := [(1, -2), (344, -2)]

/-- The nonzero entries of row 205 of the flattening. -/
noncomputable def aSp205 : List (ℕ × ℤ) := [(2, -2), (343, 2), (345, -2)]

/-- The nonzero entries of row 206 of the flattening. -/
noncomputable def aSp206 : List (ℕ × ℤ) := [(3, 1), (344, 2), (345, -1), (346, 3)]

/-- The nonzero entries of row 207 of the flattening. -/
noncomputable def aSp207 : List (ℕ × ℤ) := [(4, -3), (346, 2), (347, 1)]

/-- The nonzero entries of row 208 of the flattening. -/
noncomputable def aSp208 : List (ℕ × ℤ) := [(5, -1), (347, -3), (348, 3)]

/-- The nonzero entries of row 209 of the flattening. -/
noncomputable def aSp209 : List (ℕ × ℤ) := [(6, -3), (348, -1)]

/-- The nonzero entries of row 210 of the flattening. -/
noncomputable def aSp210 : List (ℕ × ℤ) := [(70, -2), (72, 2), (349, -2)]

/-- The nonzero entries of row 211 of the flattening. -/
noncomputable def aSp211 : List (ℕ × ℤ) := [(71, 1), (73, 2), (350, -1), (351, 3)]

/-- The nonzero entries of row 212 of the flattening. -/
noncomputable def aSp212 : List (ℕ × ℤ) := [(72, 1), (73, 2), (349, 2), (350, 2), (352, 3)]

/-- The nonzero entries of row 213 of the flattening. -/
noncomputable def aSp213 : List (ℕ × ℤ) := [(73, -3), (74, -1), (351, 2), (352, -1), (353, 1)]

/-- The nonzero entries of row 214 of the flattening. -/
noncomputable def aSp214 : List (ℕ × ℤ) := [(74, -1), (75, 3), (353, 2), (354, 3)]

/-- The nonzero entries of row 215 of the flattening. -/
noncomputable def aSp215 : List (ℕ × ℤ) := [(75, -3), (76, 1), (354, -3)]

/-- The nonzero entries of row 216 of the flattening. -/
noncomputable def aSp216 : List (ℕ × ℤ) := [(77, 1), (79, 2), (355, 2), (356, 3)]

/-- The nonzero entries of row 217 of the flattening. -/
noncomputable def aSp217 : List (ℕ × ℤ) := [(78, 2), (79, 2), (355, 2), (357, 3)]

/-- The nonzero entries of row 218 of the flattening. -/
noncomputable def aSp218 : List (ℕ × ℤ) := [(78, -3), (80, 2), (357, -1), (358, 1)]

/-- The nonzero entries of row 219 of the flattening. -/
noncomputable def aSp219 : List (ℕ × ℤ) := [(79, -3), (80, 2), (356, 2), (357, 2), (359, 1)]

/-- The nonzero entries of row 220 of the flattening. -/
noncomputable def aSp220 : List (ℕ × ℤ) := [(80, -1), (81, -1), (358, 2), (359, -1), (360, 3)]

/-- The nonzero entries of row 221 of the flattening. -/
noncomputable def aSp221 : List (ℕ × ℤ) := [(81, -3), (82, 3), (360, 2)]

/-- The nonzero entries of row 222 of the flattening. -/
noncomputable def aSp222 : List (ℕ × ℤ) := [(83, 2), (84, 2), (361, 3)]

/-- The nonzero entries of row 223 of the flattening. -/
noncomputable def aSp223 : List (ℕ × ℤ) := [(83, -3), (86, 2), (361, 2), (362, 1)]

/-- The nonzero entries of row 224 of the flattening. -/
noncomputable def aSp224 : List (ℕ × ℤ) := [(84, -3), (85, 2), (86, 2), (361, 2), (363, 2), (364, 1)]

/-- The nonzero entries of row 225 of the flattening. -/
noncomputable def aSp225 : List (ℕ × ℤ) := [(85, -1), (87, 2), (364, -1), (365, 3)]

/-- The nonzero entries of row 226 of the flattening. -/
noncomputable def aSp226 : List (ℕ × ℤ) := [(86, -1), (87, 2), (362, 2), (364, 2), (366, 3)]

/-- The nonzero entries of row 227 of the flattening. -/
noncomputable def aSp227 : List (ℕ × ℤ) := [(87, -3), (88, -1), (365, 2), (366, -1)]

/-- The nonzero entries of row 228 of the flattening. -/
noncomputable def aSp228 : List (ℕ × ℤ) := [(89, -3), (90, 2), (91, 2), (367, 2), (368, 1)]

/-- The nonzero entries of row 229 of the flattening. -/
noncomputable def aSp229 : List (ℕ × ℤ) := [(90, -1), (93, 2), (368, 2), (369, 3)]

/-- The nonzero entries of row 230 of the flattening. -/
noncomputable def aSp230 : List (ℕ × ℤ) := [(91, -1), (367, 2), (370, 1)]

/-- The nonzero entries of row 231 of the flattening. -/
noncomputable def aSp231 : List (ℕ × ℤ) := [(91, -1), (92, 2), (93, 2), (368, 2), (370, 2), (371, 3)]

/-- The nonzero entries of row 232 of the flattening. -/
noncomputable def aSp232 : List (ℕ × ℤ) := [(92, -3), (94, 2), (371, -1)]

/-- The nonzero entries of row 233 of the flattening. -/
noncomputable def aSp233 : List (ℕ × ℤ) := [(93, -3), (94, 2), (369, 2), (371, 2)]

/-- The nonzero entries of row 234 of the flattening. -/
noncomputable def aSp234 : List (ℕ × ℤ) := [(95, -1), (97, 2), (372, -1), (373, 1)]

/-- The nonzero entries of row 235 of the flattening. -/
noncomputable def aSp235 : List (ℕ × ℤ) := [(95, -1), (96, 2), (98, 2), (373, 2), (374, 3)]

/-- The nonzero entries of row 236 of the flattening. -/
noncomputable def aSp236 : List (ℕ × ℤ) := [(96, -3), (100, 2), (374, 2)]

/-- The nonzero entries of row 237 of the flattening. -/
noncomputable def aSp237 : List (ℕ × ℤ) := [(97, -1), (98, -1), (373, 2), (375, -3), (376, 3)]

/-- The nonzero entries of row 238 of the flattening. -/
noncomputable def aSp238 : List (ℕ × ℤ) := [(98, -3), (99, 2), (100, 2), (374, 2), (376, 2)]

/-- The nonzero entries of row 239 of the flattening. -/
noncomputable def aSp239 : List (ℕ × ℤ) := [(101, 2), (377, 1)]

/-- The nonzero entries of row 240 of the flattening. -/
noncomputable def aSp240 : List (ℕ × ℤ) := [(101, -1), (102, -1), (104, 2), (377, -1), (378, -3), (379, 3)]

/-- The nonzero entries of row 241 of the flattening. -/
noncomputable def aSp241 : List (ℕ × ℤ) := [(102, -3), (103, 2), (105, 2), (379, 2)]

/-- The nonzero entries of row 242 of the flattening. -/
noncomputable def aSp242 : List (ℕ × ℤ) := [(104, 3), (378, 2), (380, 3)]

/-- The nonzero entries of row 243 of the flattening. -/
noncomputable def aSp243 : List (ℕ × ℤ) := [(104, -3), (105, -1), (379, 2), (380, -3)]

/-- The nonzero entries of row 244 of the flattening. -/
noncomputable def aSp244 : List (ℕ × ℤ) := [(106, -1), (107, 2), (381, -3), (382, 3)]

/-- The nonzero entries of row 245 of the flattening. -/
noncomputable def aSp245 : List (ℕ × ℤ) := [(107, 3), (109, 2), (381, -1), (383, 3)]

/-- The nonzero entries of row 246 of the flattening. -/
noncomputable def aSp246 : List (ℕ × ℤ) := [(107, -3), (108, -1), (110, 2), (382, -1), (383, -3)]

/-- The nonzero entries of row 247 of the flattening. -/
noncomputable def aSp247 : List (ℕ × ℤ) := [(109, -3), (110, 3), (383, 2), (384, -1)]

/-- The nonzero entries of row 248 of the flattening. -/
noncomputable def aSp248 : List (ℕ × ℤ) := [(111, 3), (112, 2), (385, 2), (386, 3)]

/-- The nonzero entries of row 249 of the flattening. -/
noncomputable def aSp249 : List (ℕ × ℤ) := [(111, -3), (113, 2), (386, -3)]

/-- The nonzero entries of row 250 of the flattening. -/
noncomputable def aSp250 : List (ℕ × ℤ) := [(112, -3), (113, 3), (114, 2), (386, -1), (387, -1)]

/-- The nonzero entries of row 251 of the flattening. -/
noncomputable def aSp251 : List (ℕ × ℤ) := [(114, 1), (387, 2)]

/-- The nonzero entries of row 252 of the flattening. -/
noncomputable def aSp252 : List (ℕ × ℤ) := [(115, -1), (388, 2), (389, 3)]

/-- The nonzero entries of row 253 of the flattening. -/
noncomputable def aSp253 : List (ℕ × ℤ) := [(115, -3), (116, 3), (117, 2), (389, 2), (390, -1)]

/-- The nonzero entries of row 254 of the flattening. -/
noncomputable def aSp254 : List (ℕ × ℤ) := [(117, 1), (118, 2), (390, -1)]

/-- The nonzero entries of row 255 of the flattening. -/
noncomputable def aSp255 : List (ℕ × ℤ) := [(119, 2), (391, 3)]

/-- The nonzero entries of row 256 of the flattening. -/
noncomputable def aSp256 : List (ℕ × ℤ) := [(119, -3), (120, -1), (391, 2), (392, -1)]

/-- The nonzero entries of row 257 of the flattening. -/
noncomputable def aSp257 : List (ℕ × ℤ) := [(120, 1), (121, 2), (392, 2)]

/-- The nonzero entries of row 258 of the flattening. -/
noncomputable def aSp258 : List (ℕ × ℤ) := [(122, -3), (123, 2), (393, -1)]

/-- The nonzero entries of row 259 of the flattening. -/
noncomputable def aSp259 : List (ℕ × ℤ) := [(123, 1), (124, -1), (393, 2), (394, -3)]

/-- The nonzero entries of row 260 of the flattening. -/
noncomputable def aSp260 : List (ℕ × ℤ) := [(125, 1), (126, 2), (395, -3)]

/-- The nonzero entries of row 261 of the flattening. -/
noncomputable def aSp261 : List (ℕ × ℤ) := [(126, 3), (395, 2)]

/-- The nonzero entries of row 262 of the flattening. -/
noncomputable def aSp262 : List (ℕ × ℤ) := [(127, 3), (128, 2), (396, 2)]

/-- The nonzero entries of row 263 of the flattening. -/
noncomputable def aSp263 : List (ℕ × ℤ) := [(129, -1), (397, -1)]

/-- The nonzero entries of row 264 of the flattening. -/
noncomputable def aSp264 : List (ℕ × ℤ) := [(130, 2), (398, 2)]

/-- The nonzero entries of row 265 of the flattening. -/
noncomputable def aSp265 : List (ℕ × ℤ) := [(131, 2)]

/-- The nonzero entries of row 266 of the flattening. -/
noncomputable def aSp266 : List (ℕ × ℤ) := [(140, 4), (142, -2)]

/-- The nonzero entries of row 267 of the flattening. -/
noncomputable def aSp267 : List (ℕ × ℤ) := [(141, 4), (143, 1)]

/-- The nonzero entries of row 268 of the flattening. -/
noncomputable def aSp268 : List (ℕ × ℤ) := [(140, -2), (142, 4), (143, 1)]

/-- The nonzero entries of row 269 of the flattening. -/
noncomputable def aSp269 : List (ℕ × ℤ) := [(141, -2), (142, -2), (143, -2), (144, -3)]

/-- The nonzero entries of row 270 of the flattening. -/
noncomputable def aSp270 : List (ℕ × ℤ) := [(143, 1), (144, 6), (145, -1)]

/-- The nonzero entries of row 271 of the flattening. -/
noncomputable def aSp271 : List (ℕ × ℤ) := [(144, -3), (145, 2), (146, -3)]

/-- The nonzero entries of row 272 of the flattening. -/
noncomputable def aSp272 : List (ℕ × ℤ) := [(145, -1), (146, 6)]

/-- The nonzero entries of row 273 of the flattening. -/
noncomputable def aSp273 : List (ℕ × ℤ) := [(147, 2), (273, 4)]

/-- The nonzero entries of row 274 of the flattening. -/
noncomputable def aSp274 : List (ℕ × ℤ) := [(148, -1), (274, -1)]

/-- The nonzero entries of row 275 of the flattening. -/
noncomputable def aSp275 : List (ℕ × ℤ) := [(147, -2), (149, -1), (275, -2)]

/-- The nonzero entries of row 276 of the flattening. -/
noncomputable def aSp276 : List (ℕ × ℤ) := [(148, -2), (149, -2), (150, 3), (276, -1)]

/-- The nonzero entries of row 277 of the flattening. -/
noncomputable def aSp277 : List (ℕ × ℤ) := [(150, 1), (151, 1), (277, 4)]

/-- The nonzero entries of row 278 of the flattening. -/
noncomputable def aSp278 : List (ℕ × ℤ) := [(151, -3), (152, 3), (278, -2)]

/-- The nonzero entries of row 279 of the flattening. -/
noncomputable def aSp279 : List (ℕ × ℤ) := [(152, -1), (279, -3)]

/-- The nonzero entries of row 280 of the flattening. -/
noncomputable def aSp280 : List (ℕ × ℤ) := [(153, -1), (280, 2)]

/-- The nonzero entries of row 281 of the flattening. -/
noncomputable def aSp281 : List (ℕ × ℤ) := [(154, -2), (155, 3), (281, -2)]

/-- The nonzero entries of row 282 of the flattening. -/
noncomputable def aSp282 : List (ℕ × ℤ) := [(153, -2), (154, -2), (156, 3), (282, -3)]

/-- The nonzero entries of row 283 of the flattening. -/
noncomputable def aSp283 : List (ℕ × ℤ) := [(155, -2), (156, -2), (157, 1), (283, 3)]

/-- The nonzero entries of row 284 of the flattening. -/
noncomputable def aSp284 : List (ℕ × ℤ) := [(157, 1), (158, 3), (284, 2)]

/-- The nonzero entries of row 285 of the flattening. -/
noncomputable def aSp285 : List (ℕ × ℤ) := [(158, -3), (285, -5)]

/-- The nonzero entries of row 286 of the flattening. -/
noncomputable def aSp286 : List (ℕ × ℤ) := [(159, -2), (160, 3), (286, 1)]

/-- The nonzero entries of row 287 of the flattening. -/
noncomputable def aSp287 : List (ℕ × ℤ) := [(159, -2), (161, 3), (287, -4)]

/-- The nonzero entries of row 288 of the flattening. -/
noncomputable def aSp288 : List (ℕ × ℤ) := [(161, -2), (162, 1), (288, 2)]

/-- The nonzero entries of row 289 of the flattening. -/
noncomputable def aSp289 : List (ℕ × ℤ) := [(160, -2), (161, -2), (163, 1), (289, 1)]

/-- The nonzero entries of row 290 of the flattening. -/
noncomputable def aSp290 : List (ℕ × ℤ) := [(162, -2), (163, -2), (164, 3), (290, 1)]

/-- The nonzero entries of row 291 of the flattening. -/
noncomputable def aSp291 : List (ℕ × ℤ) := [(164, 1), (291, -1)]

/-- The nonzero entries of row 292 of the flattening. -/
noncomputable def aSp292 : List (ℕ × ℤ) := [(165, 3)]

/-- The nonzero entries of row 293 of the flattening. -/
noncomputable def aSp293 : List (ℕ × ℤ) := [(165, -2), (166, 1), (293, 5)]

/-- The nonzero entries of row 294 of the flattening. -/
noncomputable def aSp294 : List (ℕ × ℤ) := [(165, -2), (167, 1), (168, 1)]

/-- The nonzero entries of row 295 of the flattening. -/
noncomputable def aSp295 : List (ℕ × ℤ) := [(168, -2), (169, 3)]

/-- The nonzero entries of row 296 of the flattening. -/
noncomputable def aSp296 : List (ℕ × ℤ) := [(166, -2), (168, -2), (170, 3), (296, -1)]

/-- The nonzero entries of row 297 of the flattening. -/
noncomputable def aSp297 : List (ℕ × ℤ) := [(169, -2), (170, -2), (297, -2)]

/-- The nonzero entries of row 298 of the flattening. -/
noncomputable def aSp298 : List (ℕ × ℤ) := [(171, 1), (172, 1), (298, 4)]

/-- The nonzero entries of row 299 of the flattening. -/
noncomputable def aSp299 : List (ℕ × ℤ) := [(172, -2), (173, 3), (299, 3)]

/-- The nonzero entries of row 300 of the flattening. -/
noncomputable def aSp300 : List (ℕ × ℤ) := [(171, -2), (174, 1), (300, -1)]

/-- The nonzero entries of row 301 of the flattening. -/
noncomputable def aSp301 : List (ℕ × ℤ) := [(172, -2), (174, 1), (175, 3), (301, -2)]

/-- The nonzero entries of row 302 of the flattening. -/
noncomputable def aSp302 : List (ℕ × ℤ) := [(175, -2), (302, -3)]

/-- The nonzero entries of row 303 of the flattening. -/
noncomputable def aSp303 : List (ℕ × ℤ) := [(173, -2), (175, -2), (303, -4)]

/-- The nonzero entries of row 304 of the flattening. -/
noncomputable def aSp304 : List (ℕ × ℤ) := [(176, -2), (177, 1), (304, 3)]

/-- The nonzero entries of row 305 of the flattening. -/
noncomputable def aSp305 : List (ℕ × ℤ) := [(177, 1), (178, 3), (305, 2)]

/-- The nonzero entries of row 306 of the flattening. -/
noncomputable def aSp306 : List (ℕ × ℤ) := [(178, -2)]

/-- The nonzero entries of row 307 of the flattening. -/
noncomputable def aSp307 : List (ℕ × ℤ) := [(177, -2), (179, -3), (180, 3), (307, -3)]

/-- The nonzero entries of row 308 of the flattening. -/
noncomputable def aSp308 : List (ℕ × ℤ) := [(178, -2), (180, 1), (308, -5)]

/-- The nonzero entries of row 309 of the flattening. -/
noncomputable def aSp309 : List (ℕ × ℤ) := [(181, 1), (309, 1)]

/-- The nonzero entries of row 310 of the flattening. -/
noncomputable def aSp310 : List (ℕ × ℤ) := [(181, -2), (182, -3), (183, 3), (310, 1)]

/-- The nonzero entries of row 311 of the flattening. -/
noncomputable def aSp311 : List (ℕ × ℤ) := [(183, 1), (311, -1)]

/-- The nonzero entries of row 312 of the flattening. -/
noncomputable def aSp312 : List (ℕ × ℤ) := [(182, -2), (184, 3), (312, 1)]

/-- The nonzero entries of row 313 of the flattening. -/
noncomputable def aSp313 : List (ℕ × ℤ) := [(183, -2), (184, -3), (313, -6)]

/-- The nonzero entries of row 314 of the flattening. -/
noncomputable def aSp314 : List (ℕ × ℤ) := [(185, -3), (186, 3), (314, -1)]

/-- The nonzero entries of row 315 of the flattening. -/
noncomputable def aSp315 : List (ℕ × ℤ) := [(185, -2), (187, 3), (315, 5)]

/-- The nonzero entries of row 316 of the flattening. -/
noncomputable def aSp316 : List (ℕ × ℤ) := [(186, -2), (187, -3), (316, -2)]

/-- The nonzero entries of row 317 of the flattening. -/
noncomputable def aSp317 : List (ℕ × ℤ) := [(187, -2), (188, -1), (317, -2)]

/-- The nonzero entries of row 318 of the flattening. -/
noncomputable def aSp318 : List (ℕ × ℤ) := [(189, 1), (190, 3), (318, 3)]

/-- The nonzero entries of row 319 of the flattening. -/
noncomputable def aSp319 : List (ℕ × ℤ) := [(190, -3), (319, -4)]

/-- The nonzero entries of row 320 of the flattening. -/
noncomputable def aSp320 : List (ℕ × ℤ) := [(190, -2), (191, -1), (320, 2)]

/-- The nonzero entries of row 321 of the flattening. -/
noncomputable def aSp321 : List (ℕ × ℤ) := [(191, -2), (321, -4)]

/-- The nonzero entries of row 322 of the flattening. -/
noncomputable def aSp322 : List (ℕ × ℤ) := [(192, -2), (193, 3), (322, 2)]

/-- The nonzero entries of row 323 of the flattening. -/
noncomputable def aSp323 : List (ℕ × ℤ) := [(193, 1), (194, -1)]

/-- The nonzero entries of row 324 of the flattening. -/
noncomputable def aSp324 : List (ℕ × ℤ) := [(194, -2)]

/-- The nonzero entries of row 325 of the flattening. -/
noncomputable def aSp325 : List (ℕ × ℤ) := [(195, 3), (325, 1)]

/-- The nonzero entries of row 326 of the flattening. -/
noncomputable def aSp326 : List (ℕ × ℤ) := [(195, -2), (196, -1), (326, -1)]

/-- The nonzero entries of row 327 of the flattening. -/
noncomputable def aSp327 : List (ℕ × ℤ) := [(196, 1), (327, -2)]

/-- The nonzero entries of row 328 of the flattening. -/
noncomputable def aSp328 : List (ℕ × ℤ) := [(197, -1), (328, -2)]

/-- The nonzero entries of row 329 of the flattening. -/
noncomputable def aSp329 : List (ℕ × ℤ) := [(197, -2), (198, -3), (329, -3)]

/-- The nonzero entries of row 330 of the flattening. -/
noncomputable def aSp330 : List (ℕ × ℤ) := [(199, -3), (330, -4)]

/-- The nonzero entries of row 331 of the flattening. -/
noncomputable def aSp331 : List (ℕ × ℤ) := [(199, -2), (331, 1)]

/-- The nonzero entries of row 332 of the flattening. -/
noncomputable def aSp332 : List (ℕ × ℤ) := [(200, 1)]

/-- The nonzero entries of row 333 of the flattening. -/
noncomputable def aSp333 : List (ℕ × ℤ) := [(201, -2), (333, -1)]

/-- The nonzero entries of row 334 of the flattening. -/
noncomputable def aSp334 : List (ℕ × ℤ) := [(202, -2), (334, -3)]

/-- The nonzero entries of row 335 of the flattening. -/
noncomputable def aSp335 : List (ℕ × ℤ) := [(335, 1)]

/-- The nonzero entries of row 336 of the flattening. -/
noncomputable def aSp336 : List (ℕ × ℤ) := [(133, -2), (336, -4)]

/-- The nonzero entries of row 337 of the flattening. -/
noncomputable def aSp337 : List (ℕ × ℤ) := [(134, -2), (337, 1)]

/-- The nonzero entries of row 338 of the flattening. -/
noncomputable def aSp338 : List (ℕ × ℤ) := [(135, -2), (338, 2)]

/-- The nonzero entries of row 339 of the flattening. -/
noncomputable def aSp339 : List (ℕ × ℤ) := [(136, 1), (339, 1)]

/-- The nonzero entries of row 340 of the flattening. -/
noncomputable def aSp340 : List (ℕ × ℤ) := [(137, -3), (340, -4)]

/-- The nonzero entries of row 341 of the flattening. -/
noncomputable def aSp341 : List (ℕ × ℤ) := [(138, -1), (341, 2)]

/-- The nonzero entries of row 342 of the flattening. -/
noncomputable def aSp342 : List (ℕ × ℤ) := [(139, -3), (342, 3)]

/-- The nonzero entries of row 343 of the flattening. -/
noncomputable def aSp343 : List (ℕ × ℤ) := [(203, -2), (205, 2), (343, -2)]

/-- The nonzero entries of row 344 of the flattening. -/
noncomputable def aSp344 : List (ℕ × ℤ) := [(204, 1), (206, 2), (344, 2)]

/-- The nonzero entries of row 345 of the flattening. -/
noncomputable def aSp345 : List (ℕ × ℤ) := [(205, 1), (206, 2), (345, 3)]

/-- The nonzero entries of row 346 of the flattening. -/
noncomputable def aSp346 : List (ℕ × ℤ) := [(206, -3), (207, -1), (346, -3)]

/-- The nonzero entries of row 347 of the flattening. -/
noncomputable def aSp347 : List (ℕ × ℤ) := [(207, -1), (208, 3), (347, -2)]

/-- The nonzero entries of row 348 of the flattening. -/
noncomputable def aSp348 : List (ℕ × ℤ) := [(208, -3), (209, 1), (348, 5)]

/-- The nonzero entries of row 349 of the flattening. -/
noncomputable def aSp349 : List (ℕ × ℤ) := [(210, 1), (212, 2), (349, -1)]

/-- The nonzero entries of row 350 of the flattening. -/
noncomputable def aSp350 : List (ℕ × ℤ) := [(211, 2), (212, 2), (350, 4)]

/-- The nonzero entries of row 351 of the flattening. -/
noncomputable def aSp351 : List (ℕ × ℤ) := [(211, -3), (213, 2), (351, -2)]

/-- The nonzero entries of row 352 of the flattening. -/
noncomputable def aSp352 : List (ℕ × ℤ) := [(212, -3), (213, 2), (352, -1)]

/-- The nonzero entries of row 353 of the flattening. -/
noncomputable def aSp353 : List (ℕ × ℤ) := [(213, -1), (214, -1), (353, -1)]

/-- The nonzero entries of row 354 of the flattening. -/
noncomputable def aSp354 : List (ℕ × ℤ) := [(214, -3), (215, 3), (354, 1)]

/-- The nonzero entries of row 355 of the flattening. -/
noncomputable def aSp355 : List (ℕ × ℤ) := [(216, 2), (217, 2)]

/-- The nonzero entries of row 356 of the flattening. -/
noncomputable def aSp356 : List (ℕ × ℤ) := [(216, -3), (219, 2), (356, -5)]

/-- The nonzero entries of row 357 of the flattening. -/
noncomputable def aSp357 : List (ℕ × ℤ) := [(217, -3), (218, 2), (219, 2)]

/-- The nonzero entries of row 358 of the flattening. -/
noncomputable def aSp358 : List (ℕ × ℤ) := [(218, -1), (220, 2)]

/-- The nonzero entries of row 359 of the flattening. -/
noncomputable def aSp359 : List (ℕ × ℤ) := [(219, -1), (220, 2), (359, 1)]

/-- The nonzero entries of row 360 of the flattening. -/
noncomputable def aSp360 : List (ℕ × ℤ) := [(220, -3), (221, -1), (360, 2)]

/-- The nonzero entries of row 361 of the flattening. -/
noncomputable def aSp361 : List (ℕ × ℤ) := [(222, -3), (223, 2), (224, 2), (361, -4)]

/-- The nonzero entries of row 362 of the flattening. -/
noncomputable def aSp362 : List (ℕ × ℤ) := [(223, -1), (226, 2), (362, -3)]

/-- The nonzero entries of row 363 of the flattening. -/
noncomputable def aSp363 : List (ℕ × ℤ) := [(224, -1), (363, 1)]

/-- The nonzero entries of row 364 of the flattening. -/
noncomputable def aSp364 : List (ℕ × ℤ) := [(224, -1), (225, 2), (226, 2), (364, 2)]

/-- The nonzero entries of row 365 of the flattening. -/
noncomputable def aSp365 : List (ℕ × ℤ) := [(225, -3), (227, 2), (365, 3)]

/-- The nonzero entries of row 366 of the flattening. -/
noncomputable def aSp366 : List (ℕ × ℤ) := [(226, -3), (227, 2), (366, 4)]

/-- The nonzero entries of row 367 of the flattening. -/
noncomputable def aSp367 : List (ℕ × ℤ) := [(228, -1), (230, 2), (367, -3)]

/-- The nonzero entries of row 368 of the flattening. -/
noncomputable def aSp368 : List (ℕ × ℤ) := [(228, -1), (229, 2), (231, 2), (368, -2)]

/-- The nonzero entries of row 369 of the flattening. -/
noncomputable def aSp369 : List (ℕ × ℤ) := [(229, -3), (233, 2)]

/-- The nonzero entries of row 370 of the flattening. -/
noncomputable def aSp370 : List (ℕ × ℤ) := [(230, -1), (231, -1), (370, 3)]

/-- The nonzero entries of row 371 of the flattening. -/
noncomputable def aSp371 : List (ℕ × ℤ) := [(231, -3), (232, 2), (233, 2), (371, 5)]

/-- The nonzero entries of row 372 of the flattening. -/
noncomputable def aSp372 : List (ℕ × ℤ) := [(234, 2), (372, -1)]

/-- The nonzero entries of row 373 of the flattening. -/
noncomputable def aSp373 : List (ℕ × ℤ) := [(234, -1), (235, -1), (237, 2), (373, -1)]

/-- The nonzero entries of row 374 of the flattening. -/
noncomputable def aSp374 : List (ℕ × ℤ) := [(235, -3), (236, 2), (238, 2), (374, 1)]

/-- The nonzero entries of row 375 of the flattening. -/
noncomputable def aSp375 : List (ℕ × ℤ) := [(237, 3), (375, -1)]

/-- The nonzero entries of row 376 of the flattening. -/
noncomputable def aSp376 : List (ℕ × ℤ) := [(237, -3), (238, -1), (376, 6)]

/-- The nonzero entries of row 377 of the flattening. -/
noncomputable def aSp377 : List (ℕ × ℤ) := [(239, -1), (240, 2), (377, 1)]

/-- The nonzero entries of row 378 of the flattening. -/
noncomputable def aSp378 : List (ℕ × ℤ) := [(240, 3), (242, 2), (378, -5)]

/-- The nonzero entries of row 379 of the flattening. -/
noncomputable def aSp379 : List (ℕ × ℤ) := [(240, -3), (241, -1), (243, 2), (379, 2)]

/-- The nonzero entries of row 380 of the flattening. -/
noncomputable def aSp380 : List (ℕ × ℤ) := [(242, -3), (243, 3), (380, 2)]

/-- The nonzero entries of row 381 of the flattening. -/
noncomputable def aSp381 : List (ℕ × ℤ) := [(244, 3), (245, 2), (381, -3)]

/-- The nonzero entries of row 382 of the flattening. -/
noncomputable def aSp382 : List (ℕ × ℤ) := [(244, -3), (246, 2), (382, 4)]

/-- The nonzero entries of row 383 of the flattening. -/
noncomputable def aSp383 : List (ℕ × ℤ) := [(245, -3), (246, 3), (247, 2), (383, -2)]

/-- The nonzero entries of row 384 of the flattening. -/
noncomputable def aSp384 : List (ℕ × ℤ) := [(247, 1), (384, 4)]

/-- The nonzero entries of row 385 of the flattening. -/
noncomputable def aSp385 : List (ℕ × ℤ) := [(248, -1), (385, -2)]

/-- The nonzero entries of row 386 of the flattening. -/
noncomputable def aSp386 : List (ℕ × ℤ) := [(248, -3), (249, 3), (250, 2)]

/-- The nonzero entries of row 387 of the flattening. -/
noncomputable def aSp387 : List (ℕ × ℤ) := [(250, 1), (251, 2)]

/-- The nonzero entries of row 388 of the flattening. -/
noncomputable def aSp388 : List (ℕ × ℤ) := [(252, 2), (388, -1)]

/-- The nonzero entries of row 389 of the flattening. -/
noncomputable def aSp389 : List (ℕ × ℤ) := [(252, -3), (253, -1), (389, 1)]

/-- The nonzero entries of row 390 of the flattening. -/
noncomputable def aSp390 : List (ℕ × ℤ) := [(253, 1), (254, 2), (390, 2)]

/-- The nonzero entries of row 391 of the flattening. -/
noncomputable def aSp391 : List (ℕ × ℤ) := [(255, -3), (256, 2), (391, 2)]

/-- The nonzero entries of row 392 of the flattening. -/
noncomputable def aSp392 : List (ℕ × ℤ) := [(256, 1), (257, -1), (392, 3)]

/-- The nonzero entries of row 393 of the flattening. -/
noncomputable def aSp393 : List (ℕ × ℤ) := [(258, 1), (259, 2), (393, 4)]

/-- The nonzero entries of row 394 of the flattening. -/
noncomputable def aSp394 : List (ℕ × ℤ) := [(259, 3), (394, -1)]

/-- The nonzero entries of row 395 of the flattening. -/
noncomputable def aSp395 : List (ℕ × ℤ) := [(260, 3), (261, 2)]

/-- The nonzero entries of row 396 of the flattening. -/
noncomputable def aSp396 : List (ℕ × ℤ) := [(262, -1), (396, 1)]

/-- The nonzero entries of row 397 of the flattening. -/
noncomputable def aSp397 : List (ℕ × ℤ) := [(263, 2), (397, 3)]

/-- The nonzero entries of row 398 of the flattening. -/
noncomputable def aSp398 : List (ℕ × ℤ) := [(264, 2), (398, -1)]

/-- The rows of the flattening, sparse. -/
noncomputable def aSpL : List (List (ℕ × ℤ)) := [aSp0, aSp1, aSp2, aSp3, aSp4, aSp5, aSp6, aSp7, aSp8, aSp9, aSp10, aSp11, aSp12, aSp13, aSp14, aSp15, aSp16, aSp17, aSp18, aSp19, aSp20, aSp21, aSp22, aSp23, aSp24, aSp25, aSp26, aSp27, aSp28, aSp29, aSp30, aSp31, aSp32, aSp33, aSp34, aSp35, aSp36, aSp37, aSp38, aSp39, aSp40, aSp41, aSp42, aSp43, aSp44, aSp45, aSp46, aSp47, aSp48, aSp49, aSp50, aSp51, aSp52, aSp53, aSp54, aSp55, aSp56, aSp57, aSp58, aSp59, aSp60, aSp61, aSp62, aSp63, aSp64, aSp65, aSp66, aSp67, aSp68, aSp69, aSp70, aSp71, aSp72, aSp73, aSp74, aSp75, aSp76, aSp77, aSp78, aSp79, aSp80, aSp81, aSp82, aSp83, aSp84, aSp85, aSp86, aSp87, aSp88, aSp89, aSp90, aSp91, aSp92, aSp93, aSp94, aSp95, aSp96, aSp97, aSp98, aSp99, aSp100, aSp101, aSp102, aSp103, aSp104, aSp105, aSp106, aSp107, aSp108, aSp109, aSp110, aSp111, aSp112, aSp113, aSp114, aSp115, aSp116, aSp117, aSp118, aSp119, aSp120, aSp121, aSp122, aSp123, aSp124, aSp125, aSp126, aSp127, aSp128, aSp129, aSp130, aSp131, aSp132, aSp133, aSp134, aSp135, aSp136, aSp137, aSp138, aSp139, aSp140, aSp141, aSp142, aSp143, aSp144, aSp145, aSp146, aSp147, aSp148, aSp149, aSp150, aSp151, aSp152, aSp153, aSp154, aSp155, aSp156, aSp157, aSp158, aSp159, aSp160, aSp161, aSp162, aSp163, aSp164, aSp165, aSp166, aSp167, aSp168, aSp169, aSp170, aSp171, aSp172, aSp173, aSp174, aSp175, aSp176, aSp177, aSp178, aSp179, aSp180, aSp181, aSp182, aSp183, aSp184, aSp185, aSp186, aSp187, aSp188, aSp189, aSp190, aSp191, aSp192, aSp193, aSp194, aSp195, aSp196, aSp197, aSp198, aSp199, aSp200, aSp201, aSp202, aSp203, aSp204, aSp205, aSp206, aSp207, aSp208, aSp209, aSp210, aSp211, aSp212, aSp213, aSp214, aSp215, aSp216, aSp217, aSp218, aSp219, aSp220, aSp221, aSp222, aSp223, aSp224, aSp225, aSp226, aSp227, aSp228, aSp229, aSp230, aSp231, aSp232, aSp233, aSp234, aSp235, aSp236, aSp237, aSp238, aSp239, aSp240, aSp241, aSp242, aSp243, aSp244, aSp245, aSp246, aSp247, aSp248, aSp249, aSp250, aSp251, aSp252, aSp253, aSp254, aSp255, aSp256, aSp257, aSp258, aSp259, aSp260, aSp261, aSp262, aSp263, aSp264, aSp265, aSp266, aSp267, aSp268, aSp269, aSp270, aSp271, aSp272, aSp273, aSp274, aSp275, aSp276, aSp277, aSp278, aSp279, aSp280, aSp281, aSp282, aSp283, aSp284, aSp285, aSp286, aSp287, aSp288, aSp289, aSp290, aSp291, aSp292, aSp293, aSp294, aSp295, aSp296, aSp297, aSp298, aSp299, aSp300, aSp301, aSp302, aSp303, aSp304, aSp305, aSp306, aSp307, aSp308, aSp309, aSp310, aSp311, aSp312, aSp313, aSp314, aSp315, aSp316, aSp317, aSp318, aSp319, aSp320, aSp321, aSp322, aSp323, aSp324, aSp325, aSp326, aSp327, aSp328, aSp329, aSp330, aSp331, aSp332, aSp333, aSp334, aSp335, aSp336, aSp337, aSp338, aSp339, aSp340, aSp341, aSp342, aSp343, aSp344, aSp345, aSp346, aSp347, aSp348, aSp349, aSp350, aSp351, aSp352, aSp353, aSp354, aSp355, aSp356, aSp357, aSp358, aSp359, aSp360, aSp361, aSp362, aSp363, aSp364, aSp365, aSp366, aSp367, aSp368, aSp369, aSp370, aSp371, aSp372, aSp373, aSp374, aSp375, aSp376, aSp377, aSp378, aSp379, aSp380, aSp381, aSp382, aSp383, aSp384, aSp385, aSp386, aSp387, aSp388, aSp389, aSp390, aSp391, aSp392, aSp393, aSp394, aSp395, aSp396, aSp397, aSp398]

/-- Row 0 of the scaled inverse, sparse. -/
noncomputable def bSp0 : List (ℕ × ℤ) := [(0, 3934343664982138323012350884773916229280), (1, 4917929581227672903765438605967395286600), (2, 7376894371841509355648157908951092929900), (3, 9835859162455345807530877211934790573200), (4, 7376894371841509355648157908951092929900), (5, 4917929581227672903765438605967395286600), (6, 2458964790613836451882719302983697643300), (203, -983585916245534580753087721193479057320), (343, -491792958122767290376543860596739528660)]

/-- Row 1 of the scaled inverse, sparse. -/
noncomputable def bSp1 : List (ℕ × ℤ) := [(0, -4917929581227672903765438605967395286600), (1, -7622790850902893000836429839249462694230), (2, -9835859162455345807530877211934790573200), (3, -14753788743683018711296315817902185859800), (4, -11065341557762264033472236863426639394850), (5, -7376894371841509355648157908951092929900), (6, -3688447185920754677824078954475546464950), (204, -983585916245534580753087721193479057320), (344, -983585916245534580753087721193479057320)]

/-- Row 2 of the scaled inverse, sparse. -/
noncomputable def bSp2 : List (ℕ × ℤ) := [(0, 7212963385800586925522643288752179753680), (1, 8524411274127966366526760250343485163440), (2, 13442340855355639270292198856310880450040), (3, 17048822548255932733053520500686970326880), (4, 12786616911191949549790140375515227745160), (5, 8524411274127966366526760250343485163440), (6, 4262205637063983183263380125171742581720), (205, -983585916245534580753087721193479057320), (343, -983585916245534580753087721193479057320), (345, -655723944163689720502058480795652704880)]

/-- Row 3 of the scaled inverse, sparse. -/
noncomputable def bSp3 : List (ℕ × ℤ) := [(0, -19015994380747001894559695943073928441520), (1, -28687922557161425271965058534809805838500), (2, -38031988761494003789119391886147856883040), (3, -56392259198077315963177029348426132619680), (4, -41802401440435219682006228150722859936100), (5, -27868267626956813121337485433815239957400), (6, -13934133813478406560668742716907619978700), (206, 1967171832491069161506175442386958114640), (344, -1967171832491069161506175442386958114640), (345, 655723944163689720502058480795652704880), (346, 1967171832491069161506175442386958114640)]

/-- Row 4 of the scaled inverse, sparse. -/
noncomputable def bSp4 : List (ℕ × ℤ) := [(0, 3825056340954856702928674471307974111800), (1, 5737584511432285054393011706961961167700), (2, 7650112681909713405857348942615948223600), (3, 11475169022864570108786023413923922335400), (4, 8906916908223452036819627697474282574620), (5, 6593668549645991078381810279111841087960), (6, 3296834274822995539190905139555920543980), (207, -655723944163689720502058480795652704880), (346, -437149296109126480334705653863768469920), (347, -327861972081844860251029240397826352440)]

/-- Row 5 of the scaled inverse, sparse. -/
noncomputable def bSp5 : List (ℕ × ℤ) := [(0, -8065404513213383562175319313786528270024), (1, -12098106769820075343262978970679792405036), (2, -16130809026426767124350638627573056540048), (3, -24196213539640150686525957941359584810072), (4, -20163511283033458905438298284466320675060), (5, -17114394942672301705103726348766535597368), (6, -8753914654585257768702480718621963610148), (208, -1967171832491069161506175442386958114640), (347, 2950757748736603742259263163580437171960), (348, 1180303099494641496903705265432174868784)]

/-- Row 6 of the scaled inverse, sparse. -/
noncomputable def bSp6 : List (ℕ × ℤ) := [(0, -743153803385515016568999611568406398864), (1, -1114730705078272524853499417352609598296), (2, -1486307606771030033137999223136812797728), (3, -2229461410156545049706998834705219196592), (4, -1857884508463787541422499028921015997160), (5, -1486307606771030033137999223136812797728), (6, -721296338580058692552264328875217975368), (209, -655723944163689720502058480795652704880), (348, -131144788832737944100411696159130540976)]

/-- Row 7 of the scaled inverse, sparse. -/
noncomputable def bSp7 : List (ℕ × ℤ) := [(7, -245896479061383645188271930298369764330), (133, 983585916245534580753087721193479057320), (134, 983585916245534580753087721193479057320), (135, 1475378874368301871129631581790218585980), (136, 1967171832491069161506175442386958114640), (137, 1475378874368301871129631581790218585980), (138, 983585916245534580753087721193479057320), (139, 491792958122767290376543860596739528660), (336, -245896479061383645188271930298369764330)]

/-- Row 8 of the scaled inverse, sparse. -/
noncomputable def bSp8 : List (ℕ × ℤ) := [(8, 983585916245534580753087721193479057320), (133, 983585916245534580753087721193479057320), (134, 1721275353429685516317903512088588350310), (135, 1967171832491069161506175442386958114640), (136, 2950757748736603742259263163580437171960), (137, 2213068311552452806694447372685327878970), (138, 1475378874368301871129631581790218585980), (139, 737689437184150935564815790895109292990), (337, 983585916245534580753087721193479057320)]

/-- Row 9 of the scaled inverse, sparse. -/
noncomputable def bSp9 : List (ℕ × ℤ) := [(9, 491792958122767290376543860596739528660), (133, 1475378874368301871129631581790218585980), (134, 1967171832491069161506175442386958114640), (135, 2950757748736603742259263163580437171960), (136, 3934343664982138323012350884773916229280), (137, 2950757748736603742259263163580437171960), (138, 1967171832491069161506175442386958114640), (139, 983585916245534580753087721193479057320), (338, -245896479061383645188271930298369764330)]

/-- Row 10 of the scaled inverse, sparse. -/
noncomputable def bSp10 : List (ℕ × ℤ) := [(10, 983585916245534580753087721193479057320), (133, -3934343664982138323012350884773916229280), (134, -5901515497473207484518526327160874343920), (135, -7868687329964276646024701769547832458560), (136, -11803030994946414969037052654321748687840), (137, -8852273246209811226777789490741311515880), (138, -5901515497473207484518526327160874343920), (139, -2950757748736603742259263163580437171960), (339, -1967171832491069161506175442386958114640)]

/-- Row 11 of the scaled inverse, sparse. -/
noncomputable def bSp11 : List (ℕ × ℤ) := [(11, -245896479061383645188271930298369764330), (133, 983585916245534580753087721193479057320), (134, 1475378874368301871129631581790218585980), (135, 1967171832491069161506175442386958114640), (136, 2950757748736603742259263163580437171960), (137, 2458964790613836451882719302983697643300), (138, 1639309860409224301255146201989131762200), (139, 819654930204612150627573100994565881100), (340, 245896479061383645188271930298369764330)]

/-- Row 12 of the scaled inverse, sparse. -/
noncomputable def bSp12 : List (ℕ × ℤ) := [(12, 491792958122767290376543860596739528660), (133, 1967171832491069161506175442386958114640), (134, 2950757748736603742259263163580437171960), (135, 3934343664982138323012350884773916229280), (136, 5901515497473207484518526327160874343920), (137, 4917929581227672903765438605967395286600), (138, 3934343664982138323012350884773916229280), (139, 1967171832491069161506175442386958114640), (341, -491792958122767290376543860596739528660)]

/-- Row 13 of the scaled inverse, sparse. -/
noncomputable def bSp13 : List (ℕ × ℤ) := [(13, 327861972081844860251029240397826352440), (133, 327861972081844860251029240397826352440), (134, 491792958122767290376543860596739528660), (135, 655723944163689720502058480795652704880), (136, 983585916245534580753087721193479057320), (137, 819654930204612150627573100994565881100), (138, 655723944163689720502058480795652704880), (139, 491792958122767290376543860596739528660), (342, -327861972081844860251029240397826352440)]

/-- Row 14 of the scaled inverse, sparse. -/
noncomputable def bSp14 : List (ℕ × ℤ) := [(14, -983585916245534580753087721193479057320), (266, -3934343664982138323012350884773916229280), (267, -4917929581227672903765438605967395286600), (268, -7376894371841509355648157908951092929900), (269, -9835859162455345807530877211934790573200), (270, -7376894371841509355648157908951092929900), (271, -4917929581227672903765438605967395286600), (272, -2458964790613836451882719302983697643300)]

/-- Row 15 of the scaled inverse, sparse. -/
noncomputable def bSp15 : List (ℕ × ℤ) := [(15, 983585916245534580753087721193479057320), (266, -9835859162455345807530877211934790573200), (267, -15245581701805786001672859678498925388460), (268, -19671718324910691615061754423869581146400), (269, -29507577487366037422592631635804371719600), (270, -22130683115524528066944473726853278789700), (271, -14753788743683018711296315817902185859800), (272, -7376894371841509355648157908951092929900)]

/-- Row 16 of the scaled inverse, sparse. -/
noncomputable def bSp16 : List (ℕ × ℤ) := [(16, 655723944163689720502058480795652704880), (266, 655723944163689720502058480795652704880), (267, 1311447888327379441004116961591305409760), (268, 1311447888327379441004116961591305409760), (269, 2622895776654758882008233923182610819520), (270, 1967171832491069161506175442386958114640), (271, 1311447888327379441004116961591305409760), (272, 655723944163689720502058480795652704880)]

/-- Row 17 of the scaled inverse, sparse. -/
noncomputable def bSp17 : List (ℕ × ℤ) := [(17, -655723944163689720502058480795652704880), (266, 6557239441636897205020584807956527048800), (267, 9835859162455345807530877211934790573200), (268, 13114478883273794410041169615913054097600), (269, 19671718324910691615061754423869581146400), (270, 14425926771601173851045286577504359507360), (271, 9617284514400782567363524385002906338240), (272, 4808642257200391283681762192501453169120)]

/-- Row 18 of the scaled inverse, sparse. -/
noncomputable def bSp18 : List (ℕ × ℤ) := [(18, -983585916245534580753087721193479057320), (266, 4917929581227672903765438605967395286600), (267, 7376894371841509355648157908951092929900), (268, 9835859162455345807530877211934790573200), (269, 14753788743683018711296315817902185859800), (270, 12294823953069182259413596514918488216500), (271, 10163721134537190667781906452332616925640), (272, 5081860567268595333890953226166308462820)]

/-- Row 19 of the scaled inverse, sparse. -/
noncomputable def bSp19 : List (ℕ × ℤ) := [(19, 393434366498213832301235088477391622928), (266, 2229461410156545049706998834705219196592), (267, 3344192115234817574560498252057828794888), (268, 4458922820313090099413997669410438393184), (269, 6688384230469635149120996504115657589776), (270, 5573653525391362624267497086763047991480), (271, 4458922820313090099413997669410438393184), (272, 2163889015740176077656792986625653926104)]

/-- Row 20 of the scaled inverse, sparse. -/
noncomputable def bSp20 : List (ℕ × ℤ) := [(20, 2473650307686090609651599166804722266800), (21, -619813812174050667569029020192784606320), (22, -313939876255600329633771044273515685040), (23, -2184500938098940832645857843992972092160), (24, -65517337829957243274345053916610135920), (25, 38665969866860012424203638377015817920), (147, -2682320787299811711560277983657464261440), (148, -360376947909427305339309727618461152640), (149, -879250676438674029798748312767108060000), (150, -226625545608540628375193547154176043920), (151, 161108207778583385100848493237565908000), (152, 173996864400870055908916372696571180640), (273, -670580196824952927890069495914366065360), (274, -720753895818854610678619455236922305280), (275, 1803070110861137681761529670890356201440), (276, 521379856205802466005451783932342377040), (277, -73035720859624467912384650267696544960), (278, -19332984933430006212101819188507908960), (279, 57998954800290018636305457565523726880)]

/-- Row 21 of the scaled inverse, sparse. -/
noncomputable def bSp21 : List (ℕ × ℤ) := [(20, -619813812174050667569029020192784606320), (21, 545288855780338454080081904861547536160), (22, 127406356358682524598519738405685174080), (23, 199471817703674067362537934162287134440), (24, -9634902622052535775638978517148549400), (25, 5686172039244119474147593878972914400), (147, 531268981863472000773453445879529662560), (148, 62719380159852994009288301372988543120), (149, 44272415155289333397787787156627471880), (150, -33327286118903033584587286346202359400), (151, 23692383496850497808948307829053810000), (152, 25587774176598537633664172455378114800), (273, 132817245465868000193363361469882415640), (274, 125438760319705988018576602745977086240), (275, -486996566708182667375665658722902190680), (276, 18815513192292446132973043449257463840), (277, -10740547185238892340056566215837727200), (278, -2843086019622059737073796939486457200), (279, 8529258058866179211221390818459371600)]

/-- Row 22 of the scaled inverse, sparse. -/
noncomputable def bSp22 : List (ℕ × ℤ) := [(20, -627879752511200659267542088547031370080), (21, 254812712717365049197039476811370348160), (22, -69317144859356885018180192048431718400), (23, 568752588972965378830810521084886033200), (24, -62764508509370804481305345768853407520), (25, 37041349284218835431590040125880699520), (147, 538182645009600565086464647326026888640), (148, 464776871683930051303540233012238455600), (149, 44848553750800047090538720610502240720), (150, -217103463860282618779597179626689655520), (151, 154338955350911814298291833857836248000), (152, 166686071778984759442155180566463147840), (273, 134545661252400141271616161831506722160), (274, 929553743367860102607080466024476911200), (275, -493334091258800517995925926715524647920), (276, -233394798036212199177750206533905703920), (277, -69966993092413355815225631348885765760), (278, -18520674642109417715795020062940349760), (279, 55562023926328253147385060188821049280)]

/-- Row 23 of the scaled inverse, sparse. -/
noncomputable def bSp23 : List (ℕ × ℤ) := [(20, 2184500938098940832645857843992972092160), (21, -199471817703674067362537934162287134440), (22, -284376294486482689415405260542443016600), (23, -2275308202998679064438554577352252237840), (24, -23123766292926085861533548441156518560), (25, 13646812894185886737954225309534994560), (147, -1872429375513377856553592437708261793280), (148, -242907854114566646678943165182219119440), (149, -156035781292781488046132703142355149440), (150, -79985486685367280603009487230885662560), (151, 56861720392441194741475938789729144000), (152, 61410658023836490320794013892907475520), (273, -468107343878344464138398109427065448320), (274, -485815708229133293357886330364438238880), (275, 1716393594220596368507459734565906643840), (276, 569736386992453647120782088914740077120), (277, -25777313244573341616135758918010545280), (278, -6823406447092943368977112654767497280), (279, 20470219341278830106931337964302491840)]

/-- Row 24 of the scaled inverse, sparse. -/
noncomputable def bSp24 : List (ℕ × ℤ) := [(20, 131034675659914486548690107833220271840), (21, 19269805244105071551277957034297098800), (22, 62764508509370804481305345768853407520), (23, -46247532585852171723067096882313037120), (24, -99927704337287728187341405763569240920), (25, 445958349935003084472432719936590000800), (147, -112315436279926702756020092428474518720), (148, 47899230178204034998890921770967074160), (149, -9359619689993891896335007702372876560), (150, 9084336757935248017031036887597203720), (151, 1858159791395846185301802999735791670000), (152, 2006812574707513880125947239714655003600), (273, -28078859069981675689005023107118629680), (274, 95798460356408069997781843541934148320), (275, 102955816589932810859685084726101642160), (276, -132411090320207705945209961907098636040), (277, 469082116227929170333966268377746519360), (278, -222979174967501542236216359968295000400), (279, 668937524902504626708649079904885001200)]

/-- Row 25 of the scaled inverse, sparse. -/
noncomputable def bSp25 : List (ℕ × ℤ) := [(20, -38665969866860012424203638377015817920), (21, -5686172039244119474147593878972914400), (22, -18520674642109417715795020062940349760), (23, 13646812894185886737954225309534994560), (24, 222979174967501542236216359968295000400), (25, -2227760973946713951121396601869031106000), (147, 33142259885880010649317404323156415360), (148, -14134199068978239835738304784875530080), (149, 2761854990490000887443117026929701280), (150, -2680623961357942037812437114372945360), (151, 225659798928859484274028797082667945760), (152, -1172651136550401553268495217669328461120), (273, 8285564971470002662329351080789103840), (274, -28268398137956479671476609569751060160), (275, -30380404895390009761874287296226714080), (276, 39072125012520306672357037939799597520), (277, 55074637751535900049600980713480513760), (278, 2097466403218891556313786022127994610320), (279, -390883712183467184422831739223109487040)]

/-- Row 26 of the scaled inverse, sparse. -/
noncomputable def bSp26 : List (ℕ × ℤ) := [(26, -7433699798261809421967342828854152165280), (27, 2783254784789365431644226435291886110120), (28, 2061309916887308962208758092465641681760), (29, 1332221093172620731794245533460121482160), (30, 2642047658195005730590352460173860759440), (31, 361757762426884917662239032056943309600), (153, 2177521642529671012555810696554522490040), (154, -3161107558775205593308898417748001547360), (155, -1049806839983901329686497583224070780800), (156, -3691854498178907060276850043397931540240), (157, -524903419991950664843248791612035390400), (158, 851194735122082159205268310722219552000), (280, -2177521642529671012555810696554522490040), (281, -5843519411750802124702834037894602480), (282, 4347578442342596780778908524193584245120), (283, 355779132739717912020202028445918196080), (284, 751888682691172573964653674471293937600), (285, 510716841073249295523160986433331731200)]

/-- Row 27 of the scaled inverse, sparse. -/
noncomputable def bSp27 : List (ℕ × ℤ) := [(26, -2783254784789365431644226435291886110120), (27, 1206568537035551460673467830448746214960), (28, 666667876472402205406126216219224099120), (29, 572732457489286709979544820500236298560), (30, 1190152638572482733317366227313389123600), (31, 186046849248112243369151502200713702080), (153, 1513302639799187495901366303848288903520), (154, -1513302639799187495901366303848288903520), (155, -539900660563149255267341614229522115840), (156, -1730053299135631988584707841542911239440), (157, -269950330281574627633670807114761057920), (158, 437757292348499396162709416942855769600), (280, -1513302639799187495901366303848288903520), (281, 53199670945130134950329269420138722000), (282, 1730053299135631988584707841542911239440), (283, 126767215909252950138784601989701983280), (284, 386685608241174466610393318299522596480), (285, 262654375409099637697625650165713461760)]

/-- Row 28 of the scaled inverse, sparse. -/
noncomputable def bSp28 : List (ℕ × ℤ) := [(26, -2061309916887308962208758092465641681760), (27, 666667876472402205406126216219224099120), (28, 441709267904423349044733876956923217520), (29, 566500496035714322742506248939591476840), (30, 987689890861301762592113121977318330160), (31, 77519520520046768070479792583630709200), (153, 302680794501149929707873386205627357360), (154, -302680794501149929707873386205627357360), (155, -224958608567978856361392339262300881600), (156, -1212648499429280618953505461239619211760), (157, -112479304283989428180696169631150440800), (158, 182398871811874748401128923726189904000), (280, -302680794501149929707873386205627357360), (281, 186097515601393319688151815790637643720), (282, 1212648499429280618953505461239619211760), (283, 216750659336444492683341537694622335920), (284, 161119003433822694420997215958134415200), (285, 109439323087124849040677354235713942400)]

/-- Row 29 of the scaled inverse, sparse. -/
noncomputable def bSp29 : List (ℕ × ℤ) := [(26, -2664442186345241463588491066920242964320), (27, 1145464914978573419959089641000472597120), (28, 1133000992071428645485012497879182953680), (29, -522876765860707612083236248015077724800), (30, -554036573128569548268429105818301833400), (31, 682171780576411559020222174735950240960), (153, 958708736784526108123933748540823712080), (154, -958708736784526108123933748540823712080), (155, -12463922907144774474077143121289643440), (156, -1425599182269644387711823479689945924680), (157, -989817877699106967990126292754123879040), (158, 1605110071944497785929934528790471155200), (280, -958708736784526108123933748540823712080), (281, -460658484031545892350851159588477390880), (282, 1425599182269644387711823479689945924680), (283, 136951152918749290257847633564414252920), (284, 1417847230217639710904775500431582853760), (285, 963066043166698671557960717274282693120)]

/-- Row 30 of the scaled inverse, sparse. -/
noncomputable def bSp30 : List (ℕ × ℤ) := [(26, 2642047658195005730590352460173860759440), (27, -1190152638572482733317366227313389123600), (28, -987689890861301762592113121977318330160), (29, 277018286564284774134214552909150916700), (30, 783175155842237200947347316249327900300), (31, -69767568468042091263431813325267638280), (153, -1059281448047462601339556224539847867480), (154, 1059281448047462601339556224539847867480), (155, 202462747711180970725253105336070793440), (156, 1386459424360012931284081231473701007780), (157, 101231373855590485362626552668035396720), (158, -164158984630687273561016031353570913600), (280, 1059281448047462601339556224539847867480), (281, 225946602456959844581898454265817743580), (282, -1386459424360012931284081231473701007780), (283, -293434185027353501490316156044508008060), (284, -145007103090440424978897494362320973680), (285, -98495390778412364136609618812142548160)]

/-- Row 31 of the scaled inverse, sparse. -/
noncomputable def bSp31 : List (ℕ × ℤ) := [(26, 723515524853769835324478064113886619200), (27, -372093698496224486738303004401427404160), (28, -155039041040093536140959585167261418400), (29, -682171780576411559020222174735950240960), (30, -139535136936084182526863626650535276560), (31, 642956023136858488113979456134819411600), (153, -382429634565564055814366976745911498720), (154, 382429634565564055814366976745911498720), (155, 217054657456130950597343419234165985760), (156, 356589794392215133124207045884701262320), (157, 108527328728065475298671709617082992880), (158, 355677800033155759382201401266070312800), (280, 382429634565564055814366976745911498720), (281, -134367168901414397988831640478293229280), (282, -356589794392215133124207045884701262320), (283, 62015616416037414456383834066904567360), (284, 642044028777799114371973811516188462080), (285, 213406680019893455629320840759642187680)]

/-- Row 32 of the scaled inverse, sparse. -/
noncomputable def bSp32 : List (ℕ × ℤ) := [(32, 1341450993573838605197058128372550208320), (33, -141315650011580669227892627834209488720), (34, -686179077788138435706664116691977857760), (35, -888338192825268325834655040587544989040), (36, -162142356510774120519014694993552119040), (37, 248410747742651880587511554384897375520), (159, 1926743126920732766591002529808638346000), (160, -1462552290800251076967364299917599812720), (161, 686179077788138435706664116691977857760), (162, -25945983548444573339479774034070386880), (163, -519302670382754534641843208207485673280), (164, -282132510088828040787741703541433758880), (286, -534170618559287697720087840135522746160), (287, -1478005871801470210075499352423302566320), (288, -356062530668291504523071945363024122320), (289, -2072049096406979817163243574658729583200), (290, -378986826980618734400341450484956377120), (291, 564265020177656081575483407082867517760)]

/-- Row 33 of the scaled inverse, sparse. -/
noncomputable def bSp33 : List (ℕ × ℤ) := [(32, 141315650011580669227892627834209488720), (33, -1026702297935247271584906024027473642040), (34, 455096826782012101783058467004397316320), (35, 781810913992656895302496407752844739440), (36, 121633488272419874192906211537681154560), (37, -256373572765758454073778261554982828960), (159, -178448779230072061693492071002091206160), (160, -95207642086257329212964895167158470360), (161, -455096826782012101783058467004397316320), (162, 45398790987443182393178306986493910720), (163, 508863709614207662017788867264152170560), (164, 250548418889794584879126777786262597920), (286, -642520484718916111025878827505657823400), (287, 430547009701545107184039885754343590320), (288, 250247808884727642088118386995445613520), (289, -591745228122331199974257857078959402800), (290, 333579129030062457405948080067623444640), (291, -501096837779589169758253555572525195840)]

/-- Row 34 of the scaled inverse, sparse. -/
noncomputable def bSp34 : List (ℕ × ℤ) := [(32, 1372358155576276871413328233383955715520), (33, 910193653564024203566116934008794632640), (34, 1071113529387526090068364173119691015120), (35, -2701134540640181859081351099672577959360), (36, -324498480136262511467190912327240760320), (37, 1057345591155460110240179874900273129600), (159, 1589305056121922073208628218330008723840), (160, -1256817030073213704451525408540165444800), (161, 896058303103543071437811269267267099520), (162, -259406393705767165787507359755669738240), (163, -1993698995382643157574938105283274671360), (164, -875857310763044515882047408124365747840), (286, -591840977975796966937319788960478886720), (287, -1466696255388618340182672561115454686560), (288, -577732348404655118612659314511468418880), (289, -2715216449321984423602366383829071361920), (290, -1152685724318024721646218838601162048640), (291, 1751714621526089031764094816248731495680)]

/-- Row 35 of the scaled inverse, sparse. -/
noncomputable def bSp35 : List (ℕ × ℤ) := [(32, 888338192825268325834655040587544989040), (33, 781810913992656895302496407752844739440), (34, -1350567270320090929540675549836288979680), (35, -1536429982971425109920556044083010923320), (36, -200359908488284780682548110866084735760), (37, 871535206912415360642437878309730438800), (159, 1510358188569008075338913499088339354080), (160, -861706373117115468201615382378869926640), (161, 1350567270320090929540675549836288979680), (162, -241162706509371148848753687539643418320), (163, -1603569557547543077054552302818702072480), (164, -662283922496483894296952697608592231120), (286, 435597257786669746072980851040068928240), (287, -1768104547024572234824963411921386411800), (288, -795864988414731039194714618687966199000), (289, -625847763141592154376431967903863966400), (290, -865607622960650903533813165086361457520), (291, 1324567844992967788593905395217184462240)]

/-- Row 36 of the scaled inverse, sparse. -/
noncomputable def bSp36 : List (ℕ × ℤ) := [(32, 324284713021548241038029389987104238080), (33, 243266976544839748385812423075362309120), (34, -324498480136262511467190912327240760320), (35, -400719816976569561365096221732169471520), (36, 68679365824294196319050349341987035920), (37, 156237039966792399913427640347280692160), (159, 446025084851325250445516362694853653760), (160, -304030278902371117874975148259168755840), (161, 324498480136262511467190912327240760320), (162, 278445027360006875884705443174078750240), (163, -516915604268445181516206208742627841600), (164, -462899326469082972447454032419380378080), (286, -20040667004462852733892719387798960000), (287, -466386402527859508823151365592857397120), (288, -23026726388127817791242734576581005040), (289, -475979201800662394331774680606483832640), (290, -314892320418789984056745002167355792160), (291, 925798652938165944894908064838760756160)]

/-- Row 37 of the scaled inverse, sparse. -/
noncomputable def bSp37 : List (ℕ × ℤ) := [(32, 248410747742651880587511554384897375520), (33, 256373572765758454073778261554982828960), (34, -528672795577730055120089937450136564800), (35, -871535206912415360642437878309730438800), (36, -78118519983396199956713820173640346080), (37, 742446590514335305232523575159788071120), (159, 516728558043070194890689876695008384640), (160, -250401453998428523959078231177418738880), (161, 528672795577730055120089937450136564800), (162, -97437722975698389992186401663478543520), (163, -509761086147851943090206507921183612880), (164, -263334364438641884923350332755678334400), (286, 282252754090854817904145059857760552640), (287, -654868875704832638785412391435106615920), (288, -313055259276714222556138169556807554160), (289, 46781597010751119231816904624252038960), (290, -475117453119470491664217293672808477360), (291, 526668728877283769846700665511356668800)]

/-- Row 38 of the scaled inverse, sparse. -/
noncomputable def bSp38 : List (ℕ × ℤ) := [(38, -569895044621301143324869183378164056880), (39, -190593247025056696123366749110588193600), (40, 176046575803645683661583325919417952640), (41, -42914449771194288588594648708744324000), (42, -160296530320609429292985702269610757440), (166, -66893451602109035408201143141877750400), (167, -128743349313582865765783946126232972000), (168, 257486698627165731531567892252465944000), (169, 85828899542388577177189297417488648000), (170, -100340177403163553112301714712816625600), (292, -1240849931645365249137683868017937427680), (293, -13378690320421807081640228628375550080), (294, -1182704539013796575238333015465072437760), (295, -37233815389110426057898202426061054720), (296, -80165961840622732909828354082726510400), (297, -135998988243970353733340154773896960800)]

/-- Row 39 of the scaled inverse, sparse. -/
noncomputable def bSp39 : List (ℕ × ℤ) := [(38, -95296623512528348061683374555294096800), (39, -731408221713774328222170713317352617320), (40, 254752561518031909846232686798651099440), (41, 47648311756264174030841687277647048400), (42, 153642578521034562278836593851265245760), (166, 33712176005824791654133115789755850400), (167, 142944935268792522092525061832941145200), (168, -285889870537585044185050123665882290400), (169, -95296623512528348061683374555294096800), (170, 50568264008737187481199673684633775600), (292, -398135489624695383956311446592640253720), (293, 6742435201164958330826623157951170080), (294, -142944935268792522092525061832941145200), (295, 29172977504253107108576609647985574480), (296, 352650597037308942618234994698351553200), (297, 120580755516896941802283211397610984600)]

/-- Row 40 of the scaled inverse, sparse. -/
noncomputable def bSp40 : List (ℕ × ℤ) := [(38, -88023287901822841830791662959708976320), (39, -254752561518031909846232686798651099440), (40, 133388727897062659891353469955530038000), (41, 44011643950911420915395831479854488160), (42, 41091691698438407465037845072867760960), (166, 518822425223500435338607675677778028400), (167, 132034931852734262746187494439563464480), (168, -264069863705468525492374988879126928960), (169, -88023287901822841830791662959708976320), (170, -205352278410283927745176207676812014720), (292, -162446676979248648288249310442028256560), (293, 103764485044700087067721535135555605680), (294, -132034931852734262746187494439563464480), (295, -23465798101692217182876908943420607680), (296, 106551712194787963543063249433133845280), (297, -14652851303319122041796440878697031040)]

/-- Row 41 of the scaled inverse, sparse. -/
noncomputable def bSp41 : List (ℕ × ℤ) := [(38, 42914449771194288588594648708744324000), (39, -95296623512528348061683374555294096800), (40, 88023287901822841830791662959708976320), (41, 634266719278092576207761156441280542880), (42, -80148265160304714646492851134805378720), (166, -33446725801054517704100571570938875200), (167, -64371674656791432882891973063116486000), (168, 128743349313582865765783946126232972000), (169, 42914449771194288588594648708744324000), (170, -50170088701581776556150857356408312800), (292, 472448274450133576267922200650452460960), (293, -6689345160210903540820114314187775040), (294, 720095618820481153384950453858769190880), (295, -18616907694555213028949101213030527360), (296, -40082980920311366454914177041363255200), (297, -67999494121985176866670077386948480400)]

/-- Row 42 of the scaled inverse, sparse. -/
noncomputable def bSp42 : List (ℕ × ℤ) := [(38, 80148265160304714646492851134805378720), (39, -153642578521034562278836593851265245760), (40, 41091691698438407465037845072867760960), (41, -40074132580152357323246425567402689360), (42, 229145465097859482799759921156773558480), (166, -86802216959879581660641959553150890400), (167, -120222397740457071969739276702208068080), (168, 240444795480914143939478553404416136160), (169, 80148265160304714646492851134805378720), (170, -130203325439819372490962939329726335600), (292, 70792620165512392763123626000500430560), (293, -17360443391975916332128391910630178080), (294, 120222397740457071969739276702208068080), (295, -173215106952762761527902854252036883840), (296, 83324819277388992915215630286648515280), (297, -145249927880214400891974320799668546520)]

/-- Row 43 of the scaled inverse, sparse. -/
noncomputable def bSp43 : List (ℕ × ℤ) := [(43, -525714515496480717753329899904989183920), (44, -2366955889191542474528468825671048839600), (45, 906679049136030795783650931489267312480), (46, -2176313276659589165798130070111063838400), (47, -275895895922736501505632341601019462560), (171, -720728658497294221876422771240984465360), (172, -195351712921188808786626007689355148640), (173, 681249856309402341476222474715547996320), (174, 725437758886529721932710023370354612800), (175, -520937901123170156764336020504947063040), (298, -409202257478944313134867887542831019840), (299, 551015381028609802285138469589311230560), (300, 716019558108058721820135519111614317920), (301, 251320805719414322000420015076421130400), (302, -173645967041056718921445340168315687680), (303, -80155977593116092355943227105300466640)]

/-- Row 44 of the scaled inverse, sparse. -/
noncomputable def bSp44 : List (ℕ × ℤ) := [(43, -4733911778383084949056937651342097679200), (44, 3350178917772673602768258425284666039680), (45, -1178017751133700684331585932319928567840), (46, 3965771424569079187187285879271719865600), (47, 524718684231373568995907147662577575680), (171, 2366955889191542474528468825671048839600), (172, 306547244692814164954441122486095404320), (173, -946647327708466867945974275727075588960), (174, -1321923808189693062395761959757239955200), (175, 817459319180837773211842993296254411520), (298, 1260114755768974778502844693457048270880), (299, -742282497913257424643013527403011986080), (300, -3411987970193391886661175691584857724000), (301, -210812415274377762376443652673237066400), (302, 272486439726945924403947664432084803840), (303, 64594004263814547367065641215410588720)]

/-- Row 45 of the scaled inverse, sparse. -/
noncomputable def bSp45 : List (ℕ × ℤ) := [(43, 906679049136030795783650931489267312480), (44, -589008875566850342165792966159964283920), (45, 125480365568840331846325668149751969360), (46, -693908728323476266358715087966543016320), (47, -42381903503119500506585269164331326960), (171, -453339524568015397891825465744633656240), (172, 326936467883482566631842558229031383200), (173, 9176275668868698437042423205499056720), (174, 231302909441158755452905029322181005440), (175, -439617307304759263319203472980555054560), (298, -144935645313137057287952093315058982320), (299, 227133920924523742858270795358186645520), (300, 675376139694872040330745902167086307040), (301, 101186583632497572894057621919620193200), (302, -146539102434919754439734490993518351520), (303, 215220515817945282441080524887527998920)]

/-- Row 46 of the scaled inverse, sparse. -/
noncomputable def bSp46 : List (ℕ × ℤ) := [(43, 4352626553319178331596260140222127676800), (44, -3965771424569079187187285879271719865600), (45, 1387817456646952532717430175933086032640), (46, -4274023397359788640692569340342282599280), (47, -272672103183152341968890889426432730800), (171, -2176313276659589165798130070111063838400), (172, -251557104663677035264893210523773037440), (173, 987392017097766140834423833577611560000), (174, 768950521622906493062131299318441494880), (175, -670818945769805427373048561396728099840), (298, -1151045914495713841715288337686475178560), (299, 819687280655314783991161693228429535040), (300, 3583676031696271838534128840903686181920), (301, 488835001695478683262334753300423692320), (302, -223606315256601809124349520465576033280), (303, -158286535663980356730687636090441730080)]

/-- Row 47 of the scaled inverse, sparse. -/
noncomputable def bSp47 : List (ℕ × ℤ) := [(43, 551791791845473003011264683202038925120), (44, -524718684231373568995907147662577575680), (45, 84763807006239001013170538328662653920), (46, -272672103183152341968890889426432730800), (47, 312212793189779694890738927616651842160), (171, -275895895922736501505632341601019462560), (172, -67041386186535506177680879777269625920), (173, 120596854054077591047212962237812557200), (174, 90890701061050780656296963142144243600), (175, -178777029830761349807149012739385669120), (298, -154708294508002127297236390744827137760), (299, 75902596596387253595425709052966139920), (300, 460901090784422222354967720059894681520), (301, 244316229871626750232107435744203886000), (302, -59592343276920449935716337579795223040), (303, 29090087888341879379968025250786555960)]

/-- Row 48 of the scaled inverse, sparse. -/
noncomputable def bSp48 : List (ℕ × ℤ) := [(48, 752746338632398679347675244567264036640), (49, 40283382235311996481355128513043510880), (50, -12242988718575214616882441018670086640), (51, -251178736290768919236684918963683067840), (176, 1043813522038525555884525535882098031920), (177, -85305985910072463136987330968798023040), (179, 27250523276828703502093175170588257360), (180, -140201967583683909322363437471867121200), (304, -376373169316199339673837622283632018320), (305, -85305985910072463136987330968798023040), (306, -171796777180007043817543930423273796400), (307, 224323148133894254915781499954987393920), (308, 56080787033473563728945374988746848480)]

/-- Row 49 of the scaled inverse, sparse. -/
noncomputable def bSp49 : List (ℕ × ℤ) := [(48, 80566764470623992962710257026087021760), (49, -422975513470775963054228849386956864240), (50, 302125366764839973610163463847826331600), (51, 1248784849294671890922008983904348837280), (176, 322267057882495971850841028104348087040), (177, 201416911176559982406775642565217554400), (179, -228272499333434646727679061573913228320), (180, 604250733529679947220326927695652663200), (304, -40283382235311996481355128513043510880), (305, 201416911176559982406775642565217554400), (306, 241700293411871978888130771078261065280), (307, -966801173647487915552523084313044261120), (308, -241700293411871978888130771078261065280)]

/-- Row 50 of the scaled inverse, sparse. -/
noncomputable def bSp50 : List (ℕ × ℤ) := [(48, -24485977437150429233764882037340173280), (49, 302125366764839973610163463847826331600), (50, -72536417031558529611851881734271158480), (51, -726680620715432093389151337882353529600), (176, -97943909748601716935059528149360693120), (177, -61214943592876073084412205093350433200), (179, -663491001522785824398790351979540179200), (180, -1147944748666407219991557910567775865600), (304, 12242988718575214616882441018670086640), (305, -61214943592876073084412205093350433200), (306, -478463897824318468011389590132864837560), (307, 525263709538872110982375695317135975200), (308, 459177899466562887996623164227110346240)]

/-- Row 51 of the scaled inverse, sparse. -/
noncomputable def bSp51 : List (ℕ × ℤ) := [(48, 502357472581537838473369837927366135680), (49, -1248784849294671890922008983904348837280), (50, 726680620715432093389151337882353529600), (51, 3042185229005963812704691715058570238320), (176, 2009429890326151353893479351709464542720), (177, 1255893681453844596183424594818415339200), (179, 1238121601055912833029885567533249084400), (180, 2610521142896198987664288230109976538400), (304, -251178736290768919236684918963683067840), (305, 1255893681453844596183424594818415339200), (306, 2201368358623814395951700846389260094560), (307, -2209661996142849218756685725789004346800), (308, -1044208457158479595065715292043990615360)]

/-- Row 52 of the scaled inverse, sparse. -/
noncomputable def bSp52 : List (ℕ × ℤ) := [(52, 166377717175861570873656629455613372880), (53, 107656169937322192918248407294808653040), (54, 3262308179918854330856012342266928880), (55, 94606937217646775594824357925740937520), (181, -567641623305880653568946147554445625120), (182, -381690057050505956710153444045230678960), (183, -636150095084176594516922406742051131600), (184, 378427748870587102379297431702963750080), (309, -567641623305880653568946147554445625120), (310, -195738490795131259851360740536015732800), (311, 1272300190168353189033844813484102263200), (312, 371903132510749393717585407018429892320), (313, 401263906130019082695289518098832252240)]

/-- Row 53 of the scaled inverse, sparse. -/
noncomputable def bSp53 : List (ℕ × ℤ) := [(52, 107656169937322192918248407294808653040), (53, 671383023427300221290167340038533963504), (54, 711835644858294014992781893082643881616), (55, -12070540265699761024167245666387636856), (181, -321011124904015266156231614479065801792), (182, 320032432450039609856974810776385723128), (183, -122336556746957037407100462835009833000), (184, -48282161062799044096668982665550547424), (309, -321011124904015266156231614479065801792), (310, -1006095842686974675635994206355120866592), (311, 244673113493914074814200925670019666000), (312, 495218381711682087423942673556119803984), (313, 16637771717586157087365662945561337288)]

/-- Row 54 of the scaled inverse, sparse. -/
noncomputable def bSp54 : List (ℕ × ℤ) := [(52, 6524616359837708661712024684533857760), (53, 1423671289716588029985563786165287763232), (54, 2296447471450878858633908954799766802928), (55, -286865632620864590826605351963338612848), (181, -1426281136260523113450248596039101306336), (182, 2129634779851028107182804857031851172864), (183, 707920875042391389795754678271923566960), (184, -1147462530483458363306421407853354451392), (309, -1426281136260523113450248596039101306336), (310, -2838860578165387038710901940240681511376), (311, -1415841750084782779591509356543847133920), (312, 816881968251681124446345490503638991552), (313, -809704890255859644918462263350651748016)]

/-- Row 55 of the scaled inverse, sparse. -/
noncomputable def bSp55 : List (ℕ × ℤ) := [(52, -189213874435293551189648715851481875040), (53, 24141080531399522048334491332775273712), (54, 286865632620864590826605351963338612848), (55, 450416016040796487946853437388987314032), (181, 51544469242717898427524995007817476304), (182, 206504107788863479143185581265496598104), (183, 125598864926875891737956475177276761880), (184, -165507768327883209718761692831008858512), (309, 51544469242717898427524995007817476304), (310, -294260197828680660643212313272476984976), (311, -251197729853751783475912950354553523760), (312, -83515089405922670869913915962033379328), (313, -124620172472900235438699671474596683216)]

/-- Row 56 of the scaled inverse, sparse. -/
noncomputable def bSp56 : List (ℕ × ℤ) := [(56, -953212916293790069587700494608401235330), (57, -626599149689414161850317304618180820780), (58, 330774451529272416116203358015573540850), (185, 60745999903489022330774453170155643980), (186, -292080081727734888193175795379789466260), (187, 529239122446835865785925372824917665360), (188, -264619561223417932892962686412458832680), (314, 1058478244893671731571850745649835330720), (315, 305394273487403715005400333060919470420), (316, 647818642806386354582300161547481764910), (317, -661548903058544832232406716031147081700)]

/-- Row 57 of the scaled inverse, sparse. -/
noncomputable def bSp57 : List (ℕ × ℤ) := [(56, -313299574844707080925158652309090410390), (57, -2968232625421169077450307869286920302420), (58, 293328287205203840706821845787395404150), (185, -626599149689414161850317304618180820780), (186, -1595206600205321312439652420920388623420), (187, 469325259528326145130914953259832646640), (188, -234662629764163072565457476629916323320), (314, 2905822351547721451768005348906623407920), (315, 406914985654878519448612432879535752140), (316, -93615410810171438523453780570445341750), (317, -586656574410407681413643691574790808300)]

/-- Row 58 of the scaled inverse, sparse. -/
noncomputable def bSp58 : List (ℕ × ℤ) := [(56, 330774451529272416116203358015573540850), (57, 586656574410407681413643691574790808300), (58, 58665657441040768141364369157479080830), (185, 661548903058544832232406716031147081700), (186, 861261779453577234415774781248097144100), (187, -299569314592548603275052097825425093600), (188, -833801258949260279115561672280766510520), (314, -599138629185097206550104195650850187200), (315, -312051369367238128411512601901484472500), (316, -18723082162034287704690756114089068350), (317, -117331314882081536282728738314958161660)]

/-- Row 59 of the scaled inverse, sparse. -/
noncomputable def bSp59 : List (ℕ × ℤ) := [(59, -175292539528907153005500781994877455760), (60, 610277730211750828982113833611795586720), (61, 207754120923149218376889815697632540160), (189, -895939646481081004250337330196040329440), (190, 2077541209231492183768898156976325401600), (191, -831016483692596873507559262790530160640), (318, 1480248111577438180935339936845631848640), (319, 1558155906923619137826673617732244051200), (320, -623262362769447655130669447092897620480), (321, 415508241846298436753779631395265080320)]

/-- Row 60 of the scaled inverse, sparse. -/
noncomputable def bSp60 : List (ℕ × ℤ) := [(59, -610277730211750828982113833611795586720), (60, 618934151916882046414484242599196942560), (61, 43282108525656087161852044937006779200), (189, 305138865105875414491056916805897793360), (190, 432821085256560871618520449370067792000), (191, -173128434102624348647408179748027116800), (318, 636246995327144481279225060573999654240), (319, 324615813942420653713890337027550844000), (320, -129846325576968261485556134811020337600), (321, 86564217051312174323704089874013558400)]

/-- Row 61 of the scaled inverse, sparse. -/
noncomputable def bSp61 : List (ℕ × ℤ) := [(59, -103877060461574609188444907848816270080), (60, 21641054262828043580926022468503389600), (61, 572405885251801752715493294291914654920), (189, 51938530230787304594222453924408135040), (190, -177456644955189957363593384241727794720), (191, -322451708516137849355797734780700505040), (318, -142830958134665087634111748292122371360), (319, -133092483716392468022695038181295846040), (320, 249954176735663903359695559511214149880), (321, 161225854258068924677898867390350252520)]

/-- Row 62 of the scaled inverse, sparse. -/
noncomputable def bSp62 : List (ℕ × ℤ) := [(62, -786868732996427664602470176954783245856), (192, 1180303099494641496903705265432174868784), (322, 1180303099494641496903705265432174868784), (323, -5114646764476779819916056150206091098064), (324, 2557323382238389909958028075103045549032)]

/-- Row 63 of the scaled inverse, sparse. -/
noncomputable def bSp63 : List (ℕ × ℤ) := [(63, 655723944163689720502058480795652704880), (323, -655723944163689720502058480795652704880), (324, -327861972081844860251029240397826352440)]

/-- Row 64 of the scaled inverse, sparse. -/
noncomputable def bSp64 : List (ℕ × ℤ) := [(64, 436103484395946751912852291055481942480), (65, 263544551721291562307047427688204914880), (195, -47061527093087778983401326372893734800), (196, -87848183907097187435682475896068304960), (325, -141184581279263336950203979118681204400), (326, 6274870279078370531120176849719164640), (327, 87848183907097187435682475896068304960)]

/-- Row 65 of the scaled inverse, sparse. -/
noncomputable def bSp65 : List (ℕ × ℤ) := [(64, -263544551721291562307047427688204914880), (65, -470615270930877789834013263728937348000), (195, -56473832511705334780081591647472481760), (196, -498852187186730457224054059552673588880), (325, -169421497535116004340244774942417445280), (326, -385904522163319787663890876257728625360), (327, 498852187186730457224054059552673588880)]

/-- Row 66 of the scaled inverse, sparse. -/
noncomputable def bSp66 : List (ℕ × ℤ) := [(66, -54308424823373075010906683992277984760), (197, -470673015135899983427857927933075867920), (198, -277576393541684605611300829293865255440), (328, -235336507567949991713928963966537933960), (329, 36205616548915383340604455994851989840)]

/-- Row 67 of the scaled inverse, sparse. -/
noncomputable def bSp67 : List (ℕ × ℤ) := [(67, 2892899753663337002214963885863173698000), (199, -925727921172267840708788443476215583360), (330, -694295940879200880531591332607161687520), (331, -1851455842344535681417576886952431166720)]

/-- Row 68 of the scaled inverse, sparse. -/
noncomputable def bSp68 : List (ℕ × ℤ) := [(68, 655723944163689720502058480795652704880), (332, -655723944163689720502058480795652704880)]

/-- Row 69 of the scaled inverse, sparse. -/
noncomputable def bSp69 : List (ℕ × ℤ) := [(69, 1967171832491069161506175442386958114640), (201, -1967171832491069161506175442386958114640), (333, -1967171832491069161506175442386958114640)]

/-- Row 70 of the scaled inverse, sparse. -/
noncomputable def bSp70 : List (ℕ × ℤ) := [(70, 565232577710576162013481058207426610000), (71, 154447263389754559431132740407911922560), (72, 52673809557188382938294218853469727680), (73, 223448509802486771145193621685289590160), (74, -15650511612776671695510996485934973920), (75, -4142782485735001331164675540394551920), (76, 12428347457205003993494026621183655760), (210, 146879239175617743273874395221374162680), (211, 154447263389754559431132740407911922560), (212, -188410859236858720671160352735808870000), (213, -97125233832231697875082948780361161680), (214, 34523187381125011093038962836621266000), (215, 37285042371615011980482079863550967280), (349, -670580196824952927890069495914366065360), (350, 132817245465868000193363361469882415640), (351, 134545661252400141271616161831506722160), (352, -468107343878344464138398109427065448320), (353, -28078859069981675689005023107118629680), (354, 8285564971470002662329351080789103840)]

/-- Row 71 of the scaled inverse, sparse. -/
noncomputable def bSp71 : List (ℕ × ℤ) := [(70, 154447263389754559431132740407911922560), (71, -1568381633472081582385957525008324384720), (72, 283153316214550025623743357414505191360), (73, -299489778739997416493913428717586104160), (74, 53395863149473350490566929187307558080), (75, 14134199068978239835738304784875530080), (76, -42402597206934719507214914354626590240), (210, 308894526779509118862265480815823845120), (211, 398790199018987579120217917378633729920), (212, -51482421129918186477044246802637307520), (213, 331368444839378733926753589956526316320), (214, -117784992241485331964485873207296084000), (215, -127207791620804158521644743063879770720), (349, -720753895818854610678619455236922305280), (350, 125438760319705988018576602745977086240), (351, 929553743367860102607080466024476911200), (352, -485815708229133293357886330364438238880), (353, 95798460356408069997781843541934148320), (354, -28268398137956479671476609569751060160)]

/-- Row 72 of the scaled inverse, sparse. -/
noncomputable def bSp72 : List (ℕ × ℤ) := [(70, -105347619114376765876588437706939455360), (71, -566306632429100051247486714829010382720), (72, -848861245873380457942470616591708373040), (73, -819311202609118160865709946179395163920), (74, 57385209246847796216873653781761571040), (75, 15190202447695004880937143648113357040), (76, -45570607343085014642811430944340071120), (210, -210695238228753531753176875413878910720), (211, -566306632429100051247486714829010382720), (212, 690839817201815309127587960031299190000), (213, 356125857384849558875304145527990926160), (214, -126585020397458374007809530400944642000), (215, -136711822029255043928434292833020213360), (349, 1803070110861137681761529670890356201440), (350, -486996566708182667375665658722902190680), (351, -493334091258800517995925926715524647920), (352, 1716393594220596368507459734565906643840), (353, 102955816589932810859685084726101642160), (354, -30380404895390009761874287296226714080)]

/-- Row 73 of the scaled inverse, sparse. -/
noncomputable def bSp73 : List (ℕ × ℤ) := [(70, -111724254901243385572596810842644795080), (71, 149744889369998708246956714358793052080), (72, -204827800652279540216427486544848790980), (73, -219162820876612036652641638891322967640), (74, -73802902801427245936674404997399239760), (75, -19536062506260153336178518969899798760), (76, 58608187518780460008535556909699396280), (210, -223448509802486771145193621685289590160), (211, 149744889369998708246956714358793052080), (212, 37241418300414461857532270280881598360), (213, -458012132091210261548185278072095282040), (214, 162800520885501277801487658082498323000), (215, 175824562556341380025606670729098188840), (349, 521379856205802466005451783932342377040), (350, 18815513192292446132973043449257463840), (351, -233394798036212199177750206533905703920), (352, 569736386992453647120782088914740077120), (353, -132411090320207705945209961907098636040), (354, 39072125012520306672357037939799597520)]

/-- Row 74 of the scaled inverse, sparse. -/
noncomputable def bSp74 : List (ℕ × ℤ) := [(70, 15650511612776671695510996485934973920), (71, -53395863149473350490566929187307558080), (72, 28692604623423898108436826890880785520), (73, -147605805602854491873348809994798479520), (74, 551694072855233020408367739447967290000), (75, -27537318875767950024800490356740256880), (76, 82611956627303850074401471070220770640), (210, 31301023225553343391021992971869947840), (211, -53395863149473350490566929187307558080), (212, -5216837204258890565170332161978324640), (213, 10126801631796669920624762432075571360), (214, 229477657298066250206670752972835474000), (215, 247835869881911550223204413210662311920), (349, -73035720859624467912384650267696544960), (350, -10740547185238892340056566215837727200), (351, -69966993092413355815225631348885765760), (352, -25777313244573341616135758918010545280), (353, 469082116227929170333966268377746519360), (354, 55074637751535900049600980713480513760)]

/-- Row 75 of the scaled inverse, sparse. -/
noncomputable def bSp75 : List (ℕ × ℤ) := [(70, 4142782485735001331164675540394551920), (71, -14134199068978239835738304784875530080), (72, 7595101223847502440468571824056678520), (73, -39072125012520306672357037939799597520), (74, -27537318875767950024800490356740256880), (75, -2032319117854980358909980732257476362480), (76, 195441856091733592211415869611554743520), (210, 8285564971470002662329351080789103840), (211, -14134199068978239835738304784875530080), (212, -1380927495245000443721558513464850640), (213, 2680623961357942037812437114372945360), (214, -112829899464429742137014398541333972880), (215, 586325568275200776634247608834664230560), (349, -19332984933430006212101819188507908960), (350, -2843086019622059737073796939486457200), (351, -18520674642109417715795020062940349760), (352, -6823406447092943368977112654767497280), (353, -222979174967501542236216359968295000400), (354, 2097466403218891556313786022127994610320)]

/-- Row 76 of the scaled inverse, sparse. -/
noncomputable def bSp76 : List (ℕ × ℤ) := [(70, -12428347457205003993494026621183655760), (71, 42402597206934719507214914354626590240), (72, -22785303671542507321405715472170035560), (73, 117216375037560920017071113819398792560), (74, 82611956627303850074401471070220770640), (75, 195441856091733592211415869611554743520), (76, -586325568275200776634247608834664230560), (210, -24856694914410007986988053242367311520), (211, 42402597206934719507214914354626590240), (212, 4142782485735001331164675540394551920), (213, -8041871884073826113437311343118836080), (214, 338489698393289226411043195624001918640), (215, 208195127665466831603432615882965422960), (349, 57998954800290018636305457565523726880), (350, 8529258058866179211221390818459371600), (351, 55562023926328253147385060188821049280), (352, 20470219341278830106931337964302491840), (353, 668937524902504626708649079904885001200), (354, -390883712183467184422831739223109487040)]

/-- Row 77 of the scaled inverse, sparse. -/
noncomputable def bSp77 : List (ℕ × ℤ) := [(77, 1706611666350920678327229420604767574000), (78, -218642203192271341926019911718449490480), (79, 1614179349181810447030990661386856708760), (80, 151289730897293888534936379512889737040), (81, 397426875136762646238459799363398224160), (82, 269950330281574627633670807114761057920), (216, -1446051500210772195148283398822577033360), (217, 1446051500210772195148283398822577033360), (218, 1109795802268695691382868873694017682560), (219, -1614179349181810447030990661386856708760), (220, -554897901134347845691434436847008841280), (221, 449917217135957712722784678524601763200), (355, -2177521642529671012555810696554522490040), (356, -1513302639799187495901366303848288903520), (357, -302680794501149929707873386205627357360), (358, -958708736784526108123933748540823712080), (359, 1059281448047462601339556224539847867480), (360, 382429634565564055814366976745911498720)]

/-- Row 78 of the scaled inverse, sparse. -/
noncomputable def bSp78 : List (ℕ × ℤ) := [(77, -54660550798067835481504977929612372620), (78, -508014635564925225176477594970721510400), (79, 30982475031378169068691760238490312860), (80, 345595195730221571901138996871205926440), (81, -139636469642646335164864253830383159840), (82, -94847413342174869168587040337618750080), (216, 109321101596135670963009955859224745240), (217, -109321101596135670963009955859224745240), (218, -389928254851163351026413388054654861440), (219, -30982475031378169068691760238490312860), (220, 194964127425581675513206694027327430720), (221, -158079022236958115280978400562697916800), (355, -5843519411750802124702834037894602480), (356, 53199670945130134950329269420138722000), (357, 186097515601393319688151815790637643720), (358, -460658484031545892350851159588477390880), (359, 225946602456959844581898454265817743580), (360, -134367168901414397988831640478293229280)]

/-- Row 79 of the scaled inverse, sparse. -/
noncomputable def bSp79 : List (ℕ × ℤ) := [(77, -807089674590905223515495330693428354380), (78, -61964950062756338137383520476980625720), (79, -2559588168230054021417342092572645740340), (80, -406901483200323917891518440679175310840), (81, -370573707897792197168293596703709154960), (82, -251710443100387152793557914742142067520), (216, 1614179349181810447030990661386856708760), (217, -1614179349181810447030990661386856708760), (218, -1034809599412702739262404760606584055360), (219, 1903864224066364300915283611776993035460), (220, 517404799706351369631202380303292027680), (221, -419517405167311921322596524570236779200), (355, 4347578442342596780778908524193584245120), (356, 1730053299135631988584707841542911239440), (357, 1212648499429280618953505461239619211760), (358, 1425599182269644387711823479689945924680), (359, -1386459424360012931284081231473701007780), (360, -356589794392215133124207045884701262320)]

/-- Row 80 of the scaled inverse, sparse. -/
noncomputable def bSp80 : List (ℕ × ℤ) := [(77, -37822432724323472133734094878222434260), (78, -345595195730221571901138996871205926440), (79, -203450741600161958945759220339587655420), (80, 370117710718262510297290774394393680200), (81, 64447601373529077768398886383253766080), (82, 43775729234849939616270941694285576960), (216, 75644865448646944267468189756444868520), (217, -75644865448646944267468189756444868520), (218, 179966886854383085089113871409840705280), (219, 203450741600161958945759220339587655420), (220, -89983443427191542544556935704920352640), (221, 72959548724749899360451569490475961600), (355, 355779132739717912020202028445918196080), (356, 126767215909252950138784601989701983280), (357, 216750659336444492683341537694622335920), (358, 136951152918749290257847633564414252920), (359, -293434185027353501490316156044508008060), (360, 62015616416037414456383834066904567360)]

/-- Row 81 of the scaled inverse, sparse. -/
noncomputable def bSp81 : List (ℕ × ℤ) := [(77, -198713437568381323119229899681699112080), (78, 279272939285292670329728507660766319680), (79, -370573707897792197168293596703709154960), (80, 128895202747058155536797772766507532160), (81, -374221685334029692136316175178232953040), (82, -588236361593296063593640779016962440400), (216, 397426875136762646238459799363398224160), (217, -397426875136762646238459799363398224160), (218, -451133209614703544378792204682776362560), (219, 370573707897792197168293596703709154960), (220, 225566604807351772189396102341388181280), (221, -980393935988826772656067965028270734000), (355, 751888682691172573964653674471293937600), (356, 386685608241174466610393318299522596480), (357, 161119003433822694420997215958134415200), (358, 1417847230217639710904775500431582853760), (359, -145007103090440424978897494362320973680), (360, 642044028777799114371973811516188462080)]

/-- Row 82 of the scaled inverse, sparse. -/
noncomputable def bSp82 : List (ℕ × ℤ) := [(77, -134975165140787313816835403557380528960), (78, 189694826684349738337174080675237500160), (79, -251710443100387152793557914742142067520), (80, 87551458469699879232541883388571153920), (81, -588236361593296063593640779016962440400), (82, -659371921599927215470081059270176502960), (216, 269950330281574627633670807114761057920), (217, -269950330281574627633670807114761057920), (218, -306430104643949577313896591859999038720), (219, 251710443100387152793557914742142067520), (220, 153215052321974788656948295929999519360), (221, -443229258502855638614743284654641466720), (355, 510716841073249295523160986433331731200), (356, 262654375409099637697625650165713461760), (357, 109439323087124849040677354235713942400), (358, 963066043166698671557960717274282693120), (359, -98495390778412364136609618812142548160), (360, 213406680019893455629320840759642187680)]

/-- Row 83 of the scaled inverse, sparse. -/
noncomputable def bSp83 : List (ℕ × ℤ) := [(83, -450457412370478951375162302466121857080), (84, -350798515468452595204969457737162262160), (85, -187300073823709821650961355398369080160), (86, 888596494755548069269891880081876620080), (87, -372008221381509114348339252422582828160), (88, 295800244985871706352256538163912649600), (222, -257716297455057465206949073753965359280), (223, -977687279923887681098411964120336896760), (224, 295920488987898483468659894480239443360), (225, 217240830328377323635397078163740726400), (226, -474937087116430325989612259198318286720), (227, -295800244985871706352256538163912649600), (361, -534170618559287697720087840135522746160), (362, -642520484718916111025878827505657823400), (363, -591840977975796966937319788960478886720), (364, 435597257786669746072980851040068928240), (365, -20040667004462852733892719387798960000), (366, 282252754090854817904145059857760552640)]

/-- Row 84 of the scaled inverse, sparse. -/
noncomputable def bSp84 : List (ℕ × ℤ) := [(83, -350798515468452595204969457737162262160), (84, -1866210292233752719908279570897791587320), (85, -880887518181164691918254480690703286800), (86, 2219477149854921656474973481906217754720), (87, 1508968702323365317549363603877451959520), (88, -1142197775252355828715481648788213926240), (222, -1648812476680507103926466999765513102400), (223, -1216141156276488934352634485756062822320), (224, 733348127694309170091336280557727343280), (225, -295078780973711043653836400265951887040), (226, 1253891092690562127952377071509546796640), (227, 1142197775252355828715481648788213926240), (361, -1478005871801470210075499352423302566320), (362, 430547009701545107184039885754343590320), (363, -1466696255388618340182672561115454686560), (364, -1768104547024572234824963411921386411800), (365, -466386402527859508823151365592857397120), (366, -654868875704832638785412391435106615920)]

/-- Row 85 of the scaled inverse, sparse. -/
noncomputable def bSp85 : List (ℕ × ℤ) := [(83, -93650036911854910825480677699184540080), (84, -440443759090582345959127240345351643400), (85, 583463979167931494494552632256378921440), (86, 621661490478437691805352155409523739200), (87, 469592909248573565260574200694905230720), (88, -368307378208018307543480396908969286880), (222, -447588256877673352958759994807101972640), (223, -329608850222400538914333555771129495120), (224, 288866174202327559306329657255734209440), (225, -222511525750551053904410863362731852880), (226, 540176138438291732589344358378733167840), (227, 368307378208018307543480396908969286880), (361, -356062530668291504523071945363024122320), (362, 250247808884727642088118386995445613520), (363, -577732348404655118612659314511468418880), (364, -795864988414731039194714618687966199000), (365, -23026726388127817791242734576581005040), (366, -313055259276714222556138169556807554160)]

/-- Row 86 of the scaled inverse, sparse. -/
noncomputable def bSp86 : List (ℕ × ℤ) := [(83, -888596494755548069269891880081876620080), (84, -2219477149854921656474973481906217754720), (85, -1243322980956875383610704310819047478400), (86, 3109071224479136321080952466242064811920), (87, 533540450919036254684122102403661956640), (88, -371113071588643106926225377623261141280), (222, -2402541962718354995248172175940631988000), (223, -1897893473397419353255412077321046865360), (224, 1357608224660992211801183191914535680960), (225, 228570487408233656380957762190976405120), (226, 61328894515212876666319253042084328480), (227, 371113071588643106926225377623261141280), (361, -2072049096406979817163243574658729583200), (362, -591745228122331199974257857078959402800), (363, -2715216449321984423602366383829071361920), (364, -625847763141592154376431967903863966400), (365, -475979201800662394331774680606483832640), (366, 46781597010751119231816904624252038960)]

/-- Row 87 of the scaled inverse, sparse. -/
noncomputable def bSp87 : List (ℕ × ℤ) := [(83, 186004110690754557174169626211291414080), (84, -754484351161682658774681801938725979760), (85, -469592909248573565260574200694905230720), (86, 266770225459518127342061051201830978320), (87, 628065596956752710078982762182780384640), (88, -152088621896868589397511847434006307440), (222, -644454409084846776314699474926580423040), (223, -367634902492979665151743107880623144000), (224, 576342862159012360823109419300581024320), (225, 213499905820877591125070437211351587200), (226, 684186144791583518684793674041746738960), (227, 152088621896868589397511847434006307440), (361, -378986826980618734400341450484956377120), (362, 333579129030062457405948080067623444640), (363, -1152685724318024721646218838601162048640), (364, -865607622960650903533813165086361457520), (365, -314892320418789984056745002167355792160), (366, -475117453119470491664217293672808477360)]

/-- Row 88 of the scaled inverse, sparse. -/
noncomputable def bSp88 : List (ℕ × ℤ) := [(83, -295800244985871706352256538163912649600), (84, 1142197775252355828715481648788213926240), (85, 736614756416036615086960793817938573760), (86, -371113071588643106926225377623261141280), (87, -304177243793737178795023694868012614880), (88, -996201516124843946549073188048098502640), (222, 970609584360144883607892185389879230720), (223, 548472974578139353621175944205281937280), (224, -875857310763044515882047408124365747840), (225, -278485108694015801590173228612854348160), (226, -1025881743958453431447968305461428762400), (227, -970970316366225214957102254338859612000), (361, 564265020177656081575483407082867517760), (362, -501096837779589169758253555572525195840), (363, 1751714621526089031764094816248731495680), (364, 1324567844992967788593905395217184462240), (365, 925798652938165944894908064838760756160), (366, 526668728877283769846700665511356668800)]

/-- Row 89 of the scaled inverse, sparse. -/
noncomputable def bSp89 : List (ℕ × ℤ) := [(89, -1710654027111314929892226336533174130120), (90, 269414261161510041019696879151308696320), (91, 1477074068870432037271644968343163658160), (92, 35493641824505296829907079213816439520), (93, 19758343575067391014089041353943520720), (94, -124033082902270338007984244821225089840), (228, -655723944163689720502058480795652704880), (229, 35623417480170764094367434165238071840), (230, -1205550953304358153204467321231253436640), (231, -105896935023021287799649640360051973120), (232, -70597956682014191866433093573367982080), (233, -53435126220256146141551151247857107760), (367, -1240849931645365249137683868017937427680), (368, -398135489624695383956311446592640253720), (369, -162446676979248648288249310442028256560), (370, 472448274450133576267922200650452460960), (371, 70792620165512392763123626000500430560)]

/-- Row 90 of the scaled inverse, sparse. -/
noncomputable def bSp90 : List (ℕ × ℤ) := [(89, -269414261161510041019696879151308696320), (90, 390769246442320281842908344520469191920), (91, 10034017740316355311230171471281662560), (92, -10671098231765012791308277596442403040), (93, -46480330855274968650698492714852357520), (94, 33367090739623435519090808305293782640), (229, -13325600279467752291633719784612155040), (230, -20068035480632710622460342942563325120), (231, 20068035480632710622460342942563325120), (232, 13378690320421807081640228628375550080), (233, 19988400419201628437450579676918232560), (367, -13378690320421807081640228628375550080), (368, 6742435201164958330826623157951170080), (369, 103764485044700087067721535135555605680), (370, -6689345160210903540820114314187775040), (371, -17360443391975916332128391910630178080)]

/-- Row 91 of the scaled inverse, sparse. -/
noncomputable def bSp91 : List (ℕ × ℤ) := [(89, -1477074068870432037271644968343163658160), (90, 10034017740316355311230171471281662560), (91, 1542752348424037151930808242394457033200), (92, 55850723083665639086847303639091582080), (93, -60124471380467049682371265562044882800), (94, -203998482365955530600010232160845441200), (229, 50170088701581776556150857356408312800), (230, -1774056808520694862857499523197608656640), (231, -193115023970374298648675919189349458000), (232, -128743349313582865765783946126232972000), (233, -75255133052372664834226286034612469200), (367, -1182704539013796575238333015465072437760), (368, -142944935268792522092525061832941145200), (369, -132034931852734262746187494439563464480), (370, 720095618820481153384950453858769190880), (371, 120222397740457071969739276702208068080)]

/-- Row 92 of the scaled inverse, sparse. -/
noncomputable def bSp92 : List (ℕ × ℤ) := [(89, -17746820912252648414953539606908219760), (90, -5335549115882506395654138798221201520), (91, 27925361541832819543423651819545791040), (92, 501125744905482172003104727756646348400), (93, -61703900098850179685064903664005885240), (94, -578473510405460496476754237382932638760), (229, -26677745579412531978270693991106007600), (230, -55850723083665639086847303639091582080), (231, 55850723083665639086847303639091582080), (232, -618490128774579294444160278369591650160), (233, 40016618369118797967406040986659011400), (367, -37233815389110426057898202426061054720), (368, 29172977504253107108576609647985574480), (369, -23465798101692217182876908943420607680), (370, -18616907694555213028949101213030527360), (371, -173215106952762761527902854252036883840)]

/-- Row 93 of the scaled inverse, sparse. -/
noncomputable def bSp93 : List (ℕ × ℤ) := [(89, 19758343575067391014089041353943520720), (90, 46480330855274968650698492714852357520), (91, 60124471380467049682371265562044882800), (92, 123407800197700359370129807328011770480), (93, -216063194172764481628989366906076964040), (94, -268436519573939531970410341278666171000), (229, 232401654276374843253492463574261787600), (230, -120248942760934099364742531124089765600), (231, 120248942760934099364742531124089765600), (232, 80165961840622732909828354082726510400), (233, -348602481414562264880238695361392681400), (367, -80165961840622732909828354082726510400), (368, 352650597037308942618234994698351553200), (369, 106551712194787963543063249433133845280), (370, -40082980920311366454914177041363255200), (371, 83324819277388992915215630286648515280)]

/-- Row 94 of the scaled inverse, sparse. -/
noncomputable def bSp94 : List (ℕ × ℤ) := [(89, -62016541451135169003992122410612544920), (90, -16683545369811717759545404152646891320), (91, 101999241182977765300005116080422720600), (92, 578473510405460496476754237382932638760), (93, -134218259786969765985205170639333085500), (94, -722460337727976343823157035274730411620), (229, -83417726849058588797727020763234456600), (230, -203998482365955530600010232160845441200), (231, 203998482365955530600010232160845441200), (232, 135998988243970353733340154773896960800), (233, 125126590273587883196590531144851684900), (367, -135998988243970353733340154773896960800), (368, 120580755516896941802283211397610984600), (369, -14652851303319122041796440878697031040), (370, -67999494121985176866670077386948480400), (371, -145249927880214400891974320799668546520)]

/-- Row 95 of the scaled inverse, sparse. -/
noncomputable def bSp95 : List (ℕ × ℤ) := [(95, 604537091904114356688317238414518175120), (96, 93354961479790504700088858521671274160), (97, 434722543459317345697972995856836980160), (98, 17030402482934120275246729027005300240), (99, -74265382482567025977289997739170784000), (100, 4903203093451300237818805532552071080), (234, 409202257478944313134867887542831019840), (235, 41774277646443952112225623728283566000), (236, 121204479910753139441572607673860318160), (237, 383681971498571280571762779228825059520), (238, -111398073723850538965934996608756176000), (372, -409202257478944313134867887542831019840), (373, 1260114755768974778502844693457048270880), (374, -144935645313137057287952093315058982320), (375, -1151045914495713841715288337686475178560), (376, -154708294508002127297236390744827137760)]

/-- Row 96 of the scaled inverse, sparse. -/
noncomputable def bSp96 : List (ℕ × ℤ) := [(95, -93354961479790504700088858521671274160), (96, -24769192907537979686743879927780255800), (97, -828801668505448009906556374769145949440), (98, 41006306077590134002687738524389868120), (99, 121423900358997087472869146303544231840), (100, -189980131563216773328154975466516261820), (234, -551015381028609802285138469589311230560), (235, 177595535109447783484783035502626133920), (236, -562096113664929177865613670388348871400), (237, -273229093551771594663720564409476511680), (238, 182135850538495631209303719455316347760), (372, 551015381028609802285138469589311230560), (373, -742282497913257424643013527403011986080), (374, 227133920924523742858270795358186645520), (375, 819687280655314783991161693228429535040), (376, 75902596596387253595425709052966139920)]

/-- Row 97 of the scaled inverse, sparse. -/
noncomputable def bSp97 : List (ℕ × ℤ) := [(95, -217361271729658672848986497928418490080), (96, -414400834252724004953278187384572974720), (97, -2204652271475095992301736866975624689840), (98, -169848305436834541456697556193017181680), (99, 272756495663246168134774173514772697600), (100, -53774888315786032900828621090226844960), (234, -716019558108058721820135519111614317920), (235, -153425528810575969575810472602059642400), (236, -516684520126441318003818502452612736320), (237, -1194558677232090612844709613634562060640), (238, 409134743494869252202161260272159046400), (372, 716019558108058721820135519111614317920), (373, -3411987970193391886661175691584857724000), (374, 675376139694872040330745902167086307040), (375, 3583676031696271838534128840903686181920), (376, 460901090784422222354967720059894681520)]

/-- Row 98 of the scaled inverse, sparse. -/
noncomputable def bSp98 : List (ℕ × ℤ) := [(95, -17030402482934120275246729027005300240), (96, 41006306077590134002687738524389868120), (97, -339696610873669082913395112386034363360), (98, 13882562975434404287800232531924538600), (99, -325687459178093939376769953721599874560), (100, -162696042748882773898089229706204995380), (234, -251320805719414322000420015076421130400), (235, 183199195787677840899433098968399929440), (236, 163139103269375361268976471169989821080), (237, -162945000565159561087444917766807897440), (238, -488531188767140909065154930582399811840), (372, 251320805719414322000420015076421130400), (373, -210812415274377762376443652673237066400), (374, 101186583632497572894057621919620193200), (375, 488835001695478683262334753300423692320), (376, 244316229871626750232107435744203886000)]

/-- Row 99 of the scaled inverse, sparse. -/
noncomputable def bSp99 : List (ℕ × ℤ) := [(95, 37132691241283512988644998869585392000), (96, 60711950179498543736434573151772115920), (97, 272756495663246168134774173514772697600), (98, -162843729589046969688384976860799937280), (99, -611074696028716090338742312457920936560), (100, 55471177165671938835082631265860177640), (234, 173645967041056718921445340168315687680), (235, -25115202075922666966865344689974119680), (236, 43968482128883432425191010025122702800), (237, 74535438418867269708116506821858677760), (238, 66973872202460445244974252506597652480), (372, -173645967041056718921445340168315687680), (373, 272486439726945924403947664432084803840), (374, -146539102434919754439734490993518351520), (375, -223606315256601809124349520465576033280), (376, -59592343276920449935716337579795223040)]

/-- Row 100 of the scaled inverse, sparse. -/
noncomputable def bSp100 : List (ℕ × ℤ) := [(95, 4903203093451300237818805532552071080), (96, 189980131563216773328154975466516261820), (97, 107549776631572065801657242180453689920), (98, 162696042748882773898089229706204995380), (99, -110942354331343877670165262531720355280), (100, -500190713162770442433312988087302391650), (234, 80155977593116092355943227105300466640), (235, -60543165219310891404668004975092182320), (236, 149618021417009512391709638816454806940), (237, 52762178554660118910229212030147243360), (238, -166413531497015816505247893797580532920), (372, -80155977593116092355943227105300466640), (373, 64594004263814547367065641215410588720), (374, 215220515817945282441080524887527998920), (375, -158286535663980356730687636090441730080), (376, 29090087888341879379968025250786555960)]

/-- Row 101 of the scaled inverse, sparse. -/
noncomputable def bSp101 : List (ℕ × ℤ) := [(101, 376373169316199339673837622283632018320), (102, 42652992955036231568493665484399011520), (103, -85898388590003521908771965211636898200), (104, 224323148133894254915781499954987393920), (105, 28040393516736781864472687494373424240), (239, 461679155226271802810824953252430041360), (240, 85305985910072463136987330968798023040), (242, 27250523276828703502093175170588257360), (243, -140201967583683909322363437471867121200), (377, -376373169316199339673837622283632018320), (378, -40283382235311996481355128513043510880), (379, 12242988718575214616882441018670086640), (380, -251178736290768919236684918963683067840)]

/-- Row 102 of the scaled inverse, sparse. -/
noncomputable def bSp102 : List (ℕ × ℤ) := [(101, 85305985910072463136987330968798023040), (102, 770320951470353422910619393771483999720), (103, -1045886931418284261585771755732034094980), (104, -1121615740669471274578907499774936969600), (105, -140201967583683909322363437471867121200), (239, -341223943640289852547949323875192092160), (240, -426529929550362315684936654843990115200), (242, -136252616384143517510465875852941286800), (243, 701009837918419546611817187359335606000), (377, -85305985910072463136987330968798023040), (378, 201416911176559982406775642565217554400), (379, -61214943592876073084412205093350433200), (380, 1255893681453844596183424594818415339200)]

/-- Row 103 of the scaled inverse, sparse. -/
noncomputable def bSp103 : List (ℕ × ℤ) := [(101, 171796777180007043817543930423273796400), (102, 1045886931418284261585771755732034094980), (103, -2044825950452032115507611247719087333530), (104, -2040234829682566410026280332337086051040), (105, 236763604412446489123258819054603772280), (239, -687187108720028175270175721693095185600), (240, -858983885900035219087719652116368982000), (241, 983585916245534580753087721193479057320), (242, -684225095320372881411252550478900809800), (243, 783353810428836715889881347113939253240), (377, -171796777180007043817543930423273796400), (378, 241700293411871978888130771078261065280), (379, -478463897824318468011389590132864837560), (380, 2201368358623814395951700846389260094560)]

/-- Row 104 of the scaled inverse, sparse. -/
noncomputable def bSp104 : List (ℕ × ℤ) := [(101, -224323148133894254915781499954987393920), (102, 560807870334735637289453749887468484800), (103, -1020117414841283205013140166168543025520), (104, 1565127880377857275055003669580308172720), (105, 441537464108615804570147388995908285920), (239, 897292592535577019663125999819949575680), (240, 1121615740669471274578907499774936969600), (242, -734579323114512877012946461120205198400), (243, -2207687320543079022850736944979541429600), (377, 224323148133894254915781499954987393920), (378, -966801173647487915552523084313044261120), (379, 525263709538872110982375695317135975200), (380, -2209661996142849218756685725789004346800)]

/-- Row 105 of the scaled inverse, sparse. -/
noncomputable def bSp105 : List (ℕ × ℤ) := [(101, -56080787033473563728945374988746848480), (102, 140201967583683909322363437471867121200), (103, 236763604412446489123258819054603772280), (104, 883074928217231609140294777991816571840), (105, -217477606054690909108492393148849280960), (239, 224323148133894254915781499954987393920), (240, 280403935167367818644726874943734242400), (242, -183644830778628219253236615280051299600), (243, -879783802217614615963713476642711709840), (377, 56080787033473563728945374988746848480), (378, -241700293411871978888130771078261065280), (379, 459177899466562887996623164227110346240), (380, -1044208457158479595065715292043990615360)]

/-- Row 106 of the scaled inverse, sparse. -/
noncomputable def bSp106 : List (ℕ × ℤ) := [(106, 2646384395550174633190397212046932707456), (107, 1906492900344578470952253612820793237472), (108, -753593189561255350427738851063660571280), (109, 1287959269431963689821953672726983521824), (110, 354286668339187580330962940370188476368), (244, 679212563059105471684221769659974592816), (245, -334712819259674454345826866316586903088), (246, 753593189561255350427738851063660571280), (247, 206177876970871593710099980031269905216), (381, -567641623305880653568946147554445625120), (382, -321011124904015266156231614479065801792), (383, -1426281136260523113450248596039101306336), (384, 51544469242717898427524995007817476304)]

/-- Row 107 of the scaled inverse, sparse. -/
noncomputable def bSp107 : List (ℕ × ℤ) := [(106, 953246450172289235476126806410396618736), (107, 3384318505847819482830027203867712020112), (108, 1164644020231030996115596406189293610160), (109, 1013925382318779926030048635976561495904), (110, -976735069067704986658290095274718506672), (244, 953246450172289235476126806410396618736), (245, -2272523878131473926874298197623142657808), (246, -1164644020231030996115596406189293610160), (247, -1177040791314722642572849253089907939904), (381, -195738490795131259851360740536015732800), (382, -1006095842686974675635994206355120866592), (383, -2838860578165387038710901940240681511376), (384, -294260197828680660643212313272476984976)]

/-- Row 108 of the scaled inverse, sparse. -/
noncomputable def bSp108 : List (ℕ × ℤ) := [(106, -753593189561255350427738851063660571280), (107, 2329288040462061992231192812378587220320), (108, -685084717782959409479762591876055064800), (109, 97869245397565629925680370268007866400), (110, -929757831276873484293963517546074730800), (244, -753593189561255350427738851063660571280), (245, -1556121001821293515818317887261325075760), (246, -1282087114708109752026412850510903049840), (247, -1004790919415007133903651801418214095040), (381, 1272300190168353189033844813484102263200), (382, 244673113493914074814200925670019666000), (383, -1415841750084782779591509356543847133920), (384, -251197729853751783475912950354553523760)]

/-- Row 109 of the scaled inverse, sparse. -/
noncomputable def bSp109 : List (ℕ × ℤ) := [(106, -643979634715981844910976836363491760912), (107, -1013925382318779926030048635976561495904), (108, -48934622698782814962840185134003933200), (109, -667468253611397596093140125227813648848), (110, -150718637912251070085547770212732114256), (244, -643979634715981844910976836363491760912), (245, 816229506615697353580174288035185605776), (246, 48934622698782814962840185134003933200), (247, -334060357623690683479655663848133517312), (381, 371903132510749393717585407018429892320), (382, 495218381711682087423942673556119803984), (383, 816881968251681124446345490503638991552), (384, -83515089405922670869913915962033379328)]

/-- Row 110 of the scaled inverse, sparse. -/
noncomputable def bSp110 : List (ℕ × ℤ) := [(106, -177143334169593790165481470185094238184), (107, 976735069067704986658290095274718506672), (108, 464878915638436742146981758773037365400), (109, -150718637912251070085547770212732114256), (110, -732061955573790911844089169604698840672), (244, -177143334169593790165481470185094238184), (245, -672361715881275877589424143741214042168), (246, -464878915638436742146981758773037365400), (247, -498480689891600941754798685898386732864), (381, 401263906130019082695289518098832252240), (382, 16637771717586157087365662945561337288), (383, -809704890255859644918462263350651748016), (384, -124620172472900235438699671474596683216)]

/-- Row 111 of the scaled inverse, sparse. -/
noncomputable def bSp111 : List (ℕ × ℤ) := [(111, -2925793639187224691986342155428318414160), (112, -998564381975162010916840326084750312000), (113, -59913862918509720655010419565085018720), (114, -1198277258370194413100208391301700374400), (248, 1058478244893671731571850745649835330720), (249, 1378018847125723575065239649996955430560), (250, -958621806696155530480166713041360299520), (251, -479310903348077765240083356520680149760), (385, 1058478244893671731571850745649835330720), (386, 2905822351547721451768005348906623407920), (387, -599138629185097206550104195650850187200)]

/-- Row 112 of the scaled inverse, sparse. -/
noncomputable def bSp112 : List (ℕ × ℤ) := [(111, -499282190987581005458420163042375156000), (112, -28292657489296256975977142572401258840), (113, -277101615998107458029423190488518211580), (114, -624102738734476256823025203802968945000), (248, 305394273487403715005400333060919470420), (249, 471821670483264050158207054075044522420), (250, -499282190987581005458420163042375156000), (251, -249641095493790502729210081521187578000), (385, 305394273487403715005400333060919470420), (386, 406914985654878519448612432879535752140), (387, -312051369367238128411512601901484472500)]

/-- Row 113 of the scaled inverse, sparse. -/
noncomputable def bSp113 : List (ℕ × ℤ) := [(111, -29956931459254860327505209782542509360), (112, -277101615998107458029423190488518211580), (113, -370717026808278896552876971058963553330), (114, -37446164324068575409381512228178136700), (248, 647818642806386354582300161547481764910), (249, 657804286626137974691468564808329268030), (250, -29956931459254860327505209782542509360), (251, -14978465729627430163752604891271254680), (385, 647818642806386354582300161547481764910), (386, -93615410810171438523453780570445341750), (387, -18723082162034287704690756114089068350)]

/-- Row 114 of the scaled inverse, sparse. -/
noncomputable def bSp114 : List (ℕ × ℤ) := [(111, 599138629185097206550104195650850187200), (112, 624102738734476256823025203802968945000), (113, 37446164324068575409381512228178136700), (114, -234662629764163072565457476629916323320), (248, -661548903058544832232406716031147081700), (249, -861261779453577234415774781248097144100), (250, 599138629185097206550104195650850187200), (251, 299569314592548603275052097825425093600), (385, -661548903058544832232406716031147081700), (386, -586656574410407681413643691574790808300), (387, -117331314882081536282728738314958161660)]

/-- Row 115 of the scaled inverse, sparse. -/
noncomputable def bSp115 : List (ℕ × ℤ) := [(115, -525877618586721459016502345984632367280), (116, -1071232186009988157255838112190917785200), (117, 856985748807990525804670489752734228160), (118, 571323832538660350536446993168489485440), (252, 740124055788719090467669968422815924320), (253, -1428309581346650876341117482921223713600), (254, 1142647665077320701072893986336978970880), (388, 1480248111577438180935339936845631848640), (389, 636246995327144481279225060573999654240), (390, -142830958134665087634111748292122371360)]

/-- Row 116 of the scaled inverse, sparse. -/
noncomputable def bSp116 : List (ℕ × ℤ) := [(115, -1071232186009988157255838112190917785200), (116, -1489986585995710800546756646956458373960), (117, 798554902298354808136170229087775076240), (118, 532369934865569872090780152725183384160), (252, 779077953461809568913336808866122025600), (253, -1330924837163924680226950381812958460400), (254, 1064739869731139744181560305450366768320), (388, 1558155906923619137826673617732244051200), (389, 324615813942420653713890337027550844000), (390, -133092483716392468022695038181295846040)]

/-- Row 117 of the scaled inverse, sparse. -/
noncomputable def bSp117 : List (ℕ × ℤ) := [(115, 428492874403995262902335244876367114080), (116, 399277451149177404068085114543887538120), (117, 467446772077085741348002085319673215360), (118, -16230790697121032685694516851377542200), (252, -311631181384723827565334723546448810240), (253, 532369934865569872090780152725183384160), (254, -32461581394242065371389033702755084400), (388, -623262362769447655130669447092897620480), (389, -129846325576968261485556134811020337600), (390, 249954176735663903359695559511214149880)]

/-- Row 118 of the scaled inverse, sparse. -/
noncomputable def bSp118 : List (ℕ × ℤ) := [(115, -285661916269330175268223496584244742720), (116, -266184967432784936045390076362591692080), (117, 16230790697121032685694516851377542200), (118, -153110458909508408335051608964661481420), (252, 207754120923149218376889815697632540160), (253, -354913289910379914727186768483455589440), (254, 677364998426517764082984503264156094480), (388, 415508241846298436753779631395265080320), (389, 86564217051312174323704089874013558400), (390, 161225854258068924677898867390350252520)]

/-- Row 119 of the scaled inverse, sparse. -/
noncomputable def bSp119 : List (ℕ × ℤ) := [(119, 1770454649241962245355557898148262303176), (120, -3835985073357584864937042112654568323548), (121, 3835985073357584864937042112654568323548), (255, -786868732996427664602470176954783245856), (391, 1180303099494641496903705265432174868784)]

/-- Row 120 of the scaled inverse, sparse. -/
noncomputable def bSp120 : List (ℕ × ℤ) := [(119, -7671970146715169729874084225309136647096), (120, 16950463956631379274978211728567622421148), (121, -16294740012467689554476153247771969716268), (255, 4721212397978565987614821061728699475136), (256, -1967171832491069161506175442386958114640), (391, -5114646764476779819916056150206091098064), (392, -655723944163689720502058480795652704880)]

/-- Row 121 of the scaled inverse, sparse. -/
noncomputable def bSp121 : List (ℕ × ℤ) := [(119, 3835985073357584864937042112654568323548), (120, -8147370006233844777238076623885984858134), (121, 8475231978315689637489105864283811210574), (255, -2360606198989282993807410530864349737568), (256, 983585916245534580753087721193479057320), (257, 983585916245534580753087721193479057320), (391, 2557323382238389909958028075103045549032), (392, -327861972081844860251029240397826352440)]

/-- Row 122 of the scaled inverse, sparse. -/
noncomputable def bSp122 : List (ℕ × ℤ) := [(122, 611799852210141126784217242847618552400), (123, -847107487675580021701223874712087226400), (124, -28236916255852667390040795823736240880), (258, -451790660093642678240652733179779854080), (259, 56473832511705334780081591647472481760), (393, -141184581279263336950203979118681204400), (394, -169421497535116004340244774942417445280)]

/-- Row 123 of the scaled inverse, sparse. -/
noncomputable def bSp123 : List (ℕ × ℤ) := [(122, 847107487675580021701223874712087226400), (123, -1273798666652909217817395900492990421920), (124, -64317420360553297943981812709621437560), (258, 282369162558526673900407958237362408800), (259, 128634840721106595887963625419242875120), (393, 6274870279078370531120176849719164640), (394, -385904522163319787663890876257728625360)]

/-- Row 124 of the scaled inverse, sparse. -/
noncomputable def bSp124 : List (ℕ × ℤ) := [(122, 56473832511705334780081591647472481760), (123, -128634840721106595887963625419242875120), (124, -900443885047746171215745377934700125840), (258, 18824610837235111593360530549157493920), (259, -166284062395576819074684686517557862960), (393, 87848183907097187435682475896068304960), (394, 498852187186730457224054059552673588880)]

/-- Row 125 of the scaled inverse, sparse. -/
noncomputable def bSp125 : List (ℕ × ℤ) := [(125, -1019791532794449964093692177188331047160), (126, -156891005045299994475952642644358622640), (260, -72411233097830766681208911989703979680), (261, -108616849646746150021813367984555969520), (395, -235336507567949991713928963966537933960)]

/-- Row 126 of the scaled inverse, sparse. -/
noncomputable def bSp126 : List (ℕ × ℤ) := [(125, 156891005045299994475952642644358622640), (126, 24137077699276922227069637329901326560), (260, 313782010090599988951905285288717245280), (261, 470673015135899983427857927933075867920), (395, 36205616548915383340604455994851989840)]

/-- Row 127 of the scaled inverse, sparse. -/
noncomputable def bSp127 : List (ℕ × ℤ) := [(127, -231431980293066960177197110869053895840), (128, -694295940879200880531591332607161687520), (262, 347147970439600440265795666303580843760), (396, -694295940879200880531591332607161687520)]

/-- Row 128 of the scaled inverse, sparse. -/
noncomputable def bSp128 : List (ℕ × ℤ) := [(127, 694295940879200880531591332607161687520), (128, 115715990146533480088598555434526947920), (262, 925727921172267840708788443476215583360), (396, -1851455842344535681417576886952431166720)]

/-- Row 129 of the scaled inverse, sparse. -/
noncomputable def bSp129 : List (ℕ × ℤ) := [(129, 655723944163689720502058480795652704880), (263, -1967171832491069161506175442386958114640), (397, -655723944163689720502058480795652704880)]

/-- Row 130 of the scaled inverse, sparse. -/
noncomputable def bSp130 : List (ℕ × ℤ) := [(130, -3934343664982138323012350884773916229280), (264, -983585916245534580753087721193479057320), (398, -1967171832491069161506175442386958114640)]

/-- Row 131 of the scaled inverse, sparse. -/
noncomputable def bSp131 : List (ℕ × ℤ) := [(265, 983585916245534580753087721193479057320)]

/-- Row 132 of the scaled inverse, sparse. -/
noncomputable def bSp132 : List (ℕ × ℤ) := [(132, 1967171832491069161506175442386958114640)]

/-- Row 133 of the scaled inverse, sparse. -/
noncomputable def bSp133 : List (ℕ × ℤ) := [(7, 491792958122767290376543860596739528660), (133, 1967171832491069161506175442386958114640), (134, 1967171832491069161506175442386958114640), (135, 2950757748736603742259263163580437171960), (136, 3934343664982138323012350884773916229280), (137, 2950757748736603742259263163580437171960), (138, 1967171832491069161506175442386958114640), (139, 983585916245534580753087721193479057320), (336, -491792958122767290376543860596739528660)]

/-- Row 134 of the scaled inverse, sparse. -/
noncomputable def bSp134 : List (ℕ × ℤ) := [(8, 491792958122767290376543860596739528660), (133, -491792958122767290376543860596739528660), (134, -860637676714842758158951756044294175155), (135, -983585916245534580753087721193479057320), (136, -1475378874368301871129631581790218585980), (137, -1106534155776226403347223686342663939485), (138, -737689437184150935564815790895109292990), (139, -368844718592075467782407895447554646495), (337, -491792958122767290376543860596739528660)]

/-- Row 135 of the scaled inverse, sparse. -/
noncomputable def bSp135 : List (ℕ × ℤ) := [(9, -983585916245534580753087721193479057320), (133, 2950757748736603742259263163580437171960), (134, 3934343664982138323012350884773916229280), (135, 5901515497473207484518526327160874343920), (136, 7868687329964276646024701769547832458560), (137, 5901515497473207484518526327160874343920), (138, 3934343664982138323012350884773916229280), (139, 1967171832491069161506175442386958114640), (338, -491792958122767290376543860596739528660)]

/-- Row 136 of the scaled inverse, sparse. -/
noncomputable def bSp136 : List (ℕ × ℤ) := [(10, 491792958122767290376543860596739528660), (133, 1967171832491069161506175442386958114640), (134, 2950757748736603742259263163580437171960), (135, 3934343664982138323012350884773916229280), (136, 5901515497473207484518526327160874343920), (137, 4426136623104905613388894745370655757940), (138, 2950757748736603742259263163580437171960), (139, 1475378874368301871129631581790218585980), (339, 983585916245534580753087721193479057320)]

/-- Row 137 of the scaled inverse, sparse. -/
noncomputable def bSp137 : List (ℕ × ℤ) := [(11, -327861972081844860251029240397826352440), (133, -1311447888327379441004116961591305409760), (134, -1967171832491069161506175442386958114640), (135, -2622895776654758882008233923182610819520), (136, -3934343664982138323012350884773916229280), (137, -3278619720818448602510292403978263524400), (138, -2185746480545632401673528269318842349600), (139, -1092873240272816200836764134659421174800), (340, -327861972081844860251029240397826352440)]

/-- Row 138 of the scaled inverse, sparse. -/
noncomputable def bSp138 : List (ℕ × ℤ) := [(12, -983585916245534580753087721193479057320), (133, 3934343664982138323012350884773916229280), (134, 5901515497473207484518526327160874343920), (135, 7868687329964276646024701769547832458560), (136, 11803030994946414969037052654321748687840), (137, 9835859162455345807530877211934790573200), (138, 7868687329964276646024701769547832458560), (139, 3934343664982138323012350884773916229280), (341, -983585916245534580753087721193479057320)]

/-- Row 139 of the scaled inverse, sparse. -/
noncomputable def bSp139 : List (ℕ × ℤ) := [(13, -327861972081844860251029240397826352440), (133, 327861972081844860251029240397826352440), (134, 491792958122767290376543860596739528660), (135, 655723944163689720502058480795652704880), (136, 983585916245534580753087721193479057320), (137, 819654930204612150627573100994565881100), (138, 655723944163689720502058480795652704880), (139, 491792958122767290376543860596739528660), (342, -327861972081844860251029240397826352440)]

/-- Row 140 of the scaled inverse, sparse. -/
noncomputable def bSp140 : List (ℕ × ℤ) := [(266, 1967171832491069161506175442386958114640), (267, 1967171832491069161506175442386958114640), (268, 2950757748736603742259263163580437171960), (269, 3934343664982138323012350884773916229280), (270, 2950757748736603742259263163580437171960), (271, 1967171832491069161506175442386958114640), (272, 983585916245534580753087721193479057320)]

/-- Row 141 of the scaled inverse, sparse. -/
noncomputable def bSp141 : List (ℕ × ℤ) := [(266, 1967171832491069161506175442386958114640), (267, 3442550706859371032635807024177176700620), (268, 3934343664982138323012350884773916229280), (269, 5901515497473207484518526327160874343920), (270, 4426136623104905613388894745370655757940), (271, 2950757748736603742259263163580437171960), (272, 1475378874368301871129631581790218585980)]

/-- Row 142 of the scaled inverse, sparse. -/
noncomputable def bSp142 : List (ℕ × ℤ) := [(266, 2950757748736603742259263163580437171960), (267, 3934343664982138323012350884773916229280), (268, 5901515497473207484518526327160874343920), (269, 7868687329964276646024701769547832458560), (270, 5901515497473207484518526327160874343920), (271, 3934343664982138323012350884773916229280), (272, 1967171832491069161506175442386958114640)]

/-- Row 143 of the scaled inverse, sparse. -/
noncomputable def bSp143 : List (ℕ × ℤ) := [(266, -7868687329964276646024701769547832458560), (267, -11803030994946414969037052654321748687840), (268, -15737374659928553292049403539095664917120), (269, -23606061989892829938074105308643497375680), (270, -17704546492419622453555578981482623031760), (271, -11803030994946414969037052654321748687840), (272, -5901515497473207484518526327160874343920)]

/-- Row 144 of the scaled inverse, sparse. -/
noncomputable def bSp144 : List (ℕ × ℤ) := [(266, 1967171832491069161506175442386958114640), (267, 2950757748736603742259263163580437171960), (268, 3934343664982138323012350884773916229280), (269, 5901515497473207484518526327160874343920), (270, 4917929581227672903765438605967395286600), (271, 3278619720818448602510292403978263524400), (272, 1639309860409224301255146201989131762200)]

/-- Row 145 of the scaled inverse, sparse. -/
noncomputable def bSp145 : List (ℕ × ℤ) := [(266, 3934343664982138323012350884773916229280), (267, 5901515497473207484518526327160874343920), (268, 7868687329964276646024701769547832458560), (269, 11803030994946414969037052654321748687840), (270, 9835859162455345807530877211934790573200), (271, 7868687329964276646024701769547832458560), (272, 3934343664982138323012350884773916229280)]

/-- Row 146 of the scaled inverse, sparse. -/
noncomputable def bSp146 : List (ℕ × ℤ) := [(266, 655723944163689720502058480795652704880), (267, 983585916245534580753087721193479057320), (268, 1311447888327379441004116961591305409760), (269, 1967171832491069161506175442386958114640), (270, 1639309860409224301255146201989131762200), (271, 1311447888327379441004116961591305409760), (272, 983585916245534580753087721193479057320)]

/-- Row 147 of the scaled inverse, sparse. -/
noncomputable def bSp147 : List (ℕ × ℤ) := [(20, 1341160393649905855780138991828732130720), (21, -265634490931736000386726722939764831280), (22, -134545661252400141271616161831506722160), (23, -936214687756688928276796218854130896640), (24, -28078859069981675689005023107118629680), (25, 16571129942940005324658702161578207680), (147, -587516956702470973095497580885496650720), (148, -154447263389754559431132740407911922560), (149, -376821718473717441342320705471617740000), (150, -97125233832231697875082948780361161680), (151, 69046374762250022186077925673242532000), (152, 74570084743230023960964159727101934560), (273, -146879239175617743273874395221374162680), (274, -308894526779509118862265480815823845120), (275, 210695238228753531753176875413878910720), (276, 223448509802486771145193621685289590160), (277, -31301023225553343391021992971869947840), (278, -8285564971470002662329351080789103840), (279, 24856694914410007986988053242367311520)]

/-- Row 148 of the scaled inverse, sparse. -/
noncomputable def bSp148 : List (ℕ × ℤ) := [(20, 720753895818854610678619455236922305280), (21, -125438760319705988018576602745977086240), (22, -464776871683930051303540233012238455600), (23, -485815708229133293357886330364438238880), (24, 47899230178204034998890921770967074160), (25, -28268398137956479671476609569751060160), (147, -617789053559018237724530961631647690240), (148, -199395099509493789560108958689316864960), (149, -51482421129918186477044246802637307520), (150, 165684222419689366963376794978263158160), (151, -117784992241485331964485873207296084000), (152, -127207791620804158521644743063879770720), (273, -154447263389754559431132740407911922560), (274, -398790199018987579120217917378633729920), (275, 566306632429100051247486714829010382720), (276, -149744889369998708246956714358793052080), (277, 53395863149473350490566929187307558080), (278, 14134199068978239835738304784875530080), (279, -42402597206934719507214914354626590240)]

/-- Row 149 of the scaled inverse, sparse. -/
noncomputable def bSp149 : List (ℕ × ℤ) := [(20, -879250676438674029798748312767108060000), (21, 44272415155289333397787787156627471880), (22, 22424276875400023545269360305251120360), (23, 156035781292781488046132703142355149440), (24, 4679809844996945948167503851186438280), (25, -2761854990490000887443117026929701280), (147, 753643436947434882684641410943235480000), (148, 25741210564959093238522123401318653760), (149, 62803619745619573557053450911936290000), (150, 16187538972038616312513824796726860280), (151, -11507729127041670364346320945540422000), (152, -12428347457205003993494026621183655760), (273, 188410859236858720671160352735808870000), (274, 51482421129918186477044246802637307520), (275, -690839817201815309127587960031299190000), (276, -37241418300414461857532270280881598360), (277, 5216837204258890565170332161978324640), (278, 1380927495245000443721558513464850640), (279, -4142782485735001331164675540394551920)]

/-- Row 150 of the scaled inverse, sparse. -/
noncomputable def bSp150 : List (ℕ × ℤ) := [(20, -453251091217081256750387094308352087840), (21, -66654572237806067169174572692404718800), (22, -217103463860282618779597179626689655520), (23, 159970973370734561206018974461771325120), (24, -9084336757935248017031036887597203720), (25, 5361247922715884075624874228745890720), (147, 388500935328926791500331795121444646720), (148, -165684222419689366963376794978263158160), (149, 32375077944077232625027649593453720560), (150, -31422869769251431665468012840705081720), (151, 22338533011316183648436975953107878000), (152, 24125615652221478340311934029356508240), (273, 97125233832231697875082948780361161680), (274, -331368444839378733926753589956526316320), (275, -356125857384849558875304145527990926160), (276, 458012132091210261548185278072095282040), (277, -10126801631796669920624762432075571360), (278, -2680623961357942037812437114372945360), (279, 8041871884073826113437311343118836080)]

/-- Row 151 of the scaled inverse, sparse. -/
noncomputable def bSp151 : List (ℕ × ℤ) := [(20, 161108207778583385100848493237565908000), (21, 23692383496850497808948307829053810000), (22, 77169477675455907149145916928918124000), (23, -56861720392441194741475938789729144000), (24, -929079895697923092650901499867895835000), (25, -225659798928859484274028797082667945760), (147, -138092749524500044372155851346485064000), (148, 58892496120742665982242936603648042000), (149, -11507729127041670364346320945540422000), (150, 11169266505658091824218487976553939000), (151, -940249162203581184475119987844449774000), (152, -1015469095179867679233129586872005755920), (273, -34523187381125011093038962836621266000), (274, 117784992241485331964485873207296084000), (275, 126585020397458374007809530400944642000), (276, -162800520885501277801487658082498323000), (277, -229477657298066250206670752972835474000), (278, 112829899464429742137014398541333972880), (279, -338489698393289226411043195624001918640)]

/-- Row 152 of the scaled inverse, sparse. -/
noncomputable def bSp152 : List (ℕ × ℤ) := [(20, 173996864400870055908916372696571180640), (21, 25587774176598537633664172455378114800), (22, 83343035889492379721077590283231573920), (23, -61410658023836490320794013892907475520), (24, -1003406287353756940062973619857327501800), (25, 1172651136550401553268495217669328461120), (147, -149140169486460047921928319454203869120), (148, 63603895810402079260822371531939885360), (149, -12428347457205003993494026621183655760), (150, 12062807826110739170155967014678254120), (151, -1015469095179867679233129586872005755920), (152, -624585382996400494810297847648896268880), (273, -37285042371615011980482079863550967280), (274, 127207791620804158521644743063879770720), (275, 136711822029255043928434292833020213360), (276, -175824562556341380025606670729098188840), (277, -247835869881911550223204413210662311920), (278, -586325568275200776634247608834664230560), (279, -208195127665466831603432615882965422960)]

/-- Row 153 of the scaled inverse, sparse. -/
noncomputable def bSp153 : List (ℕ × ℤ) := [(26, 2177521642529671012555810696554522490040), (27, -1513302639799187495901366303848288903520), (28, -302680794501149929707873386205627357360), (29, -479354368392263054061966874270411856040), (30, -1059281448047462601339556224539847867480), (31, -191214817282782027907183488372955749360), (153, -1446051500210772195148283398822577033360), (154, 1446051500210772195148283398822577033360), (155, 554897901134347845691434436847008841280), (156, 1614179349181810447030990661386856708760), (157, 277448950567173922845717218423504420640), (158, -449917217135957712722784678524601763200), (280, 1446051500210772195148283398822577033360), (281, -109321101596135670963009955859224745240), (282, -1614179349181810447030990661386856708760), (283, -75644865448646944267468189756444868520), (284, -397426875136762646238459799363398224160), (285, -269950330281574627633670807114761057920)]

/-- Row 154 of the scaled inverse, sparse. -/
noncomputable def bSp154 : List (ℕ × ℤ) := [(26, -3161107558775205593308898417748001547360), (27, 1513302639799187495901366303848288903520), (28, 302680794501149929707873386205627357360), (29, 479354368392263054061966874270411856040), (30, 1059281448047462601339556224539847867480), (31, 191214817282782027907183488372955749360), (153, 1446051500210772195148283398822577033360), (154, -1446051500210772195148283398822577033360), (155, -554897901134347845691434436847008841280), (156, -1614179349181810447030990661386856708760), (157, -277448950567173922845717218423504420640), (158, 449917217135957712722784678524601763200), (280, -1446051500210772195148283398822577033360), (281, 109321101596135670963009955859224745240), (282, 1614179349181810447030990661386856708760), (283, 75644865448646944267468189756444868520), (284, 397426875136762646238459799363398224160), (285, 269950330281574627633670807114761057920)]

/-- Row 155 of the scaled inverse, sparse. -/
noncomputable def bSp155 : List (ℕ × ℤ) := [(26, -2099613679967802659372995166448141561600), (27, 1079801321126298510534683228459044231680), (28, 449917217135957712722784678524601763200), (29, 12463922907144774474077143121289643440), (30, 404925495422361941450506210672141586880), (31, 217054657456130950597343419234165985760), (153, 1109795802268695691382868873694017682560), (154, -1109795802268695691382868873694017682560), (155, -629884103990340797811898549934442468480), (156, -1034809599412702739262404760606584055360), (157, -314942051995170398905949274967221234240), (158, 510716841073249295523160986433331731200), (280, -1109795802268695691382868873694017682560), (281, 389928254851163351026413388054654861440), (282, 1034809599412702739262404760606584055360), (283, -179966886854383085089113871409840705280), (284, 451133209614703544378792204682776362560), (285, 306430104643949577313896591859999038720)]

/-- Row 156 of the scaled inverse, sparse. -/
noncomputable def bSp156 : List (ℕ × ℤ) := [(26, 3691854498178907060276850043397931540240), (27, -1730053299135631988584707841542911239440), (28, -1212648499429280618953505461239619211760), (29, -712799591134822193855911739844972962340), (30, -1386459424360012931284081231473701007780), (31, -178294897196107566562103522942350631160), (153, -1614179349181810447030990661386856708760), (154, 1614179349181810447030990661386856708760), (155, 517404799706351369631202380303292027680), (156, 1903864224066364300915283611776993035460), (157, 258702399853175684815601190151646013840), (158, -419517405167311921322596524570236779200), (280, 1614179349181810447030990661386856708760), (281, 30982475031378169068691760238490312860), (282, -1903864224066364300915283611776993035460), (283, -203450741600161958945759220339587655420), (284, -370573707897792197168293596703709154960), (285, -251710443100387152793557914742142067520)]

/-- Row 157 of the scaled inverse, sparse. -/
noncomputable def bSp157 : List (ℕ × ℤ) := [(26, 1049806839983901329686497583224070780800), (27, -539900660563149255267341614229522115840), (28, -224958608567978856361392339262300881600), (29, -989817877699106967990126292754123879040), (30, -202462747711180970725253105336070793440), (31, -108527328728065475298671709617082992880), (153, -554897901134347845691434436847008841280), (154, 554897901134347845691434436847008841280), (155, 314942051995170398905949274967221234240), (156, 517404799706351369631202380303292027680), (157, 157471025997585199452974637483610617120), (158, -255358420536624647761580493216665865600), (280, 554897901134347845691434436847008841280), (281, -194964127425581675513206694027327430720), (282, -517404799706351369631202380303292027680), (283, 89983443427191542544556935704920352640), (284, -225566604807351772189396102341388181280), (285, -153215052321974788656948295929999519360)]

/-- Row 158 of the scaled inverse, sparse. -/
noncomputable def bSp158 : List (ℕ × ℤ) := [(26, -851194735122082159205268310722219552000), (27, 437757292348499396162709416942855769600), (28, 182398871811874748401128923726189904000), (29, 802555035972248892964967264395235577600), (30, 164158984630687273561016031353570913600), (31, -177838900016577879691100700633035156400), (153, 449917217135957712722784678524601763200), (154, -449917217135957712722784678524601763200), (155, -255358420536624647761580493216665865600), (156, -419517405167311921322596524570236779200), (157, -127679210268312323880790246608332932800), (158, 738715430838092731024572141091069111200), (280, -449917217135957712722784678524601763200), (281, 158079022236958115280978400562697916800), (282, 419517405167311921322596524570236779200), (283, -72959548724749899360451569490475961600), (284, 980393935988826772656067965028270734000), (285, 443229258502855638614743284654641466720)]

/-- Row 159 of the scaled inverse, sparse. -/
noncomputable def bSp159 : List (ℕ × ℤ) := [(32, -1926743126920732766591002529808638346000), (33, -178448779230072061693492071002091206160), (34, 794652528060961036604314109165004361920), (35, 1510358188569008075338913499088339354080), (36, 223012542425662625222758181347426826880), (37, -516728558043070194890689876695008384640), (159, -2105646161269572652946462835783519661920), (160, 1489669539998067590366624915107001561040), (161, -794652528060961036604314109165004361920), (162, 100523985694385669313205880449199583360), (163, 1012507938844141887723550564056637589760), (164, 485304792180072441803946092694939615360), (286, 257716297455057465206949073753965359280), (287, 1648812476680507103926466999765513102400), (288, 447588256877673352958759994807101972640), (289, 2402541962718354995248172175940631988000), (290, 644454409084846776314699474926580423040), (291, -970609584360144883607892185389879230720)]

/-- Row 160 of the scaled inverse, sparse. -/
noncomputable def bSp160 : List (ℕ × ℤ) := [(32, -1462552290800251076967364299917599812720), (33, 95207642086257329212964895167158470360), (34, 628408515036606852225762704270082722400), (35, 861706373117115468201615382378869926640), (36, 152015139451185558937487574129584377920), (37, -250401453998428523959078231177418738880), (159, -1489669539998067590366624915107001561040), (160, 1319008786640007620610553931444780006280), (161, -628408515036606852225762704270082722400), (162, 30809185408194225602904407272176267840), (163, 516692930190617816485829622971652297600), (164, 274236487289069676810587972102640968640), (286, 977687279923887681098411964120336896760), (287, 1216141156276488934352634485756062822320), (288, 329608850222400538914333555771129495120), (289, 1897893473397419353255412077321046865360), (290, 367634902492979665151743107880623144000), (291, -548472974578139353621175944205281937280)]

/-- Row 161 of the scaled inverse, sparse. -/
noncomputable def bSp161 : List (ℕ × ℤ) := [(32, 686179077788138435706664116691977857760), (33, 455096826782012101783058467004397316320), (34, -448029151551771535718905634633633549760), (35, -1350567270320090929540675549836288979680), (36, -162249240068131255733595456163620380160), (37, 528672795577730055120089937450136564800), (159, 794652528060961036604314109165004361920), (160, -628408515036606852225762704270082722400), (161, 448029151551771535718905634633633549760), (162, -129703196852883582893753679877834869120), (163, -996849497691321578787469052641637335680), (164, -437928655381522257941023704062182873920), (286, -295920488987898483468659894480239443360), (287, -733348127694309170091336280557727343280), (288, -288866174202327559306329657255734209440), (289, -1357608224660992211801183191914535680960), (290, -576342862159012360823109419300581024320), (291, 875857310763044515882047408124365747840)]

/-- Row 162 of the scaled inverse, sparse. -/
noncomputable def bSp162 : List (ℕ × ℤ) := [(32, -51891967096889146678959548068140773760), (33, -90797581974886364786356613972987821440), (34, 259406393705767165787507359755669738240), (35, 482325413018742297697507375079286836640), (36, -278445027360006875884705443174078750240), (37, -194875445951396779984372803326957087040), (159, -201047971388771338626411760898399166720), (160, 61618370816388451205808814544352535680), (161, -259406393705767165787507359755669738240), (162, 185616657795334942021314366969793967520), (163, 167005558370523772782439328231658000000), (164, -139242554347007900795086614306427174080), (286, -217240830328377323635397078163740726400), (287, 295078780973711043653836400265951887040), (288, 222511525750551053904410863362731852880), (289, -228570487408233656380957762190976405120), (290, -213499905820877591125070437211351587200), (291, 278485108694015801590173228612854348160)]

/-- Row 163 of the scaled inverse, sparse. -/
noncomputable def bSp163 : List (ℕ × ℤ) := [(32, 519302670382754534641843208207485673280), (33, 508863709614207662017788867264152170560), (34, -996849497691321578787469052641637335680), (35, -1603569557547543077054552302818702072480), (36, -258457802134222590758103104371313920800), (37, 509761086147851943090206507921183612880), (159, 1012507938844141887723550564056637589760), (160, -516692930190617816485829622971652297600), (161, 996849497691321578787469052641637335680), (162, -83502779185261886391219664115829000000), (163, -1021642029516620401269598112382054404640), (164, -512940871979226715723984152730714381200), (286, 474937087116430325989612259198318286720), (287, -1253891092690562127952377071509546796640), (288, -540176138438291732589344358378733167840), (289, -61328894515212876666319253042084328480), (290, -684186144791583518684793674041746738960), (291, 1025881743958453431447968305461428762400)]

/-- Row 164 of the scaled inverse, sparse. -/
noncomputable def bSp164 : List (ℕ × ℤ) := [(32, 564265020177656081575483407082867517760), (33, 501096837779589169758253555572525195840), (34, -875857310763044515882047408124365747840), (35, -1324567844992967788593905395217184462240), (36, -462899326469082972447454032419380378080), (37, 526668728877283769846700665511356668800), (159, 970609584360144883607892185389879230720), (160, -548472974578139353621175944205281937280), (161, 875857310763044515882047408124365747840), (162, 139242554347007900795086614306427174080), (163, -1025881743958453431447968305461428762400), (164, -485485158183112607478551127169429806000), (286, 295800244985871706352256538163912649600), (287, -1142197775252355828715481648788213926240), (288, -368307378208018307543480396908969286880), (289, -371113071588643106926225377623261141280), (290, -152088621896868589397511847434006307440), (291, 970970316366225214957102254338859612000)]

/-- Row 165 of the scaled inverse, sparse. -/
noncomputable def bSp165 : List (ℕ × ℤ) := [(292, 655723944163689720502058480795652704880)]

/-- Row 166 of the scaled inverse, sparse. -/
noncomputable def bSp166 : List (ℕ × ℤ) := [(38, -33446725801054517704100571570938875200), (39, 33712176005824791654133115789755850400), (40, -518822425223500435338607675677778028400), (41, 16723362900527258852050285785469437600), (42, 86802216959879581660641959553150890400), (166, 66628001397338761458168598923060775200), (167, 50170088701581776556150857356408312800), (168, -100340177403163553112301714712816625600), (169, -33446725801054517704100571570938875200), (170, 99942002096008142187252898384591162800), (292, -35623417480170764094367434165238071840), (293, 13325600279467752291633719784612155040), (294, -50170088701581776556150857356408312800), (295, 26677745579412531978270693991106007600), (296, -232401654276374843253492463574261787600), (297, 83417726849058588797727020763234456600)]

/-- Row 167 of the scaled inverse, sparse. -/
noncomputable def bSp167 : List (ℕ × ℤ) := [(38, -128743349313582865765783946126232972000), (39, 285889870537585044185050123665882290400), (40, -264069863705468525492374988879126928960), (41, 64371674656791432882891973063116486000), (42, 240444795480914143939478553404416136160), (166, 100340177403163553112301714712816625600), (167, 193115023970374298648675919189349458000), (168, -386230047940748597297351838378698916000), (169, -128743349313582865765783946126232972000), (170, 150510266104745329668452572069224938400), (292, 1205550953304358153204467321231253436640), (293, 20068035480632710622460342942563325120), (294, 1774056808520694862857499523197608656640), (295, 55850723083665639086847303639091582080), (296, 120248942760934099364742531124089765600), (297, 203998482365955530600010232160845441200)]

/-- Row 168 of the scaled inverse, sparse. -/
noncomputable def bSp168 : List (ℕ × ℤ) := [(38, 128743349313582865765783946126232972000), (39, -285889870537585044185050123665882290400), (40, 264069863705468525492374988879126928960), (41, -64371674656791432882891973063116486000), (42, -240444795480914143939478553404416136160), (166, -100340177403163553112301714712816625600), (167, -193115023970374298648675919189349458000), (168, 386230047940748597297351838378698916000), (169, 128743349313582865765783946126232972000), (170, -150510266104745329668452572069224938400), (292, 105896935023021287799649640360051973120), (293, -20068035480632710622460342942563325120), (294, 193115023970374298648675919189349458000), (295, -55850723083665639086847303639091582080), (296, -120248942760934099364742531124089765600), (297, -203998482365955530600010232160845441200)]

/-- Row 169 of the scaled inverse, sparse. -/
noncomputable def bSp169 : List (ℕ × ℤ) := [(38, 85828899542388577177189297417488648000), (39, -190593247025056696123366749110588193600), (40, 176046575803645683661583325919417952640), (41, -42914449771194288588594648708744324000), (42, -160296530320609429292985702269610757440), (166, -66893451602109035408201143141877750400), (167, -128743349313582865765783946126232972000), (168, 257486698627165731531567892252465944000), (169, 85828899542388577177189297417488648000), (170, -100340177403163553112301714712816625600), (292, 70597956682014191866433093573367982080), (293, -13378690320421807081640228628375550080), (294, 128743349313582865765783946126232972000), (295, 618490128774579294444160278369591650160), (296, -80165961840622732909828354082726510400), (297, -135998988243970353733340154773896960800)]

/-- Row 170 of the scaled inverse, sparse. -/
noncomputable def bSp170 : List (ℕ × ℤ) := [(38, 50170088701581776556150857356408312800), (39, -50568264008737187481199673684633775600), (40, -205352278410283927745176207676812014720), (41, -25085044350790888278075428678204156400), (42, -130203325439819372490962939329726335600), (166, -99942002096008142187252898384591162800), (167, -75255133052372664834226286034612469200), (168, 150510266104745329668452572069224938400), (169, 50170088701581776556150857356408312800), (170, -149913003144012213280879347576886744200), (292, 53435126220256146141551151247857107760), (293, -19988400419201628437450579676918232560), (294, 75255133052372664834226286034612469200), (295, -40016618369118797967406040986659011400), (296, 348602481414562264880238695361392681400), (297, -125126590273587883196590531144851684900)]

/-- Row 171 of the scaled inverse, sparse. -/
noncomputable def bSp171 : List (ℕ × ℤ) := [(43, 1441457316994588443752845542481968930720), (44, -2366955889191542474528468825671048839600), (45, 906679049136030795783650931489267312480), (46, -2176313276659589165798130070111063838400), (47, -275895895922736501505632341601019462560), (171, -720728658497294221876422771240984465360), (172, -195351712921188808786626007689355148640), (173, 681249856309402341476222474715547996320), (174, 725437758886529721932710023370354612800), (175, -520937901123170156764336020504947063040), (298, -409202257478944313134867887542831019840), (299, 551015381028609802285138469589311230560), (300, 716019558108058721820135519111614317920), (301, 251320805719414322000420015076421130400), (302, -173645967041056718921445340168315687680), (303, -80155977593116092355943227105300466640)]

/-- Row 172 of the scaled inverse, sparse. -/
noncomputable def bSp172 : List (ℕ × ℤ) := [(43, 195351712921188808786626007689355148640), (44, -153273622346407082477220561243047702160), (45, -326936467883482566631842558229031383200), (46, -125778552331838517632446605261886518720), (47, -33520693093267753088840439888634812960), (171, -97675856460594404393313003844677574320), (172, 28254602335413000337723512776220884640), (173, -196431936666389783709932044020106723680), (174, 41926184110612839210815535087295506240), (175, 75345606227768000900596034069922359040), (298, -41774277646443952112225623728283566000), (299, -177595535109447783484783035502626133920), (300, 153425528810575969575810472602059642400), (301, -183199195787677840899433098968399929440), (302, 25115202075922666966865344689974119680), (303, 60543165219310891404668004975092182320)]

/-- Row 173 of the scaled inverse, sparse. -/
noncomputable def bSp173 : List (ℕ × ℤ) := [(43, 681249856309402341476222474715547996320), (44, -473323663854233433972987137863537794480), (45, 9176275668868698437042423205499056720), (46, -493696008548883070417211916788805780000), (47, -60298427027038795523606481118906278600), (171, -340624928154701170738111237357773998160), (172, 196431936666389783709932044020106723680), (173, 431141489220669322058992307708277722280), (174, 164565336182961023472403972262935260000), (175, -131905446386650297275573030075368108400), (298, -121204479910753139441572607673860318160), (299, 562096113664929177865613670388348871400), (300, 516684520126441318003818502452612736320), (301, -163139103269375361268976471169989821080), (302, -43968482128883432425191010025122702800), (303, -149618021417009512391709638816454806940)]

/-- Row 174 of the scaled inverse, sparse. -/
noncomputable def bSp174 : List (ℕ × ℤ) := [(43, 1450875517773059443865420046740709225600), (44, -1321923808189693062395761959757239955200), (45, 462605818882317510905810058644362010880), (46, -768950521622906493062131299318441494880), (47, -90890701061050780656296963142144243600), (171, -725437758886529721932710023370354612800), (172, -83852368221225678421631070174591012480), (173, 329130672365922046944807944525870520000), (174, 256316840540968831020710433106147164960), (175, -223606315256601809124349520465576033280), (298, -383681971498571280571762779228825059520), (299, 273229093551771594663720564409476511680), (300, 1194558677232090612844709613634562060640), (301, 162945000565159561087444917766807897440), (302, -74535438418867269708116506821858677760), (303, -52762178554660118910229212030147243360)]

/-- Row 175 of the scaled inverse, sparse. -/
noncomputable def bSp175 : List (ℕ × ℤ) := [(43, -520937901123170156764336020504947063040), (44, 408729659590418886605921496648127205760), (45, -439617307304759263319203472980555054560), (46, 335409472884902713686524280698364049920), (47, 89388514915380674903574506369692834560), (171, 260468950561585078382168010252473531520), (172, -75345606227768000900596034069922359040), (173, -131905446386650297275573030075368108400), (174, -111803157628300904562174760232788016640), (175, -200921616607381335734922757519792957440), (298, 111398073723850538965934996608756176000), (299, -182135850538495631209303719455316347760), (300, -409134743494869252202161260272159046400), (301, 488531188767140909065154930582399811840), (302, -66973872202460445244974252506597652480), (303, 166413531497015816505247893797580532920)]

/-- Row 176 of the scaled inverse, sparse. -/
noncomputable def bSp176 : List (ℕ × ℤ) := [(48, -1043813522038525555884525535882098031920), (49, -161133528941247985925420514052174043520), (50, 48971954874300858467529764074680346560), (51, 1004714945163075676946739675854732271360), (176, 1726261409319105260980424183632482216240), (177, 341223943640289852547949323875192092160), (179, -109002093107314814008372700682353029440), (180, 560807870334735637289453749887468484800), (304, -461679155226271802810824953252430041360), (305, 341223943640289852547949323875192092160), (306, 687187108720028175270175721693095185600), (307, -897292592535577019663125999819949575680), (308, -224323148133894254915781499954987393920)]

/-- Row 177 of the scaled inverse, sparse. -/
noncomputable def bSp177 : List (ℕ × ℤ) := [(48, 170611971820144926273974661937596046080), (49, -201416911176559982406775642565217554400), (50, 61214943592876073084412205093350433200), (51, 1255893681453844596183424594818415339200), (176, 682447887280579705095898647750384184320), (177, 426529929550362315684936654843990115200), (179, -136252616384143517510465875852941286800), (180, 701009837918419546611817187359335606000), (304, -85305985910072463136987330968798023040), (305, 426529929550362315684936654843990115200), (306, 858983885900035219087719652116368982000), (307, -1121615740669471274578907499774936969600), (308, -280403935167367818644726874943734242400)]

/-- Row 178 of the scaled inverse, sparse. -/
noncomputable def bSp178 : List (ℕ × ℤ) := [(306, -983585916245534580753087721193479057320)]

/-- Row 179 of the scaled inverse, sparse. -/
noncomputable def bSp179 : List (ℕ × ℤ) := [(48, 54501046553657407004186350341176514720), (49, -228272499333434646727679061573913228320), (50, -663491001522785824398790351979540179200), (51, -1238121601055912833029885567533249084400), (176, 218004186214629628016745401364706058880), (177, 136252616384143517510465875852941286800), (179, 366302323757371340553498840155371140600), (180, -459112076946570548133091538200128249000), (304, -27250523276828703502093175170588257360), (305, 136252616384143517510465875852941286800), (306, 684225095320372881411252550478900809800), (307, 734579323114512877012946461120205198400), (308, 183644830778628219253236615280051299600)]

/-- Row 180 of the scaled inverse, sparse. -/
noncomputable def bSp180 : List (ℕ × ℤ) := [(48, -280403935167367818644726874943734242400), (49, 604250733529679947220326927695652663200), (50, -1147944748666407219991557910567775865600), (51, -2610521142896198987664288230109976538400), (176, -1121615740669471274578907499774936969600), (177, -701009837918419546611817187359335606000), (179, -459112076946570548133091538200128249000), (180, -2199459505544036539909283691606779274600), (304, 140201967583683909322363437471867121200), (305, -701009837918419546611817187359335606000), (306, -783353810428836715889881347113939253240), (307, 2207687320543079022850736944979541429600), (308, 879783802217614615963713476642711709840)]

/-- Row 181 of the scaled inverse, sparse. -/
noncomputable def bSp181 : List (ℕ × ℤ) := [(52, 567641623305880653568946147554445625120), (53, 321011124904015266156231614479065801792), (54, 713140568130261556725124298019550653168), (55, 25772234621358949213762497503908738152), (181, -679212563059105471684221769659974592816), (182, 167356409629837227172913433158293451544), (183, -376796594780627675213869425531830285640), (184, 103088938485435796855049990015634952608), (309, -679212563059105471684221769659974592816), (310, -953246450172289235476126806410396618736), (311, 753593189561255350427738851063660571280), (312, 643979634715981844910976836363491760912), (313, 177143334169593790165481470185094238184)]

/-- Row 182 of the scaled inverse, sparse. -/
noncomputable def bSp182 : List (ℕ × ℤ) := [(52, 763380114101011913420306888090461357920), (53, -640064864900079219713949621552771446256), (54, -2129634779851028107182804857031851172864), (55, 206504107788863479143185581265496598104), (181, 334712819259674454345826866316586903088), (182, -1647139400041029551649200631610572391512), (183, -778060500910646757909158943630662537880), (184, 826016431155453916572742325061986392416), (309, 334712819259674454345826866316586903088), (310, 2272523878131473926874298197623142657808), (311, 1556121001821293515818317887261325075760), (312, -816229506615697353580174288035185605776), (313, 672361715881275877589424143741214042168)]

/-- Row 183 of the scaled inverse, sparse. -/
noncomputable def bSp183 : List (ℕ × ℤ) := [(52, 1272300190168353189033844813484102263200), (53, 244673113493914074814200925670019666000), (54, -707920875042391389795754678271923566960), (55, 125598864926875891737956475177276761880), (181, -753593189561255350427738851063660571280), (182, -778060500910646757909158943630662537880), (183, -641043557354054876013206425255451524920), (184, 502395459707503566951825900709107047520), (309, -753593189561255350427738851063660571280), (310, 1164644020231030996115596406189293610160), (311, 1282087114708109752026412850510903049840), (312, -48934622698782814962840185134003933200), (313, 464878915638436742146981758773037365400)]

/-- Row 184 of the scaled inverse, sparse. -/
noncomputable def bSp184 : List (ℕ × ℤ) := [(52, 756855497741174204758594863405927500160), (53, -96564322125598088193337965331101094848), (54, -1147462530483458363306421407853354451392), (55, 165507768327883209718761692831008858512), (181, -206177876970871593710099980031269905216), (182, -826016431155453916572742325061986392416), (183, -502395459707503566951825900709107047520), (184, 662031073311532838875046771324035434048), (309, -206177876970871593710099980031269905216), (310, 1177040791314722642572849253089907939904), (311, 1004790919415007133903651801418214095040), (312, 334060357623690683479655663848133517312), (313, 498480689891600941754798685898386732864)]

/-- Row 185 of the scaled inverse, sparse. -/
noncomputable def bSp185 : List (ℕ × ℤ) := [(56, -30372999951744511165387226585077821990), (57, 626599149689414161850317304618180820780), (58, -330774451529272416116203358015573540850), (185, -60745999903489022330774453170155643980), (186, 292080081727734888193175795379789466260), (187, -529239122446835865785925372824917665360), (188, 264619561223417932892962686412458832680), (314, -1058478244893671731571850745649835330720), (315, -305394273487403715005400333060919470420), (316, -647818642806386354582300161547481764910), (317, 661548903058544832232406716031147081700)]

/-- Row 186 of the scaled inverse, sparse. -/
noncomputable def bSp186 : List (ℕ × ℤ) := [(56, 146040040863867444096587897689894733130), (57, 1595206600205321312439652420920388623420), (58, -430630889726788617207887390624048572050), (185, 292080081727734888193175795379789466260), (186, 751419697436309413214922345378774609780), (187, -689009423562861787532619824998477715280), (188, 344504711781430893766309912499238857640), (314, -1378018847125723575065239649996955430560), (315, -471821670483264050158207054075044522420), (316, -657804286626137974691468564808329268030), (317, 861261779453577234415774781248097144100)]

/-- Row 187 of the scaled inverse, sparse. -/
noncomputable def bSp187 : List (ℕ × ℤ) := [(56, -529239122446835865785925372824917665360), (57, -938650519056652290261829906519665293280), (58, 299569314592548603275052097825425093600), (185, -1058478244893671731571850745649835330720), (186, -1378018847125723575065239649996955430560), (187, 479310903348077765240083356520680149760), (188, -239655451674038882620041678260340074880), (314, 958621806696155530480166713041360299520), (315, 499282190987581005458420163042375156000), (316, 29956931459254860327505209782542509360), (317, -599138629185097206550104195650850187200)]

/-- Row 188 of the scaled inverse, sparse. -/
noncomputable def bSp188 : List (ℕ × ℤ) := [(56, -264619561223417932892962686412458832680), (57, -469325259528326145130914953259832646640), (58, -833801258949260279115561672280766510520), (185, -529239122446835865785925372824917665360), (186, -689009423562861787532619824998477715280), (187, 239655451674038882620041678260340074880), (188, -119827725837019441310020839130170037440), (314, 479310903348077765240083356520680149760), (315, 249641095493790502729210081521187578000), (316, 14978465729627430163752604891271254680), (317, -299569314592548603275052097825425093600)]

/-- Row 189 of the scaled inverse, sparse. -/
noncomputable def bSp189 : List (ℕ × ℤ) := [(59, -895939646481081004250337330196040329440), (60, -305138865105875414491056916805897793360), (61, -103877060461574609188444907848816270080), (189, 447969823240540502125168665098020164720), (190, -1038770604615746091884449078488162700800), (191, 415508241846298436753779631395265080320), (318, -740124055788719090467669968422815924320), (319, -779077953461809568913336808866122025600), (320, 311631181384723827565334723546448810240), (321, -207754120923149218376889815697632540160)]

/-- Row 190 of the scaled inverse, sparse. -/
noncomputable def bSp190 : List (ℕ × ℤ) := [(59, 1038770604615746091884449078488162700800), (60, -216410542628280435809260224685033896000), (61, 177456644955189957363593384241727794720), (189, -519385302307873045942224539244081350400), (190, 1774566449551899573635933842417277947200), (191, -709826579820759829454373536966911178880), (318, 1428309581346650876341117482921223713600), (319, 1330924837163924680226950381812958460400), (320, -532369934865569872090780152725183384160), (321, 354913289910379914727186768483455589440)]

/-- Row 191 of the scaled inverse, sparse. -/
noncomputable def bSp191 : List (ℕ × ℤ) := [(59, -831016483692596873507559262790530160640), (60, 173128434102624348647408179748027116800), (61, 644903417032275698711595469561401010080), (189, 415508241846298436753779631395265080320), (190, -1419653159641519658908747073933822357760), (191, 1354729996853035528165969006528312188960), (318, -1142647665077320701072893986336978970880), (319, -1064739869731139744181560305450366768320), (320, 32461581394242065371389033702755084400), (321, -677364998426517764082984503264156094480)]

/-- Row 192 of the scaled inverse, sparse. -/
noncomputable def bSp192 : List (ℕ × ℤ) := [(62, -1180303099494641496903705265432174868784), (192, 786868732996427664602470176954783245856), (322, 786868732996427664602470176954783245856), (323, -4721212397978565987614821061728699475136), (324, 2360606198989282993807410530864349737568)]

/-- Row 193 of the scaled inverse, sparse. -/
noncomputable def bSp193 : List (ℕ × ℤ) := [(323, 1967171832491069161506175442386958114640), (324, -983585916245534580753087721193479057320)]

/-- Row 194 of the scaled inverse, sparse. -/
noncomputable def bSp194 : List (ℕ × ℤ) := [(324, -983585916245534580753087721193479057320)]

/-- Row 195 of the scaled inverse, sparse. -/
noncomputable def bSp195 : List (ℕ × ℤ) := [(64, 47061527093087778983401326372893734800), (65, -56473832511705334780081591647472481760), (195, 150596886697880892746884244393259951360), (196, 18824610837235111593360530549157493920), (325, 451790660093642678240652733179779854080), (326, -282369162558526673900407958237362408800), (327, -18824610837235111593360530549157493920)]

/-- Row 196 of the scaled inverse, sparse. -/
noncomputable def bSp196 : List (ℕ × ℤ) := [(64, -87848183907097187435682475896068304960), (65, 498852187186730457224054059552673588880), (195, -18824610837235111593360530549157493920), (196, -166284062395576819074684686517557862960), (325, -56473832511705334780081591647472481760), (326, -128634840721106595887963625419242875120), (327, 166284062395576819074684686517557862960)]

/-- Row 197 of the scaled inverse, sparse. -/
noncomputable def bSp197 : List (ℕ × ℤ) := [(66, 470673015135899983427857927933075867920), (197, 144822466195661533362417823979407959360), (198, -217233699293492300043626735969111939040), (328, 72411233097830766681208911989703979680), (329, -313782010090599988951905285288717245280)]

/-- Row 198 of the scaled inverse, sparse. -/
noncomputable def bSp198 : List (ℕ × ℤ) := [(66, -277576393541684605611300829293865255440), (197, 217233699293492300043626735969111939040), (198, -325850548940238450065440103953667908560), (328, 108616849646746150021813367984555969520), (329, -470673015135899983427857927933075867920)]

/-- Row 199 of the scaled inverse, sparse. -/
noncomputable def bSp199 : List (ℕ × ℤ) := [(67, 462863960586133920354394221738107791680), (199, -462863960586133920354394221738107791680), (330, -347147970439600440265795666303580843760), (331, -925727921172267840708788443476215583360)]

/-- Row 200 of the scaled inverse, sparse. -/
noncomputable def bSp200 : List (ℕ × ℤ) := [(332, 1967171832491069161506175442386958114640)]

/-- Row 201 of the scaled inverse, sparse. -/
noncomputable def bSp201 : List (ℕ × ℤ) := [(69, -1967171832491069161506175442386958114640), (201, 983585916245534580753087721193479057320), (333, 983585916245534580753087721193479057320)]

/-- Row 202 of the scaled inverse, sparse. -/
noncomputable def bSp202 : List (ℕ × ℤ) := [(202, 1475378874368301871129631581790218585980), (334, -983585916245534580753087721193479057320)]

/-- Row 203 of the scaled inverse, sparse. -/
noncomputable def bSp203 : List (ℕ × ℤ) := [(0, -1967171832491069161506175442386958114640), (1, -1967171832491069161506175442386958114640), (2, -2950757748736603742259263163580437171960), (3, -3934343664982138323012350884773916229280), (4, -2950757748736603742259263163580437171960), (5, -1967171832491069161506175442386958114640), (6, -983585916245534580753087721193479057320)]

/-- Row 204 of the scaled inverse, sparse. -/
noncomputable def bSp204 : List (ℕ × ℤ) := [(0, -1967171832491069161506175442386958114640), (1, -3442550706859371032635807024177176700620), (2, -3934343664982138323012350884773916229280), (3, -5901515497473207484518526327160874343920), (4, -4426136623104905613388894745370655757940), (5, -2950757748736603742259263163580437171960), (6, -1475378874368301871129631581790218585980)]

/-- Row 205 of the scaled inverse, sparse. -/
noncomputable def bSp205 : List (ℕ × ℤ) := [(0, 5901515497473207484518526327160874343920), (1, 7868687329964276646024701769547832458560), (2, 11803030994946414969037052654321748687840), (3, 15737374659928553292049403539095664917120), (4, 11803030994946414969037052654321748687840), (5, 7868687329964276646024701769547832458560), (6, 3934343664982138323012350884773916229280)]

/-- Row 206 of the scaled inverse, sparse. -/
noncomputable def bSp206 : List (ℕ × ℤ) := [(0, -3934343664982138323012350884773916229280), (1, -5901515497473207484518526327160874343920), (2, -7868687329964276646024701769547832458560), (3, -11803030994946414969037052654321748687840), (4, -8852273246209811226777789490741311515880), (5, -5901515497473207484518526327160874343920), (6, -2950757748736603742259263163580437171960)]

/-- Row 207 of the scaled inverse, sparse. -/
noncomputable def bSp207 : List (ℕ × ℤ) := [(0, 1967171832491069161506175442386958114640), (1, 2950757748736603742259263163580437171960), (2, 3934343664982138323012350884773916229280), (3, 5901515497473207484518526327160874343920), (4, 4917929581227672903765438605967395286600), (5, 3278619720818448602510292403978263524400), (6, 1639309860409224301255146201989131762200)]

/-- Row 208 of the scaled inverse, sparse. -/
noncomputable def bSp208 : List (ℕ × ℤ) := [(0, 3934343664982138323012350884773916229280), (1, 5901515497473207484518526327160874343920), (2, 7868687329964276646024701769547832458560), (3, 11803030994946414969037052654321748687840), (4, 9835859162455345807530877211934790573200), (5, 7868687329964276646024701769547832458560), (6, 3934343664982138323012350884773916229280)]

/-- Row 209 of the scaled inverse, sparse. -/
noncomputable def bSp209 : List (ℕ × ℤ) := [(0, 655723944163689720502058480795652704880), (1, 983585916245534580753087721193479057320), (2, 1311447888327379441004116961591305409760), (3, 1967171832491069161506175442386958114640), (4, 1639309860409224301255146201989131762200), (5, 1311447888327379441004116961591305409760), (6, 983585916245534580753087721193479057320)]

/-- Row 210 of the scaled inverse, sparse. -/
noncomputable def bSp210 : List (ℕ × ℤ) := [(70, -293758478351235486547748790442748325360), (71, -617789053559018237724530961631647690240), (72, -210695238228753531753176875413878910720), (73, -893794039209947084580774486741158360640), (74, 62602046451106686782043985943739895680), (75, 16571129942940005324658702161578207680), (76, -49713389828820015973976106484734623040), (210, -587516956702470973095497580885496650720), (211, -617789053559018237724530961631647690240), (212, 753643436947434882684641410943235480000), (213, 388500935328926791500331795121444646720), (214, -138092749524500044372155851346485064000), (215, -149140169486460047921928319454203869120), (349, 2682320787299811711560277983657464261440), (350, -531268981863472000773453445879529662560), (351, -538182645009600565086464647326026888640), (352, 1872429375513377856553592437708261793280), (353, 112315436279926702756020092428474518720), (354, -33142259885880010649317404323156415360)]

/-- Row 211 of the scaled inverse, sparse. -/
noncomputable def bSp211 : List (ℕ × ℤ) := [(70, -77223631694877279715566370203955961280), (71, -199395099509493789560108958689316864960), (72, -141576658107275012811871678707252595680), (73, 149744889369998708246956714358793052080), (74, -26697931574736675245283464593653779040), (75, -7067099534489119917869152392437765040), (76, 21201298603467359753607457177313295120), (210, -154447263389754559431132740407911922560), (211, -199395099509493789560108958689316864960), (212, 25741210564959093238522123401318653760), (213, -165684222419689366963376794978263158160), (214, 58892496120742665982242936603648042000), (215, 63603895810402079260822371531939885360), (349, 360376947909427305339309727618461152640), (350, -62719380159852994009288301372988543120), (351, -464776871683930051303540233012238455600), (352, 242907854114566646678943165182219119440), (353, -47899230178204034998890921770967074160), (354, 14134199068978239835738304784875530080)]

/-- Row 212 of the scaled inverse, sparse. -/
noncomputable def bSp212 : List (ℕ × ℤ) := [(70, -188410859236858720671160352735808870000), (71, -51482421129918186477044246802637307520), (72, -345419908600907654563793980015649595000), (73, -74482836600828923715064540561763196720), (74, 5216837204258890565170332161978324640), (75, 1380927495245000443721558513464850640), (76, -4142782485735001331164675540394551920), (210, -376821718473717441342320705471617740000), (211, -51482421129918186477044246802637307520), (212, 62803619745619573557053450911936290000), (213, 32375077944077232625027649593453720560), (214, -11507729127041670364346320945540422000), (215, -12428347457205003993494026621183655760), (349, 879250676438674029798748312767108060000), (350, -44272415155289333397787787156627471880), (351, -44848553750800047090538720610502240720), (352, 156035781292781488046132703142355149440), (353, 9359619689993891896335007702372876560), (354, -2761854990490000887443117026929701280)]

/-- Row 213 of the scaled inverse, sparse. -/
noncomputable def bSp213 : List (ℕ × ℤ) := [(70, -48562616916115848937541474390180580840), (71, 165684222419689366963376794978263158160), (72, -89031464346212389718826036381997731540), (73, 458012132091210261548185278072095282040), (74, -5063400815898334960312381216037785680), (75, -1340311980678971018906218557186472680), (76, 4020935942036913056718655671559418040), (210, -97125233832231697875082948780361161680), (211, 165684222419689366963376794978263158160), (212, 16187538972038616312513824796726860280), (213, -31422869769251431665468012840705081720), (214, 11169266505658091824218487976553939000), (215, 12062807826110739170155967014678254120), (349, 226625545608540628375193547154176043920), (350, 33327286118903033584587286346202359400), (351, 217103463860282618779597179626689655520), (352, 79985486685367280603009487230885662560), (353, -9084336757935248017031036887597203720), (354, 2680623961357942037812437114372945360)]

/-- Row 214 of the scaled inverse, sparse. -/
noncomputable def bSp214 : List (ℕ × ℤ) := [(70, 34523187381125011093038962836621266000), (71, -117784992241485331964485873207296084000), (72, 63292510198729187003904765200472321000), (73, -325601041771002555602975316164996646000), (74, -229477657298066250206670752972835474000), (75, 112829899464429742137014398541333972880), (76, -338489698393289226411043195624001918640), (210, 69046374762250022186077925673242532000), (211, -117784992241485331964485873207296084000), (212, -11507729127041670364346320945540422000), (213, 22338533011316183648436975953107878000), (214, -940249162203581184475119987844449774000), (215, -1015469095179867679233129586872005755920), (349, -161108207778583385100848493237565908000), (350, -23692383496850497808948307829053810000), (351, -154338955350911814298291833857836248000), (352, -56861720392441194741475938789729144000), (353, -1858159791395846185301802999735791670000), (354, -225659798928859484274028797082667945760)]

/-- Row 215 of the scaled inverse, sparse. -/
noncomputable def bSp215 : List (ℕ × ℤ) := [(70, 37285042371615011980482079863550967280), (71, -127207791620804158521644743063879770720), (72, 68355911014627521964217146416510106680), (73, -351649125112682760051213341458196377680), (74, -247835869881911550223204413210662311920), (75, -586325568275200776634247608834664230560), (76, -208195127665466831603432615882965422960), (210, 74570084743230023960964159727101934560), (211, -127207791620804158521644743063879770720), (212, -12428347457205003993494026621183655760), (213, 24125615652221478340311934029356508240), (214, -1015469095179867679233129586872005755920), (215, -624585382996400494810297847648896268880), (349, -173996864400870055908916372696571180640), (350, -25587774176598537633664172455378114800), (351, -166686071778984759442155180566463147840), (352, -61410658023836490320794013892907475520), (353, -2006812574707513880125947239714655003600), (354, 1172651136550401553268495217669328461120)]

/-- Row 216 of the scaled inverse, sparse. -/
noncomputable def bSp216 : List (ℕ × ℤ) := [(77, 723025750105386097574141699411288516680), (78, -218642203192271341926019911718449490480), (79, 1614179349181810447030990661386856708760), (80, 151289730897293888534936379512889737040), (81, 397426875136762646238459799363398224160), (82, 269950330281574627633670807114761057920), (216, -1446051500210772195148283398822577033360), (217, 1446051500210772195148283398822577033360), (218, 1109795802268695691382868873694017682560), (219, -1614179349181810447030990661386856708760), (220, -554897901134347845691434436847008841280), (221, 449917217135957712722784678524601763200), (355, -2177521642529671012555810696554522490040), (356, -1513302639799187495901366303848288903520), (357, -302680794501149929707873386205627357360), (358, -958708736784526108123933748540823712080), (359, 1059281448047462601339556224539847867480), (360, 382429634565564055814366976745911498720)]

/-- Row 217 of the scaled inverse, sparse. -/
noncomputable def bSp217 : List (ℕ × ℤ) := [(77, -723025750105386097574141699411288516680), (78, 218642203192271341926019911718449490480), (79, -1614179349181810447030990661386856708760), (80, -151289730897293888534936379512889737040), (81, -397426875136762646238459799363398224160), (82, -269950330281574627633670807114761057920), (216, 1446051500210772195148283398822577033360), (217, -1446051500210772195148283398822577033360), (218, -1109795802268695691382868873694017682560), (219, 1614179349181810447030990661386856708760), (220, 554897901134347845691434436847008841280), (221, -449917217135957712722784678524601763200), (355, 3161107558775205593308898417748001547360), (356, 1513302639799187495901366303848288903520), (357, 302680794501149929707873386205627357360), (358, 958708736784526108123933748540823712080), (359, -1059281448047462601339556224539847867480), (360, -382429634565564055814366976745911498720)]

/-- Row 218 of the scaled inverse, sparse. -/
noncomputable def bSp218 : List (ℕ × ℤ) := [(77, -277448950567173922845717218423504420640), (78, 389928254851163351026413388054654861440), (79, -517404799706351369631202380303292027680), (80, 179966886854383085089113871409840705280), (81, -225566604807351772189396102341388181280), (82, -153215052321974788656948295929999519360), (216, 554897901134347845691434436847008841280), (217, -554897901134347845691434436847008841280), (218, -629884103990340797811898549934442468480), (219, 517404799706351369631202380303292027680), (220, 314942051995170398905949274967221234240), (221, -255358420536624647761580493216665865600), (355, 1049806839983901329686497583224070780800), (356, 539900660563149255267341614229522115840), (357, 224958608567978856361392339262300881600), (358, 12463922907144774474077143121289643440), (359, -202462747711180970725253105336070793440), (360, -217054657456130950597343419234165985760)]

/-- Row 219 of the scaled inverse, sparse. -/
noncomputable def bSp219 : List (ℕ × ℤ) := [(77, -807089674590905223515495330693428354380), (78, -61964950062756338137383520476980625720), (79, -1903864224066364300915283611776993035460), (80, -406901483200323917891518440679175310840), (81, -370573707897792197168293596703709154960), (82, -251710443100387152793557914742142067520), (216, 1614179349181810447030990661386856708760), (217, -1614179349181810447030990661386856708760), (218, -1034809599412702739262404760606584055360), (219, 1903864224066364300915283611776993035460), (220, 517404799706351369631202380303292027680), (221, -419517405167311921322596524570236779200), (355, 3691854498178907060276850043397931540240), (356, 1730053299135631988584707841542911239440), (357, 1212648499429280618953505461239619211760), (358, 1425599182269644387711823479689945924680), (359, -1386459424360012931284081231473701007780), (360, -356589794392215133124207045884701262320)]

/-- Row 220 of the scaled inverse, sparse. -/
noncomputable def bSp220 : List (ℕ × ℤ) := [(77, -138724475283586961422858609211752210320), (78, 194964127425581675513206694027327430720), (79, -258702399853175684815601190151646013840), (80, 89983443427191542544556935704920352640), (81, -112783302403675886094698051170694090640), (82, -76607526160987394328474147964999759680), (216, 277448950567173922845717218423504420640), (217, -277448950567173922845717218423504420640), (218, -314942051995170398905949274967221234240), (219, 258702399853175684815601190151646013840), (220, 157471025997585199452974637483610617120), (221, -127679210268312323880790246608332932800), (355, 524903419991950664843248791612035390400), (356, 269950330281574627633670807114761057920), (357, 112479304283989428180696169631150440800), (358, 989817877699106967990126292754123879040), (359, -101231373855590485362626552668035396720), (360, -108527328728065475298671709617082992880)]

/-- Row 221 of the scaled inverse, sparse. -/
noncomputable def bSp221 : List (ℕ × ℤ) := [(77, 224958608567978856361392339262300881600), (78, -316158044473916230561956801125395833600), (79, 419517405167311921322596524570236779200), (80, -145919097449499798720903138980951923200), (81, 980393935988826772656067965028270734000), (82, 443229258502855638614743284654641466720), (216, -449917217135957712722784678524601763200), (217, 449917217135957712722784678524601763200), (218, 510716841073249295523160986433331731200), (219, -419517405167311921322596524570236779200), (220, -255358420536624647761580493216665865600), (221, 738715430838092731024572141091069111200), (355, -851194735122082159205268310722219552000), (356, -437757292348499396162709416942855769600), (357, -182398871811874748401128923726189904000), (358, -1605110071944497785929934528790471155200), (359, 164158984630687273561016031353570913600), (360, -355677800033155759382201401266070312800)]

/-- Row 222 of the scaled inverse, sparse. -/
noncomputable def bSp222 : List (ℕ × ℤ) := [(83, -257716297455057465206949073753965359280), (84, -1648812476680507103926466999765513102400), (85, -895176513755346705917519989614203945280), (86, 2402541962718354995248172175940631988000), (87, 1288908818169693552629398949853160846080), (88, -970609584360144883607892185389879230720), (222, -2105646161269572652946462835783519661920), (223, -1489669539998067590366624915107001561040), (224, 794652528060961036604314109165004361920), (225, -201047971388771338626411760898399166720), (226, 1012507938844141887723550564056637589760), (227, 970609584360144883607892185389879230720), (361, -1926743126920732766591002529808638346000), (362, 178448779230072061693492071002091206160), (363, -1589305056121922073208628218330008723840), (364, -1510358188569008075338913499088339354080), (365, -446025084851325250445516362694853653760), (366, -516728558043070194890689876695008384640)]

/-- Row 223 of the scaled inverse, sparse. -/
noncomputable def bSp223 : List (ℕ × ℤ) := [(83, 977687279923887681098411964120336896760), (84, 1216141156276488934352634485756062822320), (85, 659217700444801077828667111542258990240), (86, -1897893473397419353255412077321046865360), (87, -735269804985959330303486215761246288000), (88, 548472974578139353621175944205281937280), (222, 1489669539998067590366624915107001561040), (223, 1319008786640007620610553931444780006280), (224, -628408515036606852225762704270082722400), (225, 61618370816388451205808814544352535680), (226, -516692930190617816485829622971652297600), (227, -548472974578139353621175944205281937280), (361, 1462552290800251076967364299917599812720), (362, 95207642086257329212964895167158470360), (363, 1256817030073213704451525408540165444800), (364, 861706373117115468201615382378869926640), (365, 304030278902371117874975148259168755840), (366, 250401453998428523959078231177418738880)]

/-- Row 224 of the scaled inverse, sparse. -/
noncomputable def bSp224 : List (ℕ × ℤ) := [(83, -295920488987898483468659894480239443360), (84, -733348127694309170091336280557727343280), (85, -577732348404655118612659314511468418880), (86, 1357608224660992211801183191914535680960), (87, 1152685724318024721646218838601162048640), (88, -875857310763044515882047408124365747840), (222, -794652528060961036604314109165004361920), (223, -628408515036606852225762704270082722400), (224, 448029151551771535718905634633633549760), (225, -259406393705767165787507359755669738240), (226, 996849497691321578787469052641637335680), (227, 875857310763044515882047408124365747840), (361, -686179077788138435706664116691977857760), (362, 455096826782012101783058467004397316320), (363, -896058303103543071437811269267267099520), (364, -1350567270320090929540675549836288979680), (365, -324498480136262511467190912327240760320), (366, -528672795577730055120089937450136564800)]

/-- Row 225 of the scaled inverse, sparse. -/
noncomputable def bSp225 : List (ℕ × ℤ) := [(83, -108620415164188661817698539081870363200), (84, 147539390486855521826918200132975943520), (85, 222511525750551053904410863362731852880), (86, 114285243704116828190478881095488202560), (87, 213499905820877591125070437211351587200), (88, -139242554347007900795086614306427174080), (222, 100523985694385669313205880449199583360), (223, 30809185408194225602904407272176267840), (224, -129703196852883582893753679877834869120), (225, 185616657795334942021314366969793967520), (226, -83502779185261886391219664115829000000), (227, 139242554347007900795086614306427174080), (361, 25945983548444573339479774034070386880), (362, -45398790987443182393178306986493910720), (363, 259406393705767165787507359755669738240), (364, 241162706509371148848753687539643418320), (365, -278445027360006875884705443174078750240), (366, 97437722975698389992186401663478543520)]

/-- Row 226 of the scaled inverse, sparse. -/
noncomputable def bSp226 : List (ℕ × ℤ) := [(83, -474937087116430325989612259198318286720), (84, 1253891092690562127952377071509546796640), (85, 1080352276876583465178688716757466335680), (86, -61328894515212876666319253042084328480), (87, -1368372289583167037369587348083493477920), (88, 1025881743958453431447968305461428762400), (222, 1012507938844141887723550564056637589760), (223, 516692930190617816485829622971652297600), (224, -996849497691321578787469052641637335680), (225, 167005558370523772782439328231658000000), (226, -1021642029516620401269598112382054404640), (227, -1025881743958453431447968305461428762400), (361, 519302670382754534641843208207485673280), (362, -508863709614207662017788867264152170560), (363, 1993698995382643157574938105283274671360), (364, 1603569557547543077054552302818702072480), (365, 516915604268445181516206208742627841600), (366, 509761086147851943090206507921183612880)]

/-- Row 227 of the scaled inverse, sparse. -/
noncomputable def bSp227 : List (ℕ × ℤ) := [(83, -147900122492935853176128269081956324800), (84, 571098887626177914357740824394106963120), (85, 368307378208018307543480396908969286880), (86, -185556535794321553463112688811630570640), (87, -152088621896868589397511847434006307440), (88, 485485158183112607478551127169429806000), (222, 485304792180072441803946092694939615360), (223, 274236487289069676810587972102640968640), (224, -437928655381522257941023704062182873920), (225, -139242554347007900795086614306427174080), (226, -512940871979226715723984152730714381200), (227, -485485158183112607478551127169429806000), (361, 282132510088828040787741703541433758880), (362, -250548418889794584879126777786262597920), (363, 875857310763044515882047408124365747840), (364, 662283922496483894296952697608592231120), (365, 462899326469082972447454032419380378080), (366, 263334364438641884923350332755678334400)]

/-- Row 228 of the scaled inverse, sparse. -/
noncomputable def bSp228 : List (ℕ × ℤ) := [(89, 655723944163689720502058480795652704880)]

/-- Row 229 of the scaled inverse, sparse. -/
noncomputable def bSp229 : List (ℕ × ℤ) := [(89, 35623417480170764094367434165238071840), (90, 13325600279467752291633719784612155040), (91, -50170088701581776556150857356408312800), (92, 53355491158825063956541387982212015200), (93, 232401654276374843253492463574261787600), (94, -166835453698117177595454041526468913200), (229, 66628001397338761458168598923060775200), (230, 100340177403163553112301714712816625600), (231, -100340177403163553112301714712816625600), (232, -66893451602109035408201143141877750400), (233, -99942002096008142187252898384591162800), (367, 66893451602109035408201143141877750400), (368, -33712176005824791654133115789755850400), (369, -518822425223500435338607675677778028400), (370, 33446725801054517704100571570938875200), (371, 86802216959879581660641959553150890400)]

/-- Row 230 of the scaled inverse, sparse. -/
noncomputable def bSp230 : List (ℕ × ℤ) := [(89, -602775476652179076602233660615626718320), (90, 10034017740316355311230171471281662560), (91, 887028404260347431428749761598804328320), (92, 55850723083665639086847303639091582080), (93, -60124471380467049682371265562044882800), (94, -203998482365955530600010232160845441200), (229, 50170088701581776556150857356408312800), (230, 193115023970374298648675919189349458000), (231, -193115023970374298648675919189349458000), (232, -128743349313582865765783946126232972000), (233, -75255133052372664834226286034612469200), (367, 128743349313582865765783946126232972000), (368, -142944935268792522092525061832941145200), (369, -132034931852734262746187494439563464480), (370, 64371674656791432882891973063116486000), (371, 120222397740457071969739276702208068080)]

/-- Row 231 of the scaled inverse, sparse. -/
noncomputable def bSp231 : List (ℕ × ℤ) := [(89, -105896935023021287799649640360051973120), (90, -20068035480632710622460342942563325120), (91, 193115023970374298648675919189349458000), (92, -111701446167331278173694607278183164160), (93, 120248942760934099364742531124089765600), (94, 407996964731911061200020464321690882400), (229, -100340177403163553112301714712816625600), (230, -386230047940748597297351838378698916000), (231, 386230047940748597297351838378698916000), (232, 257486698627165731531567892252465944000), (233, 150510266104745329668452572069224938400), (367, -257486698627165731531567892252465944000), (368, 285889870537585044185050123665882290400), (369, 264069863705468525492374988879126928960), (370, -128743349313582865765783946126232972000), (371, -240444795480914143939478553404416136160)]

/-- Row 232 of the scaled inverse, sparse. -/
noncomputable def bSp232 : List (ℕ × ℤ) := [(89, -35298978341007095933216546786683991040), (90, -6689345160210903540820114314187775040), (91, 64371674656791432882891973063116486000), (92, 618490128774579294444160278369591650160), (93, 40082980920311366454914177041363255200), (94, 135998988243970353733340154773896960800), (229, -33446725801054517704100571570938875200), (230, -128743349313582865765783946126232972000), (231, 128743349313582865765783946126232972000), (232, 85828899542388577177189297417488648000), (233, 50170088701581776556150857356408312800), (367, -85828899542388577177189297417488648000), (368, 95296623512528348061683374555294096800), (369, 88023287901822841830791662959708976320), (370, -42914449771194288588594648708744324000), (371, -80148265160304714646492851134805378720)]

/-- Row 233 of the scaled inverse, sparse. -/
noncomputable def bSp233 : List (ℕ × ℤ) := [(89, 53435126220256146141551151247857107760), (90, 19988400419201628437450579676918232560), (91, -75255133052372664834226286034612469200), (92, 80033236738237595934812081973318022800), (93, 348602481414562264880238695361392681400), (94, -250253180547175766393181062289703369800), (229, 99942002096008142187252898384591162800), (230, 150510266104745329668452572069224938400), (231, -150510266104745329668452572069224938400), (232, -100340177403163553112301714712816625600), (233, -149913003144012213280879347576886744200), (367, 100340177403163553112301714712816625600), (368, -50568264008737187481199673684633775600), (369, 205352278410283927745176207676812014720), (370, 50170088701581776556150857356408312800), (371, 130203325439819372490962939329726335600)]

/-- Row 234 of the scaled inverse, sparse. -/
noncomputable def bSp234 : List (ℕ × ℤ) := [(95, -204601128739472156567433943771415509920), (96, -275507690514304901142569234794655615280), (97, -716019558108058721820135519111614317920), (98, -125660402859707161000210007538210565200), (99, 173645967041056718921445340168315687680), (100, -40077988796558046177971613552650233320), (234, -720728658497294221876422771240984465360), (235, -97675856460594404393313003844677574320), (236, -340624928154701170738111237357773998160), (237, -725437758886529721932710023370354612800), (238, 260468950561585078382168010252473531520), (372, 720728658497294221876422771240984465360), (373, -2366955889191542474528468825671048839600), (374, 453339524568015397891825465744633656240), (375, 2176313276659589165798130070111063838400), (376, 275895895922736501505632341601019462560)]

/-- Row 235 of the scaled inverse, sparse. -/
noncomputable def bSp235 : List (ℕ × ℤ) := [(95, -41774277646443952112225623728283566000), (96, 177595535109447783484783035502626133920), (97, -306851057621151939151620945204119284800), (98, 183199195787677840899433098968399929440), (99, -50230404151845333933730689379948239360), (100, 60543165219310891404668004975092182320), (234, -195351712921188808786626007689355148640), (235, 28254602335413000337723512776220884640), (236, 196431936666389783709932044020106723680), (237, -83852368221225678421631070174591012480), (238, -75345606227768000900596034069922359040), (372, 195351712921188808786626007689355148640), (373, -306547244692814164954441122486095404320), (374, -326936467883482566631842558229031383200), (375, 251557104663677035264893210523773037440), (376, 67041386186535506177680879777269625920)]

/-- Row 236 of the scaled inverse, sparse. -/
noncomputable def bSp236 : List (ℕ × ℤ) := [(95, 121204479910753139441572607673860318160), (96, 562096113664929177865613670388348871400), (97, 1033369040252882636007637004905225472640), (98, -163139103269375361268976471169989821080), (99, -87936964257766864850382020050245405600), (100, 149618021417009512391709638816454806940), (234, 681249856309402341476222474715547996320), (235, -196431936666389783709932044020106723680), (236, 431141489220669322058992307708277722280), (237, 329130672365922046944807944525870520000), (238, -131905446386650297275573030075368108400), (372, -681249856309402341476222474715547996320), (373, 946647327708466867945974275727075588960), (374, -9176275668868698437042423205499056720), (375, -987392017097766140834423833577611560000), (376, -120596854054077591047212962237812557200)]

/-- Row 237 of the scaled inverse, sparse. -/
noncomputable def bSp237 : List (ℕ × ℤ) := [(95, 191840985749285640285881389614412529760), (96, 136614546775885797331860282204738255840), (97, 1194558677232090612844709613634562060640), (98, 81472500282579780543722458883403948720), (99, -74535438418867269708116506821858677760), (100, 26381089277330059455114606015073621680), (234, 725437758886529721932710023370354612800), (235, 41926184110612839210815535087295506240), (236, 164565336182961023472403972262935260000), (237, 256316840540968831020710433106147164960), (238, -111803157628300904562174760232788016640), (372, -725437758886529721932710023370354612800), (373, 1321923808189693062395761959757239955200), (374, -231302909441158755452905029322181005440), (375, -768950521622906493062131299318441494880), (376, -90890701061050780656296963142144243600)]

/-- Row 238 of the scaled inverse, sparse. -/
noncomputable def bSp238 : List (ℕ × ℤ) := [(95, -111398073723850538965934996608756176000), (96, -182135850538495631209303719455316347760), (97, -818269486989738504404322520544318092800), (98, 488531188767140909065154930582399811840), (99, -133947744404920890489948505013195304960), (100, -166413531497015816505247893797580532920), (234, -520937901123170156764336020504947063040), (235, 75345606227768000900596034069922359040), (236, -131905446386650297275573030075368108400), (237, -223606315256601809124349520465576033280), (238, -200921616607381335734922757519792957440), (372, 520937901123170156764336020504947063040), (373, -817459319180837773211842993296254411520), (374, 439617307304759263319203472980555054560), (375, 670818945769805427373048561396728099840), (376, 178777029830761349807149012739385669120)]

/-- Row 239 of the scaled inverse, sparse. -/
noncomputable def bSp239 : List (ℕ × ℤ) := [(101, -923358310452543605621649906504860082720), (102, 341223943640289852547949323875192092160), (103, -687187108720028175270175721693095185600), (104, 1794585185071154039326251999639899151360), (105, 224323148133894254915781499954987393920), (239, 1726261409319105260980424183632482216240), (240, 682447887280579705095898647750384184320), (242, 218004186214629628016745401364706058880), (243, -1121615740669471274578907499774936969600), (377, -1043813522038525555884525535882098031920), (378, -322267057882495971850841028104348087040), (379, 97943909748601716935059528149360693120), (380, -2009429890326151353893479351709464542720)]

/-- Row 240 of the scaled inverse, sparse. -/
noncomputable def bSp240 : List (ℕ × ℤ) := [(101, -85305985910072463136987330968798023040), (102, 213264964775181157842468327421995057600), (103, -429491942950017609543859826058184491000), (104, 1121615740669471274578907499774936969600), (105, 140201967583683909322363437471867121200), (239, 341223943640289852547949323875192092160), (240, 426529929550362315684936654843990115200), (242, 136252616384143517510465875852941286800), (243, -701009837918419546611817187359335606000), (377, 85305985910072463136987330968798023040), (378, -201416911176559982406775642565217554400), (379, 61214943592876073084412205093350433200), (380, -1255893681453844596183424594818415339200)]

/-- Row 241 of the scaled inverse, sparse. -/
noncomputable def bSp241 : List (ℕ × ℤ) := [(103, 983585916245534580753087721193479057320)]

/-- Row 242 of the scaled inverse, sparse. -/
noncomputable def bSp242 : List (ℕ × ℤ) := [(101, 27250523276828703502093175170588257360), (102, -68126308192071758755232937926470643400), (103, 342112547660186440705626275239450404900), (104, 734579323114512877012946461120205198400), (105, 91822415389314109626618307640025649800), (239, -109002093107314814008372700682353029440), (240, -136252616384143517510465875852941286800), (242, 366302323757371340553498840155371140600), (243, -459112076946570548133091538200128249000), (377, -27250523276828703502093175170588257360), (378, 228272499333434646727679061573913228320), (379, 663491001522785824398790351979540179200), (380, -1238121601055912833029885567533249084400)]

/-- Row 243 of the scaled inverse, sparse. -/
noncomputable def bSp243 : List (ℕ × ℤ) := [(101, -140201967583683909322363437471867121200), (102, 350504918959209773305908593679667803000), (103, -391676905214418357944940673556969626620), (104, 2207687320543079022850736944979541429600), (105, 439891901108807307981856738321355854920), (239, 560807870334735637289453749887468484800), (240, 701009837918419546611817187359335606000), (242, -459112076946570548133091538200128249000), (243, -2199459505544036539909283691606779274600), (377, 140201967583683909322363437471867121200), (378, -604250733529679947220326927695652663200), (379, 1147944748666407219991557910567775865600), (380, -2610521142896198987664288230109976538400)]

/-- Row 244 of the scaled inverse, sparse. -/
noncomputable def bSp244 : List (ℕ × ℤ) := [(106, -679212563059105471684221769659974592816), (107, -1906492900344578470952253612820793237472), (108, 753593189561255350427738851063660571280), (109, -1287959269431963689821953672726983521824), (110, -354286668339187580330962940370188476368), (244, -679212563059105471684221769659974592816), (245, 334712819259674454345826866316586903088), (246, -753593189561255350427738851063660571280), (247, -206177876970871593710099980031269905216), (381, 567641623305880653568946147554445625120), (382, 321011124904015266156231614479065801792), (383, 1426281136260523113450248596039101306336), (384, -51544469242717898427524995007817476304)]

/-- Row 245 of the scaled inverse, sparse. -/
noncomputable def bSp245 : List (ℕ × ℤ) := [(106, 167356409629837227172913433158293451544), (107, 2272523878131473926874298197623142657808), (108, 778060500910646757909158943630662537880), (109, 816229506615697353580174288035185605776), (110, -672361715881275877589424143741214042168), (244, 167356409629837227172913433158293451544), (245, -1647139400041029551649200631610572391512), (246, -778060500910646757909158943630662537880), (247, -826016431155453916572742325061986392416), (381, 381690057050505956710153444045230678960), (382, -320032432450039609856974810776385723128), (383, -2129634779851028107182804857031851172864), (384, -206504107788863479143185581265496598104)]

/-- Row 246 of the scaled inverse, sparse. -/
noncomputable def bSp246 : List (ℕ × ℤ) := [(106, -376796594780627675213869425531830285640), (107, 1164644020231030996115596406189293610160), (108, 641043557354054876013206425255451524920), (109, 48934622698782814962840185134003933200), (110, -464878915638436742146981758773037365400), (244, -376796594780627675213869425531830285640), (245, -778060500910646757909158943630662537880), (246, -641043557354054876013206425255451524920), (247, -502395459707503566951825900709107047520), (381, 636150095084176594516922406742051131600), (382, 122336556746957037407100462835009833000), (383, -707920875042391389795754678271923566960), (384, -125598864926875891737956475177276761880)]

/-- Row 247 of the scaled inverse, sparse. -/
noncomputable def bSp247 : List (ℕ × ℤ) := [(106, 103088938485435796855049990015634952608), (107, -1177040791314722642572849253089907939904), (108, -502395459707503566951825900709107047520), (109, 334060357623690683479655663848133517312), (110, 498480689891600941754798685898386732864), (244, 103088938485435796855049990015634952608), (245, 826016431155453916572742325061986392416), (246, 502395459707503566951825900709107047520), (247, 662031073311532838875046771324035434048), (381, -378427748870587102379297431702963750080), (382, 48282161062799044096668982665550547424), (383, 1147462530483458363306421407853354451392), (384, 165507768327883209718761692831008858512)]

/-- Row 248 of the scaled inverse, sparse. -/
noncomputable def bSp248 : List (ℕ × ℤ) := [(111, -1058478244893671731571850745649835330720), (112, -610788546974807430010800666121838940840), (113, -1295637285612772709164600323094963529820), (114, -1323097806117089664464813432062294163400), (248, -60745999903489022330774453170155643980), (249, 292080081727734888193175795379789466260), (250, -1058478244893671731571850745649835330720), (251, -529239122446835865785925372824917665360), (385, -60745999903489022330774453170155643980), (386, 626599149689414161850317304618180820780), (387, -661548903058544832232406716031147081700)]

/-- Row 249 of the scaled inverse, sparse. -/
noncomputable def bSp249 : List (ℕ × ℤ) := [(111, -1378018847125723575065239649996955430560), (112, -943643340966528100316414108150089044840), (113, -1315608573252275949382937129616658536060), (114, -1722523558907154468831549562496194288200), (248, 292080081727734888193175795379789466260), (249, 751419697436309413214922345378774609780), (250, -1378018847125723575065239649996955430560), (251, -689009423562861787532619824998477715280), (385, 292080081727734888193175795379789466260), (386, 1595206600205321312439652420920388623420), (387, -861261779453577234415774781248097144100)]

/-- Row 250 of the scaled inverse, sparse. -/
noncomputable def bSp250 : List (ℕ × ℤ) := [(111, 479310903348077765240083356520680149760), (112, 499282190987581005458420163042375156000), (113, 29956931459254860327505209782542509360), (114, 599138629185097206550104195650850187200), (248, -529239122446835865785925372824917665360), (249, -689009423562861787532619824998477715280), (250, 479310903348077765240083356520680149760), (251, 239655451674038882620041678260340074880), (385, -529239122446835865785925372824917665360), (386, -469325259528326145130914953259832646640), (387, 299569314592548603275052097825425093600)]

/-- Row 251 of the scaled inverse, sparse. -/
noncomputable def bSp251 : List (ℕ × ℤ) := [(111, -239655451674038882620041678260340074880), (112, -249641095493790502729210081521187578000), (113, -14978465729627430163752604891271254680), (114, -299569314592548603275052097825425093600), (248, 264619561223417932892962686412458832680), (249, 344504711781430893766309912499238857640), (250, -239655451674038882620041678260340074880), (251, -119827725837019441310020839130170037440), (385, 264619561223417932892962686412458832680), (386, 234662629764163072565457476629916323320), (387, 833801258949260279115561672280766510520)]

/-- Row 252 of the scaled inverse, sparse. -/
noncomputable def bSp252 : List (ℕ × ℤ) := [(115, -370062027894359545233834984211407962160), (116, -389538976730904784456668404433061012800), (117, 311631181384723827565334723546448810240), (118, 207754120923149218376889815697632540160), (252, 447969823240540502125168665098020164720), (253, -519385302307873045942224539244081350400), (254, 415508241846298436753779631395265080320), (388, 895939646481081004250337330196040329440), (389, -305138865105875414491056916805897793360), (390, -51938530230787304594222453924408135040)]

/-- Row 253 of the scaled inverse, sparse. -/
noncomputable def bSp253 : List (ℕ × ℤ) := [(115, 1428309581346650876341117482921223713600), (116, 1330924837163924680226950381812958460400), (117, -1064739869731139744181560305450366768320), (118, -709826579820759829454373536966911178880), (252, -1038770604615746091884449078488162700800), (253, 1774566449551899573635933842417277947200), (254, -1419653159641519658908747073933822357760), (388, -2077541209231492183768898156976325401600), (389, -432821085256560871618520449370067792000), (390, 177456644955189957363593384241727794720)]

/-- Row 254 of the scaled inverse, sparse. -/
noncomputable def bSp254 : List (ℕ × ℤ) := [(115, -571323832538660350536446993168489485440), (116, -532369934865569872090780152725183384160), (117, 32461581394242065371389033702755084400), (118, 677364998426517764082984503264156094480), (252, 415508241846298436753779631395265080320), (253, -709826579820759829454373536966911178880), (254, 1354729996853035528165969006528312188960), (388, 831016483692596873507559262790530160640), (389, 173128434102624348647408179748027116800), (390, 322451708516137849355797734780700505040)]

/-- Row 255 of the scaled inverse, sparse. -/
noncomputable def bSp255 : List (ℕ × ℤ) := [(119, -786868732996427664602470176954783245856), (120, 2360606198989282993807410530864349737568), (121, -2360606198989282993807410530864349737568), (255, 786868732996427664602470176954783245856), (391, -1180303099494641496903705265432174868784)]

/-- Row 256 of the scaled inverse, sparse. -/
noncomputable def bSp256 : List (ℕ × ℤ) := [(120, 983585916245534580753087721193479057320), (121, -983585916245534580753087721193479057320)]

/-- Row 257 of the scaled inverse, sparse. -/
noncomputable def bSp257 : List (ℕ × ℤ) := [(121, -1967171832491069161506175442386958114640)]

/-- Row 258 of the scaled inverse, sparse. -/
noncomputable def bSp258 : List (ℕ × ℤ) := [(122, 451790660093642678240652733179779854080), (123, 282369162558526673900407958237362408800), (124, 9412305418617555796680265274578746960), (258, 150596886697880892746884244393259951360), (259, -18824610837235111593360530549157493920), (393, 47061527093087778983401326372893734800), (394, 56473832511705334780081591647472481760)]

/-- Row 259 of the scaled inverse, sparse. -/
noncomputable def bSp259 : List (ℕ × ℤ) := [(122, 56473832511705334780081591647472481760), (123, -128634840721106595887963625419242875120), (124, 83142031197788409537342343258778931480), (258, 18824610837235111593360530549157493920), (259, -166284062395576819074684686517557862960), (393, 87848183907097187435682475896068304960), (394, 498852187186730457224054059552673588880)]

/-- Row 260 of the scaled inverse, sparse. -/
noncomputable def bSp260 : List (ℕ × ℤ) := [(125, 72411233097830766681208911989703979680), (126, 313782010090599988951905285288717245280), (260, 144822466195661533362417823979407959360), (261, 217233699293492300043626735969111939040), (395, 470673015135899983427857927933075867920)]

/-- Row 261 of the scaled inverse, sparse. -/
noncomputable def bSp261 : List (ℕ × ℤ) := [(125, -108616849646746150021813367984555969520), (126, -470673015135899983427857927933075867920), (260, -217233699293492300043626735969111939040), (261, -325850548940238450065440103953667908560), (395, 277576393541684605611300829293865255440)]

/-- Row 262 of the scaled inverse, sparse. -/
noncomputable def bSp262 : List (ℕ × ℤ) := [(127, -347147970439600440265795666303580843760), (128, 925727921172267840708788443476215583360), (262, -462863960586133920354394221738107791680), (396, 925727921172267840708788443476215583360)]

/-- Row 263 of the scaled inverse, sparse. -/
noncomputable def bSp263 : List (ℕ × ℤ) := [(129, 983585916245534580753087721193479057320)]

/-- Row 264 of the scaled inverse, sparse. -/
noncomputable def bSp264 : List (ℕ × ℤ) := [(130, 1967171832491069161506175442386958114640), (264, 983585916245534580753087721193479057320), (398, 1967171832491069161506175442386958114640)]

/-- Row 265 of the scaled inverse, sparse. -/
noncomputable def bSp265 : List (ℕ × ℤ) := [(131, 983585916245534580753087721193479057320), (265, 1475378874368301871129631581790218585980)]

/-- Row 266 of the scaled inverse, sparse. -/
noncomputable def bSp266 : List (ℕ × ℤ) := [(14, 983585916245534580753087721193479057320), (140, 983585916245534580753087721193479057320), (266, 3934343664982138323012350884773916229280), (267, 4917929581227672903765438605967395286600), (268, 7376894371841509355648157908951092929900), (269, 9835859162455345807530877211934790573200), (270, 7376894371841509355648157908951092929900), (271, 4917929581227672903765438605967395286600), (272, 2458964790613836451882719302983697643300)]

/-- Row 267 of the scaled inverse, sparse. -/
noncomputable def bSp267 : List (ℕ × ℤ) := [(15, 491792958122767290376543860596739528660), (141, 983585916245534580753087721193479057320), (266, -4917929581227672903765438605967395286600), (267, -7622790850902893000836429839249462694230), (268, -9835859162455345807530877211934790573200), (269, -14753788743683018711296315817902185859800), (270, -11065341557762264033472236863426639394850), (271, -7376894371841509355648157908951092929900), (272, -3688447185920754677824078954475546464950)]

/-- Row 268 of the scaled inverse, sparse. -/
noncomputable def bSp268 : List (ℕ × ℤ) := [(14, 1967171832491069161506175442386958114640), (16, -655723944163689720502058480795652704880), (142, -1967171832491069161506175442386958114640), (266, 7212963385800586925522643288752179753680), (267, 8524411274127966366526760250343485163440), (268, 13442340855355639270292198856310880450040), (269, 17048822548255932733053520500686970326880), (270, 12786616911191949549790140375515227745160), (271, 8524411274127966366526760250343485163440), (272, 4262205637063983183263380125171742581720)]

/-- Row 269 of the scaled inverse, sparse. -/
noncomputable def bSp269 : List (ℕ × ℤ) := [(15, 983585916245534580753087721193479057320), (16, 655723944163689720502058480795652704880), (17, 983585916245534580753087721193479057320), (143, 983585916245534580753087721193479057320), (266, -19015994380747001894559695943073928441520), (267, -28687922557161425271965058534809805838500), (268, -38031988761494003789119391886147856883040), (269, -56392259198077315963177029348426132619680), (270, -41802401440435219682006228150722859936100), (271, -27868267626956813121337485433815239957400), (272, -13934133813478406560668742716907619978700)]

/-- Row 270 of the scaled inverse, sparse. -/
noncomputable def bSp270 : List (ℕ × ℤ) := [(17, -218574648054563240167352826931884234960), (18, -327861972081844860251029240397826352440), (144, -655723944163689720502058480795652704880), (266, 3825056340954856702928674471307974111800), (267, 5737584511432285054393011706961961167700), (268, 7650112681909713405857348942615948223600), (269, 11475169022864570108786023413923922335400), (270, 8906916908223452036819627697474282574620), (271, 6593668549645991078381810279111841087960), (272, 3296834274822995539190905139555920543980)]

/-- Row 271 of the scaled inverse, sparse. -/
noncomputable def bSp271 : List (ℕ × ℤ) := [(18, 2950757748736603742259263163580437171960), (19, 1180303099494641496903705265432174868784), (145, -1967171832491069161506175442386958114640), (266, -8065404513213383562175319313786528270024), (267, -12098106769820075343262978970679792405036), (268, -16130809026426767124350638627573056540048), (269, -24196213539640150686525957941359584810072), (270, -20163511283033458905438298284466320675060), (271, -17114394942672301705103726348766535597368), (272, -8753914654585257768702480718621963610148)]

/-- Row 272 of the scaled inverse, sparse. -/
noncomputable def bSp272 : List (ℕ × ℤ) := [(19, -131144788832737944100411696159130540976), (146, -655723944163689720502058480795652704880), (266, -743153803385515016568999611568406398864), (267, -1114730705078272524853499417352609598296), (268, -1486307606771030033137999223136812797728), (269, -2229461410156545049706998834705219196592), (270, -1857884508463787541422499028921015997160), (271, -1486307606771030033137999223136812797728), (272, -721296338580058692552264328875217975368)]

/-- Row 273 of the scaled inverse, sparse. -/
noncomputable def bSp273 : List (ℕ × ℤ) := [(20, -670580196824952927890069495914366065360), (21, 132817245465868000193363361469882415640), (22, 67272830626200070635808080915753361080), (23, 468107343878344464138398109427065448320), (24, 14039429534990837844502511553559314840), (25, -8285564971470002662329351080789103840), (147, 293758478351235486547748790442748325360), (148, 77223631694877279715566370203955961280), (149, 188410859236858720671160352735808870000), (150, 48562616916115848937541474390180580840), (151, -34523187381125011093038962836621266000), (152, -37285042371615011980482079863550967280), (273, 565232577710576162013481058207426610000), (274, 154447263389754559431132740407911922560), (275, -105347619114376765876588437706939455360), (276, -111724254901243385572596810842644795080), (277, 15650511612776671695510996485934973920), (278, 4142782485735001331164675540394551920), (279, -12428347457205003993494026621183655760)]

/-- Row 274 of the scaled inverse, sparse. -/
noncomputable def bSp274 : List (ℕ × ℤ) := [(20, -720753895818854610678619455236922305280), (21, 125438760319705988018576602745977086240), (22, 464776871683930051303540233012238455600), (23, 485815708229133293357886330364438238880), (24, -47899230178204034998890921770967074160), (25, 28268398137956479671476609569751060160), (147, 617789053559018237724530961631647690240), (148, 199395099509493789560108958689316864960), (149, 51482421129918186477044246802637307520), (150, -165684222419689366963376794978263158160), (151, 117784992241485331964485873207296084000), (152, 127207791620804158521644743063879770720), (273, 154447263389754559431132740407911922560), (274, -1568381633472081582385957525008324384720), (275, -566306632429100051247486714829010382720), (276, 149744889369998708246956714358793052080), (277, -53395863149473350490566929187307558080), (278, -14134199068978239835738304784875530080), (279, 42402597206934719507214914354626590240)]

/-- Row 275 of the scaled inverse, sparse. -/
noncomputable def bSp275 : List (ℕ × ℤ) := [(20, -901535055430568840880764835445178100720), (21, 243498283354091333687832829361451095340), (22, 123333522814700129498981481678881161980), (23, 858196797110298184253729867282953321920), (24, 25738954147483202714921271181525410540), (25, -15190202447695004880937143648113357040), (147, 210695238228753531753176875413878910720), (148, 141576658107275012811871678707252595680), (149, 345419908600907654563793980015649595000), (150, 89031464346212389718826036381997731540), (151, -63292510198729187003904765200472321000), (152, -68355911014627521964217146416510106680), (273, 52673809557188382938294218853469727680), (274, 283153316214550025623743357414505191360), (275, -848861245873380457942470616591708373040), (276, -204827800652279540216427486544848790980), (277, 28692604623423898108436826890880785520), (278, 7595101223847502440468571824056678520), (279, -22785303671542507321405715472170035560)]

/-- Row 276 of the scaled inverse, sparse. -/
noncomputable def bSp276 : List (ℕ × ℤ) := [(20, -1042759712411604932010903567864684754080), (21, -37631026384584892265946086898514927680), (22, 233394798036212199177750206533905703920), (23, 1139472773984907294241564177829480154240), (24, -132411090320207705945209961907098636040), (25, 78144250025040613344714075879599195040), (147, 893794039209947084580774486741158360640), (148, -149744889369998708246956714358793052080), (149, 74482836600828923715064540561763196720), (150, -458012132091210261548185278072095282040), (151, 325601041771002555602975316164996646000), (152, 351649125112682760051213341458196377680), (273, 223448509802486771145193621685289590160), (274, -299489778739997416493913428717586104160), (275, -819311202609118160865709946179395163920), (276, -219162820876612036652641638891322967640), (277, -147605805602854491873348809994798479520), (278, -39072125012520306672357037939799597520), (279, 117216375037560920017071113819398792560)]

/-- Row 277 of the scaled inverse, sparse. -/
noncomputable def bSp277 : List (ℕ × ℤ) := [(20, 73035720859624467912384650267696544960), (21, 10740547185238892340056566215837727200), (22, 34983496546206677907612815674442882880), (23, -25777313244573341616135758918010545280), (24, 234541058113964585166983134188873259680), (25, 55074637751535900049600980713480513760), (147, -62602046451106686782043985943739895680), (148, 26697931574736675245283464593653779040), (149, -5216837204258890565170332161978324640), (150, 5063400815898334960312381216037785680), (151, 229477657298066250206670752972835474000), (152, 247835869881911550223204413210662311920), (273, -15650511612776671695510996485934973920), (274, 53395863149473350490566929187307558080), (275, 57385209246847796216873653781761571040), (276, -73802902801427245936674404997399239760), (277, 551694072855233020408367739447967290000), (278, -27537318875767950024800490356740256880), (279, 82611956627303850074401471070220770640)]

/-- Row 278 of the scaled inverse, sparse. -/
noncomputable def bSp278 : List (ℕ × ℤ) := [(20, 19332984933430006212101819188507908960), (21, 2843086019622059737073796939486457200), (22, 9260337321054708857897510031470174880), (23, -6823406447092943368977112654767497280), (24, -111489587483750771118108179984147500200), (25, 2097466403218891556313786022127994610320), (147, -16571129942940005324658702161578207680), (148, 7067099534489119917869152392437765040), (149, -1380927495245000443721558513464850640), (150, 1340311980678971018906218557186472680), (151, -112829899464429742137014398541333972880), (152, 586325568275200776634247608834664230560), (273, -4142782485735001331164675540394551920), (274, 14134199068978239835738304784875530080), (275, 15190202447695004880937143648113357040), (276, -19536062506260153336178518969899798760), (277, -27537318875767950024800490356740256880), (278, -2032319117854980358909980732257476362480), (279, 195441856091733592211415869611554743520)]

/-- Row 279 of the scaled inverse, sparse. -/
noncomputable def bSp279 : List (ℕ × ℤ) := [(20, -57998954800290018636305457565523726880), (21, -8529258058866179211221390818459371600), (22, -27781011963164126573692530094410524640), (23, 20470219341278830106931337964302491840), (24, 334468762451252313354324539952442500600), (25, -390883712183467184422831739223109487040), (147, 49713389828820015973976106484734623040), (148, -21201298603467359753607457177313295120), (149, 4142782485735001331164675540394551920), (150, -4020935942036913056718655671559418040), (151, 338489698393289226411043195624001918640), (152, 208195127665466831603432615882965422960), (273, 12428347457205003993494026621183655760), (274, -42402597206934719507214914354626590240), (275, -45570607343085014642811430944340071120), (276, 58608187518780460008535556909699396280), (277, 82611956627303850074401471070220770640), (278, 195441856091733592211415869611554743520), (279, -586325568275200776634247608834664230560)]

/-- Row 280 of the scaled inverse, sparse. -/
noncomputable def bSp280 : List (ℕ × ℤ) := [(26, 1088760821264835506277905348277261245020), (27, -756651319899593747950683151924144451760), (28, -151340397250574964853936693102813678680), (29, -239677184196131527030983437135205928020), (30, -529640724023731300669778112269923933740), (31, -95607408641391013953591744186477874680), (153, -723025750105386097574141699411288516680), (154, 723025750105386097574141699411288516680), (155, 277448950567173922845717218423504420640), (156, 807089674590905223515495330693428354380), (157, 138724475283586961422858609211752210320), (158, -224958608567978856361392339262300881600), (280, 1706611666350920678327229420604767574000), (281, -54660550798067835481504977929612372620), (282, -807089674590905223515495330693428354380), (283, -37822432724323472133734094878222434260), (284, -198713437568381323119229899681699112080), (285, -134975165140787313816835403557380528960)]

/-- Row 281 of the scaled inverse, sparse. -/
noncomputable def bSp281 : List (ℕ × ℤ) := [(26, 11687038823501604249405668075789204960), (27, 106399341890260269900658538840277444000), (28, 372195031202786639376303631581275287440), (29, -460658484031545892350851159588477390880), (30, -451893204913919689163796908531635487160), (31, 134367168901414397988831640478293229280), (153, 218642203192271341926019911718449490480), (154, -218642203192271341926019911718449490480), (155, -389928254851163351026413388054654861440), (156, 61964950062756338137383520476980625720), (157, -194964127425581675513206694027327430720), (158, 316158044473916230561956801125395833600), (280, -218642203192271341926019911718449490480), (281, -508014635564925225176477594970721510400), (282, -61964950062756338137383520476980625720), (283, -345595195730221571901138996871205926440), (284, 279272939285292670329728507660766319680), (285, 189694826684349738337174080675237500160)]

/-- Row 282 of the scaled inverse, sparse. -/
noncomputable def bSp282 : List (ℕ × ℤ) := [(26, 4347578442342596780778908524193584245120), (27, -1730053299135631988584707841542911239440), (28, -1212648499429280618953505461239619211760), (29, -712799591134822193855911739844972962340), (30, -1386459424360012931284081231473701007780), (31, -178294897196107566562103522942350631160), (153, -1614179349181810447030990661386856708760), (154, 1614179349181810447030990661386856708760), (155, 517404799706351369631202380303292027680), (156, 1903864224066364300915283611776993035460), (157, 258702399853175684815601190151646013840), (158, -419517405167311921322596524570236779200), (280, 1614179349181810447030990661386856708760), (281, 30982475031378169068691760238490312860), (282, -2559588168230054021417342092572645740340), (283, -203450741600161958945759220339587655420), (284, -370573707897792197168293596703709154960), (285, -251710443100387152793557914742142067520)]

/-- Row 283 of the scaled inverse, sparse. -/
noncomputable def bSp283 : List (ℕ × ℤ) := [(26, 711558265479435824040404056891836392160), (27, -253534431818505900277569203979403966560), (28, -433501318672888985366683075389244671840), (29, -136951152918749290257847633564414252920), (30, -586868370054707002980632312089016016120), (31, 62015616416037414456383834066904567360), (153, -151289730897293888534936379512889737040), (154, 151289730897293888534936379512889737040), (155, -179966886854383085089113871409840705280), (156, 406901483200323917891518440679175310840), (157, -89983443427191542544556935704920352640), (158, 145919097449499798720903138980951923200), (280, 151289730897293888534936379512889737040), (281, 345595195730221571901138996871205926440), (282, -406901483200323917891518440679175310840), (283, 370117710718262510297290774394393680200), (284, 128895202747058155536797772766507532160), (285, 87551458469699879232541883388571153920)]

/-- Row 284 of the scaled inverse, sparse. -/
noncomputable def bSp284 : List (ℕ × ℤ) := [(26, 751888682691172573964653674471293937600), (27, -386685608241174466610393318299522596480), (28, -161119003433822694420997215958134415200), (29, -708923615108819855452387750215791426880), (30, -145007103090440424978897494362320973680), (31, 321022014388899557185986905758094231040), (153, -397426875136762646238459799363398224160), (154, 397426875136762646238459799363398224160), (155, 225566604807351772189396102341388181280), (156, 370573707897792197168293596703709154960), (157, 112783302403675886094698051170694090640), (158, -980393935988826772656067965028270734000), (280, 397426875136762646238459799363398224160), (281, -139636469642646335164864253830383159840), (282, -370573707897792197168293596703709154960), (283, 64447601373529077768398886383253766080), (284, -374221685334029692136316175178232953040), (285, -588236361593296063593640779016962440400)]

/-- Row 285 of the scaled inverse, sparse. -/
noncomputable def bSp285 : List (ℕ × ℤ) := [(26, 510716841073249295523160986433331731200), (27, -262654375409099637697625650165713461760), (28, -109439323087124849040677354235713942400), (29, -481533021583349335778980358637141346560), (30, -98495390778412364136609618812142548160), (31, 106703340009946727814660420379821093840), (153, -269950330281574627633670807114761057920), (154, 269950330281574627633670807114761057920), (155, 153215052321974788656948295929999519360), (156, 251710443100387152793557914742142067520), (157, 76607526160987394328474147964999759680), (158, -443229258502855638614743284654641466720), (280, 269950330281574627633670807114761057920), (281, -94847413342174869168587040337618750080), (282, -251710443100387152793557914742142067520), (283, 43775729234849939616270941694285576960), (284, -588236361593296063593640779016962440400), (285, -659371921599927215470081059270176502960)]

/-- Row 286 of the scaled inverse, sparse. -/
noncomputable def bSp286 : List (ℕ × ℤ) := [(32, 534170618559287697720087840135522746160), (33, -642520484718916111025878827505657823400), (34, -295920488987898483468659894480239443360), (35, 435597257786669746072980851040068928240), (36, -10020333502231426366946359693899480000), (37, -282252754090854817904145059857760552640), (159, 257716297455057465206949073753965359280), (160, -977687279923887681098411964120336896760), (161, 295920488987898483468659894480239443360), (162, 108620415164188661817698539081870363200), (163, 474937087116430325989612259198318286720), (164, 147900122492935853176128269081956324800), (286, -450457412370478951375162302466121857080), (287, -350798515468452595204969457737162262160), (288, -93650036911854910825480677699184540080), (289, -888596494755548069269891880081876620080), (290, 186004110690754557174169626211291414080), (291, -295800244985871706352256538163912649600)]

/-- Row 287 of the scaled inverse, sparse. -/
noncomputable def bSp287 : List (ℕ × ℤ) := [(32, 1478005871801470210075499352423302566320), (33, 430547009701545107184039885754343590320), (34, -733348127694309170091336280557727343280), (35, -1768104547024572234824963411921386411800), (36, -233193201263929754411575682796428698560), (37, 654868875704832638785412391435106615920), (159, 1648812476680507103926466999765513102400), (160, -1216141156276488934352634485756062822320), (161, 733348127694309170091336280557727343280), (162, -147539390486855521826918200132975943520), (163, -1253891092690562127952377071509546796640), (164, -571098887626177914357740824394106963120), (286, -350798515468452595204969457737162262160), (287, -1866210292233752719908279570897791587320), (288, -440443759090582345959127240345351643400), (289, -2219477149854921656474973481906217754720), (290, -754484351161682658774681801938725979760), (291, 1142197775252355828715481648788213926240)]

/-- Row 288 of the scaled inverse, sparse. -/
noncomputable def bSp288 : List (ℕ × ℤ) := [(32, 712125061336583009046143890726048244640), (33, 500495617769455284176236773990891227040), (34, -577732348404655118612659314511468418880), (35, -1591729976829462078389429237375932398000), (36, -23026726388127817791242734576581005040), (37, 626110518553428445112276339113615108320), (159, 895176513755346705917519989614203945280), (160, -659217700444801077828667111542258990240), (161, 577732348404655118612659314511468418880), (162, -222511525750551053904410863362731852880), (163, -1080352276876583465178688716757466335680), (164, -368307378208018307543480396908969286880), (286, -187300073823709821650961355398369080160), (287, -880887518181164691918254480690703286800), (288, 583463979167931494494552632256378921440), (289, -1243322980956875383610704310819047478400), (290, -469592909248573565260574200694905230720), (291, 736614756416036615086960793817938573760)]

/-- Row 289 of the scaled inverse, sparse. -/
noncomputable def bSp289 : List (ℕ × ℤ) := [(32, -2072049096406979817163243574658729583200), (33, 591745228122331199974257857078959402800), (34, 1357608224660992211801183191914535680960), (35, 625847763141592154376431967903863966400), (36, 237989600900331197165887340303241916320), (37, 46781597010751119231816904624252038960), (159, -2402541962718354995248172175940631988000), (160, 1897893473397419353255412077321046865360), (161, -1357608224660992211801183191914535680960), (162, -114285243704116828190478881095488202560), (163, 61328894515212876666319253042084328480), (164, 185556535794321553463112688811630570640), (286, 888596494755548069269891880081876620080), (287, 2219477149854921656474973481906217754720), (288, 621661490478437691805352155409523739200), (289, 3109071224479136321080952466242064811920), (290, 266770225459518127342061051201830978320), (291, -371113071588643106926225377623261141280)]

/-- Row 290 of the scaled inverse, sparse. -/
noncomputable def bSp290 : List (ℕ × ℤ) := [(32, -757973653961237468800682900969912754240), (33, -667158258060124914811896160135246889280), (34, 1152685724318024721646218838601162048640), (35, 1731215245921301807067626330172722915040), (36, 314892320418789984056745002167355792160), (37, -950234906238940983328434587345616954720), (159, -1288908818169693552629398949853160846080), (160, 735269804985959330303486215761246288000), (161, -1152685724318024721646218838601162048640), (162, -213499905820877591125070437211351587200), (163, 1368372289583167037369587348083493477920), (164, 152088621896868589397511847434006307440), (286, -372008221381509114348339252422582828160), (287, 1508968702323365317549363603877451959520), (288, 469592909248573565260574200694905230720), (289, 533540450919036254684122102403661956640), (290, 628065596956752710078982762182780384640), (291, -304177243793737178795023694868012614880)]

/-- Row 291 of the scaled inverse, sparse. -/
noncomputable def bSp291 : List (ℕ × ℤ) := [(32, 564265020177656081575483407082867517760), (33, 501096837779589169758253555572525195840), (34, -875857310763044515882047408124365747840), (35, -1324567844992967788593905395217184462240), (36, -462899326469082972447454032419380378080), (37, 526668728877283769846700665511356668800), (159, 970609584360144883607892185389879230720), (160, -548472974578139353621175944205281937280), (161, 875857310763044515882047408124365747840), (162, 139242554347007900795086614306427174080), (163, -1025881743958453431447968305461428762400), (164, -485485158183112607478551127169429806000), (286, 295800244985871706352256538163912649600), (287, -1142197775252355828715481648788213926240), (288, -368307378208018307543480396908969286880), (289, -371113071588643106926225377623261141280), (290, -152088621896868589397511847434006307440), (291, -996201516124843946549073188048098502640)]

/-- Row 292 of the scaled inverse, sparse. -/
noncomputable def bSp292 : List (ℕ × ℤ) := [(38, -620424965822682624568841934008968713840), (39, -398135489624695383956311446592640253720), (40, 162446676979248648288249310442028256560), (41, -236224137225066788133961100325226230480), (42, -70792620165512392763123626000500430560), (165, -655723944163689720502058480795652704880), (166, -35623417480170764094367434165238071840), (167, 602775476652179076602233660615626718320), (168, 105896935023021287799649640360051973120), (169, 35298978341007095933216546786683991040), (170, -53435126220256146141551151247857107760), (292, -1710654027111314929892226336533174130120), (293, -269414261161510041019696879151308696320), (294, -1477074068870432037271644968343163658160), (295, -17746820912252648414953539606908219760), (296, 19758343575067391014089041353943520720), (297, -62016541451135169003992122410612544920)]

/-- Row 293 of the scaled inverse, sparse. -/
noncomputable def bSp293 : List (ℕ × ℤ) := [(38, 6689345160210903540820114314187775040), (39, -6742435201164958330826623157951170080), (40, 103764485044700087067721535135555605680), (41, -3344672580105451770410057157093887520), (42, -17360443391975916332128391910630178080), (166, -13325600279467752291633719784612155040), (167, -10034017740316355311230171471281662560), (168, 20068035480632710622460342942563325120), (169, 6689345160210903540820114314187775040), (170, -19988400419201628437450579676918232560), (292, 269414261161510041019696879151308696320), (293, 390769246442320281842908344520469191920), (294, 10034017740316355311230171471281662560), (295, -5335549115882506395654138798221201520), (296, 46480330855274968650698492714852357520), (297, -16683545369811717759545404152646891320)]

/-- Row 294 of the scaled inverse, sparse. -/
noncomputable def bSp294 : List (ℕ × ℤ) := [(38, 591352269506898287619166507732536218880), (39, 142944935268792522092525061832941145200), (40, -132034931852734262746187494439563464480), (41, 360047809410240576692475226929384595440), (42, 120222397740457071969739276702208068080), (166, 50170088701581776556150857356408312800), (167, -887028404260347431428749761598804328320), (168, -193115023970374298648675919189349458000), (169, -64371674656791432882891973063116486000), (170, 75255133052372664834226286034612469200), (292, 1477074068870432037271644968343163658160), (293, 10034017740316355311230171471281662560), (294, 1542752348424037151930808242394457033200), (295, 27925361541832819543423651819545791040), (296, 60124471380467049682371265562044882800), (297, 101999241182977765300005116080422720600)]

/-- Row 295 of the scaled inverse, sparse. -/
noncomputable def bSp295 : List (ℕ × ℤ) := [(38, 37233815389110426057898202426061054720), (39, -58345955008506214217153219295971148960), (40, -46931596203384434365753817886841215360), (41, -18616907694555213028949101213030527360), (42, -346430213905525523055805708504073767680), (166, -53355491158825063956541387982212015200), (167, -55850723083665639086847303639091582080), (168, 111701446167331278173694607278183164160), (169, -618490128774579294444160278369591650160), (170, -80033236738237595934812081973318022800), (292, 35493641824505296829907079213816439520), (293, -10671098231765012791308277596442403040), (294, 55850723083665639086847303639091582080), (295, 501125744905482172003104727756646348400), (296, 123407800197700359370129807328011770480), (297, 578473510405460496476754237382932638760)]

/-- Row 296 of the scaled inverse, sparse. -/
noncomputable def bSp296 : List (ℕ × ℤ) := [(38, -40082980920311366454914177041363255200), (39, 352650597037308942618234994698351553200), (40, -106551712194787963543063249433133845280), (41, 20041490460155683227457088520681627600), (42, -83324819277388992915215630286648515280), (166, -232401654276374843253492463574261787600), (167, 60124471380467049682371265562044882800), (168, -120248942760934099364742531124089765600), (169, -40082980920311366454914177041363255200), (170, -348602481414562264880238695361392681400), (292, 19758343575067391014089041353943520720), (293, -46480330855274968650698492714852357520), (294, -60124471380467049682371265562044882800), (295, -61703900098850179685064903664005885240), (296, -216063194172764481628989366906076964040), (297, -134218259786969765985205170639333085500)]

/-- Row 297 of the scaled inverse, sparse. -/
noncomputable def bSp297 : List (ℕ × ℤ) := [(38, -135998988243970353733340154773896960800), (39, 241161511033793883604566422795221969200), (40, 29305702606638244083592881757394062080), (41, 67999494121985176866670077386948480400), (42, 290499855760428801783948641599337093040), (166, 166835453698117177595454041526468913200), (167, 203998482365955530600010232160845441200), (168, -407996964731911061200020464321690882400), (169, -135998988243970353733340154773896960800), (170, 250253180547175766393181062289703369800), (292, -124033082902270338007984244821225089840), (293, 33367090739623435519090808305293782640), (294, -203998482365955530600010232160845441200), (295, -578473510405460496476754237382932638760), (296, -268436519573939531970410341278666171000), (297, -722460337727976343823157035274730411620)]

/-- Row 298 of the scaled inverse, sparse. -/
noncomputable def bSp298 : List (ℕ × ℤ) := [(43, -409202257478944313134867887542831019840), (44, 630057377884487389251422346728524135440), (45, -144935645313137057287952093315058982320), (46, 575522957247856920857644168843237589280), (47, 77354147254001063648618195372413568880), (171, 204601128739472156567433943771415509920), (172, 41774277646443952112225623728283566000), (173, -121204479910753139441572607673860318160), (174, -191840985749285640285881389614412529760), (175, 111398073723850538965934996608756176000), (298, 604537091904114356688317238414518175120), (299, -93354961479790504700088858521671274160), (300, -217361271729658672848986497928418490080), (301, -17030402482934120275246729027005300240), (302, 37132691241283512988644998869585392000), (303, 4903203093451300237818805532552071080)]

/-- Row 299 of the scaled inverse, sparse. -/
noncomputable def bSp299 : List (ℕ × ℤ) := [(43, -551015381028609802285138469589311230560), (44, 371141248956628712321506763701505993040), (45, -227133920924523742858270795358186645520), (46, 409843640327657391995580846614214767520), (47, 37951298298193626797712854526483069960), (171, 275507690514304901142569234794655615280), (172, -177595535109447783484783035502626133920), (173, -562096113664929177865613670388348871400), (174, -136614546775885797331860282204738255840), (175, 182135850538495631209303719455316347760), (298, 93354961479790504700088858521671274160), (299, -24769192907537979686743879927780255800), (300, -414400834252724004953278187384572974720), (301, 41006306077590134002687738524389868120), (302, 60711950179498543736434573151772115920), (303, 189980131563216773328154975466516261820)]

/-- Row 300 of the scaled inverse, sparse. -/
noncomputable def bSp300 : List (ℕ × ℤ) := [(43, -1432039116216117443640271038223228635840), (44, 3411987970193391886661175691584857724000), (45, -1350752279389744080661491804334172614080), (46, 3583676031696271838534128840903686181920), (47, 460901090784422222354967720059894681520), (171, 716019558108058721820135519111614317920), (172, 306851057621151939151620945204119284800), (173, -1033369040252882636007637004905225472640), (174, -1194558677232090612844709613634562060640), (175, 818269486989738504404322520544318092800), (298, 434722543459317345697972995856836980160), (299, -828801668505448009906556374769145949440), (300, -2204652271475095992301736866975624689840), (301, -339696610873669082913395112386034363360), (302, 272756495663246168134774173514772697600), (303, 107549776631572065801657242180453689920)]

/-- Row 301 of the scaled inverse, sparse. -/
noncomputable def bSp301 : List (ℕ × ℤ) := [(43, -251320805719414322000420015076421130400), (44, 105406207637188881188221826336618533200), (45, -101186583632497572894057621919620193200), (46, 244417500847739341631167376650211846160), (47, 122158114935813375116053717872101943000), (171, 125660402859707161000210007538210565200), (172, -183199195787677840899433098968399929440), (173, 163139103269375361268976471169989821080), (174, -81472500282579780543722458883403948720), (175, -488531188767140909065154930582399811840), (298, 17030402482934120275246729027005300240), (299, 41006306077590134002687738524389868120), (300, -169848305436834541456697556193017181680), (301, 13882562975434404287800232531924538600), (302, -162843729589046969688384976860799937280), (303, 162696042748882773898089229706204995380)]

/-- Row 302 of the scaled inverse, sparse. -/
noncomputable def bSp302 : List (ℕ × ℤ) := [(43, 347291934082113437842890680336631375360), (44, -272486439726945924403947664432084803840), (45, 293078204869839508879468981987036703040), (46, -223606315256601809124349520465576033280), (47, -59592343276920449935716337579795223040), (171, -173645967041056718921445340168315687680), (172, 50230404151845333933730689379948239360), (173, 87936964257766864850382020050245405600), (174, 74535438418867269708116506821858677760), (175, 133947744404920890489948505013195304960), (298, -74265382482567025977289997739170784000), (299, 121423900358997087472869146303544231840), (300, 272756495663246168134774173514772697600), (301, -325687459178093939376769953721599874560), (302, -611074696028716090338742312457920936560), (303, -110942354331343877670165262531720355280)]

/-- Row 303 of the scaled inverse, sparse. -/
noncomputable def bSp303 : List (ℕ × ℤ) := [(43, -80155977593116092355943227105300466640), (44, 32297002131907273683532820607705294360), (45, 215220515817945282441080524887527998920), (46, 79143267831990178365343818045220865040), (47, -14545043944170939689984012625393277980), (171, 40077988796558046177971613552650233320), (172, -60543165219310891404668004975092182320), (173, -149618021417009512391709638816454806940), (174, -26381089277330059455114606015073621680), (175, 166413531497015816505247893797580532920), (298, 4903203093451300237818805532552071080), (299, -189980131563216773328154975466516261820), (300, -53774888315786032900828621090226844960), (301, -162696042748882773898089229706204995380), (302, 55471177165671938835082631265860177640), (303, -500190713162770442433312988087302391650)]

/-- Row 304 of the scaled inverse, sparse. -/
noncomputable def bSp304 : List (ℕ × ℤ) := [(48, -752746338632398679347675244567264036640), (49, -40283382235311996481355128513043510880), (50, 12242988718575214616882441018670086640), (51, 251178736290768919236684918963683067840), (176, 923358310452543605621649906504860082720), (177, 85305985910072463136987330968798023040), (179, -27250523276828703502093175170588257360), (180, 140201967583683909322363437471867121200), (304, 376373169316199339673837622283632018320), (305, 85305985910072463136987330968798023040), (306, 171796777180007043817543930423273796400), (307, -224323148133894254915781499954987393920), (308, -56080787033473563728945374988746848480)]

/-- Row 305 of the scaled inverse, sparse. -/
noncomputable def bSp305 : List (ℕ × ℤ) := [(48, -85305985910072463136987330968798023040), (49, 100708455588279991203387821282608777200), (50, -30607471796438036542206102546675216600), (51, -627946840726922298091712297409207669600), (176, -341223943640289852547949323875192092160), (177, -213264964775181157842468327421995057600), (179, 68126308192071758755232937926470643400), (180, -350504918959209773305908593679667803000), (304, 42652992955036231568493665484399011520), (305, 770320951470353422910619393771483999720), (306, 1045886931418284261585771755732034094980), (307, 560807870334735637289453749887468484800), (308, 140201967583683909322363437471867121200)]

/-- Row 306 of the scaled inverse, sparse. -/
noncomputable def bSp306 : List (ℕ × ℤ) := [(48, 171796777180007043817543930423273796400), (49, -120850146705935989444065385539130532640), (50, 239231948912159234005694795066432418780), (51, 1100684179311907197975850423194630047280), (176, 687187108720028175270175721693095185600), (177, 429491942950017609543859826058184491000), (178, -983585916245534580753087721193479057320), (179, -342112547660186440705626275239450404900), (180, 391676905214418357944940673556969626620), (304, -85898388590003521908771965211636898200), (305, -1045886931418284261585771755732034094980), (306, -2044825950452032115507611247719087333530), (307, -1020117414841283205013140166168543025520), (308, 236763604412446489123258819054603772280)]

/-- Row 307 of the scaled inverse, sparse. -/
noncomputable def bSp307 : List (ℕ × ℤ) := [(48, -448646296267788509831562999909974787840), (49, 966801173647487915552523084313044261120), (50, -525263709538872110982375695317135975200), (51, -2209661996142849218756685725789004346800), (176, -1794585185071154039326251999639899151360), (177, -1121615740669471274578907499774936969600), (179, -734579323114512877012946461120205198400), (180, -2207687320543079022850736944979541429600), (304, 224323148133894254915781499954987393920), (305, -1121615740669471274578907499774936969600), (306, -2040234829682566410026280332337086051040), (307, 1565127880377857275055003669580308172720), (308, 883074928217231609140294777991816571840)]

/-- Row 308 of the scaled inverse, sparse. -/
noncomputable def bSp308 : List (ℕ × ℤ) := [(48, -56080787033473563728945374988746848480), (49, 120850146705935989444065385539130532640), (50, -229588949733281443998311582113555173120), (51, -522104228579239797532857646021995307680), (176, -224323148133894254915781499954987393920), (177, -140201967583683909322363437471867121200), (179, -91822415389314109626618307640025649800), (180, -439891901108807307981856738321355854920), (304, 28040393516736781864472687494373424240), (305, -140201967583683909322363437471867121200), (306, 236763604412446489123258819054603772280), (307, 441537464108615804570147388995908285920), (308, -217477606054690909108492393148849280960)]

/-- Row 309 of the scaled inverse, sparse. -/
noncomputable def bSp309 : List (ℕ × ℤ) := [(52, -567641623305880653568946147554445625120), (53, -321011124904015266156231614479065801792), (54, -713140568130261556725124298019550653168), (55, -25772234621358949213762497503908738152), (181, 679212563059105471684221769659974592816), (182, -167356409629837227172913433158293451544), (183, 376796594780627675213869425531830285640), (184, -103088938485435796855049990015634952608), (309, 2646384395550174633190397212046932707456), (310, 953246450172289235476126806410396618736), (311, -753593189561255350427738851063660571280), (312, -643979634715981844910976836363491760912), (313, -177143334169593790165481470185094238184)]

/-- Row 310 of the scaled inverse, sparse. -/
noncomputable def bSp310 : List (ℕ × ℤ) := [(52, -391476981590262519702721481072031465600), (53, -2012191685373949351271988412710241733184), (54, -2838860578165387038710901940240681511376), (55, 294260197828680660643212313272476984976), (181, 1906492900344578470952253612820793237472), (182, -2272523878131473926874298197623142657808), (183, -1164644020231030996115596406189293610160), (184, 1177040791314722642572849253089907939904), (309, 1906492900344578470952253612820793237472), (310, 3384318505847819482830027203867712020112), (311, 2329288040462061992231192812378587220320), (312, -1013925382318779926030048635976561495904), (313, 976735069067704986658290095274718506672)]

/-- Row 311 of the scaled inverse, sparse. -/
noncomputable def bSp311 : List (ℕ × ℤ) := [(52, 1272300190168353189033844813484102263200), (53, 244673113493914074814200925670019666000), (54, -707920875042391389795754678271923566960), (55, 125598864926875891737956475177276761880), (181, -753593189561255350427738851063660571280), (182, -778060500910646757909158943630662537880), (183, -641043557354054876013206425255451524920), (184, 502395459707503566951825900709107047520), (309, -753593189561255350427738851063660571280), (310, 1164644020231030996115596406189293610160), (311, -685084717782959409479762591876055064800), (312, -48934622698782814962840185134003933200), (313, 464878915638436742146981758773037365400)]

/-- Row 312 of the scaled inverse, sparse. -/
noncomputable def bSp312 : List (ℕ × ℤ) := [(52, -743806265021498787435170814036859784640), (53, -990436763423364174847885347112239607968), (54, -816881968251681124446345490503638991552), (55, -83515089405922670869913915962033379328), (181, 1287959269431963689821953672726983521824), (182, -816229506615697353580174288035185605776), (183, -48934622698782814962840185134003933200), (184, -334060357623690683479655663848133517312), (309, 1287959269431963689821953672726983521824), (310, 1013925382318779926030048635976561495904), (311, 97869245397565629925680370268007866400), (312, -667468253611397596093140125227813648848), (313, -150718637912251070085547770212732114256)]

/-- Row 313 of the scaled inverse, sparse. -/
noncomputable def bSp313 : List (ℕ × ℤ) := [(52, -802527812260038165390579036197664504480), (53, -33275543435172314174731325891122674576), (54, 809704890255859644918462263350651748016), (55, -124620172472900235438699671474596683216), (181, 354286668339187580330962940370188476368), (182, 672361715881275877589424143741214042168), (183, 464878915638436742146981758773037365400), (184, -498480689891600941754798685898386732864), (309, 354286668339187580330962940370188476368), (310, -976735069067704986658290095274718506672), (311, -929757831276873484293963517546074730800), (312, -150718637912251070085547770212732114256), (313, -732061955573790911844089169604698840672)]

/-- Row 314 of the scaled inverse, sparse. -/
noncomputable def bSp314 : List (ℕ × ℤ) := [(56, 529239122446835865785925372824917665360), (57, 2905822351547721451768005348906623407920), (58, -299569314592548603275052097825425093600), (185, 1058478244893671731571850745649835330720), (186, 1378018847125723575065239649996955430560), (187, -479310903348077765240083356520680149760), (188, 239655451674038882620041678260340074880), (314, -2925793639187224691986342155428318414160), (315, -499282190987581005458420163042375156000), (316, -29956931459254860327505209782542509360), (317, 599138629185097206550104195650850187200)]

/-- Row 315 of the scaled inverse, sparse. -/
noncomputable def bSp315 : List (ℕ × ℤ) := [(56, 305394273487403715005400333060919470420), (57, 813829971309757038897224865759071504280), (58, -312051369367238128411512601901484472500), (185, 610788546974807430010800666121838940840), (186, 943643340966528100316414108150089044840), (187, -499282190987581005458420163042375156000), (188, 249641095493790502729210081521187578000), (314, -998564381975162010916840326084750312000), (315, -28292657489296256975977142572401258840), (316, -277101615998107458029423190488518211580), (317, 624102738734476256823025203802968945000)]

/-- Row 316 of the scaled inverse, sparse. -/
noncomputable def bSp316 : List (ℕ × ℤ) := [(56, 647818642806386354582300161547481764910), (57, -187230821620342877046907561140890683500), (58, -18723082162034287704690756114089068350), (185, 1295637285612772709164600323094963529820), (186, 1315608573252275949382937129616658536060), (187, -29956931459254860327505209782542509360), (188, 14978465729627430163752604891271254680), (314, -59913862918509720655010419565085018720), (315, -277101615998107458029423190488518211580), (316, -370717026808278896552876971058963553330), (317, 37446164324068575409381512228178136700)]

/-- Row 317 of the scaled inverse, sparse. -/
noncomputable def bSp317 : List (ℕ × ℤ) := [(56, 661548903058544832232406716031147081700), (57, 1173313148820815362827287383149581616600), (58, 117331314882081536282728738314958161660), (185, 1323097806117089664464813432062294163400), (186, 1722523558907154468831549562496194288200), (187, -599138629185097206550104195650850187200), (188, 299569314592548603275052097825425093600), (314, -1198277258370194413100208391301700374400), (315, -624102738734476256823025203802968945000), (316, -37446164324068575409381512228178136700), (317, -234662629764163072565457476629916323320)]

/-- Row 318 of the scaled inverse, sparse. -/
noncomputable def bSp318 : List (ℕ × ℤ) := [(59, -740124055788719090467669968422815924320), (60, 318123497663572240639612530286999827120), (61, -142830958134665087634111748292122371360), (189, 370062027894359545233834984211407962160), (190, -1428309581346650876341117482921223713600), (191, 571323832538660350536446993168489485440), (318, -525877618586721459016502345984632367280), (319, -1071232186009988157255838112190917785200), (320, 428492874403995262902335244876367114080), (321, -285661916269330175268223496584244742720)]

/-- Row 319 of the scaled inverse, sparse. -/
noncomputable def bSp319 : List (ℕ × ℤ) := [(59, -779077953461809568913336808866122025600), (60, 162307906971210326856945168513775422000), (61, -133092483716392468022695038181295846040), (189, 389538976730904784456668404433061012800), (190, -1330924837163924680226950381812958460400), (191, 532369934865569872090780152725183384160), (318, -1071232186009988157255838112190917785200), (319, -1489986585995710800546756646956458373960), (320, 399277451149177404068085114543887538120), (321, -266184967432784936045390076362591692080)]

/-- Row 320 of the scaled inverse, sparse. -/
noncomputable def bSp320 : List (ℕ × ℤ) := [(59, 623262362769447655130669447092897620480), (60, -129846325576968261485556134811020337600), (61, 499908353471327806719391119022428299760), (189, -311631181384723827565334723546448810240), (190, 1064739869731139744181560305450366768320), (191, -32461581394242065371389033702755084400), (318, 856985748807990525804670489752734228160), (319, 798554902298354808136170229087775076240), (320, 467446772077085741348002085319673215360), (321, 16230790697121032685694516851377542200)]

/-- Row 321 of the scaled inverse, sparse. -/
noncomputable def bSp321 : List (ℕ × ℤ) := [(59, 415508241846298436753779631395265080320), (60, -86564217051312174323704089874013558400), (61, -322451708516137849355797734780700505040), (189, -207754120923149218376889815697632540160), (190, 709826579820759829454373536966911178880), (191, -677364998426517764082984503264156094480), (318, 571323832538660350536446993168489485440), (319, 532369934865569872090780152725183384160), (320, -16230790697121032685694516851377542200), (321, -153110458909508408335051608964661481420)]

/-- Row 322 of the scaled inverse, sparse. -/
noncomputable def bSp322 : List (ℕ × ℤ) := [(62, -1180303099494641496903705265432174868784), (192, 786868732996427664602470176954783245856), (322, 1770454649241962245355557898148262303176), (323, -7671970146715169729874084225309136647096), (324, 3835985073357584864937042112654568323548)]

/-- Row 323 of the scaled inverse, sparse. -/
noncomputable def bSp323 : List (ℕ × ℤ) := [(62, 2557323382238389909958028075103045549032), (63, -327861972081844860251029240397826352440), (192, -2360606198989282993807410530864349737568), (193, -983585916245534580753087721193479057320), (322, -3835985073357584864937042112654568323548), (323, 16950463956631379274978211728567622421148), (324, -8147370006233844777238076623885984858134)]

/-- Row 324 of the scaled inverse, sparse. -/
noncomputable def bSp324 : List (ℕ × ℤ) := [(62, -2557323382238389909958028075103045549032), (63, -327861972081844860251029240397826352440), (192, 2360606198989282993807410530864349737568), (193, 983585916245534580753087721193479057320), (194, 1967171832491069161506175442386958114640), (322, 3835985073357584864937042112654568323548), (323, -16294740012467689554476153247771969716268), (324, 8475231978315689637489105864283811210574)]

/-- Row 325 of the scaled inverse, sparse. -/
noncomputable def bSp325 : List (ℕ × ℤ) := [(64, -141184581279263336950203979118681204400), (65, 169421497535116004340244774942417445280), (195, -451790660093642678240652733179779854080), (196, -56473832511705334780081591647472481760), (325, 611799852210141126784217242847618552400), (326, 847107487675580021701223874712087226400), (327, 56473832511705334780081591647472481760)]

/-- Row 326 of the scaled inverse, sparse. -/
noncomputable def bSp326 : List (ℕ × ℤ) := [(64, -6274870279078370531120176849719164640), (65, -385904522163319787663890876257728625360), (195, -282369162558526673900407958237362408800), (196, 128634840721106595887963625419242875120), (325, -847107487675580021701223874712087226400), (326, -1273798666652909217817395900492990421920), (327, -128634840721106595887963625419242875120)]

/-- Row 327 of the scaled inverse, sparse. -/
noncomputable def bSp327 : List (ℕ × ℤ) := [(64, -43924091953548593717841237948034152480), (65, 249426093593365228612027029776336794440), (195, -9412305418617555796680265274578746960), (196, -83142031197788409537342343258778931480), (325, -28236916255852667390040795823736240880), (326, -64317420360553297943981812709621437560), (327, -900443885047746171215745377934700125840)]

/-- Row 328 of the scaled inverse, sparse. -/
noncomputable def bSp328 : List (ℕ × ℤ) := [(66, -235336507567949991713928963966537933960), (197, -72411233097830766681208911989703979680), (198, 108616849646746150021813367984555969520), (328, -1019791532794449964093692177188331047160), (329, 156891005045299994475952642644358622640)]

/-- Row 329 of the scaled inverse, sparse. -/
noncomputable def bSp329 : List (ℕ × ℤ) := [(66, -36205616548915383340604455994851989840), (197, -313782010090599988951905285288717245280), (198, 470673015135899983427857927933075867920), (328, -156891005045299994475952642644358622640), (329, 24137077699276922227069637329901326560)]

/-- Row 330 of the scaled inverse, sparse. -/
noncomputable def bSp330 : List (ℕ × ℤ) := [(67, -347147970439600440265795666303580843760), (199, 347147970439600440265795666303580843760), (330, -231431980293066960177197110869053895840), (331, 694295940879200880531591332607161687520)]

/-- Row 331 of the scaled inverse, sparse. -/
noncomputable def bSp331 : List (ℕ × ℤ) := [(67, 925727921172267840708788443476215583360), (199, -925727921172267840708788443476215583360), (330, -694295940879200880531591332607161687520), (331, 115715990146533480088598555434526947920)]

/-- Row 332 of the scaled inverse, sparse. -/
noncomputable def bSp332 : List (ℕ × ℤ) := [(68, -655723944163689720502058480795652704880), (200, -983585916245534580753087721193479057320), (332, 655723944163689720502058480795652704880)]

/-- Row 333 of the scaled inverse, sparse. -/
noncomputable def bSp333 : List (ℕ × ℤ) := [(69, 3934343664982138323012350884773916229280), (201, -1967171832491069161506175442386958114640), (333, -3934343664982138323012350884773916229280)]

/-- Row 334 of the scaled inverse, sparse. -/
noncomputable def bSp334 : List (ℕ × ℤ) := [(202, -983585916245534580753087721193479057320)]

/-- Row 335 of the scaled inverse, sparse. -/
noncomputable def bSp335 : List (ℕ × ℤ) := [(335, 1967171832491069161506175442386958114640)]

/-- Row 336 of the scaled inverse, sparse. -/
noncomputable def bSp336 : List (ℕ × ℤ) := [(7, -245896479061383645188271930298369764330), (133, -983585916245534580753087721193479057320), (134, -983585916245534580753087721193479057320), (135, -1475378874368301871129631581790218585980), (136, -1967171832491069161506175442386958114640), (137, -1475378874368301871129631581790218585980), (138, -983585916245534580753087721193479057320), (139, -491792958122767290376543860596739528660), (336, -245896479061383645188271930298369764330)]

/-- Row 337 of the scaled inverse, sparse. -/
noncomputable def bSp337 : List (ℕ × ℤ) := [(8, 983585916245534580753087721193479057320), (133, -983585916245534580753087721193479057320), (134, -1721275353429685516317903512088588350310), (135, -1967171832491069161506175442386958114640), (136, -2950757748736603742259263163580437171960), (137, -2213068311552452806694447372685327878970), (138, -1475378874368301871129631581790218585980), (139, -737689437184150935564815790895109292990), (337, 983585916245534580753087721193479057320)]

/-- Row 338 of the scaled inverse, sparse. -/
noncomputable def bSp338 : List (ℕ × ℤ) := [(9, -983585916245534580753087721193479057320), (133, 2950757748736603742259263163580437171960), (134, 3934343664982138323012350884773916229280), (135, 5901515497473207484518526327160874343920), (136, 7868687329964276646024701769547832458560), (137, 5901515497473207484518526327160874343920), (138, 3934343664982138323012350884773916229280), (139, 1967171832491069161506175442386958114640), (338, 491792958122767290376543860596739528660)]

/-- Row 339 of the scaled inverse, sparse. -/
noncomputable def bSp339 : List (ℕ × ℤ) := [(10, -491792958122767290376543860596739528660), (133, -1967171832491069161506175442386958114640), (134, -2950757748736603742259263163580437171960), (135, -3934343664982138323012350884773916229280), (136, -5901515497473207484518526327160874343920), (137, -4426136623104905613388894745370655757940), (138, -2950757748736603742259263163580437171960), (139, -1475378874368301871129631581790218585980), (339, 983585916245534580753087721193479057320)]

/-- Row 340 of the scaled inverse, sparse. -/
noncomputable def bSp340 : List (ℕ × ℤ) := [(11, 245896479061383645188271930298369764330), (133, 983585916245534580753087721193479057320), (134, 1475378874368301871129631581790218585980), (135, 1967171832491069161506175442386958114640), (136, 2950757748736603742259263163580437171960), (137, 2458964790613836451882719302983697643300), (138, 1639309860409224301255146201989131762200), (139, 819654930204612150627573100994565881100), (340, -245896479061383645188271930298369764330)]

/-- Row 341 of the scaled inverse, sparse. -/
noncomputable def bSp341 : List (ℕ × ℤ) := [(12, -491792958122767290376543860596739528660), (133, 1967171832491069161506175442386958114640), (134, 2950757748736603742259263163580437171960), (135, 3934343664982138323012350884773916229280), (136, 5901515497473207484518526327160874343920), (137, 4917929581227672903765438605967395286600), (138, 3934343664982138323012350884773916229280), (139, 1967171832491069161506175442386958114640), (341, 491792958122767290376543860596739528660)]

/-- Row 342 of the scaled inverse, sparse. -/
noncomputable def bSp342 : List (ℕ × ℤ) := [(13, -327861972081844860251029240397826352440), (133, 327861972081844860251029240397826352440), (134, 491792958122767290376543860596739528660), (135, 655723944163689720502058480795652704880), (136, 983585916245534580753087721193479057320), (137, 819654930204612150627573100994565881100), (138, 655723944163689720502058480795652704880), (139, 491792958122767290376543860596739528660), (342, 327861972081844860251029240397826352440)]

/-- Row 343 of the scaled inverse, sparse. -/
noncomputable def bSp343 : List (ℕ × ℤ) := [(0, 7868687329964276646024701769547832458560), (1, 9835859162455345807530877211934790573200), (2, 14753788743683018711296315817902185859800), (3, 19671718324910691615061754423869581146400), (4, 14753788743683018711296315817902185859800), (5, 9835859162455345807530877211934790573200), (6, 4917929581227672903765438605967395286600), (343, -983585916245534580753087721193479057320)]

/-- Row 344 of the scaled inverse, sparse. -/
noncomputable def bSp344 : List (ℕ × ℤ) := [(0, 4917929581227672903765438605967395286600), (1, 7622790850902893000836429839249462694230), (2, 9835859162455345807530877211934790573200), (3, 14753788743683018711296315817902185859800), (4, 11065341557762264033472236863426639394850), (5, 7376894371841509355648157908951092929900), (6, 3688447185920754677824078954475546464950), (344, 983585916245534580753087721193479057320)]

/-- Row 345 of the scaled inverse, sparse. -/
noncomputable def bSp345 : List (ℕ × ℤ) := [(0, 655723944163689720502058480795652704880), (1, 1311447888327379441004116961591305409760), (2, 1311447888327379441004116961591305409760), (3, 2622895776654758882008233923182610819520), (4, 1967171832491069161506175442386958114640), (5, 1311447888327379441004116961591305409760), (6, 655723944163689720502058480795652704880), (345, 655723944163689720502058480795652704880)]

/-- Row 346 of the scaled inverse, sparse. -/
noncomputable def bSp346 : List (ℕ × ℤ) := [(0, 3278619720818448602510292403978263524400), (1, 4917929581227672903765438605967395286600), (2, 6557239441636897205020584807956527048800), (3, 9835859162455345807530877211934790573200), (4, 7212963385800586925522643288752179753680), (5, 4808642257200391283681762192501453169120), (6, 2404321128600195641840881096250726584560), (346, -655723944163689720502058480795652704880)]

/-- Row 347 of the scaled inverse, sparse. -/
noncomputable def bSp347 : List (ℕ × ℤ) := [(0, 4917929581227672903765438605967395286600), (1, 7376894371841509355648157908951092929900), (2, 9835859162455345807530877211934790573200), (3, 14753788743683018711296315817902185859800), (4, 12294823953069182259413596514918488216500), (5, 10163721134537190667781906452332616925640), (6, 5081860567268595333890953226166308462820), (347, -983585916245534580753087721193479057320)]

/-- Row 348 of the scaled inverse, sparse. -/
noncomputable def bSp348 : List (ℕ × ℤ) := [(0, 2229461410156545049706998834705219196592), (1, 3344192115234817574560498252057828794888), (2, 4458922820313090099413997669410438393184), (3, 6688384230469635149120996504115657589776), (4, 5573653525391362624267497086763047991480), (5, 4458922820313090099413997669410438393184), (6, 2163889015740176077656792986625653926104), (348, 393434366498213832301235088477391622928)]

/-- Row 349 of the scaled inverse, sparse. -/
noncomputable def bSp349 : List (ℕ × ℤ) := [(70, -670580196824952927890069495914366065360), (71, -720753895818854610678619455236922305280), (72, -901535055430568840880764835445178100720), (73, -1042759712411604932010903567864684754080), (74, 73035720859624467912384650267696544960), (75, 19332984933430006212101819188507908960), (76, -57998954800290018636305457565523726880), (210, -1341160393649905855780138991828732130720), (211, -720753895818854610678619455236922305280), (212, 879250676438674029798748312767108060000), (213, 453251091217081256750387094308352087840), (214, -161108207778583385100848493237565908000), (215, -173996864400870055908916372696571180640), (349, 2473650307686090609651599166804722266800), (350, -619813812174050667569029020192784606320), (351, -627879752511200659267542088547031370080), (352, 2184500938098940832645857843992972092160), (353, 131034675659914486548690107833220271840), (354, -38665969866860012424203638377015817920)]

/-- Row 350 of the scaled inverse, sparse. -/
noncomputable def bSp350 : List (ℕ × ℤ) := [(70, 132817245465868000193363361469882415640), (71, 125438760319705988018576602745977086240), (72, 243498283354091333687832829361451095340), (73, -37631026384584892265946086898514927680), (74, 10740547185238892340056566215837727200), (75, 2843086019622059737073796939486457200), (76, -8529258058866179211221390818459371600), (210, 265634490931736000386726722939764831280), (211, 125438760319705988018576602745977086240), (212, -44272415155289333397787787156627471880), (213, 66654572237806067169174572692404718800), (214, -23692383496850497808948307829053810000), (215, -25587774176598537633664172455378114800), (349, -619813812174050667569029020192784606320), (350, 545288855780338454080081904861547536160), (351, 254812712717365049197039476811370348160), (352, -199471817703674067362537934162287134440), (353, 19269805244105071551277957034297098800), (354, -5686172039244119474147593878972914400)]

/-- Row 351 of the scaled inverse, sparse. -/
noncomputable def bSp351 : List (ℕ × ℤ) := [(70, 67272830626200070635808080915753361080), (71, 464776871683930051303540233012238455600), (72, 123333522814700129498981481678881161980), (73, 233394798036212199177750206533905703920), (74, 34983496546206677907612815674442882880), (75, 9260337321054708857897510031470174880), (76, -27781011963164126573692530094410524640), (210, 134545661252400141271616161831506722160), (211, 464776871683930051303540233012238455600), (212, -22424276875400023545269360305251120360), (213, 217103463860282618779597179626689655520), (214, -77169477675455907149145916928918124000), (215, -83343035889492379721077590283231573920), (349, -313939876255600329633771044273515685040), (350, 127406356358682524598519738405685174080), (351, -69317144859356885018180192048431718400), (352, -284376294486482689415405260542443016600), (353, 62764508509370804481305345768853407520), (354, -18520674642109417715795020062940349760)]

/-- Row 352 of the scaled inverse, sparse. -/
noncomputable def bSp352 : List (ℕ × ℤ) := [(70, 468107343878344464138398109427065448320), (71, 485815708229133293357886330364438238880), (72, 858196797110298184253729867282953321920), (73, 1139472773984907294241564177829480154240), (74, -25777313244573341616135758918010545280), (75, -6823406447092943368977112654767497280), (76, 20470219341278830106931337964302491840), (210, 936214687756688928276796218854130896640), (211, 485815708229133293357886330364438238880), (212, -156035781292781488046132703142355149440), (213, -159970973370734561206018974461771325120), (214, 56861720392441194741475938789729144000), (215, 61410658023836490320794013892907475520), (349, -2184500938098940832645857843992972092160), (350, 199471817703674067362537934162287134440), (351, 568752588972965378830810521084886033200), (352, -2275308202998679064438554577352252237840), (353, -46247532585852171723067096882313037120), (354, 13646812894185886737954225309534994560)]

/-- Row 353 of the scaled inverse, sparse. -/
noncomputable def bSp353 : List (ℕ × ℤ) := [(70, 14039429534990837844502511553559314840), (71, -47899230178204034998890921770967074160), (72, 25738954147483202714921271181525410540), (73, -132411090320207705945209961907098636040), (74, 234541058113964585166983134188873259680), (75, -111489587483750771118108179984147500200), (76, 334468762451252313354324539952442500600), (210, 28078859069981675689005023107118629680), (211, -47899230178204034998890921770967074160), (212, -4679809844996945948167503851186438280), (213, 9084336757935248017031036887597203720), (214, 929079895697923092650901499867895835000), (215, 1003406287353756940062973619857327501800), (349, -65517337829957243274345053916610135920), (350, -9634902622052535775638978517148549400), (351, -62764508509370804481305345768853407520), (352, -23123766292926085861533548441156518560), (353, -99927704337287728187341405763569240920), (354, 222979174967501542236216359968295000400)]

/-- Row 354 of the scaled inverse, sparse. -/
noncomputable def bSp354 : List (ℕ × ℤ) := [(70, -8285564971470002662329351080789103840), (71, 28268398137956479671476609569751060160), (72, -15190202447695004880937143648113357040), (73, 78144250025040613344714075879599195040), (74, 55074637751535900049600980713480513760), (75, 2097466403218891556313786022127994610320), (76, -390883712183467184422831739223109487040), (210, -16571129942940005324658702161578207680), (211, 28268398137956479671476609569751060160), (212, 2761854990490000887443117026929701280), (213, -5361247922715884075624874228745890720), (214, 225659798928859484274028797082667945760), (215, -1172651136550401553268495217669328461120), (349, 38665969866860012424203638377015817920), (350, 5686172039244119474147593878972914400), (351, 37041349284218835431590040125880699520), (352, 13646812894185886737954225309534994560), (353, 445958349935003084472432719936590000800), (354, -2227760973946713951121396601869031106000)]

/-- Row 355 of the scaled inverse, sparse. -/
noncomputable def bSp355 : List (ℕ × ℤ) := [(77, 1088760821264835506277905348277261245020), (78, 11687038823501604249405668075789204960), (79, 4347578442342596780778908524193584245120), (80, 711558265479435824040404056891836392160), (81, 751888682691172573964653674471293937600), (82, 510716841073249295523160986433331731200), (216, -2177521642529671012555810696554522490040), (217, 3161107558775205593308898417748001547360), (218, 2099613679967802659372995166448141561600), (219, -3691854498178907060276850043397931540240), (220, -1049806839983901329686497583224070780800), (221, 851194735122082159205268310722219552000), (355, -7433699798261809421967342828854152165280), (356, -2783254784789365431644226435291886110120), (357, -2061309916887308962208758092465641681760), (358, -2664442186345241463588491066920242964320), (359, 2642047658195005730590352460173860759440), (360, 723515524853769835324478064113886619200)]

/-- Row 356 of the scaled inverse, sparse. -/
noncomputable def bSp356 : List (ℕ × ℤ) := [(77, -756651319899593747950683151924144451760), (78, 106399341890260269900658538840277444000), (79, -1730053299135631988584707841542911239440), (80, -253534431818505900277569203979403966560), (81, -386685608241174466610393318299522596480), (82, -262654375409099637697625650165713461760), (216, 1513302639799187495901366303848288903520), (217, -1513302639799187495901366303848288903520), (218, -1079801321126298510534683228459044231680), (219, 1730053299135631988584707841542911239440), (220, 539900660563149255267341614229522115840), (221, -437757292348499396162709416942855769600), (355, 2783254784789365431644226435291886110120), (356, 1206568537035551460673467830448746214960), (357, 666667876472402205406126216219224099120), (358, 1145464914978573419959089641000472597120), (359, -1190152638572482733317366227313389123600), (360, -372093698496224486738303004401427404160)]

/-- Row 357 of the scaled inverse, sparse. -/
noncomputable def bSp357 : List (ℕ × ℤ) := [(77, -151340397250574964853936693102813678680), (78, 372195031202786639376303631581275287440), (79, -1212648499429280618953505461239619211760), (80, -433501318672888985366683075389244671840), (81, -161119003433822694420997215958134415200), (82, -109439323087124849040677354235713942400), (216, 302680794501149929707873386205627357360), (217, -302680794501149929707873386205627357360), (218, -449917217135957712722784678524601763200), (219, 1212648499429280618953505461239619211760), (220, 224958608567978856361392339262300881600), (221, -182398871811874748401128923726189904000), (355, 2061309916887308962208758092465641681760), (356, 666667876472402205406126216219224099120), (357, 441709267904423349044733876956923217520), (358, 1133000992071428645485012497879182953680), (359, -987689890861301762592113121977318330160), (360, -155039041040093536140959585167261418400)]

/-- Row 358 of the scaled inverse, sparse. -/
noncomputable def bSp358 : List (ℕ × ℤ) := [(77, -239677184196131527030983437135205928020), (78, -460658484031545892350851159588477390880), (79, -712799591134822193855911739844972962340), (80, -136951152918749290257847633564414252920), (81, -708923615108819855452387750215791426880), (82, -481533021583349335778980358637141346560), (216, 479354368392263054061966874270411856040), (217, -479354368392263054061966874270411856040), (218, -12463922907144774474077143121289643440), (219, 712799591134822193855911739844972962340), (220, 989817877699106967990126292754123879040), (221, -802555035972248892964967264395235577600), (355, 1332221093172620731794245533460121482160), (356, 572732457489286709979544820500236298560), (357, 566500496035714322742506248939591476840), (358, -522876765860707612083236248015077724800), (359, 277018286564284774134214552909150916700), (360, -682171780576411559020222174735950240960)]

/-- Row 359 of the scaled inverse, sparse. -/
noncomputable def bSp359 : List (ℕ × ℤ) := [(77, -529640724023731300669778112269923933740), (78, -451893204913919689163796908531635487160), (79, -1386459424360012931284081231473701007780), (80, -586868370054707002980632312089016016120), (81, -145007103090440424978897494362320973680), (82, -98495390778412364136609618812142548160), (216, 1059281448047462601339556224539847867480), (217, -1059281448047462601339556224539847867480), (218, -404925495422361941450506210672141586880), (219, 1386459424360012931284081231473701007780), (220, 202462747711180970725253105336070793440), (221, -164158984630687273561016031353570913600), (355, 2642047658195005730590352460173860759440), (356, 1190152638572482733317366227313389123600), (357, 987689890861301762592113121977318330160), (358, -554036573128569548268429105818301833400), (359, 783175155842237200947347316249327900300), (360, -139535136936084182526863626650535276560)]

/-- Row 360 of the scaled inverse, sparse. -/
noncomputable def bSp360 : List (ℕ × ℤ) := [(77, -95607408641391013953591744186477874680), (78, 134367168901414397988831640478293229280), (79, -178294897196107566562103522942350631160), (80, 62015616416037414456383834066904567360), (81, 321022014388899557185986905758094231040), (82, 106703340009946727814660420379821093840), (216, 191214817282782027907183488372955749360), (217, -191214817282782027907183488372955749360), (218, -217054657456130950597343419234165985760), (219, 178294897196107566562103522942350631160), (220, 108527328728065475298671709617082992880), (221, 177838900016577879691100700633035156400), (355, 361757762426884917662239032056943309600), (356, 186046849248112243369151502200713702080), (357, 77519520520046768070479792583630709200), (358, 682171780576411559020222174735950240960), (359, -69767568468042091263431813325267638280), (360, 642956023136858488113979456134819411600)]

/-- Row 361 of the scaled inverse, sparse. -/
noncomputable def bSp361 : List (ℕ × ℤ) := [(83, 534170618559287697720087840135522746160), (84, 1478005871801470210075499352423302566320), (85, 712125061336583009046143890726048244640), (86, -2072049096406979817163243574658729583200), (87, -757973653961237468800682900969912754240), (88, 564265020177656081575483407082867517760), (222, 1926743126920732766591002529808638346000), (223, 1462552290800251076967364299917599812720), (224, -686179077788138435706664116691977857760), (225, 51891967096889146678959548068140773760), (226, -519302670382754534641843208207485673280), (227, -564265020177656081575483407082867517760), (361, 1341450993573838605197058128372550208320), (362, 141315650011580669227892627834209488720), (363, 1372358155576276871413328233383955715520), (364, 888338192825268325834655040587544989040), (365, 324284713021548241038029389987104238080), (366, 248410747742651880587511554384897375520)]

/-- Row 362 of the scaled inverse, sparse. -/
noncomputable def bSp362 : List (ℕ × ℤ) := [(83, -642520484718916111025878827505657823400), (84, 430547009701545107184039885754343590320), (85, 500495617769455284176236773990891227040), (86, 591745228122331199974257857078959402800), (87, -667158258060124914811896160135246889280), (88, 501096837779589169758253555572525195840), (222, 178448779230072061693492071002091206160), (223, -95207642086257329212964895167158470360), (224, -455096826782012101783058467004397316320), (225, 90797581974886364786356613972987821440), (226, -508863709614207662017788867264152170560), (227, -501096837779589169758253555572525195840), (361, -141315650011580669227892627834209488720), (362, -1026702297935247271584906024027473642040), (363, 910193653564024203566116934008794632640), (364, 781810913992656895302496407752844739440), (365, 243266976544839748385812423075362309120), (366, 256373572765758454073778261554982828960)]

/-- Row 363 of the scaled inverse, sparse. -/
noncomputable def bSp363 : List (ℕ × ℤ) := [(83, -295920488987898483468659894480239443360), (84, -733348127694309170091336280557727343280), (85, -577732348404655118612659314511468418880), (86, 1357608224660992211801183191914535680960), (87, 1152685724318024721646218838601162048640), (88, -875857310763044515882047408124365747840), (222, -794652528060961036604314109165004361920), (223, -628408515036606852225762704270082722400), (224, 448029151551771535718905634633633549760), (225, -259406393705767165787507359755669738240), (226, 996849497691321578787469052641637335680), (227, 875857310763044515882047408124365747840), (361, -686179077788138435706664116691977857760), (362, 455096826782012101783058467004397316320), (363, 1071113529387526090068364173119691015120), (364, -1350567270320090929540675549836288979680), (365, -324498480136262511467190912327240760320), (366, -528672795577730055120089937450136564800)]

/-- Row 364 of the scaled inverse, sparse. -/
noncomputable def bSp364 : List (ℕ × ℤ) := [(83, 435597257786669746072980851040068928240), (84, -1768104547024572234824963411921386411800), (85, -1591729976829462078389429237375932398000), (86, 625847763141592154376431967903863966400), (87, 1731215245921301807067626330172722915040), (88, -1324567844992967788593905395217184462240), (222, -1510358188569008075338913499088339354080), (223, -861706373117115468201615382378869926640), (224, 1350567270320090929540675549836288979680), (225, -482325413018742297697507375079286836640), (226, 1603569557547543077054552302818702072480), (227, 1324567844992967788593905395217184462240), (361, -888338192825268325834655040587544989040), (362, 781810913992656895302496407752844739440), (363, -2701134540640181859081351099672577959360), (364, -1536429982971425109920556044083010923320), (365, -400719816976569561365096221732169471520), (366, -871535206912415360642437878309730438800)]

/-- Row 365 of the scaled inverse, sparse. -/
noncomputable def bSp365 : List (ℕ × ℤ) := [(83, -10020333502231426366946359693899480000), (84, -233193201263929754411575682796428698560), (85, -23026726388127817791242734576581005040), (86, 237989600900331197165887340303241916320), (87, 314892320418789984056745002167355792160), (88, -462899326469082972447454032419380378080), (222, -223012542425662625222758181347426826880), (223, -152015139451185558937487574129584377920), (224, 162249240068131255733595456163620380160), (225, 278445027360006875884705443174078750240), (226, 258457802134222590758103104371313920800), (227, 462899326469082972447454032419380378080), (361, -162142356510774120519014694993552119040), (362, 121633488272419874192906211537681154560), (363, -324498480136262511467190912327240760320), (364, -200359908488284780682548110866084735760), (365, 68679365824294196319050349341987035920), (366, -78118519983396199956713820173640346080)]

/-- Row 366 of the scaled inverse, sparse. -/
noncomputable def bSp366 : List (ℕ × ℤ) := [(83, -282252754090854817904145059857760552640), (84, 654868875704832638785412391435106615920), (85, 626110518553428445112276339113615108320), (86, 46781597010751119231816904624252038960), (87, -950234906238940983328434587345616954720), (88, 526668728877283769846700665511356668800), (222, 516728558043070194890689876695008384640), (223, 250401453998428523959078231177418738880), (224, -528672795577730055120089937450136564800), (225, 194875445951396779984372803326957087040), (226, -509761086147851943090206507921183612880), (227, -526668728877283769846700665511356668800), (361, 248410747742651880587511554384897375520), (362, -256373572765758454073778261554982828960), (363, 1057345591155460110240179874900273129600), (364, 871535206912415360642437878309730438800), (365, 156237039966792399913427640347280692160), (366, 742446590514335305232523575159788071120)]

/-- Row 367 of the scaled inverse, sparse. -/
noncomputable def bSp367 : List (ℕ × ℤ) := [(89, -620424965822682624568841934008968713840), (90, 6689345160210903540820114314187775040), (91, 591352269506898287619166507732536218880), (92, 37233815389110426057898202426061054720), (93, -40082980920311366454914177041363255200), (94, -135998988243970353733340154773896960800), (229, 33446725801054517704100571570938875200), (230, 128743349313582865765783946126232972000), (231, -128743349313582865765783946126232972000), (232, -85828899542388577177189297417488648000), (233, -50170088701581776556150857356408312800), (367, -569895044621301143324869183378164056880), (368, -95296623512528348061683374555294096800), (369, -88023287901822841830791662959708976320), (370, 42914449771194288588594648708744324000), (371, 80148265160304714646492851134805378720)]

/-- Row 368 of the scaled inverse, sparse. -/
noncomputable def bSp368 : List (ℕ × ℤ) := [(89, -398135489624695383956311446592640253720), (90, -6742435201164958330826623157951170080), (91, 142944935268792522092525061832941145200), (92, -58345955008506214217153219295971148960), (93, 352650597037308942618234994698351553200), (94, 241161511033793883604566422795221969200), (229, -33712176005824791654133115789755850400), (230, -285889870537585044185050123665882290400), (231, 285889870537585044185050123665882290400), (232, 190593247025056696123366749110588193600), (233, 50568264008737187481199673684633775600), (367, -190593247025056696123366749110588193600), (368, -731408221713774328222170713317352617320), (369, -254752561518031909846232686798651099440), (370, -95296623512528348061683374555294096800), (371, -153642578521034562278836593851265245760)]

/-- Row 369 of the scaled inverse, sparse. -/
noncomputable def bSp369 : List (ℕ × ℤ) := [(89, 162446676979248648288249310442028256560), (90, 103764485044700087067721535135555605680), (91, -132034931852734262746187494439563464480), (92, -46931596203384434365753817886841215360), (93, -106551712194787963543063249433133845280), (94, 29305702606638244083592881757394062080), (229, 518822425223500435338607675677778028400), (230, 264069863705468525492374988879126928960), (231, -264069863705468525492374988879126928960), (232, -176046575803645683661583325919417952640), (233, 205352278410283927745176207676812014720), (367, 176046575803645683661583325919417952640), (368, 254752561518031909846232686798651099440), (369, 133388727897062659891353469955530038000), (370, 88023287901822841830791662959708976320), (371, 41091691698438407465037845072867760960)]

/-- Row 370 of the scaled inverse, sparse. -/
noncomputable def bSp370 : List (ℕ × ℤ) := [(89, -236224137225066788133961100325226230480), (90, -3344672580105451770410057157093887520), (91, 360047809410240576692475226929384595440), (92, -18616907694555213028949101213030527360), (93, 20041490460155683227457088520681627600), (94, 67999494121985176866670077386948480400), (229, -16723362900527258852050285785469437600), (230, -64371674656791432882891973063116486000), (231, 64371674656791432882891973063116486000), (232, 42914449771194288588594648708744324000), (233, 25085044350790888278075428678204156400), (367, -42914449771194288588594648708744324000), (368, 47648311756264174030841687277647048400), (369, 44011643950911420915395831479854488160), (370, 634266719278092576207761156441280542880), (371, -40074132580152357323246425567402689360)]

/-- Row 371 of the scaled inverse, sparse. -/
noncomputable def bSp371 : List (ℕ × ℤ) := [(89, -70792620165512392763123626000500430560), (90, -17360443391975916332128391910630178080), (91, 120222397740457071969739276702208068080), (92, -346430213905525523055805708504073767680), (93, -83324819277388992915215630286648515280), (94, 290499855760428801783948641599337093040), (229, -86802216959879581660641959553150890400), (230, -240444795480914143939478553404416136160), (231, 240444795480914143939478553404416136160), (232, 160296530320609429292985702269610757440), (233, 130203325439819372490962939329726335600), (367, -160296530320609429292985702269610757440), (368, 153642578521034562278836593851265245760), (369, 41091691698438407465037845072867760960), (370, -80148265160304714646492851134805378720), (371, 229145465097859482799759921156773558480)]

/-- Row 372 of the scaled inverse, sparse. -/
noncomputable def bSp372 : List (ℕ × ℤ) := [(95, -409202257478944313134867887542831019840), (96, -551015381028609802285138469589311230560), (97, -1432039116216117443640271038223228635840), (98, -251320805719414322000420015076421130400), (99, 347291934082113437842890680336631375360), (100, -80155977593116092355943227105300466640), (234, -1441457316994588443752845542481968930720), (235, -195351712921188808786626007689355148640), (236, -681249856309402341476222474715547996320), (237, -1450875517773059443865420046740709225600), (238, 520937901123170156764336020504947063040), (372, -525714515496480717753329899904989183920), (373, -4733911778383084949056937651342097679200), (374, 906679049136030795783650931489267312480), (375, 4352626553319178331596260140222127676800), (376, 551791791845473003011264683202038925120)]

/-- Row 373 of the scaled inverse, sparse. -/
noncomputable def bSp373 : List (ℕ × ℤ) := [(95, 630057377884487389251422346728524135440), (96, 371141248956628712321506763701505993040), (97, 3411987970193391886661175691584857724000), (98, 105406207637188881188221826336618533200), (99, -272486439726945924403947664432084803840), (100, 32297002131907273683532820607705294360), (234, 2366955889191542474528468825671048839600), (235, 153273622346407082477220561243047702160), (236, 473323663854233433972987137863537794480), (237, 1321923808189693062395761959757239955200), (238, -408729659590418886605921496648127205760), (372, -2366955889191542474528468825671048839600), (373, 3350178917772673602768258425284666039680), (374, -589008875566850342165792966159964283920), (375, -3965771424569079187187285879271719865600), (376, -524718684231373568995907147662577575680)]

/-- Row 374 of the scaled inverse, sparse. -/
noncomputable def bSp374 : List (ℕ × ℤ) := [(95, -144935645313137057287952093315058982320), (96, -227133920924523742858270795358186645520), (97, -1350752279389744080661491804334172614080), (98, -101186583632497572894057621919620193200), (99, 293078204869839508879468981987036703040), (100, 215220515817945282441080524887527998920), (234, -906679049136030795783650931489267312480), (235, 326936467883482566631842558229031383200), (236, -9176275668868698437042423205499056720), (237, -462605818882317510905810058644362010880), (238, 439617307304759263319203472980555054560), (372, 906679049136030795783650931489267312480), (373, -1178017751133700684331585932319928567840), (374, 125480365568840331846325668149751969360), (375, 1387817456646952532717430175933086032640), (376, 84763807006239001013170538328662653920)]

/-- Row 375 of the scaled inverse, sparse. -/
noncomputable def bSp375 : List (ℕ × ℤ) := [(95, 575522957247856920857644168843237589280), (96, 409843640327657391995580846614214767520), (97, 3583676031696271838534128840903686181920), (98, 244417500847739341631167376650211846160), (99, -223606315256601809124349520465576033280), (100, 79143267831990178365343818045220865040), (234, 2176313276659589165798130070111063838400), (235, 125778552331838517632446605261886518720), (236, 493696008548883070417211916788805780000), (237, 768950521622906493062131299318441494880), (238, -335409472884902713686524280698364049920), (372, -2176313276659589165798130070111063838400), (373, 3965771424569079187187285879271719865600), (374, -693908728323476266358715087966543016320), (375, -4274023397359788640692569340342282599280), (376, -272672103183152341968890889426432730800)]

/-- Row 376 of the scaled inverse, sparse. -/
noncomputable def bSp376 : List (ℕ × ℤ) := [(95, 77354147254001063648618195372413568880), (96, 37951298298193626797712854526483069960), (97, 460901090784422222354967720059894681520), (98, 122158114935813375116053717872101943000), (99, -59592343276920449935716337579795223040), (100, -14545043944170939689984012625393277980), (234, 275895895922736501505632341601019462560), (235, 33520693093267753088840439888634812960), (236, 60298427027038795523606481118906278600), (237, 90890701061050780656296963142144243600), (238, -89388514915380674903574506369692834560), (372, -275895895922736501505632341601019462560), (373, 524718684231373568995907147662577575680), (374, -42381903503119500506585269164331326960), (375, -272672103183152341968890889426432730800), (376, 312212793189779694890738927616651842160)]

/-- Row 377 of the scaled inverse, sparse. -/
noncomputable def bSp377 : List (ℕ × ℤ) := [(101, -752746338632398679347675244567264036640), (102, -85305985910072463136987330968798023040), (103, 171796777180007043817543930423273796400), (104, -448646296267788509831562999909974787840), (105, -56080787033473563728945374988746848480), (239, 1043813522038525555884525535882098031920), (240, -170611971820144926273974661937596046080), (242, -54501046553657407004186350341176514720), (243, 280403935167367818644726874943734242400), (377, 752746338632398679347675244567264036640), (378, 80566764470623992962710257026087021760), (379, -24485977437150429233764882037340173280), (380, 502357472581537838473369837927366135680)]

/-- Row 378 of the scaled inverse, sparse. -/
noncomputable def bSp378 : List (ℕ × ℤ) := [(101, -40283382235311996481355128513043510880), (102, 100708455588279991203387821282608777200), (103, -120850146705935989444065385539130532640), (104, 966801173647487915552523084313044261120), (105, 120850146705935989444065385539130532640), (239, 161133528941247985925420514052174043520), (240, 201416911176559982406775642565217554400), (242, 228272499333434646727679061573913228320), (243, -604250733529679947220326927695652663200), (377, 40283382235311996481355128513043510880), (378, -422975513470775963054228849386956864240), (379, 302125366764839973610163463847826331600), (380, -1248784849294671890922008983904348837280)]

/-- Row 379 of the scaled inverse, sparse. -/
noncomputable def bSp379 : List (ℕ × ℤ) := [(101, 12242988718575214616882441018670086640), (102, -30607471796438036542206102546675216600), (103, 239231948912159234005694795066432418780), (104, -525263709538872110982375695317135975200), (105, -229588949733281443998311582113555173120), (239, -48971954874300858467529764074680346560), (240, -61214943592876073084412205093350433200), (242, 663491001522785824398790351979540179200), (243, 1147944748666407219991557910567775865600), (377, -12242988718575214616882441018670086640), (378, 302125366764839973610163463847826331600), (379, -72536417031558529611851881734271158480), (380, 726680620715432093389151337882353529600)]

/-- Row 380 of the scaled inverse, sparse. -/
noncomputable def bSp380 : List (ℕ × ℤ) := [(101, 251178736290768919236684918963683067840), (102, -627946840726922298091712297409207669600), (103, 1100684179311907197975850423194630047280), (104, -2209661996142849218756685725789004346800), (105, -522104228579239797532857646021995307680), (239, -1004714945163075676946739675854732271360), (240, -1255893681453844596183424594818415339200), (242, 1238121601055912833029885567533249084400), (243, 2610521142896198987664288230109976538400), (377, -251178736290768919236684918963683067840), (378, 1248784849294671890922008983904348837280), (379, -726680620715432093389151337882353529600), (380, 3042185229005963812704691715058570238320)]

/-- Row 381 of the scaled inverse, sparse. -/
noncomputable def bSp381 : List (ℕ × ℤ) := [(106, -567641623305880653568946147554445625120), (107, -391476981590262519702721481072031465600), (108, 1272300190168353189033844813484102263200), (109, -743806265021498787435170814036859784640), (110, -802527812260038165390579036197664504480), (244, -567641623305880653568946147554445625120), (245, -763380114101011913420306888090461357920), (246, -1272300190168353189033844813484102263200), (247, -756855497741174204758594863405927500160), (381, 166377717175861570873656629455613372880), (382, 107656169937322192918248407294808653040), (383, 6524616359837708661712024684533857760), (384, -189213874435293551189648715851481875040)]

/-- Row 382 of the scaled inverse, sparse. -/
noncomputable def bSp382 : List (ℕ × ℤ) := [(106, -321011124904015266156231614479065801792), (107, -2012191685373949351271988412710241733184), (108, 244673113493914074814200925670019666000), (109, -990436763423364174847885347112239607968), (110, -33275543435172314174731325891122674576), (244, -321011124904015266156231614479065801792), (245, 640064864900079219713949621552771446256), (246, -244673113493914074814200925670019666000), (247, 96564322125598088193337965331101094848), (381, 107656169937322192918248407294808653040), (382, 671383023427300221290167340038533963504), (383, 1423671289716588029985563786165287763232), (384, 24141080531399522048334491332775273712)]

/-- Row 383 of the scaled inverse, sparse. -/
noncomputable def bSp383 : List (ℕ × ℤ) := [(106, -713140568130261556725124298019550653168), (107, -2838860578165387038710901940240681511376), (108, -707920875042391389795754678271923566960), (109, -816881968251681124446345490503638991552), (110, 809704890255859644918462263350651748016), (244, -713140568130261556725124298019550653168), (245, 2129634779851028107182804857031851172864), (246, 707920875042391389795754678271923566960), (247, 1147462530483458363306421407853354451392), (381, 3262308179918854330856012342266928880), (382, 711835644858294014992781893082643881616), (383, 2296447471450878858633908954799766802928), (384, 286865632620864590826605351963338612848)]

/-- Row 384 of the scaled inverse, sparse. -/
noncomputable def bSp384 : List (ℕ × ℤ) := [(106, -25772234621358949213762497503908738152), (107, 294260197828680660643212313272476984976), (108, 125598864926875891737956475177276761880), (109, -83515089405922670869913915962033379328), (110, -124620172472900235438699671474596683216), (244, -25772234621358949213762497503908738152), (245, -206504107788863479143185581265496598104), (246, -125598864926875891737956475177276761880), (247, -165507768327883209718761692831008858512), (381, 94606937217646775594824357925740937520), (382, -12070540265699761024167245666387636856), (383, -286865632620864590826605351963338612848), (384, 450416016040796487946853437388987314032)]

/-- Row 385 of the scaled inverse, sparse. -/
noncomputable def bSp385 : List (ℕ × ℤ) := [(111, 529239122446835865785925372824917665360), (112, 305394273487403715005400333060919470420), (113, 647818642806386354582300161547481764910), (114, 661548903058544832232406716031147081700), (248, 30372999951744511165387226585077821990), (249, -146040040863867444096587897689894733130), (250, 529239122446835865785925372824917665360), (251, 264619561223417932892962686412458832680), (385, -953212916293790069587700494608401235330), (386, -313299574844707080925158652309090410390), (387, 330774451529272416116203358015573540850)]

/-- Row 386 of the scaled inverse, sparse. -/
noncomputable def bSp386 : List (ℕ × ℤ) := [(111, 2905822351547721451768005348906623407920), (112, 813829971309757038897224865759071504280), (113, -187230821620342877046907561140890683500), (114, 1173313148820815362827287383149581616600), (248, -626599149689414161850317304618180820780), (249, -1595206600205321312439652420920388623420), (250, 938650519056652290261829906519665293280), (251, 469325259528326145130914953259832646640), (385, -626599149689414161850317304618180820780), (386, -2968232625421169077450307869286920302420), (387, 586656574410407681413643691574790808300)]

/-- Row 387 of the scaled inverse, sparse. -/
noncomputable def bSp387 : List (ℕ × ℤ) := [(111, -299569314592548603275052097825425093600), (112, -312051369367238128411512601901484472500), (113, -18723082162034287704690756114089068350), (114, 117331314882081536282728738314958161660), (248, 330774451529272416116203358015573540850), (249, 430630889726788617207887390624048572050), (250, -299569314592548603275052097825425093600), (251, 833801258949260279115561672280766510520), (385, 330774451529272416116203358015573540850), (386, 293328287205203840706821845787395404150), (387, 58665657441040768141364369157479080830)]

/-- Row 388 of the scaled inverse, sparse. -/
noncomputable def bSp388 : List (ℕ × ℤ) := [(115, -740124055788719090467669968422815924320), (116, -779077953461809568913336808866122025600), (117, 623262362769447655130669447092897620480), (118, 415508241846298436753779631395265080320), (252, 895939646481081004250337330196040329440), (253, -1038770604615746091884449078488162700800), (254, 831016483692596873507559262790530160640), (388, -175292539528907153005500781994877455760), (389, -610277730211750828982113833611795586720), (390, -103877060461574609188444907848816270080)]

/-- Row 389 of the scaled inverse, sparse. -/
noncomputable def bSp389 : List (ℕ × ℤ) := [(115, 318123497663572240639612530286999827120), (116, 162307906971210326856945168513775422000), (117, -129846325576968261485556134811020337600), (118, -86564217051312174323704089874013558400), (252, 305138865105875414491056916805897793360), (253, 216410542628280435809260224685033896000), (254, -173128434102624348647408179748027116800), (388, 610277730211750828982113833611795586720), (389, 618934151916882046414484242599196942560), (390, 21641054262828043580926022468503389600)]

/-- Row 390 of the scaled inverse, sparse. -/
noncomputable def bSp390 : List (ℕ × ℤ) := [(115, -142830958134665087634111748292122371360), (116, -133092483716392468022695038181295846040), (117, 499908353471327806719391119022428299760), (118, -322451708516137849355797734780700505040), (252, 103877060461574609188444907848816270080), (253, -177456644955189957363593384241727794720), (254, -644903417032275698711595469561401010080), (388, 207754120923149218376889815697632540160), (389, 43282108525656087161852044937006779200), (390, 572405885251801752715493294291914654920)]

/-- Row 391 of the scaled inverse, sparse. -/
noncomputable def bSp391 : List (ℕ × ℤ) := [(119, -1180303099494641496903705265432174868784), (120, 2557323382238389909958028075103045549032), (121, -2557323382238389909958028075103045549032), (255, 1180303099494641496903705265432174868784), (391, -786868732996427664602470176954783245856)]

/-- Row 392 of the scaled inverse, sparse. -/
noncomputable def bSp392 : List (ℕ × ℤ) := [(120, -327861972081844860251029240397826352440), (121, -327861972081844860251029240397826352440), (392, 655723944163689720502058480795652704880)]

/-- Row 393 of the scaled inverse, sparse. -/
noncomputable def bSp393 : List (ℕ × ℤ) := [(122, -141184581279263336950203979118681204400), (123, -6274870279078370531120176849719164640), (124, -43924091953548593717841237948034152480), (258, -47061527093087778983401326372893734800), (259, 87848183907097187435682475896068304960), (393, 436103484395946751912852291055481942480), (394, -263544551721291562307047427688204914880)]

/-- Row 394 of the scaled inverse, sparse. -/
noncomputable def bSp394 : List (ℕ × ℤ) := [(122, 169421497535116004340244774942417445280), (123, -385904522163319787663890876257728625360), (124, 249426093593365228612027029776336794440), (258, 56473832511705334780081591647472481760), (259, -498852187186730457224054059552673588880), (393, 263544551721291562307047427688204914880), (394, -470615270930877789834013263728937348000)]

/-- Row 395 of the scaled inverse, sparse. -/
noncomputable def bSp395 : List (ℕ × ℤ) := [(125, -235336507567949991713928963966537933960), (126, -36205616548915383340604455994851989840), (260, -470673015135899983427857927933075867920), (261, 277576393541684605611300829293865255440), (395, -54308424823373075010906683992277984760)]

/-- Row 396 of the scaled inverse, sparse. -/
noncomputable def bSp396 : List (ℕ × ℤ) := [(127, -347147970439600440265795666303580843760), (128, 925727921172267840708788443476215583360), (262, -462863960586133920354394221738107791680), (396, 2892899753663337002214963885863173698000)]

/-- Row 397 of the scaled inverse, sparse. -/
noncomputable def bSp397 : List (ℕ × ℤ) := [(129, -655723944163689720502058480795652704880), (397, 655723944163689720502058480795652704880)]

/-- Row 398 of the scaled inverse, sparse. -/
noncomputable def bSp398 : List (ℕ × ℤ) := [(130, 3934343664982138323012350884773916229280), (264, 1967171832491069161506175442386958114640), (398, 1967171832491069161506175442386958114640)]

/-- The rows of the scaled inverse, sparse. -/
noncomputable def bSpL : List (List (ℕ × ℤ)) := [bSp0, bSp1, bSp2, bSp3, bSp4, bSp5, bSp6, bSp7, bSp8, bSp9, bSp10, bSp11, bSp12, bSp13, bSp14, bSp15, bSp16, bSp17, bSp18, bSp19, bSp20, bSp21, bSp22, bSp23, bSp24, bSp25, bSp26, bSp27, bSp28, bSp29, bSp30, bSp31, bSp32, bSp33, bSp34, bSp35, bSp36, bSp37, bSp38, bSp39, bSp40, bSp41, bSp42, bSp43, bSp44, bSp45, bSp46, bSp47, bSp48, bSp49, bSp50, bSp51, bSp52, bSp53, bSp54, bSp55, bSp56, bSp57, bSp58, bSp59, bSp60, bSp61, bSp62, bSp63, bSp64, bSp65, bSp66, bSp67, bSp68, bSp69, bSp70, bSp71, bSp72, bSp73, bSp74, bSp75, bSp76, bSp77, bSp78, bSp79, bSp80, bSp81, bSp82, bSp83, bSp84, bSp85, bSp86, bSp87, bSp88, bSp89, bSp90, bSp91, bSp92, bSp93, bSp94, bSp95, bSp96, bSp97, bSp98, bSp99, bSp100, bSp101, bSp102, bSp103, bSp104, bSp105, bSp106, bSp107, bSp108, bSp109, bSp110, bSp111, bSp112, bSp113, bSp114, bSp115, bSp116, bSp117, bSp118, bSp119, bSp120, bSp121, bSp122, bSp123, bSp124, bSp125, bSp126, bSp127, bSp128, bSp129, bSp130, bSp131, bSp132, bSp133, bSp134, bSp135, bSp136, bSp137, bSp138, bSp139, bSp140, bSp141, bSp142, bSp143, bSp144, bSp145, bSp146, bSp147, bSp148, bSp149, bSp150, bSp151, bSp152, bSp153, bSp154, bSp155, bSp156, bSp157, bSp158, bSp159, bSp160, bSp161, bSp162, bSp163, bSp164, bSp165, bSp166, bSp167, bSp168, bSp169, bSp170, bSp171, bSp172, bSp173, bSp174, bSp175, bSp176, bSp177, bSp178, bSp179, bSp180, bSp181, bSp182, bSp183, bSp184, bSp185, bSp186, bSp187, bSp188, bSp189, bSp190, bSp191, bSp192, bSp193, bSp194, bSp195, bSp196, bSp197, bSp198, bSp199, bSp200, bSp201, bSp202, bSp203, bSp204, bSp205, bSp206, bSp207, bSp208, bSp209, bSp210, bSp211, bSp212, bSp213, bSp214, bSp215, bSp216, bSp217, bSp218, bSp219, bSp220, bSp221, bSp222, bSp223, bSp224, bSp225, bSp226, bSp227, bSp228, bSp229, bSp230, bSp231, bSp232, bSp233, bSp234, bSp235, bSp236, bSp237, bSp238, bSp239, bSp240, bSp241, bSp242, bSp243, bSp244, bSp245, bSp246, bSp247, bSp248, bSp249, bSp250, bSp251, bSp252, bSp253, bSp254, bSp255, bSp256, bSp257, bSp258, bSp259, bSp260, bSp261, bSp262, bSp263, bSp264, bSp265, bSp266, bSp267, bSp268, bSp269, bSp270, bSp271, bSp272, bSp273, bSp274, bSp275, bSp276, bSp277, bSp278, bSp279, bSp280, bSp281, bSp282, bSp283, bSp284, bSp285, bSp286, bSp287, bSp288, bSp289, bSp290, bSp291, bSp292, bSp293, bSp294, bSp295, bSp296, bSp297, bSp298, bSp299, bSp300, bSp301, bSp302, bSp303, bSp304, bSp305, bSp306, bSp307, bSp308, bSp309, bSp310, bSp311, bSp312, bSp313, bSp314, bSp315, bSp316, bSp317, bSp318, bSp319, bSp320, bSp321, bSp322, bSp323, bSp324, bSp325, bSp326, bSp327, bSp328, bSp329, bSp330, bSp331, bSp332, bSp333, bSp334, bSp335, bSp336, bSp337, bSp338, bSp339, bSp340, bSp341, bSp342, bSp343, bSp344, bSp345, bSp346, bSp347, bSp348, bSp349, bSp350, bSp351, bSp352, bSp353, bSp354, bSp355, bSp356, bSp357, bSp358, bSp359, bSp360, bSp361, bSp362, bSp363, bSp364, bSp365, bSp366, bSp367, bSp368, bSp369, bSp370, bSp371, bSp372, bSp373, bSp374, bSp375, bSp376, bSp377, bSp378, bSp379, bSp380, bSp381, bSp382, bSp383, bSp384, bSp385, bSp386, bSp387, bSp388, bSp389, bSp390, bSp391, bSp392, bSp393, bSp394, bSp395, bSp396, bSp397, bSp398]

/-- The scaled inverse. -/
noncomputable def B (z y : Fin 399) : ℤ := spLookup (bSpL.getD z.val []) y.val

theorem hA0 : ∀ x : Fin 399, 0 ≤ x.val → x.val < 6 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA6 : ∀ x : Fin 399, 6 ≤ x.val → x.val < 12 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA12 : ∀ x : Fin 399, 12 ≤ x.val → x.val < 18 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA18 : ∀ x : Fin 399, 18 ≤ x.val → x.val < 24 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA24 : ∀ x : Fin 399, 24 ≤ x.val → x.val < 30 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA30 : ∀ x : Fin 399, 30 ≤ x.val → x.val < 36 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA36 : ∀ x : Fin 399, 36 ≤ x.val → x.val < 42 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA42 : ∀ x : Fin 399, 42 ≤ x.val → x.val < 48 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA48 : ∀ x : Fin 399, 48 ≤ x.val → x.val < 54 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA54 : ∀ x : Fin 399, 54 ≤ x.val → x.val < 60 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA60 : ∀ x : Fin 399, 60 ≤ x.val → x.val < 66 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA66 : ∀ x : Fin 399, 66 ≤ x.val → x.val < 72 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA72 : ∀ x : Fin 399, 72 ≤ x.val → x.val < 78 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA78 : ∀ x : Fin 399, 78 ≤ x.val → x.val < 84 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA84 : ∀ x : Fin 399, 84 ≤ x.val → x.val < 90 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA90 : ∀ x : Fin 399, 90 ≤ x.val → x.val < 96 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA96 : ∀ x : Fin 399, 96 ≤ x.val → x.val < 102 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA102 : ∀ x : Fin 399, 102 ≤ x.val → x.val < 108 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA108 : ∀ x : Fin 399, 108 ≤ x.val → x.val < 114 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA114 : ∀ x : Fin 399, 114 ≤ x.val → x.val < 120 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA120 : ∀ x : Fin 399, 120 ≤ x.val → x.val < 126 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA126 : ∀ x : Fin 399, 126 ≤ x.val → x.val < 132 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA132 : ∀ x : Fin 399, 132 ≤ x.val → x.val < 138 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA138 : ∀ x : Fin 399, 138 ≤ x.val → x.val < 144 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA144 : ∀ x : Fin 399, 144 ≤ x.val → x.val < 150 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA150 : ∀ x : Fin 399, 150 ≤ x.val → x.val < 156 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA156 : ∀ x : Fin 399, 156 ≤ x.val → x.val < 162 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA162 : ∀ x : Fin 399, 162 ≤ x.val → x.val < 168 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA168 : ∀ x : Fin 399, 168 ≤ x.val → x.val < 174 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA174 : ∀ x : Fin 399, 174 ≤ x.val → x.val < 180 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA180 : ∀ x : Fin 399, 180 ≤ x.val → x.val < 186 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA186 : ∀ x : Fin 399, 186 ≤ x.val → x.val < 192 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA192 : ∀ x : Fin 399, 192 ≤ x.val → x.val < 198 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA198 : ∀ x : Fin 399, 198 ≤ x.val → x.val < 204 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA204 : ∀ x : Fin 399, 204 ≤ x.val → x.val < 210 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA210 : ∀ x : Fin 399, 210 ≤ x.val → x.val < 216 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA216 : ∀ x : Fin 399, 216 ≤ x.val → x.val < 222 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA222 : ∀ x : Fin 399, 222 ≤ x.val → x.val < 228 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA228 : ∀ x : Fin 399, 228 ≤ x.val → x.val < 234 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA234 : ∀ x : Fin 399, 234 ≤ x.val → x.val < 240 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA240 : ∀ x : Fin 399, 240 ≤ x.val → x.val < 246 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA246 : ∀ x : Fin 399, 246 ≤ x.val → x.val < 252 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA252 : ∀ x : Fin 399, 252 ≤ x.val → x.val < 258 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA258 : ∀ x : Fin 399, 258 ≤ x.val → x.val < 264 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA264 : ∀ x : Fin 399, 264 ≤ x.val → x.val < 270 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA270 : ∀ x : Fin 399, 270 ≤ x.val → x.val < 276 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA276 : ∀ x : Fin 399, 276 ≤ x.val → x.val < 282 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA282 : ∀ x : Fin 399, 282 ≤ x.val → x.val < 288 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA288 : ∀ x : Fin 399, 288 ≤ x.val → x.val < 294 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA294 : ∀ x : Fin 399, 294 ≤ x.val → x.val < 300 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA300 : ∀ x : Fin 399, 300 ≤ x.val → x.val < 306 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA306 : ∀ x : Fin 399, 306 ≤ x.val → x.val < 312 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA312 : ∀ x : Fin 399, 312 ≤ x.val → x.val < 318 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA318 : ∀ x : Fin 399, 318 ≤ x.val → x.val < 324 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA324 : ∀ x : Fin 399, 324 ≤ x.val → x.val < 330 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA330 : ∀ x : Fin 399, 330 ≤ x.val → x.val < 336 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA336 : ∀ x : Fin 399, 336 ≤ x.val → x.val < 342 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA342 : ∀ x : Fin 399, 342 ≤ x.val → x.val < 348 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA348 : ∀ x : Fin 399, 348 ≤ x.val → x.val < 354 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA354 : ∀ x : Fin 399, 354 ≤ x.val → x.val < 360 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA360 : ∀ x : Fin 399, 360 ≤ x.val → x.val < 366 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA366 : ∀ x : Fin 399, 366 ≤ x.val → x.val < 372 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA372 : ∀ x : Fin 399, 372 ≤ x.val → x.val < 378 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA378 : ∀ x : Fin 399, 378 ≤ x.val → x.val < 384 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA384 : ∀ x : Fin 399, 384 ≤ x.val → x.val < 390 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA390 : ∀ x : Fin 399, 390 ≤ x.val → x.val < 396 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA396 : ∀ x : Fin 399, 396 ≤ x.val → x.val < 399 → ∀ z : Fin 399,
    ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val := by
  decide +kernel

theorem hA (x z : Fin 399) : ent (rows x) (cols z) = spLookup (aSpL.getD x.val []) z.val :=
  if h0 : x.val < 6 then hA0 x (Nat.zero_le _) h0 z else
      if h1 : x.val < 12 then hA6 x (Nat.le_of_not_lt h0) h1 z else
      if h2 : x.val < 18 then hA12 x (Nat.le_of_not_lt h1) h2 z else
      if h3 : x.val < 24 then hA18 x (Nat.le_of_not_lt h2) h3 z else
      if h4 : x.val < 30 then hA24 x (Nat.le_of_not_lt h3) h4 z else
      if h5 : x.val < 36 then hA30 x (Nat.le_of_not_lt h4) h5 z else
      if h6 : x.val < 42 then hA36 x (Nat.le_of_not_lt h5) h6 z else
      if h7 : x.val < 48 then hA42 x (Nat.le_of_not_lt h6) h7 z else
      if h8 : x.val < 54 then hA48 x (Nat.le_of_not_lt h7) h8 z else
      if h9 : x.val < 60 then hA54 x (Nat.le_of_not_lt h8) h9 z else
      if h10 : x.val < 66 then hA60 x (Nat.le_of_not_lt h9) h10 z else
      if h11 : x.val < 72 then hA66 x (Nat.le_of_not_lt h10) h11 z else
      if h12 : x.val < 78 then hA72 x (Nat.le_of_not_lt h11) h12 z else
      if h13 : x.val < 84 then hA78 x (Nat.le_of_not_lt h12) h13 z else
      if h14 : x.val < 90 then hA84 x (Nat.le_of_not_lt h13) h14 z else
      if h15 : x.val < 96 then hA90 x (Nat.le_of_not_lt h14) h15 z else
      if h16 : x.val < 102 then hA96 x (Nat.le_of_not_lt h15) h16 z else
      if h17 : x.val < 108 then hA102 x (Nat.le_of_not_lt h16) h17 z else
      if h18 : x.val < 114 then hA108 x (Nat.le_of_not_lt h17) h18 z else
      if h19 : x.val < 120 then hA114 x (Nat.le_of_not_lt h18) h19 z else
      if h20 : x.val < 126 then hA120 x (Nat.le_of_not_lt h19) h20 z else
      if h21 : x.val < 132 then hA126 x (Nat.le_of_not_lt h20) h21 z else
      if h22 : x.val < 138 then hA132 x (Nat.le_of_not_lt h21) h22 z else
      if h23 : x.val < 144 then hA138 x (Nat.le_of_not_lt h22) h23 z else
      if h24 : x.val < 150 then hA144 x (Nat.le_of_not_lt h23) h24 z else
      if h25 : x.val < 156 then hA150 x (Nat.le_of_not_lt h24) h25 z else
      if h26 : x.val < 162 then hA156 x (Nat.le_of_not_lt h25) h26 z else
      if h27 : x.val < 168 then hA162 x (Nat.le_of_not_lt h26) h27 z else
      if h28 : x.val < 174 then hA168 x (Nat.le_of_not_lt h27) h28 z else
      if h29 : x.val < 180 then hA174 x (Nat.le_of_not_lt h28) h29 z else
      if h30 : x.val < 186 then hA180 x (Nat.le_of_not_lt h29) h30 z else
      if h31 : x.val < 192 then hA186 x (Nat.le_of_not_lt h30) h31 z else
      if h32 : x.val < 198 then hA192 x (Nat.le_of_not_lt h31) h32 z else
      if h33 : x.val < 204 then hA198 x (Nat.le_of_not_lt h32) h33 z else
      if h34 : x.val < 210 then hA204 x (Nat.le_of_not_lt h33) h34 z else
      if h35 : x.val < 216 then hA210 x (Nat.le_of_not_lt h34) h35 z else
      if h36 : x.val < 222 then hA216 x (Nat.le_of_not_lt h35) h36 z else
      if h37 : x.val < 228 then hA222 x (Nat.le_of_not_lt h36) h37 z else
      if h38 : x.val < 234 then hA228 x (Nat.le_of_not_lt h37) h38 z else
      if h39 : x.val < 240 then hA234 x (Nat.le_of_not_lt h38) h39 z else
      if h40 : x.val < 246 then hA240 x (Nat.le_of_not_lt h39) h40 z else
      if h41 : x.val < 252 then hA246 x (Nat.le_of_not_lt h40) h41 z else
      if h42 : x.val < 258 then hA252 x (Nat.le_of_not_lt h41) h42 z else
      if h43 : x.val < 264 then hA258 x (Nat.le_of_not_lt h42) h43 z else
      if h44 : x.val < 270 then hA264 x (Nat.le_of_not_lt h43) h44 z else
      if h45 : x.val < 276 then hA270 x (Nat.le_of_not_lt h44) h45 z else
      if h46 : x.val < 282 then hA276 x (Nat.le_of_not_lt h45) h46 z else
      if h47 : x.val < 288 then hA282 x (Nat.le_of_not_lt h46) h47 z else
      if h48 : x.val < 294 then hA288 x (Nat.le_of_not_lt h47) h48 z else
      if h49 : x.val < 300 then hA294 x (Nat.le_of_not_lt h48) h49 z else
      if h50 : x.val < 306 then hA300 x (Nat.le_of_not_lt h49) h50 z else
      if h51 : x.val < 312 then hA306 x (Nat.le_of_not_lt h50) h51 z else
      if h52 : x.val < 318 then hA312 x (Nat.le_of_not_lt h51) h52 z else
      if h53 : x.val < 324 then hA318 x (Nat.le_of_not_lt h52) h53 z else
      if h54 : x.val < 330 then hA324 x (Nat.le_of_not_lt h53) h54 z else
      if h55 : x.val < 336 then hA330 x (Nat.le_of_not_lt h54) h55 z else
      if h56 : x.val < 342 then hA336 x (Nat.le_of_not_lt h55) h56 z else
      if h57 : x.val < 348 then hA342 x (Nat.le_of_not_lt h56) h57 z else
      if h58 : x.val < 354 then hA348 x (Nat.le_of_not_lt h57) h58 z else
      if h59 : x.val < 360 then hA354 x (Nat.le_of_not_lt h58) h59 z else
      if h60 : x.val < 366 then hA360 x (Nat.le_of_not_lt h59) h60 z else
      if h61 : x.val < 372 then hA366 x (Nat.le_of_not_lt h60) h61 z else
      if h62 : x.val < 378 then hA372 x (Nat.le_of_not_lt h61) h62 z else
      if h63 : x.val < 384 then hA378 x (Nat.le_of_not_lt h62) h63 z else
      if h64 : x.val < 390 then hA384 x (Nat.le_of_not_lt h63) h64 z else
      if h65 : x.val < 396 then hA390 x (Nat.le_of_not_lt h64) h65 z else
      hA396 x (Nat.le_of_not_lt h65) x.isLt z

theorem hAin : ∀ x : Fin 399, ∀ p ∈ aSpL.getD x.val [], p.1 < 399 := by
  decide +kernel


theorem hcombo0 : ∀ x : Fin 399, 0 ≤ x.val → x.val < 2 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo2 : ∀ x : Fin 399, 2 ≤ x.val → x.val < 4 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo4 : ∀ x : Fin 399, 4 ≤ x.val → x.val < 6 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo6 : ∀ x : Fin 399, 6 ≤ x.val → x.val < 8 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo8 : ∀ x : Fin 399, 8 ≤ x.val → x.val < 10 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo10 : ∀ x : Fin 399, 10 ≤ x.val → x.val < 12 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo12 : ∀ x : Fin 399, 12 ≤ x.val → x.val < 14 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo14 : ∀ x : Fin 399, 14 ≤ x.val → x.val < 16 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo16 : ∀ x : Fin 399, 16 ≤ x.val → x.val < 18 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo18 : ∀ x : Fin 399, 18 ≤ x.val → x.val < 20 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo20 : ∀ x : Fin 399, 20 ≤ x.val → x.val < 22 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo22 : ∀ x : Fin 399, 22 ≤ x.val → x.val < 24 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo24 : ∀ x : Fin 399, 24 ≤ x.val → x.val < 26 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo26 : ∀ x : Fin 399, 26 ≤ x.val → x.val < 28 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo28 : ∀ x : Fin 399, 28 ≤ x.val → x.val < 30 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo30 : ∀ x : Fin 399, 30 ≤ x.val → x.val < 32 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo32 : ∀ x : Fin 399, 32 ≤ x.val → x.val < 34 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo34 : ∀ x : Fin 399, 34 ≤ x.val → x.val < 36 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo36 : ∀ x : Fin 399, 36 ≤ x.val → x.val < 38 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo38 : ∀ x : Fin 399, 38 ≤ x.val → x.val < 40 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo40 : ∀ x : Fin 399, 40 ≤ x.val → x.val < 42 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo42 : ∀ x : Fin 399, 42 ≤ x.val → x.val < 44 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo44 : ∀ x : Fin 399, 44 ≤ x.val → x.val < 46 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo46 : ∀ x : Fin 399, 46 ≤ x.val → x.val < 48 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo48 : ∀ x : Fin 399, 48 ≤ x.val → x.val < 50 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo50 : ∀ x : Fin 399, 50 ≤ x.val → x.val < 52 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo52 : ∀ x : Fin 399, 52 ≤ x.val → x.val < 54 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo54 : ∀ x : Fin 399, 54 ≤ x.val → x.val < 56 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo56 : ∀ x : Fin 399, 56 ≤ x.val → x.val < 58 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo58 : ∀ x : Fin 399, 58 ≤ x.val → x.val < 60 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo60 : ∀ x : Fin 399, 60 ≤ x.val → x.val < 62 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo62 : ∀ x : Fin 399, 62 ≤ x.val → x.val < 64 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo64 : ∀ x : Fin 399, 64 ≤ x.val → x.val < 66 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo66 : ∀ x : Fin 399, 66 ≤ x.val → x.val < 68 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo68 : ∀ x : Fin 399, 68 ≤ x.val → x.val < 70 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo70 : ∀ x : Fin 399, 70 ≤ x.val → x.val < 72 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo72 : ∀ x : Fin 399, 72 ≤ x.val → x.val < 74 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo74 : ∀ x : Fin 399, 74 ≤ x.val → x.val < 76 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo76 : ∀ x : Fin 399, 76 ≤ x.val → x.val < 78 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo78 : ∀ x : Fin 399, 78 ≤ x.val → x.val < 80 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo80 : ∀ x : Fin 399, 80 ≤ x.val → x.val < 82 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo82 : ∀ x : Fin 399, 82 ≤ x.val → x.val < 84 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo84 : ∀ x : Fin 399, 84 ≤ x.val → x.val < 86 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo86 : ∀ x : Fin 399, 86 ≤ x.val → x.val < 88 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo88 : ∀ x : Fin 399, 88 ≤ x.val → x.val < 90 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo90 : ∀ x : Fin 399, 90 ≤ x.val → x.val < 92 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo92 : ∀ x : Fin 399, 92 ≤ x.val → x.val < 94 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo94 : ∀ x : Fin 399, 94 ≤ x.val → x.val < 96 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo96 : ∀ x : Fin 399, 96 ≤ x.val → x.val < 98 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo98 : ∀ x : Fin 399, 98 ≤ x.val → x.val < 100 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo100 : ∀ x : Fin 399, 100 ≤ x.val → x.val < 102 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo102 : ∀ x : Fin 399, 102 ≤ x.val → x.val < 104 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo104 : ∀ x : Fin 399, 104 ≤ x.val → x.val < 106 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo106 : ∀ x : Fin 399, 106 ≤ x.val → x.val < 108 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo108 : ∀ x : Fin 399, 108 ≤ x.val → x.val < 110 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo110 : ∀ x : Fin 399, 110 ≤ x.val → x.val < 112 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo112 : ∀ x : Fin 399, 112 ≤ x.val → x.val < 114 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo114 : ∀ x : Fin 399, 114 ≤ x.val → x.val < 116 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo116 : ∀ x : Fin 399, 116 ≤ x.val → x.val < 118 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo118 : ∀ x : Fin 399, 118 ≤ x.val → x.val < 120 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo120 : ∀ x : Fin 399, 120 ≤ x.val → x.val < 122 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo122 : ∀ x : Fin 399, 122 ≤ x.val → x.val < 124 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo124 : ∀ x : Fin 399, 124 ≤ x.val → x.val < 126 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo126 : ∀ x : Fin 399, 126 ≤ x.val → x.val < 128 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo128 : ∀ x : Fin 399, 128 ≤ x.val → x.val < 130 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo130 : ∀ x : Fin 399, 130 ≤ x.val → x.val < 132 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo132 : ∀ x : Fin 399, 132 ≤ x.val → x.val < 134 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo134 : ∀ x : Fin 399, 134 ≤ x.val → x.val < 136 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo136 : ∀ x : Fin 399, 136 ≤ x.val → x.val < 138 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo138 : ∀ x : Fin 399, 138 ≤ x.val → x.val < 140 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo140 : ∀ x : Fin 399, 140 ≤ x.val → x.val < 142 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo142 : ∀ x : Fin 399, 142 ≤ x.val → x.val < 144 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo144 : ∀ x : Fin 399, 144 ≤ x.val → x.val < 146 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo146 : ∀ x : Fin 399, 146 ≤ x.val → x.val < 148 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo148 : ∀ x : Fin 399, 148 ≤ x.val → x.val < 150 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo150 : ∀ x : Fin 399, 150 ≤ x.val → x.val < 152 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo152 : ∀ x : Fin 399, 152 ≤ x.val → x.val < 154 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo154 : ∀ x : Fin 399, 154 ≤ x.val → x.val < 156 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo156 : ∀ x : Fin 399, 156 ≤ x.val → x.val < 158 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo158 : ∀ x : Fin 399, 158 ≤ x.val → x.val < 160 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo160 : ∀ x : Fin 399, 160 ≤ x.val → x.val < 162 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo162 : ∀ x : Fin 399, 162 ≤ x.val → x.val < 164 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo164 : ∀ x : Fin 399, 164 ≤ x.val → x.val < 166 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo166 : ∀ x : Fin 399, 166 ≤ x.val → x.val < 168 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo168 : ∀ x : Fin 399, 168 ≤ x.val → x.val < 170 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo170 : ∀ x : Fin 399, 170 ≤ x.val → x.val < 172 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo172 : ∀ x : Fin 399, 172 ≤ x.val → x.val < 174 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo174 : ∀ x : Fin 399, 174 ≤ x.val → x.val < 176 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo176 : ∀ x : Fin 399, 176 ≤ x.val → x.val < 178 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo178 : ∀ x : Fin 399, 178 ≤ x.val → x.val < 180 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo180 : ∀ x : Fin 399, 180 ≤ x.val → x.val < 182 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo182 : ∀ x : Fin 399, 182 ≤ x.val → x.val < 184 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo184 : ∀ x : Fin 399, 184 ≤ x.val → x.val < 186 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo186 : ∀ x : Fin 399, 186 ≤ x.val → x.val < 188 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo188 : ∀ x : Fin 399, 188 ≤ x.val → x.val < 190 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo190 : ∀ x : Fin 399, 190 ≤ x.val → x.val < 192 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo192 : ∀ x : Fin 399, 192 ≤ x.val → x.val < 194 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo194 : ∀ x : Fin 399, 194 ≤ x.val → x.val < 196 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo196 : ∀ x : Fin 399, 196 ≤ x.val → x.val < 198 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo198 : ∀ x : Fin 399, 198 ≤ x.val → x.val < 200 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo200 : ∀ x : Fin 399, 200 ≤ x.val → x.val < 202 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo202 : ∀ x : Fin 399, 202 ≤ x.val → x.val < 204 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo204 : ∀ x : Fin 399, 204 ≤ x.val → x.val < 206 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo206 : ∀ x : Fin 399, 206 ≤ x.val → x.val < 208 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo208 : ∀ x : Fin 399, 208 ≤ x.val → x.val < 210 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo210 : ∀ x : Fin 399, 210 ≤ x.val → x.val < 212 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo212 : ∀ x : Fin 399, 212 ≤ x.val → x.val < 214 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo214 : ∀ x : Fin 399, 214 ≤ x.val → x.val < 216 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo216 : ∀ x : Fin 399, 216 ≤ x.val → x.val < 218 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo218 : ∀ x : Fin 399, 218 ≤ x.val → x.val < 220 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo220 : ∀ x : Fin 399, 220 ≤ x.val → x.val < 222 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo222 : ∀ x : Fin 399, 222 ≤ x.val → x.val < 224 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo224 : ∀ x : Fin 399, 224 ≤ x.val → x.val < 226 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo226 : ∀ x : Fin 399, 226 ≤ x.val → x.val < 228 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo228 : ∀ x : Fin 399, 228 ≤ x.val → x.val < 230 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo230 : ∀ x : Fin 399, 230 ≤ x.val → x.val < 232 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo232 : ∀ x : Fin 399, 232 ≤ x.val → x.val < 234 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo234 : ∀ x : Fin 399, 234 ≤ x.val → x.val < 236 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo236 : ∀ x : Fin 399, 236 ≤ x.val → x.val < 238 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo238 : ∀ x : Fin 399, 238 ≤ x.val → x.val < 240 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo240 : ∀ x : Fin 399, 240 ≤ x.val → x.val < 242 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo242 : ∀ x : Fin 399, 242 ≤ x.val → x.val < 244 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo244 : ∀ x : Fin 399, 244 ≤ x.val → x.val < 246 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo246 : ∀ x : Fin 399, 246 ≤ x.val → x.val < 248 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo248 : ∀ x : Fin 399, 248 ≤ x.val → x.val < 250 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo250 : ∀ x : Fin 399, 250 ≤ x.val → x.val < 252 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo252 : ∀ x : Fin 399, 252 ≤ x.val → x.val < 254 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo254 : ∀ x : Fin 399, 254 ≤ x.val → x.val < 256 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo256 : ∀ x : Fin 399, 256 ≤ x.val → x.val < 258 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo258 : ∀ x : Fin 399, 258 ≤ x.val → x.val < 260 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo260 : ∀ x : Fin 399, 260 ≤ x.val → x.val < 262 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo262 : ∀ x : Fin 399, 262 ≤ x.val → x.val < 264 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo264 : ∀ x : Fin 399, 264 ≤ x.val → x.val < 266 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo266 : ∀ x : Fin 399, 266 ≤ x.val → x.val < 268 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo268 : ∀ x : Fin 399, 268 ≤ x.val → x.val < 270 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo270 : ∀ x : Fin 399, 270 ≤ x.val → x.val < 272 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo272 : ∀ x : Fin 399, 272 ≤ x.val → x.val < 274 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo274 : ∀ x : Fin 399, 274 ≤ x.val → x.val < 276 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo276 : ∀ x : Fin 399, 276 ≤ x.val → x.val < 278 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo278 : ∀ x : Fin 399, 278 ≤ x.val → x.val < 280 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo280 : ∀ x : Fin 399, 280 ≤ x.val → x.val < 282 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo282 : ∀ x : Fin 399, 282 ≤ x.val → x.val < 284 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo284 : ∀ x : Fin 399, 284 ≤ x.val → x.val < 286 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo286 : ∀ x : Fin 399, 286 ≤ x.val → x.val < 288 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo288 : ∀ x : Fin 399, 288 ≤ x.val → x.val < 290 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo290 : ∀ x : Fin 399, 290 ≤ x.val → x.val < 292 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo292 : ∀ x : Fin 399, 292 ≤ x.val → x.val < 294 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo294 : ∀ x : Fin 399, 294 ≤ x.val → x.val < 296 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo296 : ∀ x : Fin 399, 296 ≤ x.val → x.val < 298 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo298 : ∀ x : Fin 399, 298 ≤ x.val → x.val < 300 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo300 : ∀ x : Fin 399, 300 ≤ x.val → x.val < 302 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo302 : ∀ x : Fin 399, 302 ≤ x.val → x.val < 304 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo304 : ∀ x : Fin 399, 304 ≤ x.val → x.val < 306 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo306 : ∀ x : Fin 399, 306 ≤ x.val → x.val < 308 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo308 : ∀ x : Fin 399, 308 ≤ x.val → x.val < 310 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo310 : ∀ x : Fin 399, 310 ≤ x.val → x.val < 312 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo312 : ∀ x : Fin 399, 312 ≤ x.val → x.val < 314 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo314 : ∀ x : Fin 399, 314 ≤ x.val → x.val < 316 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo316 : ∀ x : Fin 399, 316 ≤ x.val → x.val < 318 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo318 : ∀ x : Fin 399, 318 ≤ x.val → x.val < 320 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo320 : ∀ x : Fin 399, 320 ≤ x.val → x.val < 322 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo322 : ∀ x : Fin 399, 322 ≤ x.val → x.val < 324 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo324 : ∀ x : Fin 399, 324 ≤ x.val → x.val < 326 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo326 : ∀ x : Fin 399, 326 ≤ x.val → x.val < 328 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo328 : ∀ x : Fin 399, 328 ≤ x.val → x.val < 330 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo330 : ∀ x : Fin 399, 330 ≤ x.val → x.val < 332 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo332 : ∀ x : Fin 399, 332 ≤ x.val → x.val < 334 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo334 : ∀ x : Fin 399, 334 ≤ x.val → x.val < 336 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo336 : ∀ x : Fin 399, 336 ≤ x.val → x.val < 338 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo338 : ∀ x : Fin 399, 338 ≤ x.val → x.val < 340 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo340 : ∀ x : Fin 399, 340 ≤ x.val → x.val < 342 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo342 : ∀ x : Fin 399, 342 ≤ x.val → x.val < 344 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo344 : ∀ x : Fin 399, 344 ≤ x.val → x.val < 346 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo346 : ∀ x : Fin 399, 346 ≤ x.val → x.val < 348 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo348 : ∀ x : Fin 399, 348 ≤ x.val → x.val < 350 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo350 : ∀ x : Fin 399, 350 ≤ x.val → x.val < 352 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo352 : ∀ x : Fin 399, 352 ≤ x.val → x.val < 354 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo354 : ∀ x : Fin 399, 354 ≤ x.val → x.val < 356 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo356 : ∀ x : Fin 399, 356 ≤ x.val → x.val < 358 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo358 : ∀ x : Fin 399, 358 ≤ x.val → x.val < 360 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo360 : ∀ x : Fin 399, 360 ≤ x.val → x.val < 362 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo362 : ∀ x : Fin 399, 362 ≤ x.val → x.val < 364 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo364 : ∀ x : Fin 399, 364 ≤ x.val → x.val < 366 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo366 : ∀ x : Fin 399, 366 ≤ x.val → x.val < 368 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo368 : ∀ x : Fin 399, 368 ≤ x.val → x.val < 370 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo370 : ∀ x : Fin 399, 370 ≤ x.val → x.val < 372 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo372 : ∀ x : Fin 399, 372 ≤ x.val → x.val < 374 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo374 : ∀ x : Fin 399, 374 ≤ x.val → x.val < 376 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo376 : ∀ x : Fin 399, 376 ≤ x.val → x.val < 378 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo378 : ∀ x : Fin 399, 378 ≤ x.val → x.val < 380 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo380 : ∀ x : Fin 399, 380 ≤ x.val → x.val < 382 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo382 : ∀ x : Fin 399, 382 ≤ x.val → x.val < 384 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo384 : ∀ x : Fin 399, 384 ≤ x.val → x.val < 386 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo386 : ∀ x : Fin 399, 386 ≤ x.val → x.val < 388 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo388 : ∀ x : Fin 399, 388 ≤ x.val → x.val < 390 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo390 : ∀ x : Fin 399, 390 ≤ x.val → x.val < 392 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo392 : ∀ x : Fin 399, 392 ≤ x.val → x.val < 394 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo394 : ∀ x : Fin 399, 394 ≤ x.val → x.val < 396 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo396 : ∀ x : Fin 399, 396 ≤ x.val → x.val < 398 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcombo398 : ∀ x : Fin 399, 398 ≤ x.val → x.val < 399 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  decide +kernel

theorem hcomboG0 : ∀ x : Fin 399, 0 ≤ x.val → x.val < 20 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 2 then hcombo0 x (hlo) h0 else
      if h1 : x.val < 4 then hcombo2 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 6 then hcombo4 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 8 then hcombo6 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 10 then hcombo8 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 12 then hcombo10 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 14 then hcombo12 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 16 then hcombo14 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 18 then hcombo16 x (Nat.le_of_not_lt h7) h8 else
      hcombo18 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG20 : ∀ x : Fin 399, 20 ≤ x.val → x.val < 40 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 22 then hcombo20 x (hlo) h0 else
      if h1 : x.val < 24 then hcombo22 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 26 then hcombo24 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 28 then hcombo26 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 30 then hcombo28 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 32 then hcombo30 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 34 then hcombo32 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 36 then hcombo34 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 38 then hcombo36 x (Nat.le_of_not_lt h7) h8 else
      hcombo38 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG40 : ∀ x : Fin 399, 40 ≤ x.val → x.val < 60 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 42 then hcombo40 x (hlo) h0 else
      if h1 : x.val < 44 then hcombo42 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 46 then hcombo44 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 48 then hcombo46 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 50 then hcombo48 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 52 then hcombo50 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 54 then hcombo52 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 56 then hcombo54 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 58 then hcombo56 x (Nat.le_of_not_lt h7) h8 else
      hcombo58 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG60 : ∀ x : Fin 399, 60 ≤ x.val → x.val < 80 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 62 then hcombo60 x (hlo) h0 else
      if h1 : x.val < 64 then hcombo62 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 66 then hcombo64 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 68 then hcombo66 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 70 then hcombo68 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 72 then hcombo70 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 74 then hcombo72 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 76 then hcombo74 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 78 then hcombo76 x (Nat.le_of_not_lt h7) h8 else
      hcombo78 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG80 : ∀ x : Fin 399, 80 ≤ x.val → x.val < 100 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 82 then hcombo80 x (hlo) h0 else
      if h1 : x.val < 84 then hcombo82 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 86 then hcombo84 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 88 then hcombo86 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 90 then hcombo88 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 92 then hcombo90 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 94 then hcombo92 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 96 then hcombo94 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 98 then hcombo96 x (Nat.le_of_not_lt h7) h8 else
      hcombo98 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG100 : ∀ x : Fin 399, 100 ≤ x.val → x.val < 120 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 102 then hcombo100 x (hlo) h0 else
      if h1 : x.val < 104 then hcombo102 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 106 then hcombo104 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 108 then hcombo106 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 110 then hcombo108 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 112 then hcombo110 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 114 then hcombo112 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 116 then hcombo114 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 118 then hcombo116 x (Nat.le_of_not_lt h7) h8 else
      hcombo118 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG120 : ∀ x : Fin 399, 120 ≤ x.val → x.val < 140 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 122 then hcombo120 x (hlo) h0 else
      if h1 : x.val < 124 then hcombo122 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 126 then hcombo124 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 128 then hcombo126 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 130 then hcombo128 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 132 then hcombo130 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 134 then hcombo132 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 136 then hcombo134 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 138 then hcombo136 x (Nat.le_of_not_lt h7) h8 else
      hcombo138 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG140 : ∀ x : Fin 399, 140 ≤ x.val → x.val < 160 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 142 then hcombo140 x (hlo) h0 else
      if h1 : x.val < 144 then hcombo142 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 146 then hcombo144 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 148 then hcombo146 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 150 then hcombo148 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 152 then hcombo150 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 154 then hcombo152 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 156 then hcombo154 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 158 then hcombo156 x (Nat.le_of_not_lt h7) h8 else
      hcombo158 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG160 : ∀ x : Fin 399, 160 ≤ x.val → x.val < 180 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 162 then hcombo160 x (hlo) h0 else
      if h1 : x.val < 164 then hcombo162 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 166 then hcombo164 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 168 then hcombo166 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 170 then hcombo168 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 172 then hcombo170 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 174 then hcombo172 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 176 then hcombo174 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 178 then hcombo176 x (Nat.le_of_not_lt h7) h8 else
      hcombo178 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG180 : ∀ x : Fin 399, 180 ≤ x.val → x.val < 200 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 182 then hcombo180 x (hlo) h0 else
      if h1 : x.val < 184 then hcombo182 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 186 then hcombo184 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 188 then hcombo186 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 190 then hcombo188 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 192 then hcombo190 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 194 then hcombo192 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 196 then hcombo194 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 198 then hcombo196 x (Nat.le_of_not_lt h7) h8 else
      hcombo198 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG200 : ∀ x : Fin 399, 200 ≤ x.val → x.val < 220 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 202 then hcombo200 x (hlo) h0 else
      if h1 : x.val < 204 then hcombo202 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 206 then hcombo204 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 208 then hcombo206 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 210 then hcombo208 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 212 then hcombo210 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 214 then hcombo212 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 216 then hcombo214 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 218 then hcombo216 x (Nat.le_of_not_lt h7) h8 else
      hcombo218 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG220 : ∀ x : Fin 399, 220 ≤ x.val → x.val < 240 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 222 then hcombo220 x (hlo) h0 else
      if h1 : x.val < 224 then hcombo222 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 226 then hcombo224 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 228 then hcombo226 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 230 then hcombo228 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 232 then hcombo230 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 234 then hcombo232 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 236 then hcombo234 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 238 then hcombo236 x (Nat.le_of_not_lt h7) h8 else
      hcombo238 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG240 : ∀ x : Fin 399, 240 ≤ x.val → x.val < 260 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 242 then hcombo240 x (hlo) h0 else
      if h1 : x.val < 244 then hcombo242 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 246 then hcombo244 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 248 then hcombo246 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 250 then hcombo248 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 252 then hcombo250 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 254 then hcombo252 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 256 then hcombo254 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 258 then hcombo256 x (Nat.le_of_not_lt h7) h8 else
      hcombo258 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG260 : ∀ x : Fin 399, 260 ≤ x.val → x.val < 280 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 262 then hcombo260 x (hlo) h0 else
      if h1 : x.val < 264 then hcombo262 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 266 then hcombo264 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 268 then hcombo266 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 270 then hcombo268 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 272 then hcombo270 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 274 then hcombo272 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 276 then hcombo274 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 278 then hcombo276 x (Nat.le_of_not_lt h7) h8 else
      hcombo278 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG280 : ∀ x : Fin 399, 280 ≤ x.val → x.val < 300 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 282 then hcombo280 x (hlo) h0 else
      if h1 : x.val < 284 then hcombo282 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 286 then hcombo284 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 288 then hcombo286 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 290 then hcombo288 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 292 then hcombo290 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 294 then hcombo292 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 296 then hcombo294 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 298 then hcombo296 x (Nat.le_of_not_lt h7) h8 else
      hcombo298 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG300 : ∀ x : Fin 399, 300 ≤ x.val → x.val < 320 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 302 then hcombo300 x (hlo) h0 else
      if h1 : x.val < 304 then hcombo302 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 306 then hcombo304 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 308 then hcombo306 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 310 then hcombo308 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 312 then hcombo310 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 314 then hcombo312 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 316 then hcombo314 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 318 then hcombo316 x (Nat.le_of_not_lt h7) h8 else
      hcombo318 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG320 : ∀ x : Fin 399, 320 ≤ x.val → x.val < 340 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 322 then hcombo320 x (hlo) h0 else
      if h1 : x.val < 324 then hcombo322 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 326 then hcombo324 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 328 then hcombo326 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 330 then hcombo328 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 332 then hcombo330 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 334 then hcombo332 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 336 then hcombo334 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 338 then hcombo336 x (Nat.le_of_not_lt h7) h8 else
      hcombo338 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG340 : ∀ x : Fin 399, 340 ≤ x.val → x.val < 360 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 342 then hcombo340 x (hlo) h0 else
      if h1 : x.val < 344 then hcombo342 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 346 then hcombo344 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 348 then hcombo346 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 350 then hcombo348 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 352 then hcombo350 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 354 then hcombo352 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 356 then hcombo354 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 358 then hcombo356 x (Nat.le_of_not_lt h7) h8 else
      hcombo358 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG360 : ∀ x : Fin 399, 360 ≤ x.val → x.val < 380 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 362 then hcombo360 x (hlo) h0 else
      if h1 : x.val < 364 then hcombo362 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 366 then hcombo364 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 368 then hcombo366 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 370 then hcombo368 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 372 then hcombo370 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 374 then hcombo372 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 376 then hcombo374 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 378 then hcombo376 x (Nat.le_of_not_lt h7) h8 else
      hcombo378 x (Nat.le_of_not_lt h8) hhi

theorem hcomboG380 : ∀ x : Fin 399, 380 ≤ x.val → x.val < 399 →
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  fun x hlo hhi =>
    if h0 : x.val < 382 then hcombo380 x (hlo) h0 else
      if h1 : x.val < 384 then hcombo382 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 386 then hcombo384 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 388 then hcombo386 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 390 then hcombo388 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 392 then hcombo390 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 394 then hcombo392 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 396 then hcombo394 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 398 then hcombo396 x (Nat.le_of_not_lt h7) h8 else
      hcombo398 x (Nat.le_of_not_lt h8) hhi

theorem hcombo (x : Fin 399) :
    combo 399 (fun k => denseOf 399 (bSpL.getD k [])) (aSpL.getD x.val []) = (List.range 399).map fun y => if x.val = y then (1967171832491069161506175442386958114640 : ℤ) else 0 :=
  if h0 : x.val < 20 then hcomboG0 x (Nat.zero_le _) h0 else
      if h1 : x.val < 40 then hcomboG20 x (Nat.le_of_not_lt h0) h1 else
      if h2 : x.val < 60 then hcomboG40 x (Nat.le_of_not_lt h1) h2 else
      if h3 : x.val < 80 then hcomboG60 x (Nat.le_of_not_lt h2) h3 else
      if h4 : x.val < 100 then hcomboG80 x (Nat.le_of_not_lt h3) h4 else
      if h5 : x.val < 120 then hcomboG100 x (Nat.le_of_not_lt h4) h5 else
      if h6 : x.val < 140 then hcomboG120 x (Nat.le_of_not_lt h5) h6 else
      if h7 : x.val < 160 then hcomboG140 x (Nat.le_of_not_lt h6) h7 else
      if h8 : x.val < 180 then hcomboG160 x (Nat.le_of_not_lt h7) h8 else
      if h9 : x.val < 200 then hcomboG180 x (Nat.le_of_not_lt h8) h9 else
      if h10 : x.val < 220 then hcomboG200 x (Nat.le_of_not_lt h9) h10 else
      if h11 : x.val < 240 then hcomboG220 x (Nat.le_of_not_lt h10) h11 else
      if h12 : x.val < 260 then hcomboG240 x (Nat.le_of_not_lt h11) h12 else
      if h13 : x.val < 280 then hcomboG260 x (Nat.le_of_not_lt h12) h13 else
      if h14 : x.val < 300 then hcomboG280 x (Nat.le_of_not_lt h13) h14 else
      if h15 : x.val < 320 then hcomboG300 x (Nat.le_of_not_lt h14) h15 else
      if h16 : x.val < 340 then hcomboG320 x (Nat.le_of_not_lt h15) h16 else
      if h17 : x.val < 360 then hcomboG340 x (Nat.le_of_not_lt h16) h17 else
      if h18 : x.val < 380 then hcomboG360 x (Nat.le_of_not_lt h17) h18 else
      hcomboG380 x (Nat.le_of_not_lt h18) x.isLt

theorem hB : ∀ x y : Fin 399,
    ∑ z, koszulRestrictedEntry cT form (rows x) (cols z) * B z y = if x = y then (1967171832491069161506175442386958114640 : ℤ) else 0 := by
  intro x y
  have h1 := sum_spLookup_mul (q := 399) (fun k => spLookup (bSpL.getD k []) y.val) (aSpL.getD x.val [])
    (hAin x)
  have h2 := (combo_spec 399 (fun k => denseOf 399 (bSpL.getD k [])) (fun k => length_denseOf _ _) y.val y.2
    (aSpL.getD x.val [])).2
  rw [hcombo x, getD_dRow 399 _ x.val y.val y.2] at h2
  simp only [getD_denseOf _ _ _ y.2] at h2
  simp only [kre_eq, hA, B]
  refine (h1.trans h2.symm).trans ?_
  simp [Fin.ext_iff]

theorem border_lower :
    200 ≤ OpenTanuki.bilinearBorderRank (Catalogue.splitSimpleLieBracket Catalogue.SplitSimpleLieAlgebras.CartanType.E7 ℂ) := by
  unfold Catalogue.splitSimpleLieBracket
  rw [Phase1.bilinearBorderRank_structAlg, borderRank_cast _ cT hdim (fun _ _ _ => rfl)]
  have h := le_borderRank_of_int_koszul ℂ cT form rows cols B 1967171832491069161506175442386958114640 hB (by norm_num)
  omega

theorem main [CharZero ℂ] :
    200 ≤ OpenTanuki.bilinearRank (Catalogue.splitSimpleLieBracket Catalogue.SplitSimpleLieAlgebras.CartanType.E7 ℂ) :=
  border_lower.trans (bilinearBorderRank_le_bilinearRank _)

end SplitSimpleLieAlgebras.R004366