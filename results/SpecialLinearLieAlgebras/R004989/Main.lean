import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulRestriction

/-! Over every field of characteristic other than two or three, the bracket of `𝔰𝔩₃` in the basis of the
off-diagonal matrix units in lexicographic order followed by `H_i = E_ii − E_(i+1)(i+1)` has
tensor rank at least twelve. Restricting the first factor to three elements gives a degree-one
Koszul flattening, a square matrix of size 24 whose inverse is an integer matrix divided by 6, so
the border rank and hence the tensor rank are at least twelve. -/

namespace SpecialLinearLieAlgebras.R004989

open OpenTanuki

/-- The basis `E12`, `E13`, `E21`, `E23`, `E31`, `E32`, `H1`, `H2` of `𝔰𝔩₃`. -/
def basis : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 0, 0; 0, 1, 0; 0, 0, -1]]

/-- The nonzero structure constants of the bracket, each listed as the indices of the two
factors, the index of the basis element, and its coefficient. -/
def products : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0, 2, 6, 1), (0, 3, 1, 1), (0, 4, 5, -1), (0, 6, 0, -2), (0, 7, 0, 1), (1, 2, 3, -1), (1, 4,
  6, 1), (1, 4, 7, 1), (1, 5, 0, 1), (1, 6, 1, -1), (1, 7, 1, -1), (2, 0, 6, -1), (2, 1, 3, 1),
  (2, 5, 4, -1), (2, 6, 2, 2), (2, 7, 2, -1), (3, 0, 1, -1), (3, 4, 2, 1), (3, 5, 7, 1), (3, 6, 3,
  1), (3, 7, 3, -2), (4, 0, 5, 1), (4, 1, 6, -1), (4, 1, 7, -1), (4, 3, 2, -1), (4, 6, 4, 1), (4,
  7, 4, 1), (5, 1, 0, -1), (5, 2, 4, 1), (5, 3, 7, -1), (5, 6, 5, -1), (5, 7, 5, 2), (6, 0, 0, 2),
  (6, 1, 1, 1), (6, 2, 2, -2), (6, 3, 3, -1), (6, 4, 4, -1), (6, 5, 5, 1), (7, 0, 0, -1), (7, 1,
  1, 1), (7, 2, 2, 1), (7, 3, 3, 2), (7, 4, 4, -1), (7, 5, 5, -2)]

/-- The structure constants of the bracket of `𝔰𝔩₃` in this basis. -/
def c : Fin 8 → Fin 8 → Fin 8 → ℤ := fun i j k =>
  ((products.filter fun p => p.1 = i.val ∧ p.2.1 = j.val ∧ p.2.2.1 = k.val).map
    fun p => p.2.2.2).sum

/-- The constants give the commutator of every pair of basis matrices. -/
theorem bracket_basis (i j : Fin 8) :
    basis i * basis j - basis j * basis i = ∑ k, c i j k • basis k := by
  revert i j
  decide +kernel

/-- Three elements of `𝔰𝔩₃`, given by their coordinates. -/
def P : Matrix (Fin 3) (Fin 8) ℤ :=
  !![0, 0, 0, 1, 1, -1, 0, 0;
    -1, 0, 1, 0, 0, 1, 0, -1;
    -1, 0, -1, 0, 1, 0, 0, 0]

/-- The restriction of the first mode to these three elements. -/
def restricted : Tensor 3 8 8 ℤ :=
  ![![![0, -1, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, -1, -1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 1, 1, 0, 0], ![0, 0, 0, -2, 1, -2, 0, 0]],
    ![![1, 0, 0, 0, 0, 0, -1, 0], ![-1, -1, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 1, 0, -1, 0], ![0, -1, 0, -2, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, -1, 2, 0, 0], ![2, 0, 2, 0, 0, -1, 0, 0], ![-1, 0, -1, 0, 0, 2, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, -1, 0, 0, -1, -1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, -1, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![2, 0, -2, 0, 1, 0, 0, 0], ![-1, 0, 1, 0, 1, 0, 0, 0]]]

/-- The Koszul flattening of the restriction, a square matrix of size 24, times a scaled
inverse. -/
theorem koszul_minor : (Tensor.koszulFirst restricted).submatrix
    ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 0), (1, 1), (1, 2), (1,
    3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 1), 6),
    ((0, 1), 7), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((0, 2), 4), ((0, 2), 5), ((0,
    2), 6), ((0, 2), 7), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2), ((1, 2), 3), ((1, 2), 4), ((1, 2),
    5), ((1, 2), 6), ((1, 2), 7)] *
    !![-6, -12, 36, -15, 3, -51, 50, 70, -27, 30, -249, 60, 54, -15, -100, -59, -15, 30, -177, 30, 15, 12, -68, -40;
    0, 0, -3, 0, 0, 9, -6, -9, 6, -3, 24, -6, -6, 3, 8, 4, 0, -3, 15, -3, 0, 0, 6, 3;
    0, 0, 3, 0, 0, -3, 4, 5, 0, 3, -18, 6, 0, -3, -8, -4, 0, 3, -15, 3, 0, 0, -6, -3;
    0, 0, 0, 0, 0, 0, -2, -4, 0, 0, 12, 0, 0, 0, 6, 6, 0, 0, 12, 0, 0, 0, 4, 2;
    0, 0, -3, 3, 3, 6, -8, -13, 3, -3, 39, -6, -6, 0, 16, 11, 3, -3, 30, -3, -3, 0, 10, 5;
    0, 0, -3, 3, 3, 12, -10, -17, 3, -3, 39, -6, -6, 0, 16, 11, 3, -3, 30, -3, -3, 0, 10, 5;
    -6, -6, 15, -9, 3, -30, 28, 41, -15, 15, -135, 30, 30, -6, -54, -33, -9, 15, -96, 15, 9, 6, -36, -21;
    0, 0, 0, 0, 0, -6, 4, 8, 0, 0, -12, 0, 0, -6, -4, -2, 0, 0, -12, 0, 0, 0, -4, -2;
    6, 12, -45, 18, 0, 75, -70, -107, 30, -39, 336, -78, -66, 21, 136, 80, 18, -39, 249, -39, -24, -12, 94, 53;
    0, 0, 6, -6, 0, -12, 14, 22, -6, 6, -66, 12, 12, 0, -28, -20, 0, 6, -54, 6, 6, 0, -20, -10;
    0, 0, -3, 0, 0, 9, -8, -13, 0, -3, 30, -6, -6, 3, 12, 6, 0, -3, 27, -3, -6, 0, 10, 5;
    0, 0, 0, 3, -3, 3, -2, -4, 3, 0, 21, 0, 0, -3, 8, 7, 3, 0, 15, 0, -3, 0, 6, 6;
    0, 0, 3, -3, -3, -12, 12, 21, -3, 3, -39, 6, 6, 0, -16, -11, -3, 3, -30, 3, 3, 0, -10, -5;
    0, 0, 6, -6, 0, -18, 18, 30, -6, 6, -78, 12, 12, 0, -32, -22, -6, 6, -60, 6, 6, 0, -20, -10;
    6, 6, -27, 12, 0, 39, -40, -59, 18, -21, 192, -42, -36, 9, 78, 48, 12, -21, 141, -21, -12, -6, 52, 29;
    0, 0, -6, 0, 0, 0, -4, -2, 0, -6, 24, -12, -12, 6, 12, 6, 0, -6, 18, -6, 0, -6, 8, 4;
    0, 0, -3, 3, 3, 12, -12, -21, 3, -3, 45, -6, -6, 0, 20, 13, 3, -3, 36, -3, -3, 0, 10, 5;
    0, 0, 3, 0, 0, 3, 0, -3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 3, 3, 0, 0, 2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, -4, -2, 0, 0, -6, 0, 0, 0, -4, -2;
    0, -6, 12, -3, 3, -21, 14, 22, -9, 12, -75, 18, 12, -3, -26, -13, -3, 6, -51, 12, 9, 0, -22, -14;
    0, 0, 0, 0, 0, -6, 4, 8, 0, 0, -12, 0, 0, 0, -4, -2, 0, 0, -12, 0, 0, 0, -4, -2;
    0, 0, 3, 0, 0, -3, 4, 5, 0, 3, -18, 6, 6, -3, -8, -4, 0, 3, -15, 3, 0, 0, -6, -3;
    0, 0, -3, 3, 3, 6, -8, -13, 3, -3, 33, -6, -6, 0, 16, 11, 3, -3, 30, -3, -3, 0, 10, 5;
    0, 12, -30, 6, -6, 30, -24, -30, 18, -30, 144, -42, -30, 6, 52, 26, 6, -18, 90, -24, -12, -6, 40, 26] = 6 • 1 := by
  decide +kernel

/-- Over every field of characteristic other than two or three, the border rank is at least
twelve. -/
theorem le_borderRank (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ≤ borderRank (Tensor.structureConstants (R := F) c) := by
  have hD : ((6 : ℤ) : F) ≠ 0 := by
    have e : ((6 : ℤ) : F) = 2 ^ 1 * 3 ^ 1 := by push_cast; norm_num
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h := le_borderRank_of_restricted_koszul (F := F) (fun i j o => c i j o) P restricted
    (by decide +kernel) _ _ _ _ koszul_minor hD
  change 24 ≤ (3 - 1) * borderRank (Tensor.structureConstants (R := F) c) at h
  omega

/-- Over every field of characteristic other than two or three, the tensor rank is at least
twelve. -/
theorem main (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ≤ tensorRank (Tensor.structureConstants (R := F) c) :=
  (le_borderRank F h2 h3).trans (borderRank_le_tensorRank _)

end SpecialLinearLieAlgebras.R004989
