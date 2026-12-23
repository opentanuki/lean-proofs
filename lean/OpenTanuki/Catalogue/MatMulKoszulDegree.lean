import OpenTanuki.Border.KoszulDegree
import OpenTanuki.Border.Transform
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The multiplication of a `3 × 3` matrix by a `3 × p` matrix has border rank at least `5 p` over
every field of characteristic zero. Restrict the first mode of `⟨3, 3, p⟩` to five integer linear
forms. The Koszul flattening of degree two of the restriction does not mix the `p` columns of the
second factor, so it contains the Kronecker product of one `30 × 30` integer block with the
identity of size `p`. The block has nonzero determinant `±4856`, so the flattening has rank `30 p`,
and the bound with factor `6` gives `5 p`. -/

namespace OpenTanuki

open Matrix
open scoped Kronecker

namespace MatMulKoszulDegree

/-- Five integer linear forms on `3 × 3` matrices. -/
def forms : Matrix (Fin 5) (Fin (3 * 3)) ℤ :=
  ![![0, 0, 1, -1, 0, 0, -1, 1, 0],
    ![0, -1, -1, -1, 0, 0, 0, -1, 0],
    ![0, 0, 0, 1, 0, 1, -1, -1, -1],
    ![-1, -1, 0, 1, 0, 0, 0, -1, 0],
    ![1, -1, 1, -1, -1, 1, -1, 0, 1]]

/-- The integer tensor `⟨3, 3, p⟩` with its first mode restricted by `forms`. -/
def restricted (p : ℕ) : Tensor 5 (3 * p) (3 * p) ℤ :=
  fun i y z => if (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm z).2 then
    forms i (finProdFinEquiv ((finProdFinEquiv.symm z).1, (finProdFinEquiv.symm y).1)) else 0

theorem restricted_eq (F : Type) [Field F] (p : ℕ) :
    (fun i j o => (restricted p i j o : F)) =
      (Tensor.matMul 3 3 p).mapFirst (forms.map (Int.castRingHom F)) := by
  funext i y z
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a, c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [Tensor.matMul_mapFirst_apply]
  by_cases hc : c = c' <;> simp [restricted, hc]

/-- The two-element subsets of `Fin 5`, in lexicographic order. -/
def pairs (i : Fin 10) : Set.powersetCard (Fin 5) 2 :=
  ⟨![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}] i,
    by rw [Set.powersetCard.mem_iff]; fin_cases i <;> decide⟩

/-- The three-element subsets of `Fin 5`, in lexicographic order. -/
def triples (i : Fin 10) : Set.powersetCard (Fin 5) 3 :=
  ⟨![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4},
      {1, 3, 4}, {2, 3, 4}] i,
    by rw [Set.powersetCard.mem_iff]; fin_cases i <;> decide⟩

/-- An entry of the degree-two Koszul flattening of the restriction of `⟨3, 3, 1⟩`. -/
def block (t t' : Fin 30) : ℤ :=
  ∑ l : Fin 5, koszulSlices 2 l (pairs (finProdFinEquiv.symm t : Fin 10 × Fin 3).1)
      (triples (finProdFinEquiv.symm t' : Fin 10 × Fin 3).1) *
    forms l (finProdFinEquiv ((finProdFinEquiv.symm t' : Fin 10 × Fin 3).2,
      (finProdFinEquiv.symm t : Fin 10 × Fin 3).2))

/-- The values of `block`. -/
def blockValues : Fin 30 → Fin 30 → ℤ :=
  ![![0, 1, -1, -1, 1, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, -1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, -1]]

theorem block_eq (t t' : Fin 30) : block t t' = blockValues t t' := by
  revert t t'
  decide +kernel

/-- The adjugate of `block`, up to sign. -/
def blockInverse : Fin 30 → Fin 30 → ℤ :=
  ![![352, -4104, -2304, -768, 10720, 9000, -432, -40, -704, -568, -3200, -2904, -2720, -19496, -14864, -80, -4144, -3008, 880, 6736, 3952, 368, 12264, 9952, 2520, -576, 2488, 336, 3808, 4864],
    ![1328, 13432, 12056, -2456, -26216, -19020, 136, 3160, 2200, 1168, 10000, 8468, 6072, 59104, 45236, 1464, 11736, 9400, -1536, -22264, -18420, -4792, -36504, -28672, 16, -3056, -4740, -2264, -14328, -10344],
    ![1448, 5080, 2000, -952, -12408, -8116, -232, 608, 1960, 864, 4936, 3836, 2496, 28288, 20524, 1216, 5688, 3960, -3664, -9152, -7140, -2680, -17424, -13360, 544, -1928, -3340, 720, -6408, -6920],
    ![-4084, 5512, 6204, -360, -8936, -8680, 708, -1688, 884, -1632, 5784, 2736, 1760, 18328, 17616, -3376, 3824, 7088, 3144, -12928, -5128, -1952, -10792, -9296, -488, 944, 104, 3496, -2464, -7432],
    ![-2716, -12976, -9372, 4160, 26104, 20448, 2340, -7472, -1852, -2184, -10184, -7336, -7928, -59096, -46552, -5232, -10736, -6368, 4136, 20976, 16632, 3672, 36760, 30264, -296, 3120, 1496, 5464, 19840, 4408],
    ![-80, -9000, -3008, 616, 13456, 10536, 1864, 3320, -4696, -1416, -6336, -1768, -2472, -28016, -23992, 1784, -5680, -7704, 4656, 13920, 2192, 3448, 16416, 14072, -352, -752, 2304, -8464, 4432, 13904],
    ![1864, 892, 160, -756, -3712, -3660, -1184, 340, 1128, -28, 2920, 404, 1268, 7896, 7372, 680, 1232, 1288, -2624, -3840, 400, -700, -4696, -4468, 432, 40, 704, 2000, -3232, -2496],
    ![852, -7340, -5356, 1452, 11600, 9920, -1156, -2580, 724, 2212, -7304, -5208, -3052, -26496, -21520, -304, -5064, -4632, -1512, 12000, 9676, 1884, 16496, 13052, -136, 1696, 228, 2248, 7672, 2944],
    ![-2596, -1904, -4, 808, 5920, 4644, 1972, -312, -2092, -2488, -680, 172, -1792, -12216, -10564, -624, -2216, -2096, 2008, 4952, 1204, 928, 7280, 6728, 232, -608, 468, -1264, 3480, 2976],
    ![-836, 1856, 3044, -3032, -3608, -1344, -188, -512, -756, -472, 2744, 2648, -824, 6848, 4952, -1024, 1344, 2288, 1552, -5072, -5744, -2088, -4240, -1784, 3120, -3488, 768, 416, -1760, -1840],
    ![-1940, -5800, -2532, 1584, 8240, 6628, 284, -3256, -3404, -1560, -3112, -2812, -2888, -21400, -14868, -1656, -4200, -1080, 3648, 7352, 4596, -152, 14464, 9824, 1176, 3616, 28, 1128, 7928, 4536],
    ![2024, -2960, -3536, 440, 3368, 4404, -56, 984, 808, 376, -3832, -916, -1072, -8912, -7772, 1968, -1976, -2728, -2224, 7168, 3300, -312, 6176, 3808, 1136, 1544, -1476, -496, 2472, 3688],
    ![-288, -836, -2088, 1732, 1824, 3452, -88, -188, 576, 244, -472, -52, -644, -5680, -5276, -376, -1024, -1512, -720, 1552, 2064, 1244, 2768, 3556, -296, -1736, 1496, 608, 416, -448],
    ![900, 2916, 2276, -860, -8128, -5628, -332, 284, 628, 148, 3296, -748, 2316, 16536, 13756, 568, 3200, 2904, -1392, -6064, -2808, -1156, -9864, -8988, -896, 1176, -1640, 528, -3728, -3456],
    ![-964, 2024, 2116, -104, -4416, -1968, 852, -56, -500, 176, 376, 3704, 1048, 8640, 6384, -112, 1968, 1616, 1232, -2224, -3208, -456, -5168, -4520, -1328, 1136, -2344, -1472, -496, -960],
    ![-564, 892, 2588, -756, -3712, -3660, 1244, 340, -1300, -28, 2920, 404, 1268, 7896, 7372, 680, 1232, 1288, 2232, -3840, -4456, -700, -4696, -4468, 432, 40, 704, -2856, -3232, 2360],
    ![-1576, -7340, -2928, 1452, 11600, 9920, 1272, -2580, -1704, -2644, -7304, -352, -3052, -26496, -21520, -304, -5064, -4632, 3344, 12000, 4820, 1884, 16496, 13052, -136, 1696, 228, -2608, 7672, 7800],
    ![2260, -1904, -4860, 808, 5920, 4644, -2884, -312, 2764, 2368, -680, -4684, -1792, -12216, -10564, -624, -2216, -2096, -2848, 4952, 6060, 928, 7280, 6728, 232, -608, 468, 3592, 3480, -1880],
    ![-948, -5888, -5052, 744, 13288, 11464, -492, -720, -532, -512, -4184, -3712, -5256, -30432, -24752, -1440, -6608, -5584, 1272, 9560, 8008, 1768, 16800, 14032, 1656, -656, 1080, 1192, 5416, 5000],
    ![2052, 18400, 15484, -5360, -39704, -31576, 20, 3464, 3180, 1600, 14896, 11600, 12176, 87816, 71280, 2072, 17008, 13808, -3368, -31696, -25632, -8560, -54928, -45064, 288, -1592, -2768, -1904, -19960, -16232],
    ![1784, 8888, 6864, -2568, -19392, -14976, 680, 1232, 1288, 984, 6296, 5920, 6080, 43008, 34368, 2464, 10120, 8152, -2824, -14200, -11976, -4536, -27128, -21960, 80, -712, -1848, -1608, -8512, -8016],
    ![-288, -836, -2088, 1732, 1824, 3452, -88, -188, 576, 244, -472, -52, -644, -5680, -5276, -376, -1024, -1512, -720, 1552, 2064, 1244, 2768, 3556, -296, -1736, -3360, 608, 416, -448],
    ![900, 2916, 2276, -860, -8128, -8056, -332, 284, 628, 148, 3296, 1680, 2316, 16536, 16184, 568, 3200, 2904, -1392, -6064, -5236, -1156, -9864, -8988, -896, 1176, 788, 528, -3728, -3456],
    ![-964, 2024, 2116, -104, -4416, -4396, 852, -56, -500, 176, 376, 1276, 1048, 8640, 8812, -112, 1968, 1616, 1232, -2224, -780, -456, -5168, -4520, -1328, 1136, 84, -1472, -496, -960],
    ![912, -4232, -672, -224, 3936, 3232, 1088, 1000, -1824, -368, -2552, -240, 16, -7912, -7168, 2000, -3232, -2496, 2280, 6416, -1680, 512, 4184, 3712, 128, -168, 928, -3544, 1920, 4656],
    ![792, 4120, 4528, -1728, -9872, -7672, 1456, 3552, -1584, -64, 2512, 4392, 3592, 22904, 17544, 2248, 2816, 2944, -448, -6696, -8104, -1600, -14896, -11600, -400, -1296, -472, -6528, -6000, 1232],
    ![2648, 4112, -1440, -480, -5440, -3480, -3912, -632, 4416, 2680, 2856, -1208, 728, 11488, 8920, -1264, 3480, 2976, -5520, -4288, 1256, -984, -6296, -5920, 968, -360, -1480, 6280, -4904, -6672],
    ![1012, 948, 660, 220, -5600, -3868, -28, 492, 404, 188, 512, 756, 1892, 10112, 9468, 984, 1440, 1064, -1112, -1272, -1992, -156, -6624, -5380, 568, 3200, -1952, -248, -1192, -584],
    ![176, -6908, -6008, 2044, 15072, 11784, -216, -20, -352, -284, -6456, -3880, -3788, -31600, -26856, -40, -6928, -6360, 440, 13080, 9260, 2612, 18272, 17116, -1168, -288, 1244, 168, 6760, 7288],
    ![-1300, -1784, -2748, 1512, 7424, 4892, -60, -680, 172, 56, -984, -3236, -2536, -15792, -12316, -1360, -2464, -2576, 392, 2824, 6484, 1400, 9392, 8936, -864, -80, 1020, 856, 1608, 136]]

theorem blockValues_mul (x y : Fin 30) :
    ∑ z, blockValues x z * blockInverse z y = if x = y then 4856 else 0 := by
  revert x y
  decide +kernel

/-- The selected rows of the Koszul flattening. -/
def rows (p : ℕ) (x : Fin (30 * p)) : Set.powersetCard (Fin 5) 2 × Fin (3 * p) :=
  (pairs (finProdFinEquiv.symm (finProdFinEquiv.symm x).1 : Fin 10 × Fin 3).1,
    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1 : Fin 10 × Fin 3).2,
      (finProdFinEquiv.symm x).2))

/-- The selected columns of the Koszul flattening. -/
def cols (p : ℕ) (y : Fin (30 * p)) : Set.powersetCard (Fin 5) 3 × Fin (3 * p) :=
  (triples (finProdFinEquiv.symm (finProdFinEquiv.symm y).1 : Fin 10 × Fin 3).1,
    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm y).1 : Fin 10 × Fin 3).2,
      (finProdFinEquiv.symm y).2))

theorem minor_eq (p : ℕ) :
    ((NaturalFlattening.koszulDegreeFirst.{0} 2).intMatrix (restricted p)).submatrix (rows p)
      (cols p) =
      (Matrix.of block ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℤ)).submatrix finProdFinEquiv.symm
        finProdFinEquiv.symm := by
  rw [NaturalFlattening.intMatrix_eq]
  funext x y
  obtain ⟨⟨t, c⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨t', c'⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [Matrix.submatrix_apply, rows, cols, Equiv.symm_apply_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.of_apply]
  change (∑ l : Fin 5, ((koszulSlices 2 l).map (Int.castRingHom ℤ)) _ _ * restricted p l _ _) = _
  by_cases hc : c = c'
  · subst hc
    simp [restricted, block]
  · simp [restricted, hc]

end MatMulKoszulDegree

open MatMulKoszulDegree

/-- Over every field of characteristic zero, the multiplication of a `3 × 3` matrix by a `3 × p`
matrix has border rank at least `5 p`. -/
theorem Tensor.five_mul_le_borderRank_matMul_three_three (F : Type) [Field F] [CharZero F]
    (p : ℕ) : 5 * p ≤ borderRank (Tensor.matMul (R := F) 3 3 p) := by
  have hB : Matrix.of block * Matrix.of blockInverse = (4856 : ℤ) • 1 := by
    funext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, block_eq]
    rw [blockValues_mul x y, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have cert : ((NaturalFlattening.koszulDegreeFirst.{0} 2).intMatrix (restricted p)).submatrix
      (rows p) (cols p) * (Matrix.of blockInverse ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℤ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm = (4856 : ℤ) • 1 := by
    rw [minor_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hB, Matrix.one_mul,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
    funext x y
    rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq]
  have hb := (NaturalFlattening.koszulDegreeFirst.{0} 2).le_borderRank_of_int_mul_eq_smul_one
    (F := F) (restricted p) (rows p) (cols p) _ cert (by exact_mod_cast (by norm_num : (4856 : ℤ) ≠ 0))
  rw [restricted_eq F p] at hb
  have hr : borderRank ((Tensor.matMul 3 3 p).mapFirst (forms.map (Int.castRingHom F))) ≤
      borderRank (Tensor.matMul (R := F) 3 3 p) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)
  change 30 * p ≤ 6 * _ at hb
  omega

end OpenTanuki
