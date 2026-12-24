import Catalogue.OctavianUnitLoop
import Catalogue.Properties.Support.LoopsQuasigroups
import Catalogue.Properties.Support.UnprovedFoundationsOctavian

/-! The properties of the loop `O_240` of the 240 unit octavians that the record O000612 asserts.

* The units `e_1, e_2, e_4`, numbered `1, 2, 4`, satisfy `(e_1e_2)e_4 = e_7` and
  `e_1(e_2e_4) = -e_7`, so `O_240` is not associative (`not_isAssociative`), and the units `e_1`,
  `e_2` satisfy `e_1e_2 = e_3` and `e_2e_1 = -e_3`, so `O_240` is not commutative
  (`not_isCommutative`); both are read off the table of the product.
* The unit `-e_0 = -1`, numbered `8`, satisfies `(x(-1))(-1) = x`, `(a(-1))c = (ac)(-1)`, and
  `a(c(-1)) = (ac)(-1)` for all units, checked on the table, so the center `{±1}` is a normal
  subloop and `O_240` is not simple (`not_isSimpleLoop`).
* `O_240` is a Moufang loop (`isMoufangLoop`): numbering the unit octavians by their doubled
  coordinates gives an injective homomorphism into the octonions over `ℚ`, checked on all `240²`
  products, and the alternative octonions satisfy the Moufang identity; by Moufang's theorem
  `O_240` is diassociative (`isDiassociative`). -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace OctavianUnitLoop

/-- The unit octavian with the number `i`. -/
def el (i : Fin 240) : OctavianUnitLoop := i

/-- The loop `O_240` of the unit octavians is not associative: `(e_1e_2)e_4 ≠ e_1(e_2e_4)`. -/
theorem not_isAssociative : ¬Properties.IsAssociative OctavianUnitLoop :=
  not_isAssociative_of_ne (x := el 1) (y := el 2) (z := el 4) (by decide +kernel)

/-- The loop `O_240` of the unit octavians is not commutative: `e_1e_2 ≠ e_2e_1`. -/
theorem not_isCommutative : ¬Properties.IsCommutative OctavianUnitLoop :=
  not_isCommutative_of_ne (x := el 1) (y := el 2) (by decide +kernel)

/-- `(x(-1))(-1) = x` for every unit octavian `x`, checked on the table. -/
theorem neg_one_mul_self_check :
    OpTable.all (fun x => decide (mulTable.get (mulTable.get x 8) 8 = x)) = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` for a fixed `a` and all `c`, checked on the table. -/
def negOneLeftRow (a : Fin 240) : Bool :=
  OpTable.all fun c => decide (mulTable.get (mulTable.get a 8) c = mulTable.get (mulTable.get a c) 8)

/-- The identity `(a(-1))c = (ac)(-1)` in the rows `8k, …, 8k + 7`. -/
def negOneLeftChunk (k : ℕ) : Bool :=
  (List.range' (8 * k) 8).all fun i => negOneLeftRow (Fin.ofNat 240 i)

/-- The identity `a(c(-1)) = (ac)(-1)` for a fixed `a` and all `c`, checked on the table. -/
def negOneRightRow (a : Fin 240) : Bool :=
  OpTable.all fun c => decide (mulTable.get a (mulTable.get c 8) = mulTable.get (mulTable.get a c) 8)

/-- The identity `a(c(-1)) = (ac)(-1)` in the rows `8k, …, 8k + 7`. -/
def negOneRightChunk (k : ℕ) : Bool :=
  (List.range' (8 * k) 8).all fun i => negOneRightRow (Fin.ofNat 240 i)

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `0, …, 7`. -/
theorem negOneLeftChunk_0 : negOneLeftChunk 0 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `8, …, 15`. -/
theorem negOneLeftChunk_1 : negOneLeftChunk 1 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `16, …, 23`. -/
theorem negOneLeftChunk_2 : negOneLeftChunk 2 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `24, …, 31`. -/
theorem negOneLeftChunk_3 : negOneLeftChunk 3 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `32, …, 39`. -/
theorem negOneLeftChunk_4 : negOneLeftChunk 4 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `40, …, 47`. -/
theorem negOneLeftChunk_5 : negOneLeftChunk 5 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `48, …, 55`. -/
theorem negOneLeftChunk_6 : negOneLeftChunk 6 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `56, …, 63`. -/
theorem negOneLeftChunk_7 : negOneLeftChunk 7 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `64, …, 71`. -/
theorem negOneLeftChunk_8 : negOneLeftChunk 8 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `72, …, 79`. -/
theorem negOneLeftChunk_9 : negOneLeftChunk 9 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `80, …, 87`. -/
theorem negOneLeftChunk_10 : negOneLeftChunk 10 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `88, …, 95`. -/
theorem negOneLeftChunk_11 : negOneLeftChunk 11 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `96, …, 103`. -/
theorem negOneLeftChunk_12 : negOneLeftChunk 12 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `104, …, 111`. -/
theorem negOneLeftChunk_13 : negOneLeftChunk 13 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `112, …, 119`. -/
theorem negOneLeftChunk_14 : negOneLeftChunk 14 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `120, …, 127`. -/
theorem negOneLeftChunk_15 : negOneLeftChunk 15 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `128, …, 135`. -/
theorem negOneLeftChunk_16 : negOneLeftChunk 16 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `136, …, 143`. -/
theorem negOneLeftChunk_17 : negOneLeftChunk 17 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `144, …, 151`. -/
theorem negOneLeftChunk_18 : negOneLeftChunk 18 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `152, …, 159`. -/
theorem negOneLeftChunk_19 : negOneLeftChunk 19 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `160, …, 167`. -/
theorem negOneLeftChunk_20 : negOneLeftChunk 20 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `168, …, 175`. -/
theorem negOneLeftChunk_21 : negOneLeftChunk 21 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `176, …, 183`. -/
theorem negOneLeftChunk_22 : negOneLeftChunk 22 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `184, …, 191`. -/
theorem negOneLeftChunk_23 : negOneLeftChunk 23 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `192, …, 199`. -/
theorem negOneLeftChunk_24 : negOneLeftChunk 24 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `200, …, 207`. -/
theorem negOneLeftChunk_25 : negOneLeftChunk 25 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `208, …, 215`. -/
theorem negOneLeftChunk_26 : negOneLeftChunk 26 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `216, …, 223`. -/
theorem negOneLeftChunk_27 : negOneLeftChunk 27 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `224, …, 231`. -/
theorem negOneLeftChunk_28 : negOneLeftChunk 28 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `232, …, 239`. -/
theorem negOneLeftChunk_29 : negOneLeftChunk 29 = true := by
  decide +kernel

/-- The identity `(a(-1))c = (ac)(-1)` holds in the rows `8k, …, 8k + 7` for every `k < 30`. -/
theorem negOneLeftChunk_all (k : ℕ) (hk : k < 30) : negOneLeftChunk k = true := by
  interval_cases k
  exacts [negOneLeftChunk_0, negOneLeftChunk_1, negOneLeftChunk_2, negOneLeftChunk_3, negOneLeftChunk_4, negOneLeftChunk_5, negOneLeftChunk_6, negOneLeftChunk_7, negOneLeftChunk_8, negOneLeftChunk_9, negOneLeftChunk_10, negOneLeftChunk_11, negOneLeftChunk_12, negOneLeftChunk_13, negOneLeftChunk_14, negOneLeftChunk_15, negOneLeftChunk_16, negOneLeftChunk_17, negOneLeftChunk_18, negOneLeftChunk_19, negOneLeftChunk_20, negOneLeftChunk_21, negOneLeftChunk_22, negOneLeftChunk_23, negOneLeftChunk_24, negOneLeftChunk_25, negOneLeftChunk_26, negOneLeftChunk_27, negOneLeftChunk_28, negOneLeftChunk_29]

/-- The identity `(a(-1))c = (ac)(-1)` holds in every row. -/
theorem negOneLeftRow_all (a : Fin 240) : negOneLeftRow a = true := by
  have h := negOneLeftChunk_all (a.val / 8) (by omega)
  simp only [negOneLeftChunk, List.all_eq_true, List.mem_range'_1] at h
  have ha := h a.val ⟨by omega, by omega⟩
  rwa [Fin.ofNat_val_eq_self] at ha

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `0, …, 7`. -/
theorem negOneRightChunk_0 : negOneRightChunk 0 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `8, …, 15`. -/
theorem negOneRightChunk_1 : negOneRightChunk 1 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `16, …, 23`. -/
theorem negOneRightChunk_2 : negOneRightChunk 2 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `24, …, 31`. -/
theorem negOneRightChunk_3 : negOneRightChunk 3 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `32, …, 39`. -/
theorem negOneRightChunk_4 : negOneRightChunk 4 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `40, …, 47`. -/
theorem negOneRightChunk_5 : negOneRightChunk 5 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `48, …, 55`. -/
theorem negOneRightChunk_6 : negOneRightChunk 6 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `56, …, 63`. -/
theorem negOneRightChunk_7 : negOneRightChunk 7 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `64, …, 71`. -/
theorem negOneRightChunk_8 : negOneRightChunk 8 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `72, …, 79`. -/
theorem negOneRightChunk_9 : negOneRightChunk 9 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `80, …, 87`. -/
theorem negOneRightChunk_10 : negOneRightChunk 10 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `88, …, 95`. -/
theorem negOneRightChunk_11 : negOneRightChunk 11 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `96, …, 103`. -/
theorem negOneRightChunk_12 : negOneRightChunk 12 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `104, …, 111`. -/
theorem negOneRightChunk_13 : negOneRightChunk 13 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `112, …, 119`. -/
theorem negOneRightChunk_14 : negOneRightChunk 14 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `120, …, 127`. -/
theorem negOneRightChunk_15 : negOneRightChunk 15 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `128, …, 135`. -/
theorem negOneRightChunk_16 : negOneRightChunk 16 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `136, …, 143`. -/
theorem negOneRightChunk_17 : negOneRightChunk 17 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `144, …, 151`. -/
theorem negOneRightChunk_18 : negOneRightChunk 18 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `152, …, 159`. -/
theorem negOneRightChunk_19 : negOneRightChunk 19 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `160, …, 167`. -/
theorem negOneRightChunk_20 : negOneRightChunk 20 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `168, …, 175`. -/
theorem negOneRightChunk_21 : negOneRightChunk 21 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `176, …, 183`. -/
theorem negOneRightChunk_22 : negOneRightChunk 22 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `184, …, 191`. -/
theorem negOneRightChunk_23 : negOneRightChunk 23 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `192, …, 199`. -/
theorem negOneRightChunk_24 : negOneRightChunk 24 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `200, …, 207`. -/
theorem negOneRightChunk_25 : negOneRightChunk 25 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `208, …, 215`. -/
theorem negOneRightChunk_26 : negOneRightChunk 26 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `216, …, 223`. -/
theorem negOneRightChunk_27 : negOneRightChunk 27 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `224, …, 231`. -/
theorem negOneRightChunk_28 : negOneRightChunk 28 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `232, …, 239`. -/
theorem negOneRightChunk_29 : negOneRightChunk 29 = true := by
  decide +kernel

/-- The identity `a(c(-1)) = (ac)(-1)` holds in the rows `8k, …, 8k + 7` for every `k < 30`. -/
theorem negOneRightChunk_all (k : ℕ) (hk : k < 30) : negOneRightChunk k = true := by
  interval_cases k
  exacts [negOneRightChunk_0, negOneRightChunk_1, negOneRightChunk_2, negOneRightChunk_3, negOneRightChunk_4, negOneRightChunk_5, negOneRightChunk_6, negOneRightChunk_7, negOneRightChunk_8, negOneRightChunk_9, negOneRightChunk_10, negOneRightChunk_11, negOneRightChunk_12, negOneRightChunk_13, negOneRightChunk_14, negOneRightChunk_15, negOneRightChunk_16, negOneRightChunk_17, negOneRightChunk_18, negOneRightChunk_19, negOneRightChunk_20, negOneRightChunk_21, negOneRightChunk_22, negOneRightChunk_23, negOneRightChunk_24, negOneRightChunk_25, negOneRightChunk_26, negOneRightChunk_27, negOneRightChunk_28, negOneRightChunk_29]

/-- The identity `a(c(-1)) = (ac)(-1)` holds in every row. -/
theorem negOneRightRow_all (a : Fin 240) : negOneRightRow a = true := by
  have h := negOneRightChunk_all (a.val / 8) (by omega)
  simp only [negOneRightChunk, List.all_eq_true, List.mem_range'_1] at h
  have ha := h a.val ⟨by omega, by omega⟩
  rwa [Fin.ofNat_val_eq_self] at ha

/-- The loop `O_240` of the unit octavians is not simple: its center `{±1}` is a normal subloop. -/
theorem not_isSimpleLoop : ¬IsSimpleLoop OctavianUnitLoop := by
  have hmm : ∀ x : OctavianUnitLoop, x * el 8 * el 8 = x := fun x => by
    have h := neg_one_mul_self_check
    simp only [OpTable.all_eq_true, decide_eq_true_eq] at h
    exact h x
  have hl : ∀ a c : OctavianUnitLoop, a * el 8 * c = a * c * el 8 := fun a c => by
    have h := negOneLeftRow_all a
    simp only [negOneLeftRow, OpTable.all_eq_true, decide_eq_true_eq] at h
    exact h c
  have hr : ∀ a c : OctavianUnitLoop, a * (c * el 8) = a * c * el 8 := fun a c => by
    have h := negOneRightRow_all a
    simp only [negOneRightRow, OpTable.all_eq_true, decide_eq_true_eq] at h
    exact h c
  exact not_isSimpleLoop_of_central (el 8) hmm hl hr (by decide +kernel) (el 1) (by decide +kernel)
    (by decide +kernel)

/-- The loop `O_240` of the unit octavians is a Moufang loop: `(xy)(zx) = x((yz)x)` for all
units `x, y, z`, since the units are octonions with the loop product as octonion product, and the
octonions are alternative. -/
instance isMoufangLoop : IsMoufangLoop OctavianUnitLoop :=
  Properties.Octavian.isMoufangLoop

/-- The loop `O_240` of the unit octavians is diassociative: any two units generate an associative
subloop, by Moufang's theorem. -/
theorem isDiassociative : IsDiassociative OctavianUnitLoop :=
  Moufang.isDiassociative_of_isMoufangLoop

end OctavianUnitLoop

end Catalogue
