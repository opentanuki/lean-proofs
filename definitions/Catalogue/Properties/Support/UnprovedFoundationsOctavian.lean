import Catalogue.OctavianUnitLoop
import Catalogue.Properties.Octonions
import Catalogue.Properties.Support.UnprovedFoundationsMoufang

/-! The unit octavians as octonions, and the Moufang identity of the loop of unit octavians.

* `moufang_of_isAlternative`: an alternative ring satisfies the middle Moufang identity
  `(xy)(zx) = x((yz)x)`; the argument is that of `OpenTanuki.Structures.NormOne`, for rings without
  an identity.
* `toOct`: the unit octavian numbered `i` as the octonion over `ℚ` with the coordinates
  `dRow i / 2`; the octonion product of two unit octavians is the unit octavian of their product in
  the loop (`toOct_mul`, checked on all `240²` products in doubled coordinates, `mulCheck_*`), and
  `toOct` is injective (`toOct_injective`).
* `isMoufangLoop`: the Moufang identity passes from the octonions to the loop. -/

namespace Catalogue.Properties.Octavian

open OpenTanuki OpenTanuki.Structures

/-! ### The Moufang identity of alternative rings -/

section Alternative

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- The associator `(xy)z - x(yz)`. -/
def associator (x y z : A) : A := (x * y) * z - x * (y * z)

theorem associator_swap_left (h : IsAlternative A) (x y z : A) :
    associator x y z = -associator y x z := by
  have he := (h (x + y) z).1
  simp only [mul_add, add_mul, (h x z).1, (h y z).1] at he
  unfold associator
  linear_combination (norm := abel) -he

theorem right_alternative_add (h : IsAlternative A) (x y z : A) :
    (x * y) * z + (x * z) * y = x * (y * z + z * y) := by
  have he := (h (y + z) x).2
  simp only [mul_add, add_mul, (h y x).2, (h z x).2] at he ⊢
  linear_combination (norm := abel) he

theorem associator_swap_right (h : IsAlternative A) (x y z : A) :
    associator x y z = -associator x z y := by
  apply sub_eq_zero.mp
  calc
    _ = ((x * y) * z + (x * z) * y) - x * (y * z + z * y) := by
      simp only [associator, mul_add]
      abel
    _ = 0 := by rw [right_alternative_add h, sub_self]

theorem alternative_flexible (h : IsAlternative A) (x y : A) :
    (x * y) * x = x * (y * x) := by
  suffices associator x y x = 0 by exact sub_eq_zero.mp this
  rw [associator_swap_left h, associator, (h x y).2, sub_self, neg_zero]

theorem alternative_moufang_left (h : IsAlternative A) (x y z : A) :
    ((x * y) * x) * z = x * (y * (x * z)) := by
  apply sub_eq_zero.mp
  calc
    _ = associator (x * y) x z + associator x y (x * z) := by
      unfold associator
      abel
    _ = -associator x (x * y) z - associator x (x * z) y := by
      rw [associator_swap_left h (x * y) x z, associator_swap_right h x y (x * z)]
      abel
    _ = x * ((x * y) * z + (x * z) * y) - (((x * x) * y) * z + ((x * x) * z) * y) := by
      simp only [associator, (h x y).1, (h x z).1, mul_add]
      abel
    _ = 0 := by rw [right_alternative_add h, right_alternative_add h, (h x _).1, sub_self]

/-- Let `A` be an alternative ring, possibly without identity. Then `(xy)(zx) = x((yz)x)` for all
`x, y, z ∈ A`. -/
theorem moufang_of_isAlternative (h : IsAlternative A) (x y z : A) :
    (x * y) * (z * x) = x * ((y * z) * x) := by
  apply sub_eq_zero.mp
  have hc : associator y z x = associator z x y := by
    rw [associator_swap_left h y z x, associator_swap_right h z y x, neg_neg]
  calc
    _ = associator x y (z * x) - x * associator y z x := by
      simp only [associator, mul_sub]
      abel
    _ = -associator x (z * x) y - x * associator z x y := by
      rw [associator_swap_right h x y (z * x), hc]
    _ = x * (z * (x * y)) - (x * (z * x)) * y := by
      simp only [associator, mul_sub]
      abel
    _ = 0 := by rw [← alternative_flexible h x z, alternative_moufang_left h, sub_self]

end Alternative

/-! ### Doubled coordinates of the unit octavians -/

/-- The doubled coordinates of the unit octavian numbered `i`, `2u_0, …, 2u_7`, for `i < 240`. -/
def dRow (i : ℕ) : List ℤ :=
  if i < 120 then
    if i < 60 then
      if i < 30 then
        if i < 15 then
          if i < 7 then
            if i < 3 then
              if i < 1 then
                [2, 0, 0, 0, 0, 0, 0, 0]
              else
                if i < 2 then
                  [0, 2, 0, 0, 0, 0, 0, 0]
                else
                  [0, 0, 2, 0, 0, 0, 0, 0]
            else
              if i < 5 then
                if i < 4 then
                  [0, 0, 0, 2, 0, 0, 0, 0]
                else
                  [0, 0, 0, 0, 2, 0, 0, 0]
              else
                if i < 6 then
                  [0, 0, 0, 0, 0, 2, 0, 0]
                else
                  [0, 0, 0, 0, 0, 0, 2, 0]
          else
            if i < 11 then
              if i < 9 then
                if i < 8 then
                  [0, 0, 0, 0, 0, 0, 0, 2]
                else
                  [-2, 0, 0, 0, 0, 0, 0, 0]
              else
                if i < 10 then
                  [0, -2, 0, 0, 0, 0, 0, 0]
                else
                  [0, 0, -2, 0, 0, 0, 0, 0]
            else
              if i < 13 then
                if i < 12 then
                  [0, 0, 0, -2, 0, 0, 0, 0]
                else
                  [0, 0, 0, 0, -2, 0, 0, 0]
              else
                if i < 14 then
                  [0, 0, 0, 0, 0, -2, 0, 0]
                else
                  [0, 0, 0, 0, 0, 0, -2, 0]
        else
          if i < 22 then
            if i < 18 then
              if i < 16 then
                [0, 0, 0, 0, 0, 0, 0, -2]
              else
                if i < 17 then
                  [1, 1, 1, 1, 0, 0, 0, 0]
                else
                  [-1, 1, 1, 1, 0, 0, 0, 0]
            else
              if i < 20 then
                if i < 19 then
                  [1, -1, 1, 1, 0, 0, 0, 0]
                else
                  [-1, -1, 1, 1, 0, 0, 0, 0]
              else
                if i < 21 then
                  [1, 1, -1, 1, 0, 0, 0, 0]
                else
                  [-1, 1, -1, 1, 0, 0, 0, 0]
          else
            if i < 26 then
              if i < 24 then
                if i < 23 then
                  [1, -1, -1, 1, 0, 0, 0, 0]
                else
                  [-1, -1, -1, 1, 0, 0, 0, 0]
              else
                if i < 25 then
                  [1, 1, 1, -1, 0, 0, 0, 0]
                else
                  [-1, 1, 1, -1, 0, 0, 0, 0]
            else
              if i < 28 then
                if i < 27 then
                  [1, -1, 1, -1, 0, 0, 0, 0]
                else
                  [-1, -1, 1, -1, 0, 0, 0, 0]
              else
                if i < 29 then
                  [1, 1, -1, -1, 0, 0, 0, 0]
                else
                  [-1, 1, -1, -1, 0, 0, 0, 0]
      else
        if i < 45 then
          if i < 37 then
            if i < 33 then
              if i < 31 then
                [1, -1, -1, -1, 0, 0, 0, 0]
              else
                if i < 32 then
                  [-1, -1, -1, -1, 0, 0, 0, 0]
                else
                  [1, 1, 0, 0, 1, 1, 0, 0]
            else
              if i < 35 then
                if i < 34 then
                  [-1, 1, 0, 0, 1, 1, 0, 0]
                else
                  [1, -1, 0, 0, 1, 1, 0, 0]
              else
                if i < 36 then
                  [-1, -1, 0, 0, 1, 1, 0, 0]
                else
                  [1, 1, 0, 0, -1, 1, 0, 0]
          else
            if i < 41 then
              if i < 39 then
                if i < 38 then
                  [-1, 1, 0, 0, -1, 1, 0, 0]
                else
                  [1, -1, 0, 0, -1, 1, 0, 0]
              else
                if i < 40 then
                  [-1, -1, 0, 0, -1, 1, 0, 0]
                else
                  [1, 1, 0, 0, 1, -1, 0, 0]
            else
              if i < 43 then
                if i < 42 then
                  [-1, 1, 0, 0, 1, -1, 0, 0]
                else
                  [1, -1, 0, 0, 1, -1, 0, 0]
              else
                if i < 44 then
                  [-1, -1, 0, 0, 1, -1, 0, 0]
                else
                  [1, 1, 0, 0, -1, -1, 0, 0]
        else
          if i < 52 then
            if i < 48 then
              if i < 46 then
                [-1, 1, 0, 0, -1, -1, 0, 0]
              else
                if i < 47 then
                  [1, -1, 0, 0, -1, -1, 0, 0]
                else
                  [-1, -1, 0, 0, -1, -1, 0, 0]
            else
              if i < 50 then
                if i < 49 then
                  [1, 1, 0, 0, 0, 0, 1, 1]
                else
                  [-1, 1, 0, 0, 0, 0, 1, 1]
              else
                if i < 51 then
                  [1, -1, 0, 0, 0, 0, 1, 1]
                else
                  [-1, -1, 0, 0, 0, 0, 1, 1]
          else
            if i < 56 then
              if i < 54 then
                if i < 53 then
                  [1, 1, 0, 0, 0, 0, -1, 1]
                else
                  [-1, 1, 0, 0, 0, 0, -1, 1]
              else
                if i < 55 then
                  [1, -1, 0, 0, 0, 0, -1, 1]
                else
                  [-1, -1, 0, 0, 0, 0, -1, 1]
            else
              if i < 58 then
                if i < 57 then
                  [1, 1, 0, 0, 0, 0, 1, -1]
                else
                  [-1, 1, 0, 0, 0, 0, 1, -1]
              else
                if i < 59 then
                  [1, -1, 0, 0, 0, 0, 1, -1]
                else
                  [-1, -1, 0, 0, 0, 0, 1, -1]
    else
      if i < 90 then
        if i < 75 then
          if i < 67 then
            if i < 63 then
              if i < 61 then
                [1, 1, 0, 0, 0, 0, -1, -1]
              else
                if i < 62 then
                  [-1, 1, 0, 0, 0, 0, -1, -1]
                else
                  [1, -1, 0, 0, 0, 0, -1, -1]
            else
              if i < 65 then
                if i < 64 then
                  [-1, -1, 0, 0, 0, 0, -1, -1]
                else
                  [1, 0, 1, 0, 1, 0, 0, 1]
              else
                if i < 66 then
                  [-1, 0, 1, 0, 1, 0, 0, 1]
                else
                  [1, 0, -1, 0, 1, 0, 0, 1]
          else
            if i < 71 then
              if i < 69 then
                if i < 68 then
                  [-1, 0, -1, 0, 1, 0, 0, 1]
                else
                  [1, 0, 1, 0, -1, 0, 0, 1]
              else
                if i < 70 then
                  [-1, 0, 1, 0, -1, 0, 0, 1]
                else
                  [1, 0, -1, 0, -1, 0, 0, 1]
            else
              if i < 73 then
                if i < 72 then
                  [-1, 0, -1, 0, -1, 0, 0, 1]
                else
                  [1, 0, 1, 0, 1, 0, 0, -1]
              else
                if i < 74 then
                  [-1, 0, 1, 0, 1, 0, 0, -1]
                else
                  [1, 0, -1, 0, 1, 0, 0, -1]
        else
          if i < 82 then
            if i < 78 then
              if i < 76 then
                [-1, 0, -1, 0, 1, 0, 0, -1]
              else
                if i < 77 then
                  [1, 0, 1, 0, -1, 0, 0, -1]
                else
                  [-1, 0, 1, 0, -1, 0, 0, -1]
            else
              if i < 80 then
                if i < 79 then
                  [1, 0, -1, 0, -1, 0, 0, -1]
                else
                  [-1, 0, -1, 0, -1, 0, 0, -1]
              else
                if i < 81 then
                  [1, 0, 1, 0, 0, 1, 1, 0]
                else
                  [-1, 0, 1, 0, 0, 1, 1, 0]
          else
            if i < 86 then
              if i < 84 then
                if i < 83 then
                  [1, 0, -1, 0, 0, 1, 1, 0]
                else
                  [-1, 0, -1, 0, 0, 1, 1, 0]
              else
                if i < 85 then
                  [1, 0, 1, 0, 0, -1, 1, 0]
                else
                  [-1, 0, 1, 0, 0, -1, 1, 0]
            else
              if i < 88 then
                if i < 87 then
                  [1, 0, -1, 0, 0, -1, 1, 0]
                else
                  [-1, 0, -1, 0, 0, -1, 1, 0]
              else
                if i < 89 then
                  [1, 0, 1, 0, 0, 1, -1, 0]
                else
                  [-1, 0, 1, 0, 0, 1, -1, 0]
      else
        if i < 105 then
          if i < 97 then
            if i < 93 then
              if i < 91 then
                [1, 0, -1, 0, 0, 1, -1, 0]
              else
                if i < 92 then
                  [-1, 0, -1, 0, 0, 1, -1, 0]
                else
                  [1, 0, 1, 0, 0, -1, -1, 0]
            else
              if i < 95 then
                if i < 94 then
                  [-1, 0, 1, 0, 0, -1, -1, 0]
                else
                  [1, 0, -1, 0, 0, -1, -1, 0]
              else
                if i < 96 then
                  [-1, 0, -1, 0, 0, -1, -1, 0]
                else
                  [1, 0, 0, 1, 1, 0, 1, 0]
          else
            if i < 101 then
              if i < 99 then
                if i < 98 then
                  [-1, 0, 0, 1, 1, 0, 1, 0]
                else
                  [1, 0, 0, -1, 1, 0, 1, 0]
              else
                if i < 100 then
                  [-1, 0, 0, -1, 1, 0, 1, 0]
                else
                  [1, 0, 0, 1, -1, 0, 1, 0]
            else
              if i < 103 then
                if i < 102 then
                  [-1, 0, 0, 1, -1, 0, 1, 0]
                else
                  [1, 0, 0, -1, -1, 0, 1, 0]
              else
                if i < 104 then
                  [-1, 0, 0, -1, -1, 0, 1, 0]
                else
                  [1, 0, 0, 1, 1, 0, -1, 0]
        else
          if i < 112 then
            if i < 108 then
              if i < 106 then
                [-1, 0, 0, 1, 1, 0, -1, 0]
              else
                if i < 107 then
                  [1, 0, 0, -1, 1, 0, -1, 0]
                else
                  [-1, 0, 0, -1, 1, 0, -1, 0]
            else
              if i < 110 then
                if i < 109 then
                  [1, 0, 0, 1, -1, 0, -1, 0]
                else
                  [-1, 0, 0, 1, -1, 0, -1, 0]
              else
                if i < 111 then
                  [1, 0, 0, -1, -1, 0, -1, 0]
                else
                  [-1, 0, 0, -1, -1, 0, -1, 0]
          else
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  [1, 0, 0, 1, 0, 1, 0, 1]
                else
                  [-1, 0, 0, 1, 0, 1, 0, 1]
              else
                if i < 115 then
                  [1, 0, 0, -1, 0, 1, 0, 1]
                else
                  [-1, 0, 0, -1, 0, 1, 0, 1]
            else
              if i < 118 then
                if i < 117 then
                  [1, 0, 0, 1, 0, -1, 0, 1]
                else
                  [-1, 0, 0, 1, 0, -1, 0, 1]
              else
                if i < 119 then
                  [1, 0, 0, -1, 0, -1, 0, 1]
                else
                  [-1, 0, 0, -1, 0, -1, 0, 1]
  else
    if i < 180 then
      if i < 150 then
        if i < 135 then
          if i < 127 then
            if i < 123 then
              if i < 121 then
                [1, 0, 0, 1, 0, 1, 0, -1]
              else
                if i < 122 then
                  [-1, 0, 0, 1, 0, 1, 0, -1]
                else
                  [1, 0, 0, -1, 0, 1, 0, -1]
            else
              if i < 125 then
                if i < 124 then
                  [-1, 0, 0, -1, 0, 1, 0, -1]
                else
                  [1, 0, 0, 1, 0, -1, 0, -1]
              else
                if i < 126 then
                  [-1, 0, 0, 1, 0, -1, 0, -1]
                else
                  [1, 0, 0, -1, 0, -1, 0, -1]
          else
            if i < 131 then
              if i < 129 then
                if i < 128 then
                  [-1, 0, 0, -1, 0, -1, 0, -1]
                else
                  [0, 0, 0, 0, 1, 1, 1, 1]
              else
                if i < 130 then
                  [0, 0, 0, 0, -1, 1, 1, 1]
                else
                  [0, 0, 0, 0, 1, -1, 1, 1]
            else
              if i < 133 then
                if i < 132 then
                  [0, 0, 0, 0, -1, -1, 1, 1]
                else
                  [0, 0, 0, 0, 1, 1, -1, 1]
              else
                if i < 134 then
                  [0, 0, 0, 0, -1, 1, -1, 1]
                else
                  [0, 0, 0, 0, 1, -1, -1, 1]
        else
          if i < 142 then
            if i < 138 then
              if i < 136 then
                [0, 0, 0, 0, -1, -1, -1, 1]
              else
                if i < 137 then
                  [0, 0, 0, 0, 1, 1, 1, -1]
                else
                  [0, 0, 0, 0, -1, 1, 1, -1]
            else
              if i < 140 then
                if i < 139 then
                  [0, 0, 0, 0, 1, -1, 1, -1]
                else
                  [0, 0, 0, 0, -1, -1, 1, -1]
              else
                if i < 141 then
                  [0, 0, 0, 0, 1, 1, -1, -1]
                else
                  [0, 0, 0, 0, -1, 1, -1, -1]
          else
            if i < 146 then
              if i < 144 then
                if i < 143 then
                  [0, 0, 0, 0, 1, -1, -1, -1]
                else
                  [0, 0, 0, 0, -1, -1, -1, -1]
              else
                if i < 145 then
                  [0, 0, 1, 1, 0, 0, 1, 1]
                else
                  [0, 0, -1, 1, 0, 0, 1, 1]
            else
              if i < 148 then
                if i < 147 then
                  [0, 0, 1, -1, 0, 0, 1, 1]
                else
                  [0, 0, -1, -1, 0, 0, 1, 1]
              else
                if i < 149 then
                  [0, 0, 1, 1, 0, 0, -1, 1]
                else
                  [0, 0, -1, 1, 0, 0, -1, 1]
      else
        if i < 165 then
          if i < 157 then
            if i < 153 then
              if i < 151 then
                [0, 0, 1, -1, 0, 0, -1, 1]
              else
                if i < 152 then
                  [0, 0, -1, -1, 0, 0, -1, 1]
                else
                  [0, 0, 1, 1, 0, 0, 1, -1]
            else
              if i < 155 then
                if i < 154 then
                  [0, 0, -1, 1, 0, 0, 1, -1]
                else
                  [0, 0, 1, -1, 0, 0, 1, -1]
              else
                if i < 156 then
                  [0, 0, -1, -1, 0, 0, 1, -1]
                else
                  [0, 0, 1, 1, 0, 0, -1, -1]
          else
            if i < 161 then
              if i < 159 then
                if i < 158 then
                  [0, 0, -1, 1, 0, 0, -1, -1]
                else
                  [0, 0, 1, -1, 0, 0, -1, -1]
              else
                if i < 160 then
                  [0, 0, -1, -1, 0, 0, -1, -1]
                else
                  [0, 0, 1, 1, 1, 1, 0, 0]
            else
              if i < 163 then
                if i < 162 then
                  [0, 0, -1, 1, 1, 1, 0, 0]
                else
                  [0, 0, 1, -1, 1, 1, 0, 0]
              else
                if i < 164 then
                  [0, 0, -1, -1, 1, 1, 0, 0]
                else
                  [0, 0, 1, 1, -1, 1, 0, 0]
        else
          if i < 172 then
            if i < 168 then
              if i < 166 then
                [0, 0, -1, 1, -1, 1, 0, 0]
              else
                if i < 167 then
                  [0, 0, 1, -1, -1, 1, 0, 0]
                else
                  [0, 0, -1, -1, -1, 1, 0, 0]
            else
              if i < 170 then
                if i < 169 then
                  [0, 0, 1, 1, 1, -1, 0, 0]
                else
                  [0, 0, -1, 1, 1, -1, 0, 0]
              else
                if i < 171 then
                  [0, 0, 1, -1, 1, -1, 0, 0]
                else
                  [0, 0, -1, -1, 1, -1, 0, 0]
          else
            if i < 176 then
              if i < 174 then
                if i < 173 then
                  [0, 0, 1, 1, -1, -1, 0, 0]
                else
                  [0, 0, -1, 1, -1, -1, 0, 0]
              else
                if i < 175 then
                  [0, 0, 1, -1, -1, -1, 0, 0]
                else
                  [0, 0, -1, -1, -1, -1, 0, 0]
            else
              if i < 178 then
                if i < 177 then
                  [0, 1, 0, 1, 0, 1, 1, 0]
                else
                  [0, -1, 0, 1, 0, 1, 1, 0]
              else
                if i < 179 then
                  [0, 1, 0, -1, 0, 1, 1, 0]
                else
                  [0, -1, 0, -1, 0, 1, 1, 0]
    else
      if i < 210 then
        if i < 195 then
          if i < 187 then
            if i < 183 then
              if i < 181 then
                [0, 1, 0, 1, 0, -1, 1, 0]
              else
                if i < 182 then
                  [0, -1, 0, 1, 0, -1, 1, 0]
                else
                  [0, 1, 0, -1, 0, -1, 1, 0]
            else
              if i < 185 then
                if i < 184 then
                  [0, -1, 0, -1, 0, -1, 1, 0]
                else
                  [0, 1, 0, 1, 0, 1, -1, 0]
              else
                if i < 186 then
                  [0, -1, 0, 1, 0, 1, -1, 0]
                else
                  [0, 1, 0, -1, 0, 1, -1, 0]
          else
            if i < 191 then
              if i < 189 then
                if i < 188 then
                  [0, -1, 0, -1, 0, 1, -1, 0]
                else
                  [0, 1, 0, 1, 0, -1, -1, 0]
              else
                if i < 190 then
                  [0, -1, 0, 1, 0, -1, -1, 0]
                else
                  [0, 1, 0, -1, 0, -1, -1, 0]
            else
              if i < 193 then
                if i < 192 then
                  [0, -1, 0, -1, 0, -1, -1, 0]
                else
                  [0, 1, 0, 1, 1, 0, 0, 1]
              else
                if i < 194 then
                  [0, -1, 0, 1, 1, 0, 0, 1]
                else
                  [0, 1, 0, -1, 1, 0, 0, 1]
        else
          if i < 202 then
            if i < 198 then
              if i < 196 then
                [0, -1, 0, -1, 1, 0, 0, 1]
              else
                if i < 197 then
                  [0, 1, 0, 1, -1, 0, 0, 1]
                else
                  [0, -1, 0, 1, -1, 0, 0, 1]
            else
              if i < 200 then
                if i < 199 then
                  [0, 1, 0, -1, -1, 0, 0, 1]
                else
                  [0, -1, 0, -1, -1, 0, 0, 1]
              else
                if i < 201 then
                  [0, 1, 0, 1, 1, 0, 0, -1]
                else
                  [0, -1, 0, 1, 1, 0, 0, -1]
          else
            if i < 206 then
              if i < 204 then
                if i < 203 then
                  [0, 1, 0, -1, 1, 0, 0, -1]
                else
                  [0, -1, 0, -1, 1, 0, 0, -1]
              else
                if i < 205 then
                  [0, 1, 0, 1, -1, 0, 0, -1]
                else
                  [0, -1, 0, 1, -1, 0, 0, -1]
            else
              if i < 208 then
                if i < 207 then
                  [0, 1, 0, -1, -1, 0, 0, -1]
                else
                  [0, -1, 0, -1, -1, 0, 0, -1]
              else
                if i < 209 then
                  [0, 1, 1, 0, 0, 1, 0, 1]
                else
                  [0, -1, 1, 0, 0, 1, 0, 1]
      else
        if i < 225 then
          if i < 217 then
            if i < 213 then
              if i < 211 then
                [0, 1, -1, 0, 0, 1, 0, 1]
              else
                if i < 212 then
                  [0, -1, -1, 0, 0, 1, 0, 1]
                else
                  [0, 1, 1, 0, 0, -1, 0, 1]
            else
              if i < 215 then
                if i < 214 then
                  [0, -1, 1, 0, 0, -1, 0, 1]
                else
                  [0, 1, -1, 0, 0, -1, 0, 1]
              else
                if i < 216 then
                  [0, -1, -1, 0, 0, -1, 0, 1]
                else
                  [0, 1, 1, 0, 0, 1, 0, -1]
          else
            if i < 221 then
              if i < 219 then
                if i < 218 then
                  [0, -1, 1, 0, 0, 1, 0, -1]
                else
                  [0, 1, -1, 0, 0, 1, 0, -1]
              else
                if i < 220 then
                  [0, -1, -1, 0, 0, 1, 0, -1]
                else
                  [0, 1, 1, 0, 0, -1, 0, -1]
            else
              if i < 223 then
                if i < 222 then
                  [0, -1, 1, 0, 0, -1, 0, -1]
                else
                  [0, 1, -1, 0, 0, -1, 0, -1]
              else
                if i < 224 then
                  [0, -1, -1, 0, 0, -1, 0, -1]
                else
                  [0, 1, 1, 0, 1, 0, 1, 0]
        else
          if i < 232 then
            if i < 228 then
              if i < 226 then
                [0, -1, 1, 0, 1, 0, 1, 0]
              else
                if i < 227 then
                  [0, 1, -1, 0, 1, 0, 1, 0]
                else
                  [0, -1, -1, 0, 1, 0, 1, 0]
            else
              if i < 230 then
                if i < 229 then
                  [0, 1, 1, 0, -1, 0, 1, 0]
                else
                  [0, -1, 1, 0, -1, 0, 1, 0]
              else
                if i < 231 then
                  [0, 1, -1, 0, -1, 0, 1, 0]
                else
                  [0, -1, -1, 0, -1, 0, 1, 0]
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  [0, 1, 1, 0, 1, 0, -1, 0]
                else
                  [0, -1, 1, 0, 1, 0, -1, 0]
              else
                if i < 235 then
                  [0, 1, -1, 0, 1, 0, -1, 0]
                else
                  [0, -1, -1, 0, 1, 0, -1, 0]
            else
              if i < 238 then
                if i < 237 then
                  [0, 1, 1, 0, -1, 0, -1, 0]
                else
                  [0, -1, 1, 0, -1, 0, -1, 0]
              else
                if i < 239 then
                  [0, 1, -1, 0, -1, 0, -1, 0]
                else
                  [0, -1, -1, 0, -1, 0, -1, 0]

/-- The doubled coordinates of the unit octavians, in their numbering. -/
def dRows : List (List ℤ) := (List.range 240).map dRow

/-- The doubled coordinate `2u_c` of the unit octavian numbered `i`. -/
def dt (i c : ℕ) : ℤ := (dRow i).getD c 0

/-- The doubled coordinate `k` of the octonion product of the unit octavians with the doubled
coordinates `rx` and `ry`, times `2`. -/
def prodCoord (rx ry : List ℤ) (k : ℕ) : ℤ :=
  cdSign 3 0 (0 ^^^ k) * rx.getD 0 0 * ry.getD (0 ^^^ k) 0 +
  cdSign 3 1 (1 ^^^ k) * rx.getD 1 0 * ry.getD (1 ^^^ k) 0 +
  cdSign 3 2 (2 ^^^ k) * rx.getD 2 0 * ry.getD (2 ^^^ k) 0 +
  cdSign 3 3 (3 ^^^ k) * rx.getD 3 0 * ry.getD (3 ^^^ k) 0 +
  cdSign 3 4 (4 ^^^ k) * rx.getD 4 0 * ry.getD (4 ^^^ k) 0 +
  cdSign 3 5 (5 ^^^ k) * rx.getD 5 0 * ry.getD (5 ^^^ k) 0 +
  cdSign 3 6 (6 ^^^ k) * rx.getD 6 0 * ry.getD (6 ^^^ k) 0 +
  cdSign 3 7 (7 ^^^ k) * rx.getD 7 0 * ry.getD (7 ^^^ k) 0

/-- The check that the octonion product of the unit octavians `x` and `y`, in doubled coordinates,
is twice the doubled coordinates of their product in the loop, for `x ∈ [lo, lo + len)` and every
`y`. -/
def mulCheck (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x =>
    (List.range 240).all fun y =>
      (List.range 8).all fun k =>
        prodCoord (dRow x) (dRow y) k ==
          2 * dt (OctavianUnitLoop.mulTable.get (Fin.ofNat 240 x) (Fin.ofNat 240 y)).val k

/-- The check that distinct unit octavians have distinct doubled coordinates, for `x ∈ [lo, lo + len)`. -/
def injCheck (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x =>
    (List.range 240).all fun y =>
      x == y || (List.range 8).any fun c => dt x c != dt y c


/-- The products of the unit octavians numbered `0, …, 7`. -/
theorem mulCheck_0 : mulCheck 0 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `8, …, 15`. -/
theorem mulCheck_1 : mulCheck 8 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `16, …, 23`. -/
theorem mulCheck_2 : mulCheck 16 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `24, …, 31`. -/
theorem mulCheck_3 : mulCheck 24 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `32, …, 39`. -/
theorem mulCheck_4 : mulCheck 32 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `40, …, 47`. -/
theorem mulCheck_5 : mulCheck 40 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `48, …, 55`. -/
theorem mulCheck_6 : mulCheck 48 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `56, …, 63`. -/
theorem mulCheck_7 : mulCheck 56 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `64, …, 71`. -/
theorem mulCheck_8 : mulCheck 64 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `72, …, 79`. -/
theorem mulCheck_9 : mulCheck 72 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `80, …, 87`. -/
theorem mulCheck_10 : mulCheck 80 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `88, …, 95`. -/
theorem mulCheck_11 : mulCheck 88 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `96, …, 103`. -/
theorem mulCheck_12 : mulCheck 96 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `104, …, 111`. -/
theorem mulCheck_13 : mulCheck 104 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `112, …, 119`. -/
theorem mulCheck_14 : mulCheck 112 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `120, …, 127`. -/
theorem mulCheck_15 : mulCheck 120 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `128, …, 135`. -/
theorem mulCheck_16 : mulCheck 128 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `136, …, 143`. -/
theorem mulCheck_17 : mulCheck 136 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `144, …, 151`. -/
theorem mulCheck_18 : mulCheck 144 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `152, …, 159`. -/
theorem mulCheck_19 : mulCheck 152 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `160, …, 167`. -/
theorem mulCheck_20 : mulCheck 160 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `168, …, 175`. -/
theorem mulCheck_21 : mulCheck 168 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `176, …, 183`. -/
theorem mulCheck_22 : mulCheck 176 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `184, …, 191`. -/
theorem mulCheck_23 : mulCheck 184 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `192, …, 199`. -/
theorem mulCheck_24 : mulCheck 192 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `200, …, 207`. -/
theorem mulCheck_25 : mulCheck 200 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `208, …, 215`. -/
theorem mulCheck_26 : mulCheck 208 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `216, …, 223`. -/
theorem mulCheck_27 : mulCheck 216 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `224, …, 231`. -/
theorem mulCheck_28 : mulCheck 224 8 = true := by
  decide +kernel

/-- The products of the unit octavians numbered `232, …, 239`. -/
theorem mulCheck_29 : mulCheck 232 8 = true := by
  decide +kernel

/-- The unit octavians numbered `0, …, 39` have distinct coordinates. -/
theorem injCheck_0 : injCheck 0 40 = true := by
  decide +kernel

/-- The unit octavians numbered `40, …, 79` have distinct coordinates. -/
theorem injCheck_1 : injCheck 40 40 = true := by
  decide +kernel

/-- The unit octavians numbered `80, …, 119` have distinct coordinates. -/
theorem injCheck_2 : injCheck 80 40 = true := by
  decide +kernel

/-- The unit octavians numbered `120, …, 159` have distinct coordinates. -/
theorem injCheck_3 : injCheck 120 40 = true := by
  decide +kernel

/-- The unit octavians numbered `160, …, 199` have distinct coordinates. -/
theorem injCheck_4 : injCheck 160 40 = true := by
  decide +kernel

/-- The unit octavians numbered `200, …, 239` have distinct coordinates. -/
theorem injCheck_5 : injCheck 200 40 = true := by
  decide +kernel

theorem mulCheck_all (x : ℕ) (hx : x < 240) : mulCheck (8 * (x / 8)) 8 = true := by
  have h : x / 8 < 30 := by omega
  interval_cases hk : x / 8
  exacts [mulCheck_0, mulCheck_1, mulCheck_2, mulCheck_3, mulCheck_4, mulCheck_5, mulCheck_6,
    mulCheck_7, mulCheck_8, mulCheck_9, mulCheck_10, mulCheck_11, mulCheck_12, mulCheck_13,
    mulCheck_14, mulCheck_15, mulCheck_16, mulCheck_17, mulCheck_18, mulCheck_19, mulCheck_20,
    mulCheck_21, mulCheck_22, mulCheck_23, mulCheck_24, mulCheck_25, mulCheck_26, mulCheck_27,
    mulCheck_28, mulCheck_29]

theorem injCheck_all (x : ℕ) (hx : x < 240) : injCheck (40 * (x / 40)) 40 = true := by
  have h : x / 40 < 6 := by omega
  interval_cases hk : x / 40
  exacts [injCheck_0, injCheck_1, injCheck_2, injCheck_3, injCheck_4, injCheck_5]

/-- For unit octavians `x, y` and `k < 8`, the octonion product in doubled coordinates is twice the
doubled coordinates of the loop product `xy`. -/
theorem prodCoord_eq (x y : Fin 240) (k : ℕ) (hk : k < 8) :
    prodCoord (dRow x) (dRow y) k = 2 * dt (OctavianUnitLoop.mulTable.get x y).val k := by
  have h := mulCheck_all x.val x.isLt
  simp only [mulCheck, List.all_eq_true, List.mem_range'_1, List.mem_range, beq_iff_eq] at h
  have := h x.val ⟨Nat.mul_div_le x.val 8, by omega⟩ y.val y.isLt k hk
  simpa only [Fin.ofNat_val_eq_self] using this

/-- The number of a unit octavian. -/
def idx (x : OctavianUnitLoop) : Fin 240 := x

theorem idx_mul (x y : OctavianUnitLoop) :
    idx (x * y) = OctavianUnitLoop.mulTable.get (idx x) (idx y) := rfl

/-- The unit octavian numbered `x` as an octonion over `ℚ`, with the coordinates `dt x c / 2`. -/
def toOct (x : OctavianUnitLoop) : Octonions ℚ := fun c => (dt (idx x).val c : ℚ) / 2

/-- The coordinates of an octonion product: `(uv)_k = ∑_i s_3(i, i ⊕ k) u_i v_{i ⊕ k}`. -/
theorem oct_mul_apply (u v : Octonions ℚ) (k : Fin (2 ^ 3)) :
    (u * v) k = ∑ i : Fin (2 ^ 3), (cdSign 3 i (i.val ^^^ k.val) : ℚ) * u i *
      v ⟨i.val ^^^ k.val, Nat.xor_lt_two_pow i.isLt k.isLt⟩ := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single ⟨i.val ^^^ k.val, Nat.xor_lt_two_pow i.isLt k.isLt⟩]
  · simp only [Tensor.cayleyDickson]
    rw [ite_eq_left (by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])]
  · intro j _ hj
    simp only [Tensor.cayleyDickson]
    rw [ite_eq_right, zero_mul, zero_mul]
    intro h
    apply hj
    ext
    simp only
    rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · simp

/-- A sum over the indices `0, …, 7` of the octonions, written out. -/
theorem sum_fin_eight (g : ℕ → ℚ) :
    ∑ i : Fin (2 ^ 3), g i.val = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g i)]
  norm_num [Finset.sum_range_succ]

/-- The octonion product of two unit octavians is the unit octavian of their product in the loop. -/
theorem toOct_mul (x y : OctavianUnitLoop) : toOct (x * y) = toOct x * toOct y := by
  refine StructAlg.ext fun k => ?_
  rw [oct_mul_apply]
  let g : ℕ → ℚ := fun j => (cdSign 3 j (j ^^^ k.val) : ℚ) * ((dt (idx x).val j : ℚ) / 2) *
    ((dt (idx y).val (j ^^^ k.val) : ℚ) / 2)
  have hs : (∑ i : Fin (2 ^ 3), (cdSign 3 i (i.val ^^^ k.val) : ℚ) * toOct x i *
      toOct y ⟨i.val ^^^ k.val, Nat.xor_lt_two_pow i.isLt k.isLt⟩) = ∑ i : Fin (2 ^ 3), g i.val :=
    Finset.sum_congr rfl fun i _ => rfl
  rw [hs, sum_fin_eight g]
  have h := prodCoord_eq (idx x) (idx y) k.val k.isLt
  rw [← idx_mul] at h
  have h' : ((prodCoord (dRow (idx x).val) (dRow (idx y).val) k.val : ℤ) : ℚ) =
      2 * (dt (idx (x * y)).val k : ℚ) := by
    rw [h]; push_cast; ring
  change (dt (idx (x * y)).val k.val : ℚ) / 2 = _
  simp only [g, prodCoord, dt] at h' ⊢
  push_cast at h'
  linear_combination (-1 / 4 : ℚ) * h'

/-- Distinct unit octavians are distinct octonions. -/
theorem toOct_injective : Function.Injective toOct := by
  intro x y hxy
  have hc : ∀ c : ℕ, c < 8 → dt (idx x).val c = dt (idx y).val c := fun c hc => by
    have := congrFun hxy ⟨c, by norm_num; omega⟩
    simp only [toOct] at this
    have h2 : ((dt (idx x).val c : ℤ) : ℚ) = (dt (idx y).val c : ℚ) := by linarith
    exact_mod_cast h2
  have h := injCheck_all (idx x).val (idx x).isLt
  simp only [injCheck, List.all_eq_true, List.mem_range'_1, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true, bne_iff_ne] at h
  rcases h (idx x).val ⟨Nat.mul_div_le _ 40, by omega⟩ (idx y).val (idx y).isLt with
    h | ⟨c, hc8, hne⟩
  · exact Fin.ext h
  · exact absurd (hc c hc8) hne

/-- The loop of unit octavians is a Moufang loop: `toOct` is an injective homomorphism into the
octonions over `ℚ`, which are alternative and so satisfy the Moufang identity. -/
theorem isMoufangLoop : IsMoufangLoop OctavianUnitLoop := by
  refine ⟨fun x y z => toOct_injective ?_⟩
  simp only [toOct_mul]
  exact moufang_of_isAlternative (Catalogue.Octonions.isAlternative ℚ) _ _ _

end Catalogue.Properties.Octavian
