import Catalogue.Su3LieAlgebra
import Circuits.Support.General
import Circuits.Support.Algebraic

/-! The circuit C012683 computes Lie bracket of su(3). The definition `program` transcribes
`circuits/su3-lie-bracket-50-products/su3-lie-bracket-50-products.txt` in the order of its
assignments, and the theorem `correct` compares the resulting coordinates with the catalogue map. -/

namespace Circuits.C012683

open Catalogue

/-- The real program with each algebraic constant written as its trigonometric value. -/
noncomputable def program (x : Fin 8 → ℝ) (y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let x1 := x 0
  let x2 := x 1
  let x3 := x 2
  let x4 := x 3
  let x5 := x 4
  let x6 := x 5
  let x7 := x 6
  let x8 := x 7
  let y1 := y 0
  let y2 := y 1
  let y3 := y 2
  let y4 := y 3
  let y5 := y 4
  let y6 := y 5
  let y7 := y 6
  let y8 := y 7
  let t : ℝ := Real.cos (Real.pi / 6)
  let p12 := x1 * y2
  let p21 := x2 * y1
  let d12 := p12 - p21
  let p13 := x1 * y3
  let p31 := x3 * y1
  let d13 := p13 - p31
  let p14 := x1 * y4
  let p41 := x4 * y1
  let d14 := p14 - p41
  let p15 := x1 * y5
  let p51 := x5 * y1
  let d15 := p15 - p51
  let p16 := x1 * y6
  let p61 := x6 * y1
  let d16 := p16 - p61
  let p17 := x1 * y7
  let p71 := x7 * y1
  let d17 := p17 - p71
  let p23 := x2 * y3
  let p32 := x3 * y2
  let d23 := p23 - p32
  let p24 := x2 * y4
  let p42 := x4 * y2
  let d24 := p24 - p42
  let p25 := x2 * y5
  let p52 := x5 * y2
  let d25 := p25 - p52
  let p26 := x2 * y6
  let p62 := x6 * y2
  let d26 := p26 - p62
  let p27 := x2 * y7
  let p72 := x7 * y2
  let d27 := p27 - p72
  let p34 := x3 * y4
  let p43 := x4 * y3
  let d34 := p34 - p43
  let p35 := x3 * y5
  let p53 := x5 * y3
  let d35 := p35 - p53
  let p36 := x3 * y6
  let p63 := x6 * y3
  let d36 := p36 - p63
  let p37 := x3 * y7
  let p73 := x7 * y3
  let d37 := p37 - p73
  let p45 := x4 * y5
  let p54 := x5 * y4
  let d45 := p45 - p54
  let p46 := x4 * y6
  let p64 := x6 * y4
  let d46 := p46 - p64
  let p47 := x4 * y7
  let p74 := x7 * y4
  let d47 := p47 - p74
  let p48 := x4 * y8
  let p84 := x8 * y4
  let d48 := p48 - p84
  let p56 := x5 * y6
  let p65 := x6 * y5
  let d56 := p56 - p65
  let p57 := x5 * y7
  let p75 := x7 * y5
  let d57 := p57 - p75
  let p58 := x5 * y8
  let p85 := x8 * y5
  let d58 := p58 - p85
  let p67 := x6 * y7
  let p76 := x7 * y6
  let d67 := p67 - p76
  let p68 := x6 * y8
  let p86 := x8 * y6
  let d68 := p68 - p86
  let p78 := x7 * y8
  let p87 := x8 * y7
  let d78 := p78 - p87
  let m1 := d47 - d56
  let z1 := m1 / 2 + d23
  let m2 := d57 + d46
  let z2 := m2 / 2 - d13
  let m3 := d45 - d67
  let z3 := m3 / 2 + d12
  let m4 := d35 + d26 + d17
  let r4 := t * d58
  let z4 := r4 - m4 / 2
  let m5 := d34 + d16 - d27
  let r5 := t * d48
  let z5 := m5 / 2 - r5
  let m6 := d37 + d24 - d15
  let r6 := t * d78
  let z6 := r6 + m6 / 2
  let m7 := d25 + d14 - d36
  let r7 := t * d68
  let z7 := m7 / 2 - r7
  let n8 := d67 + d45
  let z8 := t * n8
  ![z1, z2, z3, z4, z5, z6, z7, z8]

set_option maxHeartbeats 4000000 in
/-- The bracket is expressed in the ordered basis of Gell-Mann generators. -/
theorem correct (x y : Fin 8 → ℝ) (k : Fin 8) :
    program x y k = Su3LieAlgebra.basis.repr (su3LieBracket
      (∑ i, x i • Su3LieAlgebra.basis i) (∑ i, y i • Su3LieAlgebra.basis i)) k := by
  simp only [Su3LieAlgebra.basis, su3LieBracket, structAlg_sum_smul_basis,
    LinearMap.mul_apply', StructAlg.basis_repr, StructAlg.mul_apply,
    structAlg_equivFun_symm_apply_apply]
  fin_cases k
  all_goals simp [program, Fin.sum_univ_succ, Su3LieAlgebra.tensor_eq,
    Su3LieAlgebra.tensorZ_eq_table, Su3LieAlgebra.table, Su3LieAlgebra.toReal,
    Zsqrtd.lift_apply_apply, Real.cos_pi_div_six]
  all_goals ring

end Circuits.C012683
