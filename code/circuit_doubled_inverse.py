"""Use four-dimensional intermediate products for the inverses of two group algebras.

The generic point is only used for the nonzero conditions. The identities
between blocks are polynomial equalities over the original coefficient field.
"""


def stages(program, line_text, wrap):
    wires = {line.name: line for line in program.lines}
    if set(wires) != {f"w{i}" for i in range(102)} or program.inputs != [[f"a{i}" for i in range(8)]]:
        raise ValueError("the two successive norm steps need the direct binary group circuit")

    def block(lo, hi):
        return [wrap(f"  let w{i} := {line_text(wires[f'w{i}'], [], 'F')}", 6) for i in range(lo, hi)]

    x = [f"  let a{i} := x {i}" for i in range(8)]
    t = [f"  let w{12+5*i} := t {i}" for i in range(4)]
    y = [f"  let w{43+3*i} := y {i}" for i in range(4)]
    # The four-dimensional cofactor only needs w34 and w37 from the inner norm.
    return [
        "private def halfNorm (F : Type*) [Field F] (x : Fin 8 → F) : Fin 4 → F :=",
        *x, *block(0, 28), "  ![w12, w17, w22, w27]", "",
        "private def innerNorm (F : Type*) [Field F] (t : Fin 4 → F) : F :=",
        *t, *block(28, 41), "  w40", "",
        "private def cofactors (F : Type*) [Field F] (t : Fin 4 → F) : Fin 4 → F :=",
        *t, *block(28, 38), *block(41, 53), "  ![w43, w46, w49, w52]", "",
        "private def extendCofactors (F : Type*) [Field F] (x : Fin 8 → F) (y : Fin 4 → F) : Fin 8 → F :=",
        *x, *y, *block(53, 93), "  ![w57, w62, w67, w72, -w77, -w82, -w87, -w92]", "",
        "private def characters (F : Type*) [Field F] (u : Fin 4 → F) : Fin 4 → F :=",
        "  ![u 0 + u 1 + u 2 + u 3, u 0 - u 1 + u 2 - u 3,",
        "    u 0 + u 1 - u 2 - u 3, u 0 - u 1 - u 2 + u 3]", "",
        "private theorem factor_inner (F : Type*) [Field F] (t : Fin 4 → F) :",
        "    innerNorm F t = characters F t 0 * characters F t 1 *",
        "      characters F t 2 * characters F t 3 := by",
        "  simp [innerNorm, characters]",
        "  ring", "",
    ]


def factor(ring, x, polys, wrap):
    if len(polys) != 8:
        raise ValueError("the binary group of order eight has eight linear factors")
    steps = [f"    change innerNorm {ring} (halfNorm {ring} {x}) = _"]
    for i in range(4):
        steps += [
            f"    have e{i} : characters {ring} (halfNorm {ring} {x}) {i} =",
            wrap(f"        ({polys[i]}) * ({polys[i + 4]}) := by", 10),
            "      simp [halfNorm, characters]",
            "      ring",
        ]
    return [*steps, "    rw [factor_inner, e0, e1, e2, e3]", "    ac_rfl"]


def product():
    return """private def innerMul (F : Type*) [Field F] (u v : Fin 4 → F) : Fin 4 → F :=
  ![u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3,
    u 1 * v 0 + u 0 * v 1 - u 3 * v 2 - u 2 * v 3,
    u 2 * v 0 + u 3 * v 1 - u 0 * v 2 - u 1 * v 3,
    u 3 * v 0 + u 2 * v 1 - u 1 * v 2 - u 0 * v 3]

private theorem inner_eq (F : Type*) [Field F] (u : Fin 4 → F) :
    innerMul F u (cofactors F u) = ![innerNorm F u, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [innerMul, cofactors, innerNorm] <;> ring

private theorem lift_eq (F : Type*) [Field F] (x : Fin 8 → F) (v : Fin 4 → F) (o : Fin 8) :
    (∑ i, ∑ j, (if W i j = o then (1 : F) else 0) * x i * extendCofactors F x v j) =
      ![innerMul F (halfNorm F x) v 0, innerMul F (halfNorm F x) v 1,
        innerMul F (halfNorm F x) v 2, innerMul F (halfNorm F x) v 3, 0, 0, 0, 0] o := by
  fin_cases o
  all_goals simp +decide [W, Fin.sum_univ_succ, extendCofactors, innerMul, halfNorm]
  all_goals ring

private def numerators (F : Type*) [Field F] (x : Fin 8 → F) :=
  extendCofactors F x (cofactors F (halfNorm F x))

private theorem output_eq (F : Type*) [Field F] (x : Fin 8 → F) (j : Fin 8) :
    program F x j = numerators F x j * (1 / divisors F x 0) := by
  fin_cases j <;> first | rfl | exact (neg_mul _ _).symm

private theorem product_eq (F : Type*) [Field F] (x : Fin 8 → F) (o : Fin 8) :
    (∑ i, ∑ j, (if W i j = o then (1 : F) else 0) * x i * numerators F x j) =
      ![divisors F x 0, 0, 0, 0, 0, 0, 0, 0] o := by
  unfold numerators
  rw [lift_eq, inner_eq]
  rfl

""".splitlines()


def quaternion_lemmas():
    """Separate the quotient by the central involution from the quaternion residual."""
    return """private def pairSum (F : Type*) [Field F] (x : Fin 8 → F) : Fin 4 → F :=
  ![x 0 + x 4, x 1 + x 5, x 2 + x 6, x 3 + x 7]

private def pairDiff (F : Type*) [Field F] (x : Fin 8 → F) : Fin 4 → F :=
  ![x 0 - x 4, x 1 - x 5, x 2 - x 6, x 3 - x 7]

private def delta (F : Type*) [Field F] (s : Fin 4 → F) : F :=
  let p := s 0 * s 0 + s 1 * s 1 - s 2 * s 2 - s 3 * s 3
  let q := 2 * (s 0 * s 1) - 2 * (s 2 * s 3)
  p * p - q * q

private def normSq (F : Type*) [Field F] (d : Fin 4 → F) : F :=
  d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3

private def solveSum (F : Type*) [Field F] (s : Fin 4 → F) (u : F) : Fin 4 → F :=
  let p := s 0 * s 0 + s 1 * s 1 - s 2 * s 2 - s 3 * s 3
  let q := 2 * (s 0 * s 1) - 2 * (s 2 * s 3)
  ![s 0 * (p * u) - s 1 * (q * u), s 1 * (p * u) - s 0 * (q * u),
    -(s 2 * (p * u)) + s 3 * (q * u), -(s 3 * (p * u)) + s 2 * (q * u)]

private def klein (F : Type*) [Field F] (s w : Fin 4 → F) : Fin 4 → F :=
  ![s 0 * w 0 + s 1 * w 1 + s 2 * w 2 + s 3 * w 3,
    s 1 * w 0 + s 0 * w 1 + s 3 * w 2 + s 2 * w 3,
    s 2 * w 0 + s 3 * w 1 + s 0 * w 2 + s 1 * w 3,
    s 3 * w 0 + s 2 * w 1 + s 1 * w 2 + s 0 * w 3]

private theorem quotient_eq (F : Type*) [Field F] (s : Fin 4 → F) (u : F) :
    klein F s (solveSum F s u) = ![delta F s * u, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [klein, solveSum, delta] <;> ring

private def residual (F : Type*) [Field F] (x : Fin 8 → F) (w : Fin 4 → F) : Fin 4 → F :=
  ![x 1 * w 1 + x 2 * w 2 + x 3 * w 3 + x 4 * w 0,
    x 3 * w 2 + x 4 * w 1 + x 5 * w 0 + x 6 * w 3,
    x 1 * w 3 + x 4 * w 2 + x 6 * w 0 + x 7 * w 1,
    x 2 * w 1 + x 4 * w 3 + x 5 * w 2 + x 7 * w 0]

private def adjust (F : Type*) [Field F] (d h : Fin 4 → F) (v : F) : Fin 4 → F :=
  ![(-(d 0 * h 0) - d 1 * h 1 - d 2 * h 2 - d 3 * h 3) * v,
    (-(d 0 * h 1) + d 1 * h 0 + d 2 * h 3 - d 3 * h 2) * v,
    (-(d 0 * h 2) + d 2 * h 0 + d 3 * h 1 - d 1 * h 3) * v,
    (-(d 0 * h 3) + d 1 * h 2 + d 3 * h 0 - d 2 * h 1) * v]

private def twist (F : Type*) [Field F] (d r : Fin 4 → F) : Fin 4 → F :=
  ![d 0 * r 0 - d 1 * r 1 - d 2 * r 2 - d 3 * r 3,
    d 0 * r 1 + d 1 * r 0 + d 2 * r 3 - d 3 * r 2,
    d 0 * r 2 + d 2 * r 0 + d 3 * r 1 - d 1 * r 3,
    d 0 * r 3 + d 3 * r 0 + d 1 * r 2 - d 2 * r 1]

private theorem adjust_eq (F : Type*) [Field F] (d h : Fin 4 → F) (v : F) (hv : normSq F d * v = 1) :
    h + twist F d (adjust F d h v) = 0 := by
  funext i
  have e : twist F d (adjust F d h v) i = -(normSq F d * v) * h i := by
    fin_cases i <;> simp [twist, normSq, adjust] <;> ring
  simp [e, hv]

private def combinePair (F : Type*) [Field F] (w r : Fin 4 → F) : Fin 8 → F :=
  ![w 0 - r 0, w 1 - r 1, w 2 - r 2, w 3 - r 3, r 0, r 1, r 2, r 3]

private theorem pair_product (F : Type*) [Field F] (x : Fin 8 → F) (w r : Fin 4 → F) (o : Fin 8) :
    (∑ i, ∑ j, (if W i j = o then (1 : F) else 0) * x i * combinePair F w r j) =
    combinePair F (klein F (pairSum F x) w)
      (residual F x w + twist F (pairDiff F x) r) o := by
  fin_cases o
  all_goals simp +decide [W, Fin.sum_univ_succ, combinePair, klein, pairSum, residual, twist, pairDiff]
  all_goals ring

-- `simp` alone closes the identities below when the circuit computes the solution's own expressions,
-- which leaves `ring` nothing to close; otherwise one goal remains for `ring`; and not every
-- coordinate needs every `simp` argument
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
private theorem completed (F : Type*) [Field F] (x : Fin 8 → F)
    (hd : ∀ j, divisors F x j ≠ 0) (o : Fin 8) :
    (∑ i, ∑ j, (if W i j = o then (1 : F) else 0) * x i * program F x j) =
      ![1, 0, 0, 0, 0, 0, 0, 0] o := by
  let s := pairSum F x
  let d := pairDiff F x
  let u := 1 / divisors F x 0
  let v := 1 / divisors F x 1
  let w := solveSum F s u
  -- a circuit may compute the determinant of the Klein group matrix in another form, such as the
  -- product of its characters, so the divisor equals `delta` only as a polynomial identity
  have hdelta : divisors F x 0 = delta F s := by
    simp only [divisors, delta, s, pairSum, Matrix.cons_val, Fin.isValue] <;> ring
  have hu : delta F s * u = 1 := by
    rw [← hdelta]
    change divisors F x 0 * (1 / divisors F x 0) = 1
    rw [one_div, mul_inv_cancel₀ (hd 0)]
  have hv : normSq F d * v = 1 := by
    change divisors F x 1 * (1 / divisors F x 1) = 1
    rw [one_div, mul_inv_cancel₀ (hd 1)]
  -- likewise the coordinates of the program equal those of the solution as polynomial identities,
  -- in which the two reciprocals stay atoms
  have hu0 : (1 : F) / divisors F x 0 = u := rfl
  have hv0 : (1 : F) / divisors F x 1 = v := rfl
  simp only [divisors, Matrix.cons_val, Fin.isValue] at hu0 hv0
  have hp : program F x = combinePair F w (adjust F d (residual F x w) v) := by
    funext j
    fin_cases j <;>
      simp only [program, combinePair, w, s, d, solveSum, adjust, residual, pairDiff, pairSum,
        Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hu0, hv0] <;> ring
  have hq : klein F s w = ![1, 0, 0, 0] := by rw [show w = solveSum F s u from rfl, quotient_eq, hu]
  simp only [hp]
  rw [pair_product, adjust_eq F d _ v hv, hq]
  simp [combinePair]

""".splitlines()


def quaternion_proof(ring):
    return f"""  let B : Module.Basis (Fin 8) {ring} _ := QuaternionGroupAlgebra.basis {ring}
  have hT (i j k : Fin 8) : structureTensor B i j k = if W i j = k then 1 else 0 :=
    structure_table {ring} i j k
  have he : ∀ o : Fin 8, B.repr 1 o = ![1, 0, 0, 0, 0, 0, 0, 0] o :=
    repr_one_eq B _ (by
      intro j o
      fin_cases j <;> fin_cases o <;> simp +decide [Fin.sum_univ_succ, hT, W])
  have hn := nonvanishing {ring}
  have hd := divisors_ne_zero (RatFun 8 {ring}) (vars 8 {ring})
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  have key : inverseRational B = program (RatFun 8 {ring}) (vars 8 {ring}) := by
    refine inverseRational_eq_of_mul B _ fun o => ?_
    simp only [he, hT, apply_ite, map_zero, map_one]
    rw [completed _ _ hd]
    fin_cases o <;> simp
  exact (congrFun key k).symm""".splitlines()

