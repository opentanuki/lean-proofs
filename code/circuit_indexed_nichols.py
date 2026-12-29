"""Indexed transcriptions for the signed product table of the tetrahedral Nichols algebra."""

import ast


WEIGHT = """private def weight (R : Type*) [Field R] (i j k : Fin 72) : R :=
  let row := (signedRows.getD i.val []).getD j.val []
  let entries := (List.range (row.length / 3)).map fun t => (row.drop (3 * t)).take 3
  (((entries.filter fun t => t.head? = some (k : ℕ)).map fun t =>
    (-1 : R) ^ t.getD 1 0 * (t.getD 2 0 : R))).sum"""
BODIES = {
    "Multiplication": """def program (R : Type*) [Field R] (x y : Fin 72 → R) : Fin 72 → R :=
  fun k => ∑ i, ∑ j, weight R i j k * x i * y j""",
    "Commutator": """def program (R : Type*) [Field R] (x y : Fin 72 → R) : Fin 72 → R :=
  fun k => ∑ i, ∑ j, (weight R i j k - weight R j i k) * x i * y j""",
    "Squaring": """def program (R : Type*) [Field R] (x : Fin 72 → R) : Fin 72 → R :=
  fun k => ∑ i, ∑ j, ((if i ≤ j then weight R i j k else 0) +
    (if i < j then weight R j i k else 0)) * x i * x j""",
}


def table_lines(root):
    source = (root / "definitions/Catalogue/TetrahedralNicholsAlgebra.lean").read_text(encoding="utf-8")
    literal = source.split("def table : List (List (List ℕ)) :=", 1)[1].split("/--", 1)[0].strip()
    data = ast.literal_eval(literal)
    if len(data) != 72 or any(len(row) != 72 for row in data):
        raise ValueError("unexpected Nichols table dimensions")
    return [
        "set_option maxHeartbeats 4000000 in",
        "/-- Signed destination lists of the product gates. Each triple gives an output index,",
        "the exponent of the sign, and the absolute value of its coefficient. -/",
        "private def signedRows : List (List (List ℕ)) :=",
        "  [" + ",\n   ".join(map(repr, data)) + "]", "",
        WEIGHT, "",
        "set_option maxHeartbeats 2000000 in",
        "private theorem tableAgreement : signedRows = TetrahedralNicholsAlgebra.table := rfl", "",
        "private theorem weight_eq (R : Type*) [Field R] (i j k : Fin 72) :",
        "    weight R i j k = TetrahedralNicholsAlgebra.tensor R i j k := by",
        "  unfold weight",
        "  rw [tableAgreement]",
        "  rfl", "",
    ]


def transcription(inst, root):
    if not inst.name.startswith("tetrahedralNichols"):
        return None
    op = inst.name.removeprefix("tetrahedralNichols")
    if op == "Comultiplication":
        return coproduct(root)
    if op not in BODIES:
        return None
    c = inst.circuit
    if c.ring != "R" or c.primes or c.domain or c.program.constants or c.program.field:
        return None
    lines = [*table_lines(root),
             "/-- Route each nonzero product to the coordinates in the table and collect equal terms. -/",
             BODIES[op]]
    proof = []
    if op == "Squaring":
        proof += ["  rw [tetrahedralNicholsSquaring]", "  erw [eval_diagonalPolynomial_sum]"]
    proof += [
        "  simp only [program, weight_eq, " + ("" if op == "Squaring" else inst.name + ", ") +
        "TetrahedralNicholsAlgebra.basis,",
        "    LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.flip_apply,",
        "    structAlg_sum_smul_basis, StructAlg.basis_repr, StructAlg.sub_apply,",
        "    StructAlg.mul_apply, structAlg_equivFun_symm_apply_apply]",
    ]
    if op == "Commutator":
        proof += """  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_right_comm _ _ _""".splitlines()
    if op == "Squaring":
        proof += """  simp only [add_mul, Finset.sum_add_distrib]
  have h : (∑ i, ∑ j, (if i < j then TetrahedralNicholsAlgebra.tensor R j i k else 0) *
      x i * x j) = ∑ i, ∑ j, (if j < i then TetrahedralNicholsAlgebra.tensor R i j k else 0) *
      x j * x i := Finset.sum_comm
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases le_or_gt i j with hij | hij
  · simp [hij, not_lt.mpr hij]
  · simp [hij, not_le.mpr hij, mul_right_comm]""".splitlines()
    return lines, proof


def inverse_lines(root):
    return [*table_lines(root), """private def degree (u : ℕ) : ℕ :=
  u / 24 + u / 12 % 2 + u / 6 % 2 + 2 * (u / 2 % 3) + u % 2

private def stage (R : Type*) [Field R] (x : Fin 72 → R) : ℕ → Vector R 72
  | 0 => Vector.replicate 72 0
  | n + 1 =>
    let u := stage R x n
    Vector.ofFn fun k =>
      if degree k.val = n then
        ((if k = 0 then 1 else 0) - ∑ i, ∑ j : Fin 72,
          if degree j.val < degree k.val then weight R i j k * x i * u[j.val] else 0) / x 0
      else u[k.val]

/-- Solve in increasing degree. Each stage fills one homogeneous part of the output. -/
def program (R : Type*) [Field R] (x : Fin 72 → R) : Fin 72 → R :=
  fun k => (stage R x 10)[k.val]""", "",
            """private theorem stable (R : Type*) [Field R] (x : Fin 72 → R) (k : Fin 72)
    {m n : ℕ} (hk : degree k.val < m) (hm : m ≤ n) :
    (stage R x n)[k.val] = (stage R x m)[k.val] := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hne : degree k.val ≠ n := by omega
    rw [stage]
    simp only [Vector.getElem_ofFn, hne, ↓reduceIte]
    exact ih

private theorem recurrence (R : Type*) [Field R] (x : Fin 72 → R) (k : Fin 72) :
    program R x k = ((if k = 0 then 1 else 0) - ∑ i, ∑ j : Fin 72,
      if degree j.val < degree k.val then weight R i j k * x i * program R x j else 0) / x 0 := by
  have hi : ∀ i : Fin 72, degree i.val < 10 := by decide +kernel
  have hp (j : Fin 72) (hj : degree j.val < degree k.val) :
      (stage R x (degree k.val))[j.val] = program R x j :=
    (stable R x j hj (Nat.le_of_lt (hi k))).symm
  have hw (i j : Fin 72) :
      (if degree j.val < degree k.val then
        weight R i j k * x i * (stage R x (degree k.val))[j.val] else 0) =
      (if degree j.val < degree k.val then weight R i j k * x i * program R x j else 0) := by
    by_cases hj : degree j.val < degree k.val
    · rw [ite_eq_left hj, ite_eq_left hj, hp j hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
  have hs : program R x k = (stage R x (degree k.val + 1))[k.val] :=
    stable R x k (Nat.lt_succ_self _) (hi k)
  rw [hs, stage]
  simp only [Vector.getElem_ofFn, ↓reduceIte, hw]

private theorem unit_left (R : Type*) [Field R] (j k : Fin 72) :
    TetrahedralNicholsAlgebra.tensor R 0 j k = if j = k then 1 else 0 := by
  have h : ∀ j : Fin 72, TetrahedralNicholsAlgebra.terms 0 j.val = [[j.val, 0, 1]] := by
    decide +kernel
  by_cases he : j.val = k.val <;>
    simp [TetrahedralNicholsAlgebra.tensor, h, List.getD, Fin.ext_iff, he]

private theorem unit_right (R : Type*) [Field R] (i k : Fin 72) :
    TetrahedralNicholsAlgebra.tensor R i 0 k = if i = k then 1 else 0 := by
  have h : ∀ i : Fin 72, TetrahedralNicholsAlgebra.terms i.val 0 = [[i.val, 0, 1]] := by
    decide +kernel
  by_cases he : i.val = k.val <;>
    simp [TetrahedralNicholsAlgebra.tensor, h, List.getD, Fin.ext_iff, he]

set_option maxHeartbeats 8000000 in
private theorem raises : ∀ i j : Fin 72, i = 0 ∨
    ((TetrahedralNicholsAlgebra.terms i.val j.val).all fun t =>
      decide (degree j.val < degree (t.getD 0 0))) = true := by
  decide +kernel

private theorem higher_zero (R : Type*) [Field R] (i j k : Fin 72)
    (hi : i ≠ 0) (hj : ¬degree j.val < degree k.val) :
    TetrahedralNicholsAlgebra.tensor R i j k = 0 := by
  have he : ((TetrahedralNicholsAlgebra.terms i.val j.val).filter fun t =>
      t.head? = some k.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht h
    have hlt := of_decide_eq_true (List.all_eq_true.mp ((raises i j).resolve_left hi) t ht)
    cases t with
    | nil => simp at h
    | cons a tail =>
      have ha : a = k.val := by simpa using h
      exact hj (by simpa [List.getD, ha] using hlt)
  simp [TetrahedralNicholsAlgebra.tensor, he]

private theorem solution (R : Type*) [Field R] (x : Fin 72 → R) (hx : x 0 ≠ 0) (k : Fin 72) :
    (∑ i, ∑ j, TetrahedralNicholsAlgebra.tensor R i j k * x i * program R x j) =
      if k = 0 then 1 else 0 := by
  have h (i j : Fin 72) : TetrahedralNicholsAlgebra.tensor R i j k * x i * program R x j =
      (if j = k then if i = 0 then x 0 * program R x k else 0 else 0) +
      (if degree j.val < degree k.val then weight R i j k * x i * program R x j else 0) := by
    rw [weight_eq]
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = k
      · subst j
        simp [unit_left]
      · simp [unit_left, hj]
    · by_cases hj : degree j.val < degree k.val
      · simp [hi, hj]
      · simp [hi, hj, higher_zero R i j k hi hj]
  have key := congrArg (fun z => x 0 * z) (recurrence R x k)
  simp only [mul_div_cancel₀ _ hx] at key
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [key, sub_add_cancel]

private theorem tensor_map (R : Type*) [Field R] (i j k : Fin 72) :
    algebraMap R (RatFun 72 R) (TetrahedralNicholsAlgebra.tensor R i j k) =
      TetrahedralNicholsAlgebra.tensor (RatFun 72 R) i j k := by
  simp only [TetrahedralNicholsAlgebra.tensor, map_list_sum, List.map_map, Function.comp_def,
    map_mul, map_pow, map_neg, map_one, map_natCast]"""]


def divisors():
    return ["""/-- Each of the 72 coordinates uses one division by the scalar component. -/
def divisors (R : Type*) [Field R] (x : Fin 72 → R) : Fin 72 → R :=
  fun _ => x 0

/-- Every divisor is the first power of the nonvanishing polynomial. -/
theorem divisors_eq (R : Type*) [Field R] (x : Fin 72 → R) :
    divisors R x = fun _ => x 0 := rfl

/-- No divisor vanishes where the scalar coordinate is nonzero. -/
theorem divisors_ne_zero (R : Type*) [Field R] (x : Fin 72 → R) (h : x 0 ≠ 0) (j : Fin 72) :
    divisors R x j ≠ 0 := h""", ""]


def inverse_proof():
    return """  let T := TetrahedralNicholsAlgebra.tensor R
  let e : StructAlg R T := StructAlg.equivFun.symm (fun j => if j = 0 then 1 else 0)
  have he (j : Fin 72) : e j = if j = 0 then 1 else 0 := rfl
  have select (f : Fin 72 → R) (o : Fin 72) :
      (∑ i, if i = o then f i else 0) = f o := by simp
  have hleft (x : StructAlg R T) : e * x = x := by
    apply StructAlg.ext
    intro o
    rw [StructAlg.mul_apply]
    simp [he, T, unit_left, mul_ite, ite_mul]
    exact select (fun i => x i) o
  have hright (x : StructAlg R T) : x * e = x := by
    apply StructAlg.ext
    intro o
    rw [StructAlg.mul_apply]
    simp [he, T, unit_right, mul_ite, ite_mul]
    exact select (fun i => x i) o
  have hunital : _root_.IsUnital (StructAlg R T) := ⟨⟨e, fun x => ⟨hleft x, hright x⟩⟩⟩
  have hm : (StructAlg.genericMulMatrix T).mulVec (program (RatFun 72 R) (vars 72 R)) =
      fun o => algebraMap R _ (StructAlg.identityCoords T o) := by
    funext o
    rw [StructAlg.identityCoords_eq e hleft hright]
    simp only [StructAlg.genericMulMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul,
      StructAlg.equivFun_apply, he, T, tensor_map, apply_ite (algebraMap R (RatFun 72 R)), map_one, map_zero]
    rw [Finset.sum_comm]
    exact solution _ (vars 72 R) (nonvanishing R) o
  have key : tetrahedralNicholsInverse R = program (RatFun 72 R) (vars 72 R) := by
    change StructAlg.unitInverseRational T = _
    rw [StructAlg.unitInverseRational, ← hm, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (StructAlg.det_genericMulMatrix_ne_zero hunital)),
      Matrix.one_mulVec]
  exact (congrFun key k).symm""".splitlines()


def coproduct(root):
    lines = table_lines(root)
    lines[lines.index(WEIGHT)] = WEIGHT.replace("[Field R]", "[CommRing R]")
    lines += ["""private def wireLetter (l : Fin 4) (j : Fin 72) : ℤ :=
  let e := fun (a : Fin 72) => if a = j then (1 : ℤ) else 0
  ![e 12, e 12 + e 24, e 6, e 1] l

private def wireStep (v : Vector ℤ 72) (l : Fin 4) : Vector ℤ 72 :=
  Vector.ofFn fun k => ∑ i : Fin 72, ∑ j, weight ℤ i j k * v[i.val] * wireLetter l j

private def wireWord (w : List (Fin 4)) : Vector ℤ 72 :=
  w.foldl wireStep (Vector.ofFn fun i => if (0 : Fin 72) = i then 1 else 0)

private def splits (i : Fin 72) : List (ℤ × List (Fin 4)) :=
  let n := TetrahedralNicholsAlgebra.exponents i.val
  TetrahedralNicholsAlgebra.expansion n.1 n.2.1 n.2.2.1 n.2.2.2.1 n.2.2.2.2

private def wireCoefficient (i j k : Fin 72) : ℤ :=
  ((splits i).map fun w => w.1 *
    ((TetrahedralNicholsAlgebra.coprodTerms [] w.2).map fun t =>
      t.1 * ((wireWord t.2.1)[j.val] * (wireWord t.2.2)[k.val])).sum).sum

/-- Collect signed occurrences of each input at the output indexed by a pair of basis elements. -/
def program (R : Type*) [Field R] (x : Fin 72 → R) : Fin 5184 → R :=
  fun o =>
    let p := (@finProdFinEquiv 72 72).symm o
    ∑ i, x i * (wireCoefficient i p.1 p.2 : R)""", "",
              """private theorem letter_eq (R : Type*) [Field R] (l : Fin 4) (k : Fin 72) :
    (wireLetter l k : R) = TetrahedralNicholsAlgebra.letter R l k := by
  fin_cases l <;>
    simp [wireLetter, TetrahedralNicholsAlgebra.letter, TetrahedralNicholsAlgebra.basis,
      StructAlg.basis_apply, StructAlg.add_apply, apply_ite Int.cast]

private theorem cast_weight (R : Type*) [Field R] (i j k : Fin 72) :
    (weight ℤ i j k : R) = TetrahedralNicholsAlgebra.tensor R i j k := by
  rw [← weight_eq]
  simp only [weight, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

private theorem words_eq (R : Type*) [Field R] (w : List (Fin 4)) (v : Vector ℤ 72)
    (u : TetrahedralNicholsAlgebra R) (h : ∀ k : Fin 72, (v[k.val] : R) = u k) (k : Fin 72) :
    ((w.foldl wireStep v)[k.val] : R) =
      (w.foldl (fun a l => a * TetrahedralNicholsAlgebra.letter R l) u) k := by
  induction w generalizing v u with
  | nil => exact h k
  | cons l w ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    intro j
    simp only [wireStep, Vector.getElem_ofFn, Int.cast_sum, Int.cast_mul, letter_eq, cast_weight,
      h, StructAlg.mul_apply]

private theorem wireWord_eq (R : Type*) [Field R] (w : List (Fin 4)) (k : Fin 72) :
    ((wireWord w)[k.val] : R) =
      (TetrahedralNicholsAlgebra.basis R).repr (TetrahedralNicholsAlgebra.evalWord R w) k := by
  rw [TetrahedralNicholsAlgebra.basis, StructAlg.basis_repr]
  apply words_eq
  intro j
  simp [TetrahedralNicholsAlgebra.basis, StructAlg.basis_apply, apply_ite Int.cast]"""]
    return lines, """  have hs := (@finProdFinEquiv 72 72).surjective k
  obtain ⟨⟨j, l⟩, rfl⟩ := hs
  let b := TetrahedralNicholsAlgebra.basis R
  let p := (Catalogue.HopfQuiverLocal.tensorSquareBasis b).coord (finProdFinEquiv (j, l))
  have ht (u v : TetrahedralNicholsAlgebra R) :
      p (TensorProduct.tmul R u v) = b.repr u j * b.repr v l :=
    Catalogue.HopfQuiverLocal.tensorSquareBasis_repr_tmul b u v j l
  change program R u (finProdFinEquiv (j, l)) =
    p (tetrahedralNicholsComultiplication R (∑ i, u i • b i))
  simp only [program, Equiv.symm_apply_apply, tetrahedralNicholsComultiplication, b, map_sum,
    map_smul, Module.Basis.constr_basis, map_list_sum, List.map_map, Function.comp_def,
    smul_eq_mul, ht, wireCoefficient, splits, Int.cast_list_sum, Int.cast_mul, wireWord_eq]""".splitlines()
