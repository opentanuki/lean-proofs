"""Compact trigonometric proofs for row-major eight by eight block transforms."""

from fractions import Fraction


PROGRAM = """private def jpegIndex (u x : Fin 8) : Bool × ℕ :=
  if u.val = 0 then (false, 4) else
    let t := ((2 * x.val + 1) * u.val) % 32
    let r := min t (32 - t)
    (decide (8 < r), min r (16 - r))

private noncomputable def cosine (a : ℕ) : ℝ :=
  Real.cos ((a : ℝ) * Real.pi / 16)

private noncomputable def scaledProduct (i j : ℕ) (x : ℝ) : ℝ :=
  if i = 4 ∧ j = 4 then x / 8 else
    (cosine (min i j) * cosine (max i j) / 4) * x

private noncomputable def signedProduct (p q : Bool × ℕ) (x : ℝ) : ℝ :=
  if p.1 = q.1 then scaledProduct p.2 q.2 x else -scaledProduct p.2 q.2 x

/-- Products are indexed by the input and the sorted pair of folded angle indices.
The angle pair (4, 4) uses the rational scaling by one eighth. -/
noncomputable def program (a : Fin 64 → ℝ) : Fin 64 → ℝ :=
  fun k => ∑ i : Fin 64,
    let uv := (finProdFinEquiv.symm <uv> : Fin 8 × Fin 8)
    let xy := (finProdFinEquiv.symm <xy> : Fin 8 × Fin 8)
    signedProduct (jpegIndex uv.1 xy.1) (jpegIndex uv.2 xy.2) (a i)"""


def module_text(algebraic, program, mapping, key, file_path, error):
    inv = mapping["formalization"]["declarations"][0]["name"].endswith("InverseDiscreteCosineTransform")
    proof = algebraic.RealCoordinates(program, mapping, key, file_path, error, 16)
    if [len(group) for group in program.inputs] != [64] or len(program.outputs) != 64:
        raise error(f"{key}: the JPEG block transform requires 64 inputs and outputs")
    # Validate the algebraic tower before using its trigonometric interpretation.
    prefix = "w" if inv else "k"
    c = [None] + [proof.system.chain(i) for i in range(1, 8)]
    expected = {f"c{i}": c[i] for i in range(1, 8)}
    expected.update({f"{prefix}{i}{j}": c[i]*c[j]/4 for i in range(1, 8)
                     for j in range(i, 8) if (i, j) != (4, 4)})
    if list(expected) != list(proof.constants) or any(
            proof.system.reduce(value - proof.constants[name][0])[1] != 0 for name, value in expected.items()):
        raise error(f"{key}: the circuit does not use the normalized cosine weights")
    decl = "jpegInverseDiscreteCosineTransform" if inv else "jpegForwardDiscreteCosineTransform"
    uv, xy = ("i", "k") if inv else ("k", "i")
    out = [f"import {mapping['formalization']['module']}", "import Circuits.Support.Algebraic", "",
           algebraic.wrap_doc(f"/-! The circuit {key} computes {mapping['name']}. The definition `program` "
                              f"transcribes `{file_path}` by indexing the repeated products. Folding an angle "
                              f"through a multiple of π gives the sign and one of the seven cosine constants. "
                              f"The theorem `correct` identifies the resulting sum with the catalogue matrix. -/"),
           "", f"namespace Circuits.{key}", "", "open Catalogue", "",
           PROGRAM.replace("<uv>", uv).replace("<xy>", xy), ""]
    out += """private noncomputable def amplitude (p : Bool × ℕ) : ℝ :=
  if p.1 then -cosine p.2 else cosine p.2

private theorem zeroScale : 1 / Real.sqrt 2 = cosine 4 := by
  rw [one_div, Circuits.Algebraic.inv_sqrt_two_eq_cos, cosine]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
private theorem jpegFactor (u x : Fin 8) :
    jpegScale u * Real.cos (((2 * x + 1) * u : ℕ) * Real.pi / 16) =
      amplitude (jpegIndex u x) := by
  fin_cases u <;> fin_cases x""".splitlines()
    for u in range(8):
        for x in range(8):
            t = (2*x+1)*u
            if not u:
                out += ["  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4",
                        "    simpa using zeroScale"]
                continue
            sign, a, n, negate = proof.system._reduce(Fraction(t, 16))
            rhs = f"cosine {a}" if sign == 1 else f"-cosine {a}"
            rule = "cos_reduce_neg" if negate else "cos_reduce"
            out += [f"  · change 1 * Real.cos (↑({t} : ℕ) * Real.pi / 16) = {rhs}",
                    f"    rw [one_mul, cosine, Circuits.Algebraic.{rule}",
                    f"      (x := ↑({a} : ℕ) * Real.pi / 16) {n} (by push_cast; ring)]",
                    *([] if t == a else ["    norm_num"])]
    out += """
private theorem scaledProduct_eq (i j : ℕ) (a : ℝ) :
    scaledProduct i j a = cosine i * cosine j / 4 * a := by
  unfold scaledProduct
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [← zeroScale, one_div]
    linear_combination (-a / 8) * Circuits.Algebraic.inv_sqrt_two_relation
  · rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm (cosine j)]

private theorem signedProduct_eq (p q : Bool × ℕ) (a : ℝ) :
    signedProduct p q a = amplitude p * amplitude q / 4 * a := by
  obtain ⟨s, i⟩ := p
  obtain ⟨t, j⟩ := q
  cases s <;> cases t <;> simp [signedProduct, scaledProduct_eq, amplitude]
  all_goals ring
""".splitlines()
    out += ["/-- Every row is the dot product with the two normalized cosine factors. -/",
            "theorem correct (a : Fin 64 → ℝ) (k : Fin 64) :",
            f"    program a k = {decl} a k := by",
            f"  simp only [program, {decl}, Matrix.mulVecLin_apply,",
            "    Matrix.mulVec, dotProduct, Matrix.of_apply]",
            "  refine Finset.sum_congr rfl fun i _ => ?_",
            "  rw [signedProduct_eq, ← jpegFactor, ← jpegFactor]",
            "  ring"]
    return "\n".join([*out, "", f"end Circuits.{key}", ""])
