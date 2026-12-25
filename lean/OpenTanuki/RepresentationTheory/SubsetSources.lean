import OpenTanuki.RepresentationTheory.VirtualCharacters
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Permutation representations on the `k`-subsets of `Fin n`.

A homomorphism `φ : G → S_n` lets `G` act on the `k`-subsets of `Fin n` through the images of the
subsets, and the permutation matrices of this action form a source of characters
(`subsetSource`), whose character at `g` counts the `k`-subsets fixed by `φ(g)`
(`subsetSource_character`). For a permutation group these are the restrictions of the
permutation characters of the symmetric group on `k`-subsets. -/

namespace OpenTanuki.RepresentationTheory

/-- The trace of the permutation matrix of `σ⁻¹` counts the fixed points of `σ`. -/
theorem trace_permMatrixHom_fintype {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : Equiv.Perm κ) :
    (Matrix.permMatrixHom (n := κ) (R := ℂ) σ).trace =
      ((Finset.univ.filter fun x => σ x = x).card : ℂ) := by
  simp only [Matrix.permMatrixHom_apply, Matrix.trace, Matrix.diag, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_boole]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- The permutation of the `k`-subsets of `Fin n` induced by a permutation of `Fin n`. -/
def subsetPerm (n k : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm {s : Finset (Fin n) // s.card = k} where
  toFun σ := Equiv.subtypeEquiv (Equiv.finsetCongr σ) fun s => by
    simp [Equiv.finsetCongr_apply, Finset.card_map]
  map_one' := by
    ext s x
    simp [Equiv.Perm.one_def]
  map_mul' σ τ := by
    ext s x
    simp only [Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
      Equiv.Perm.mul_apply]
    simp [Equiv.Perm.mul_def]

theorem subsetPerm_apply (n k : ℕ) (σ : Equiv.Perm (Fin n)) (s : {s : Finset (Fin n) // s.card = k}) :
    (subsetPerm n k σ s).1 = s.1.map σ.toEmbedding := rfl

variable {G : Type*} [Group G] {n : ℕ}

/-- The permutation representation of `G` on the `k`-subsets of `Fin n` through `φ : G → S_n`. -/
noncomputable def subsetSource (φ : G →* Equiv.Perm (Fin n)) (k : ℕ) : CharSource G :=
  ⟨{s : Finset (Fin n) // s.card = k}, Matrix.permMatrixHom.comp ((subsetPerm n k).comp φ)⟩

/-- The character of the source on `k`-subsets at `g` counts the `k`-subsets fixed by `φ(g)`. -/
theorem subsetSource_character (φ : G →* Equiv.Perm (Fin n)) (k : ℕ) (g : G) :
    (subsetSource φ k).character g =
      ((Finset.univ.filter fun s : {s : Finset (Fin n) // s.card = k} =>
        s.1.map (φ g).toEmbedding = s.1).card : ℂ) := by
  change (Matrix.permMatrixHom (subsetPerm n k (φ g))).trace = _
  rw [trace_permMatrixHom_fintype]
  congr 2
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← subsetPerm_apply]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end OpenTanuki.RepresentationTheory
