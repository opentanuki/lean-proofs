import Tests.FiniteReps
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! Irreducible representations of the quaternion group of order 8 over `CycModel 4`, computed by GAP: the matrices are checked
on two generators against every element, the characters are checked orthonormal and equal to GAP's
character table at the class representatives, and the class labels are checked. The family is
then a complete family of irreducible complex representations with the table as its characters at
the representatives, and it gives the Fourier isomorphism of the group algebra over `CycModel 4`.
Tensor products of members are decomposed into members by intertwiners computed by GAP. -/

namespace OpenTanuki.Tests.FiniteReps

noncomputable section

open RepresentationTheory GroupTheory FieldTheory

namespace Q8

abbrev G : Type := QuaternionGroup 2

/-- The elements in the enumeration of the GAP computation. -/
def elems : List G := [QuaternionGroup.a 0, QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.a 3, QuaternionGroup.xa 0, QuaternionGroup.xa 1, QuaternionGroup.xa 2, QuaternionGroup.xa 3]

theorem elems_nodup : elems.Nodup := by decide

theorem mem_elems : ∀ g : G, g ∈ elems := by decide

/-- The enumeration of the group. -/
def e : G ≃ Fin 8 := (List.Nodup.getEquivOfForallMemList elems elems_nodup mem_elems).symm

def gens : List G := [QuaternionGroup.a 1, QuaternionGroup.xa 0]

theorem generates : checkGenerates e gens 3 = true := by decide +kernel

def mats0 : List (List (List ℕ)) :=
  [[[2147516417]],
   [[2147516417]],
   [[2147516417]],
   [[2147516417]],
   [[2147516417]],
   [[2147516417]],
   [[2147516417]],
   [[2147516417]]]

def irr0 : CycRepCert 4 G := ⟨1, fun g => packedMatOf 2 (mats0.getD (e g).val [])⟩

def mats1 : List (List (List ℕ)) :=
  [[[2147516417]],
   [[2147516417]],
   [[2147516417]],
   [[2147516417]],
   [[2147516415]],
   [[2147516415]],
   [[2147516415]],
   [[2147516415]]]

def irr1 : CycRepCert 4 G := ⟨1, fun g => packedMatOf 2 (mats1.getD (e g).val [])⟩

def mats2 : List (List (List ℕ)) :=
  [[[2147516417]],
   [[2147516415]],
   [[2147516417]],
   [[2147516415]],
   [[2147516417]],
   [[2147516415]],
   [[2147516417]],
   [[2147516415]]]

def irr2 : CycRepCert 4 G := ⟨1, fun g => packedMatOf 2 (mats2.getD (e g).val [])⟩

def mats3 : List (List (List ℕ)) :=
  [[[2147516417]],
   [[2147516415]],
   [[2147516417]],
   [[2147516415]],
   [[2147516415]],
   [[2147516417]],
   [[2147516415]],
   [[2147516417]]]

def irr3 : CycRepCert 4 G := ⟨1, fun g => packedMatOf 2 (mats3.getD (e g).val [])⟩

def mats4 : List (List (List ℕ)) :=
  [[[2147516417, 2147516416], [2147516416, 2147516417]],
   [[2147581952, 2147516416], [2147516416, 2147450880]],
   [[2147516415, 2147516416], [2147516416, 2147516415]],
   [[2147450880, 2147516416], [2147516416, 2147581952]],
   [[2147516416, 2147516415], [2147516417, 2147516416]],
   [[2147516416, 2147581952], [2147581952, 2147516416]],
   [[2147516416, 2147516417], [2147516415, 2147516416]],
   [[2147516416, 2147450880], [2147450880, 2147516416]]]

def irr4 : CycRepCert 4 G := ⟨2, fun g => packedMatOf 2 (mats4.getD (e g).val [])⟩

/-- The irreducible representations computed by GAP. -/
def family : Fin 5 → CycRepCert 4 G := ![irr0, irr1, irr2, irr3, irr4]

theorem irr0_one : (irr0).checkOne = true := by decide +kernel

theorem irr0_chunk0 : (irr0).checkChunk e gens 8 0 = true := by decide +kernel

theorem irr0_valid : (irr0).toRepCert.IsValid e gens :=
  CycRepCert.isValid_of_checkChunk (k := 1) irr0_one (fun c hc => by
    obtain rfl : c = 0 := by omega
    exact irr0_chunk0) (by norm_num)

theorem irr1_one : (irr1).checkOne = true := by decide +kernel

theorem irr1_chunk0 : (irr1).checkChunk e gens 8 0 = true := by decide +kernel

theorem irr1_valid : (irr1).toRepCert.IsValid e gens :=
  CycRepCert.isValid_of_checkChunk (k := 1) irr1_one (fun c hc => by
    obtain rfl : c = 0 := by omega
    exact irr1_chunk0) (by norm_num)

theorem irr2_one : (irr2).checkOne = true := by decide +kernel

theorem irr2_chunk0 : (irr2).checkChunk e gens 8 0 = true := by decide +kernel

theorem irr2_valid : (irr2).toRepCert.IsValid e gens :=
  CycRepCert.isValid_of_checkChunk (k := 1) irr2_one (fun c hc => by
    obtain rfl : c = 0 := by omega
    exact irr2_chunk0) (by norm_num)

theorem irr3_one : (irr3).checkOne = true := by decide +kernel

theorem irr3_chunk0 : (irr3).checkChunk e gens 8 0 = true := by decide +kernel

theorem irr3_valid : (irr3).toRepCert.IsValid e gens :=
  CycRepCert.isValid_of_checkChunk (k := 1) irr3_one (fun c hc => by
    obtain rfl : c = 0 := by omega
    exact irr3_chunk0) (by norm_num)

theorem irr4_one : (irr4).checkOne = true := by decide +kernel

theorem irr4_chunk0 : (irr4).checkChunk e gens 8 0 = true := by decide +kernel

theorem irr4_valid : (irr4).toRepCert.IsValid e gens :=
  CycRepCert.isValid_of_checkChunk (k := 1) irr4_one (fun c hc => by
    obtain rfl : c = 0 := by omega
    exact irr4_chunk0) (by norm_num)

theorem family_valid : ∀ a, (family a).toRepCert.IsValid e gens := by
  intro a
  fin_cases a
  exacts [irr0_valid, irr1_valid, irr2_valid, irr3_valid, irr4_valid]

theorem orthonormal0 : ∀ b, CycRepCert.checkOrthonormalPair family e 0 b = true := by
  decide +kernel

theorem orthonormal1 : ∀ b, CycRepCert.checkOrthonormalPair family e 1 b = true := by
  decide +kernel

theorem orthonormal2 : ∀ b, CycRepCert.checkOrthonormalPair family e 2 b = true := by
  decide +kernel

theorem orthonormal3 : ∀ b, CycRepCert.checkOrthonormalPair family e 3 b = true := by
  decide +kernel

theorem orthonormal4 : ∀ b, CycRepCert.checkOrthonormalPair family e 4 b = true := by
  decide +kernel

theorem family_orthonormal : CycRepCert.checkOrthonormal family e = true :=
  CycRepCert.checkOrthonormal_of_pairs fun a b => by
    fin_cases a
    exacts [orthonormal0 b, orthonormal1 b, orthonormal2 b, orthonormal3 b, orthonormal4 b]

theorem checks : RepCert.FamilyChecks e gens fun a => (family a).toRepCert :=
  ⟨closure_eq_top_of_checkGenerates generates, family_valid,
    CycRepCert.isOrthonormal_of_checkOrthonormal family_orthonormal⟩

/-- The conjugacy classes computed by GAP, with conjugators to their representatives. -/
def classes : ConjugacyClassData 8 5 :=
  ⟨![0, 1, 2, 4, 5],
   ![0, 1, 2, 1, 3, 4, 3, 4],
   ![0, 0, 0, 4, 0, 0, 1, 1]⟩

theorem classes_check : classes.check e = true := by decide +kernel

def reps (r : Fin 5) : G := e.symm (classes.representative r)

/-- The character table computed by GAP, with its rows in the order of the family. -/
def charTable : Fin 5 → Fin 5 → List ℤ :=
  ![![[1], [1], [1], [1], [1]],
    ![[1], [1], [1], [-1], [-1]],
    ![[1], [-1], [1], [1], [-1]],
    ![[1], [-1], [1], [-1], [1]],
    ![[2], [], [-2], [], []]]

theorem charTable_check : CycRepCert.checkTable family reps charTable = true := by decide +kernel

/-- The complex base change of the family is a complete family of irreducible representations. -/
theorem complete : IsCompleteMatrixFamily (fun a => (family a).toRepCert.dim)
    fun a => (checks.rep a).map (CycModel.complexEmbedding 4).toRingHom :=
  checks.isCompleteMatrixFamily_map _ (classes.card_conjClasses e classes_check).symm

/-- The complex characters at the class representatives are the table computed by GAP. -/
theorem characterTable (a r : Fin 5) :
    characterClass ((checks.rep a).map (CycModel.complexEmbedding 4).toRingHom).toRepresentation
      (ConjClasses.mk (reps r)) = CycModel.complexEmbedding 4 (CycModel.ofInts 4 (charTable a r)) :=
  checks.characterClass_map _ (CycRepCert.hasTable_of_checkTable charTable_check) a r

/-- The Fourier isomorphism of the group algebra over `CycModel 4`. -/
noncomputable def fourierEquiv : MonoidAlgebra (CycModel 4) G ≃ₐ[CycModel 4]
    ((a : Fin 5) → Matrix (Fin (family a).toRepCert.dim) (Fin (family a).toRepCert.dim) (CycModel 4)) :=
  checks.fourierAlgEquiv (by rw [Fintype.card_congr e, Fintype.card_fin]; decide)

/-- The tensor product of the members 4 and 4. -/
def tensor0 : CycRepCert 4 G := (family 4).kron (family 4)

theorem tensor0_valid : (tensor0).toRepCert.IsValid e gens :=
  CycRepCert.isValid_kron (family_valid 4) (family_valid 4)

def mult0 : Fin 5 → ℕ := ![1, 1, 1, 1, 0]

/-- The intertwiner onto the block sum of the members with multiplicities. -/
def decomposition0 : CycDecompositionCert (tensor0).dim (∑ i, mult0 i * (family i).dim) :=
  ⟨matOf [[[], [-1], [1], []], [[], [1], [1], []], [[1], [], [], [1]], [[-1], [], [], [1]]],
   matOf [[[], [], [1], [-1]], [[-1], [1], [], []], [[1], [1], [], []], [[], [], [1], [1]]],
   2⟩

theorem decomposition0_check : (decomposition0).check (m := 4) (tensor0).mat
    (fun g => fastBlockSum (fun i => (family i).dim) mult0 fun i => (family i).mat g) gens = true := by
  decide +kernel

/-- The tensor product is the direct sum of copies of the members. -/
noncomputable def tensor0Equiv := CycDecompositionCert.soundBlockSum
  (closure_eq_top_of_checkGenerates generates) (tensor0)
  tensor0_valid family
  family_valid mult0 (decomposition0) decomposition0_check

end Q8

end

end OpenTanuki.Tests.FiniteReps
