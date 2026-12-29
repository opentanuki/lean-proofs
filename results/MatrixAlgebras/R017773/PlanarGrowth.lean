import MatrixAlgebras.R017773.RowElimination
import MatrixAlgebras.R017773.PlaneAtom

/-! A nonzero planar first-conductor word forces an atom in an
algorithm of the same length, without a dimension hypothesis on Z. -/
namespace MatrixAlgebras.R017773.Frontier
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal
set_option Elab.async false
noncomputable section
variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [IsAlgClosed F]
variable {d : SquareAlgorithm F 21} {v : Vec 3 F} {C : Triple F}

theorem of_planar (R : Ready d v) (hc : C ∈ D d v) (hne : C ≠ 0)
    (plan : ProductGrowth.planar d v C) :
    ∃ d' : SquareAlgorithm F 21, (parts d' 2).Nonempty := by
  by_cases few : TwoDirections d v C
  · exact ⟨d,FirstSupport.atom (Line.lineCap d le_rfl) R.generic hc hne few⟩
  by_cases already : (parts d 2).Nonempty
  · exact ⟨d,already⟩
  obtain ⟨l,hl,hg⟩ := plan
  have cap := plane_size le_rfl R.generic hc hl hg
  obtain ⟨x,hx,miss⟩ := Internal.missing_column cap d
  refine PlaneFirst.atom (d := d) (v := v)
    ⟨C,support d C,l,x,R.generic.1,R.nonzero,hc,rfl,few,hl,
      fun i hi => Frame.mem_labels.mpr (stationary R.generic hc l hg i hi),hx,miss,Or.inr ?_⟩
  intro y zero
  by_contra ny
  obtain ⟨J,basis⟩ := PlaneSpace.basis R.generic.1 R.nonzero hc few rfl
  obtain ⟨s,hs,sx,sy⟩ := common_kernel (Placement.row x) (Placement.row y)
  obtain ⟨t,ht⟩ := Joint.normalize hs
  have kill (u z) (sz : s ⬝ᵥ z = 0) : combine (C := C) u *ᵥ z = 0 := by
    obtain ⟨a,b,rfl⟩ := OneWord.decompose (u := t) (by rw [dotProduct_comm,ht]; exact one_ne_zero)
      ((dotProduct_comm s x).trans sx) ((dotProduct_comm s y).trans sy) hx ny sz
    have supp : Supported d (support d C) (combine (C := C) u) := by
      intro i hi
      change gammaForm d i (∑ a, u a • C a) = 0
      rw [map_sum]
      exact sum_eq_zero fun a _ => by
        rw [map_smul,show gammaForm d i (C a) = 0 from on_support d C a i hi,smul_zero]
    rw [mulVec_add,mulVec_smul,mulVec_smul,miss _ supp,zero,smul_zero,smul_zero,add_zero]
  have no : ¬ (parts (cycle d) 1).Nonempty := by
    rw [show parts (cycle d) 1 = parts d 2 by ext S; rw [mem_parts,mem_parts]; simp [atPart]]
    exact already
  exact PlaneSpace.exclude (J := J) (G := support d C) (C := C) (s := s)
    ⟨basis,R.nonzero,hc,rfl,few,cap,hs,kill,no⟩ R.stable already

end
end MatrixAlgebras.R017773.Frontier

