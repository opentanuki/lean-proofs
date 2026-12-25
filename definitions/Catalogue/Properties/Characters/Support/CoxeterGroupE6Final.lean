import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover0
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover1
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover2
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover3
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover4
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover5
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover6
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover7
import Catalogue.Properties.Characters.Support.CoxeterGroupE6Cover8

/-! The final check of the cover of the Coxeter group `W(E_6)` by the conjugation trees of its classes:
the packed lists of the chunks and the images of the base points of the class representatives merge
into a strictly increasing list, so the listed elements are pairwise distinct, and the class sizes and
their total are those of the chunks. -/

namespace Catalogue.CoxeterGroupE6.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- All chunks of the conjugation trees. -/
def chunks : List (Chunk 25) := chunks0 ++ chunks1 ++ chunks2 ++ chunks3 ++ chunks4 ++ chunks5 ++ chunks6 ++ chunks7 ++ chunks8

theorem chunks_ok : ∀ ch ∈ chunks, cfg.chunkOK roots ch = true := by
  simp only [chunks, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨chunks0_ok, chunks1_ok⟩, chunks2_ok⟩, chunks3_ok⟩, chunks4_ok⟩, chunks5_ok⟩, chunks6_ok⟩, chunks7_ok⟩, chunks8_ok⟩

theorem final_ok : cfg.finalOK roots chunks 51840 = true := by
  decide +kernel

theorem sizes_eq : ∀ c : Fin 25,
    1 + ((chunks.filter fun ch => ch.cls = c).map Chunk.len).sum = sizes c := by
  decide +kernel

theorem total_eq : 25 + (chunks.map Chunk.len).sum = 51840 := by
  decide +kernel

end Catalogue.CoxeterGroupE6.CharacterCertificate
