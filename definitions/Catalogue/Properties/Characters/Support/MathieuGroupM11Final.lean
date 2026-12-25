import Catalogue.Properties.Characters.Support.MathieuGroupM11Cover0
import Catalogue.Properties.Characters.Support.MathieuGroupM11Cover1
import Catalogue.Properties.Characters.Support.MathieuGroupM11Cover2

/-! The final check of the cover of the Mathieu group `M_11` by the conjugation trees of its classes:
the packed lists of the chunks and the images of the base points of the class representatives merge
into a strictly increasing list, so the listed elements are pairwise distinct, and the class sizes and
their total are those of the chunks. -/

namespace Catalogue.MathieuGroupM11.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- All chunks of the conjugation trees. -/
def chunks : List (Chunk 10) := chunks0 ++ chunks1 ++ chunks2

theorem chunks_ok : ∀ ch ∈ chunks, cfg.chunkOK roots ch = true := by
  simp only [chunks, List.forall_mem_append]
  exact ⟨⟨chunks0_ok, chunks1_ok⟩, chunks2_ok⟩

theorem final_ok : cfg.finalOK roots chunks 7920 = true := by
  decide +kernel

theorem sizes_eq : ∀ c : Fin 10,
    1 + ((chunks.filter fun ch => ch.cls = c).map Chunk.len).sum = sizes c := by
  decide +kernel

theorem total_eq : 10 + (chunks.map Chunk.len).sum = 7920 := by
  decide +kernel

end Catalogue.MathieuGroupM11.CharacterCertificate
