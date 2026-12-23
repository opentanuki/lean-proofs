import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 37. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `217 × 217` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003172

open OpenTanuki

private def projectionTable : List ℤ := [-1,0,1,-1,1,0,0,1,-1,-1,0,0,0,-1,1,0,0,0,1,-1,1,0,0,0,-1,-1,0,-1,0,0,0,0,0,-1,1,1,1,1,0,0,0,0,1,0,0,1,0,0,-1,1,0,0,-1,-1,0,0,-1,1,0,1,0,1,0,0,0,0,0,1,0,0,0,-1,0,0,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .upper 5 5)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 15 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0],[0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0],[0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0],[0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0],[0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[1,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,1,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,1,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,1,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,1,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 5 5) (5 * 5) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .upper .dense 5 5 5) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .upper .dense 5 5 5) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(10,0),(12,0),(24,0),(10,1),(12,1),(24,1),(10,2),(12,2),(24,2),(10,3),(12,3),(24,3),(10,4),(12,4),(24,4),(6,5)],[(6,6),(6,7),(6,8),(6,9),(9,20),(9,21),(9,22),(9,23),(9,24),(20,5),(20,6),(20,7),(20,8),(20,9),(3,10),(3,5)],[(18,0),(5,5),(20,0),(10,5),(10,10),(18,10),(9,10),(9,5),(17,10),(17,5),(3,11),(3,6),(18,1),(5,6),(20,1),(10,6)],[(10,11),(18,11),(9,11),(9,6),(17,11),(17,6),(3,12),(3,7),(18,2),(5,7),(20,2),(10,7),(10,12),(18,12),(9,12),(9,7)],[(17,12),(17,7),(3,13),(3,8),(18,3),(5,8),(20,3),(10,8),(10,13),(18,13),(9,13),(9,8),(17,13),(17,8),(3,14),(3,9)],[(18,4),(5,9),(20,4),(10,9),(10,14),(18,14),(9,14),(9,9),(17,14),(17,9),(5,10),(6,10),(6,0),(6,15),(10,15),(3,20)],[(24,5),(24,10),(12,15),(12,10),(10,20),(3,15),(5,15),(9,15),(17,20),(24,20),(5,11),(6,11),(6,1),(6,16),(10,16),(3,21)],[(24,6),(24,11),(12,16),(12,11),(10,21),(3,16),(5,16),(9,16),(17,21),(24,21),(5,12),(6,12),(6,2),(6,17),(10,17),(3,22)],[(24,7),(24,12),(12,17),(12,12),(10,22),(3,17),(5,17),(9,17),(17,22),(24,22),(5,13),(6,13),(6,3),(6,18),(10,18),(3,23)],[(24,8),(24,13),(12,18),(12,13),(10,23),(3,18),(5,18),(9,18),(17,23),(24,23),(5,14),(6,14),(6,4),(6,19),(10,19),(3,24)],[(24,9),(24,14),(12,19),(12,14),(10,24),(3,19),(5,19),(9,19),(17,24),(24,24),(6,20),(18,20),(17,15),(20,20),(12,20),(5,20)],[(20,10),(20,15),(18,15),(24,15),(6,21),(18,21),(17,16),(20,21),(12,21),(5,21),(20,11),(20,16),(18,16),(24,16),(6,22),(18,22)],[(17,17),(20,22),(12,22),(5,22),(20,12),(20,17),(18,17),(24,17),(6,23),(18,23),(17,18),(20,23),(12,23),(5,23),(20,13),(20,18)],[(18,18),(24,18),(6,24),(18,24),(17,19),(20,24),(12,24),(5,24),(20,14)]]

private def colTable : List (List (ℕ × ℕ)) := [[(11,0),(13,0),(25,0),(11,1),(13,1),(25,1),(11,2),(13,2),(25,2),(11,3),(13,3),(25,3),(11,4),(13,4),(25,4),(22,0)],[(22,1),(22,2),(22,3),(22,4),(25,10),(25,11),(25,12),(25,13),(25,14),(22,5),(22,6),(22,7),(22,8),(22,9),(7,5),(19,0)],[(26,0),(21,0),(28,0),(14,5),(11,10),(19,10),(13,5),(11,5),(21,5),(19,5),(7,6),(19,1),(26,1),(21,1),(28,1),(14,6)],[(11,11),(19,11),(13,6),(11,6),(21,6),(19,6),(7,7),(19,2),(26,2),(21,2),(28,2),(14,7),(11,12),(19,12),(13,7),(11,7)],[(21,7),(19,7),(7,8),(19,3),(26,3),(21,3),(28,3),(14,8),(11,13),(19,13),(13,8),(11,8),(21,8),(19,8),(7,9),(19,4)],[(26,4),(21,4),(28,4),(14,9),(11,14),(19,14),(13,9),(11,9),(21,9),(19,9),(7,10),(7,0),(14,0),(14,15),(26,5),(11,20)],[(28,5),(26,10),(14,10),(13,10),(11,15),(7,15),(13,15),(25,5),(25,20),(25,15),(7,11),(7,1),(14,1),(14,16),(26,6),(11,21)],[(28,6),(26,11),(14,11),(13,11),(11,16),(7,16),(13,16),(25,6),(25,21),(25,16),(7,12),(7,2),(14,2),(14,17),(26,7),(11,22)],[(28,7),(26,12),(14,12),(13,12),(11,17),(7,17),(13,17),(25,7),(25,22),(25,17),(7,13),(7,3),(14,3),(14,18),(26,8),(11,23)],[(28,8),(26,13),(14,13),(13,13),(11,18),(7,18),(13,18),(25,8),(25,23),(25,18),(7,14),(7,4),(14,4),(14,19),(26,9),(11,24)],[(28,9),(26,14),(14,14),(13,14),(11,19),(7,19),(13,19),(25,9),(25,24),(25,19),(7,20),(19,20),(19,15),(21,15),(28,10),(13,20)],[(21,10),(22,10),(22,15),(26,15),(7,21),(19,21),(19,16),(21,16),(28,11),(13,21),(21,11),(22,11),(22,16),(26,16),(7,22),(19,22)],[(19,17),(21,17),(28,12),(13,22),(21,12),(22,12),(22,17),(26,17),(7,23),(19,23),(19,18),(21,18),(28,13),(13,23),(21,13),(22,13)],[(22,18),(26,18),(7,24),(19,24),(19,19),(21,19),(28,14),(13,24),(21,14)]]

private def rows (i : Fin 217) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 5 5) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 217) : Set.powersetCard (Fin 5) 3 × Fin (5 * 5) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 217) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true]

private abbrev GoodDir (i : Fin 217) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 217, 0 ≤ i.val → i.val < 6 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 217, 6 ≤ i.val → i.val < 12 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 217, 12 ≤ i.val → i.val < 18 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 217, 18 ≤ i.val → i.val < 24 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 217, 24 ≤ i.val → i.val < 30 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 217, 30 ≤ i.val → i.val < 36 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 217, 36 ≤ i.val → i.val < 42 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 217, 42 ≤ i.val → i.val < 48 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 217, 48 ≤ i.val → i.val < 54 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 217, 54 ≤ i.val → i.val < 60 → GoodDir i := by
  decide +kernel

private theorem good10 : ∀ i : Fin 217, 60 ≤ i.val → i.val < 66 → GoodDir i := by
  decide +kernel

private theorem good11 : ∀ i : Fin 217, 66 ≤ i.val → i.val < 72 → GoodDir i := by
  decide +kernel

private theorem good12 : ∀ i : Fin 217, 72 ≤ i.val → i.val < 78 → GoodDir i := by
  decide +kernel

private theorem good13 : ∀ i : Fin 217, 78 ≤ i.val → i.val < 84 → GoodDir i := by
  decide +kernel

private theorem good14 : ∀ i : Fin 217, 84 ≤ i.val → i.val < 90 → GoodDir i := by
  decide +kernel

private theorem good15 : ∀ i : Fin 217, 90 ≤ i.val → i.val < 96 → GoodDir i := by
  decide +kernel

private theorem good16 : ∀ i : Fin 217, 96 ≤ i.val → i.val < 102 → GoodDir i := by
  decide +kernel

private theorem good17 : ∀ i : Fin 217, 102 ≤ i.val → i.val < 108 → GoodDir i := by
  decide +kernel

private theorem good18 : ∀ i : Fin 217, 108 ≤ i.val → i.val < 114 → GoodDir i := by
  decide +kernel

private theorem good19 : ∀ i : Fin 217, 114 ≤ i.val → i.val < 120 → GoodDir i := by
  decide +kernel

private theorem good20 : ∀ i : Fin 217, 120 ≤ i.val → i.val < 126 → GoodDir i := by
  decide +kernel

private theorem good21 : ∀ i : Fin 217, 126 ≤ i.val → i.val < 132 → GoodDir i := by
  decide +kernel

private theorem good22 : ∀ i : Fin 217, 132 ≤ i.val → i.val < 138 → GoodDir i := by
  decide +kernel

private theorem good23 : ∀ i : Fin 217, 138 ≤ i.val → i.val < 144 → GoodDir i := by
  decide +kernel

private theorem good24 : ∀ i : Fin 217, 144 ≤ i.val → i.val < 150 → GoodDir i := by
  decide +kernel

private theorem good25 : ∀ i : Fin 217, 150 ≤ i.val → i.val < 156 → GoodDir i := by
  decide +kernel

private theorem good26 : ∀ i : Fin 217, 156 ≤ i.val → i.val < 162 → GoodDir i := by
  decide +kernel

private theorem good27 : ∀ i : Fin 217, 162 ≤ i.val → i.val < 168 → GoodDir i := by
  decide +kernel

private theorem good28 : ∀ i : Fin 217, 168 ≤ i.val → i.val < 174 → GoodDir i := by
  decide +kernel

private theorem good29 : ∀ i : Fin 217, 174 ≤ i.val → i.val < 180 → GoodDir i := by
  decide +kernel

private theorem good30 : ∀ i : Fin 217, 180 ≤ i.val → i.val < 186 → GoodDir i := by
  decide +kernel

private theorem good31 : ∀ i : Fin 217, 186 ≤ i.val → i.val < 192 → GoodDir i := by
  decide +kernel

private theorem good32 : ∀ i : Fin 217, 192 ≤ i.val → i.val < 198 → GoodDir i := by
  decide +kernel

private theorem good33 : ∀ i : Fin 217, 198 ≤ i.val → i.val < 204 → GoodDir i := by
  decide +kernel

private theorem good34 : ∀ i : Fin 217, 204 ≤ i.val → i.val < 210 → GoodDir i := by
  decide +kernel

private theorem good35 : ∀ i : Fin 217, 210 ≤ i.val → i.val < 216 → GoodDir i := by
  decide +kernel

private theorem good36 : ∀ i : Fin 217, 216 ≤ i.val → i.val < 217 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 217) : GoodDir i :=
  if h : i.val < 6 then good0 i (by omega) h else if h : i.val < 12 then good1 i (by omega) h else if h : i.val < 18 then good2 i (by omega) h else if h : i.val < 24 then good3 i (by omega) h else if h : i.val < 30 then good4 i (by omega) h else if h : i.val < 36 then good5 i (by omega) h else if h : i.val < 42 then good6 i (by omega) h else if h : i.val < 48 then good7 i (by omega) h else if h : i.val < 54 then good8 i (by omega) h else if h : i.val < 60 then good9 i (by omega) h else if h : i.val < 66 then good10 i (by omega) h else if h : i.val < 72 then good11 i (by omega) h else if h : i.val < 78 then good12 i (by omega) h else if h : i.val < 84 then good13 i (by omega) h else if h : i.val < 90 then good14 i (by omega) h else if h : i.val < 96 then good15 i (by omega) h else if h : i.val < 102 then good16 i (by omega) h else if h : i.val < 108 then good17 i (by omega) h else if h : i.val < 114 then good18 i (by omega) h else if h : i.val < 120 then good19 i (by omega) h else if h : i.val < 126 then good20 i (by omega) h else if h : i.val < 132 then good21 i (by omega) h else if h : i.val < 138 then good22 i (by omega) h else if h : i.val < 144 then good23 i (by omega) h else if h : i.val < 150 then good24 i (by omega) h else if h : i.val < 156 then good25 i (by omega) h else if h : i.val < 162 then good26 i (by omega) h else if h : i.val < 168 then good27 i (by omega) h else if h : i.val < 174 then good28 i (by omega) h else if h : i.val < 180 then good29 i (by omega) h else if h : i.val < 186 then good30 i (by omega) h else if h : i.val < 192 then good31 i (by omega) h else if h : i.val < 198 then good32 i (by omega) h else if h : i.val < 204 then good33 i (by omega) h else if h : i.val < 210 then good34 i (by omega) h else if h : i.val < 216 then good35 i (by omega) h else good36 i (by omega) (by omega)

private theorem good (i : Fin 217) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 37. -/
theorem borderRank_ge (F : Type) [Field F] :
    37 ≤ borderRank (structuredProduct (R := F) .upper .dense 5 5 5) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .upper .dense 5 5 5) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 217 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 37. -/
theorem main (F : Type) [Field F] [CharZero F] :
    37 ≤ tensorRank (structuredProduct (R := F) .upper .dense 5 5 5) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003172
