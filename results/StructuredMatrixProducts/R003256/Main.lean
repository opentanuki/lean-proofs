import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 40. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `235 × 235` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003256

open OpenTanuki

private def projectionTable : List ℤ := [0,0,0,0,0,-1,0,0,-1,-1,0,-1,0,0,0,0,1,0,0,1,0,0,-1,0,0,0,0,-1,1,0,1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .skew 5 5)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1],[-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 5 5) (5 * 5) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .skew .dense 5 5 5) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .skew .dense 5 5 5) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(3,5),(3,6),(3,7),(3,8),(3,9),(12,0),(12,1),(12,2),(12,3),(12,4),(10,0),(10,1),(10,2),(10,3),(10,4),(10,5)],[(10,6),(10,7),(10,8),(10,9),(9,5),(9,6),(9,7),(9,8),(9,9),(10,10),(6,0),(12,5),(9,0),(9,10),(12,10),(6,5)],[(3,0),(3,10),(5,5),(5,10),(10,15),(5,15),(24,5),(9,20),(9,15),(12,20),(24,0),(10,11),(6,1),(12,6),(9,1),(9,11)],[(12,11),(6,6),(3,1),(3,11),(5,6),(5,11),(10,16),(5,16),(24,6),(9,21),(9,16),(12,21),(24,1),(10,12),(6,2),(12,7)],[(9,2),(9,12),(12,12),(6,7),(3,2),(3,12),(5,7),(5,12),(10,17),(5,17),(24,7),(9,22),(9,17),(12,22),(24,2),(10,13)],[(6,3),(12,8),(9,3),(9,13),(12,13),(6,8),(3,3),(3,13),(5,8),(5,13),(10,18),(5,18),(24,8),(9,23),(9,18),(12,23)],[(24,3),(10,14),(6,4),(12,9),(9,4),(9,14),(12,14),(6,9),(3,4),(3,14),(5,9),(5,14),(10,19),(5,19),(24,9),(9,24)],[(9,19),(12,24),(24,4),(10,20),(10,21),(10,22),(10,23),(10,24),(20,0),(20,1),(20,2),(20,3),(20,4),(17,10),(17,11),(17,12)],[(17,13),(17,14),(17,15),(17,16),(17,17),(17,18),(17,19),(20,15),(20,16),(20,17),(20,18),(20,19),(20,20),(20,21),(20,22),(20,23)],[(20,24),(17,20),(17,5),(18,15),(18,20),(17,0),(24,15),(24,20),(18,0),(20,10),(20,5),(5,20),(6,15),(18,10),(6,20),(3,15)],[(17,21),(17,6),(18,16),(18,21),(17,1),(24,16),(24,21),(18,1),(20,11),(20,6),(5,21),(6,16),(18,11),(6,21),(3,16),(17,22)],[(17,7),(18,17),(18,22),(17,2),(24,17),(24,22),(18,2),(20,12),(20,7),(5,22),(6,17),(18,12),(6,22),(3,17),(17,23),(17,8)],[(18,18),(18,23),(17,3),(24,18),(24,23),(18,3),(20,13),(20,8),(5,23),(6,18),(18,13),(6,23),(3,18),(17,24),(17,9),(18,19)],[(18,24),(17,4),(24,19),(24,24),(18,4),(20,14),(20,9),(5,24),(6,19),(18,14),(6,24),(3,19),(5,0),(3,20),(18,5),(24,10)],[(5,1),(3,21),(18,6),(24,11),(5,2),(3,22),(18,7),(24,12),(5,3),(3,23),(18,8)]]

private def colTable : List (List (ℕ × ℕ)) := [[(11,0),(11,1),(11,2),(11,3),(11,4),(14,10),(14,11),(14,12),(14,13),(14,14),(14,15),(14,16),(14,17),(14,18),(14,19),(11,15)],[(11,16),(11,17),(11,18),(11,19),(11,20),(11,21),(11,22),(11,23),(11,24),(14,20),(14,5),(13,15),(11,10),(13,20),(14,0),(7,15)],[(11,5),(7,20),(13,0),(7,0),(26,20),(21,20),(25,15),(13,10),(25,20),(28,15),(26,10),(14,21),(14,6),(13,16),(11,11),(13,21)],[(14,1),(7,16),(11,6),(7,21),(13,1),(7,1),(26,21),(21,21),(25,16),(13,11),(25,21),(28,16),(26,11),(14,22),(14,7),(13,17)],[(11,12),(13,22),(14,2),(7,17),(11,7),(7,22),(13,2),(7,2),(26,22),(21,22),(25,17),(13,12),(25,22),(28,17),(26,12),(14,23)],[(14,8),(13,18),(11,13),(13,23),(14,3),(7,18),(11,8),(7,23),(13,3),(7,3),(26,23),(21,23),(25,18),(13,13),(25,23),(28,18)],[(26,13),(14,24),(14,9),(13,19),(11,14),(13,24),(14,4),(7,19),(11,9),(7,24),(13,4),(7,4),(26,24),(21,24),(25,19),(13,14)],[(25,24),(28,19),(26,14),(26,15),(26,16),(26,17),(26,18),(26,19),(28,5),(28,6),(28,7),(28,8),(28,9),(19,0),(19,1),(19,2)],[(19,3),(19,4),(21,0),(21,1),(21,2),(21,3),(21,4),(21,5),(21,6),(21,7),(21,8),(21,9),(22,5),(22,6),(22,7),(22,8)],[(22,9),(21,10),(25,0),(19,5),(22,10),(19,10),(25,5),(25,10),(26,5),(22,0),(28,0),(21,15),(7,5),(22,20),(22,15),(19,20)],[(21,11),(25,1),(19,6),(22,11),(19,11),(25,6),(25,11),(26,6),(22,1),(28,1),(21,16),(7,6),(22,21),(22,16),(19,21),(21,12)],[(25,2),(19,7),(22,12),(19,12),(25,7),(25,12),(26,7),(22,2),(28,2),(21,17),(7,7),(22,22),(22,17),(19,22),(21,13),(25,3)],[(19,8),(22,13),(19,13),(25,8),(25,13),(26,8),(22,3),(28,3),(21,18),(7,8),(22,23),(22,18),(19,23),(21,14),(25,4),(19,9)],[(22,14),(19,14),(25,9),(25,14),(26,9),(22,4),(28,4),(21,19),(7,9),(22,24),(22,19),(19,24),(7,10),(19,15),(26,0),(28,20)],[(7,11),(19,16),(26,1),(28,21),(7,12),(19,17),(26,2),(28,22),(7,13),(19,18),(26,3)]]

private def rows (i : Fin 235) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 5 5) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 235) : Set.powersetCard (Fin 5) 3 × Fin (5 * 5) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 235) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 235) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 235, 0 ≤ i.val → i.val < 6 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 235, 6 ≤ i.val → i.val < 12 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 235, 12 ≤ i.val → i.val < 18 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 235, 18 ≤ i.val → i.val < 24 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 235, 24 ≤ i.val → i.val < 30 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 235, 30 ≤ i.val → i.val < 36 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 235, 36 ≤ i.val → i.val < 42 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 235, 42 ≤ i.val → i.val < 48 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 235, 48 ≤ i.val → i.val < 54 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 235, 54 ≤ i.val → i.val < 60 → GoodDir i := by
  decide +kernel

private theorem good10 : ∀ i : Fin 235, 60 ≤ i.val → i.val < 66 → GoodDir i := by
  decide +kernel

private theorem good11 : ∀ i : Fin 235, 66 ≤ i.val → i.val < 72 → GoodDir i := by
  decide +kernel

private theorem good12 : ∀ i : Fin 235, 72 ≤ i.val → i.val < 78 → GoodDir i := by
  decide +kernel

private theorem good13 : ∀ i : Fin 235, 78 ≤ i.val → i.val < 84 → GoodDir i := by
  decide +kernel

private theorem good14 : ∀ i : Fin 235, 84 ≤ i.val → i.val < 90 → GoodDir i := by
  decide +kernel

private theorem good15 : ∀ i : Fin 235, 90 ≤ i.val → i.val < 96 → GoodDir i := by
  decide +kernel

private theorem good16 : ∀ i : Fin 235, 96 ≤ i.val → i.val < 102 → GoodDir i := by
  decide +kernel

private theorem good17 : ∀ i : Fin 235, 102 ≤ i.val → i.val < 108 → GoodDir i := by
  decide +kernel

private theorem good18 : ∀ i : Fin 235, 108 ≤ i.val → i.val < 114 → GoodDir i := by
  decide +kernel

private theorem good19 : ∀ i : Fin 235, 114 ≤ i.val → i.val < 120 → GoodDir i := by
  decide +kernel

private theorem good20 : ∀ i : Fin 235, 120 ≤ i.val → i.val < 126 → GoodDir i := by
  decide +kernel

private theorem good21 : ∀ i : Fin 235, 126 ≤ i.val → i.val < 132 → GoodDir i := by
  decide +kernel

private theorem good22 : ∀ i : Fin 235, 132 ≤ i.val → i.val < 138 → GoodDir i := by
  decide +kernel

private theorem good23 : ∀ i : Fin 235, 138 ≤ i.val → i.val < 144 → GoodDir i := by
  decide +kernel

private theorem good24 : ∀ i : Fin 235, 144 ≤ i.val → i.val < 150 → GoodDir i := by
  decide +kernel

private theorem good25 : ∀ i : Fin 235, 150 ≤ i.val → i.val < 156 → GoodDir i := by
  decide +kernel

private theorem good26 : ∀ i : Fin 235, 156 ≤ i.val → i.val < 162 → GoodDir i := by
  decide +kernel

private theorem good27 : ∀ i : Fin 235, 162 ≤ i.val → i.val < 168 → GoodDir i := by
  decide +kernel

private theorem good28 : ∀ i : Fin 235, 168 ≤ i.val → i.val < 174 → GoodDir i := by
  decide +kernel

private theorem good29 : ∀ i : Fin 235, 174 ≤ i.val → i.val < 180 → GoodDir i := by
  decide +kernel

private theorem good30 : ∀ i : Fin 235, 180 ≤ i.val → i.val < 186 → GoodDir i := by
  decide +kernel

private theorem good31 : ∀ i : Fin 235, 186 ≤ i.val → i.val < 192 → GoodDir i := by
  decide +kernel

private theorem good32 : ∀ i : Fin 235, 192 ≤ i.val → i.val < 198 → GoodDir i := by
  decide +kernel

private theorem good33 : ∀ i : Fin 235, 198 ≤ i.val → i.val < 204 → GoodDir i := by
  decide +kernel

private theorem good34 : ∀ i : Fin 235, 204 ≤ i.val → i.val < 210 → GoodDir i := by
  decide +kernel

private theorem good35 : ∀ i : Fin 235, 210 ≤ i.val → i.val < 216 → GoodDir i := by
  decide +kernel

private theorem good36 : ∀ i : Fin 235, 216 ≤ i.val → i.val < 222 → GoodDir i := by
  decide +kernel

private theorem good37 : ∀ i : Fin 235, 222 ≤ i.val → i.val < 228 → GoodDir i := by
  decide +kernel

private theorem good38 : ∀ i : Fin 235, 228 ≤ i.val → i.val < 234 → GoodDir i := by
  decide +kernel

private theorem good39 : ∀ i : Fin 235, 234 ≤ i.val → i.val < 235 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 235) : GoodDir i :=
  if h : i.val < 6 then good0 i (by omega) h else if h : i.val < 12 then good1 i (by omega) h else if h : i.val < 18 then good2 i (by omega) h else if h : i.val < 24 then good3 i (by omega) h else if h : i.val < 30 then good4 i (by omega) h else if h : i.val < 36 then good5 i (by omega) h else if h : i.val < 42 then good6 i (by omega) h else if h : i.val < 48 then good7 i (by omega) h else if h : i.val < 54 then good8 i (by omega) h else if h : i.val < 60 then good9 i (by omega) h else if h : i.val < 66 then good10 i (by omega) h else if h : i.val < 72 then good11 i (by omega) h else if h : i.val < 78 then good12 i (by omega) h else if h : i.val < 84 then good13 i (by omega) h else if h : i.val < 90 then good14 i (by omega) h else if h : i.val < 96 then good15 i (by omega) h else if h : i.val < 102 then good16 i (by omega) h else if h : i.val < 108 then good17 i (by omega) h else if h : i.val < 114 then good18 i (by omega) h else if h : i.val < 120 then good19 i (by omega) h else if h : i.val < 126 then good20 i (by omega) h else if h : i.val < 132 then good21 i (by omega) h else if h : i.val < 138 then good22 i (by omega) h else if h : i.val < 144 then good23 i (by omega) h else if h : i.val < 150 then good24 i (by omega) h else if h : i.val < 156 then good25 i (by omega) h else if h : i.val < 162 then good26 i (by omega) h else if h : i.val < 168 then good27 i (by omega) h else if h : i.val < 174 then good28 i (by omega) h else if h : i.val < 180 then good29 i (by omega) h else if h : i.val < 186 then good30 i (by omega) h else if h : i.val < 192 then good31 i (by omega) h else if h : i.val < 198 then good32 i (by omega) h else if h : i.val < 204 then good33 i (by omega) h else if h : i.val < 210 then good34 i (by omega) h else if h : i.val < 216 then good35 i (by omega) h else if h : i.val < 222 then good36 i (by omega) h else if h : i.val < 228 then good37 i (by omega) h else if h : i.val < 234 then good38 i (by omega) h else good39 i (by omega) (by omega)

private theorem good (i : Fin 235) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40. -/
theorem borderRank_ge (F : Type) [Field F] :
    40 ≤ borderRank (structuredProduct (R := F) .skew .dense 5 5 5) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .skew .dense 5 5 5) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 235 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 40. -/
    theorem main (F : Type) [Field F] [CharZero F] :
        40 ≤ tensorRank (structuredProduct (R := F) .skew .dense 5 5 5) :=
      le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003256
