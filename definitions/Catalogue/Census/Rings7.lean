import Catalogue.Support.CensusRings

/-! Part 7 of 8 of the rings of order at most 31: F000459. This part holds 100 of the 785 rows of the
main list, in increasing order of the invariant `RingRow.invariant`. Each row is a ring given by the
orders of the cyclic factors of its additive group and its structure constants (`Census.RingRow`),
with the census key in a comment. The checks, one theorem for each chunk of at most 1 rows, are that
every row passes `RingRow.check`, which makes it a ring of order the product of its factor orders,
the values of the invariant, and that it increases. -/

namespace Catalogue.Census.Rings7

open Catalogue.Census

/-- Chunk 0 of the rows of part 7. -/
def chunk0 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000001000000000000000000001000000000000000000001
]

/-- Chunk 1 of the rows of part 7. -/
def chunk1 : List RingRow := [
  ⟨[4, 4], [2, 0, 2, 2, 2, 2, 0, 2]⟩  -- 4.4/20222202
]

/-- Chunk 2 of the rows of part 7. -/
def chunk2 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 2, 0, 1]⟩  -- 4.2.2/001000201010000010201000201
]

/-- Chunk 3 of the rows of part 7. -/
def chunk3 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000000000000000 x 3/0
]

/-- Chunk 4 of the rows of part 7. -/
def chunk4 : List RingRow := [
  ⟨[27], [9]⟩  -- 27/9
]

/-- Chunk 5 of the rows of part 7. -/
def chunk5 : List RingRow := [
  ⟨[4, 7], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/0 x 7/1
]

/-- Chunk 6 of the rows of part 7. -/
def chunk6 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000000000001000000000000000000001
]

/-- Chunk 7 of the rows of part 7. -/
def chunk7 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 4.2.2/000000200000000000200000010
]

/-- Chunk 8 of the rows of part 7. -/
def chunk8 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000200200000200000200200
]

/-- Chunk 9 of the rows of part 7. -/
def chunk9 : List RingRow := [
  ⟨[5, 5], [0, 1, 1, 2, 1, 2, 2, 0]⟩  -- 5.5/01121220
]

/-- Chunk 10 of the rows of part 7. -/
def chunk10 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200200000000000000000
]

/-- Chunk 11 of the rows of part 7. -/
def chunk11 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000001000000000001000100
]

/-- Chunk 12 of the rows of part 7. -/
def chunk12 : List RingRow := [
  ⟨[8, 2], [1, 0, 0, 0, 0, 1, 0, 0]⟩  -- 8.2/10000100
]

/-- Chunk 13 of the rows of part 7. -/
def chunk13 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/10010000 x 3/1
]

/-- Chunk 14 of the rows of part 7. -/
def chunk14 : List RingRow := [
  ⟨[2, 3, 5], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 3/0 x 5/1
]

/-- Chunk 15 of the rows of part 7. -/
def chunk15 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000001000000000010000000001
]

/-- Chunk 16 of the rows of part 7. -/
def chunk16 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/00000020 x 3/0
]

/-- Chunk 17 of the rows of part 7. -/
def chunk17 : List RingRow := [
  ⟨[27], [1]⟩  -- 27/1
]

/-- Chunk 18 of the rows of part 7. -/
def chunk18 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000000000000010 x 3/0
]

/-- Chunk 19 of the rows of part 7. -/
def chunk19 : List RingRow := [
  ⟨[4, 2, 3], [2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/20202000 x 3/1
]

/-- Chunk 20 of the rows of part 7. -/
def chunk20 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000001000000000000000000001000001000000000000001
]

/-- Chunk 21 of the rows of part 7. -/
def chunk21 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 2, 2, 0, 0, 2]⟩  -- 4.4/00022002
]

/-- Chunk 22 of the rows of part 7. -/
def chunk22 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2.2/000000000000000000000000001
]

/-- Chunk 23 of the rows of part 7. -/
def chunk23 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000200000000000000000
]

/-- Chunk 24 of the rows of part 7. -/
def chunk24 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000000010100010001
]

/-- Chunk 25 of the rows of part 7. -/
def chunk25 : List RingRow := [
  ⟨[8, 2], [2, 0, 4, 0, 4, 0, 0, 0]⟩  -- 8.2/20404000
]

/-- Chunk 26 of the rows of part 7. -/
def chunk26 : List RingRow := [
  ⟨[], []⟩  -- 0
]

/-- Chunk 27 of the rows of part 7. -/
def chunk27 : List RingRow := [
  ⟨[4, 4], [0, 0, 2, 0, 2, 0, 2, 0]⟩  -- 4.4/00202020
]

/-- Chunk 28 of the rows of part 7. -/
def chunk28 : List RingRow := [
  ⟨[4, 4], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.4/10000001
]

/-- Chunk 29 of the rows of part 7. -/
def chunk29 : List RingRow := [
  ⟨[3, 3], [0, 1, 1, 1, 1, 1, 1, 2]⟩  -- 3.3/01111112
]

/-- Chunk 30 of the rows of part 7. -/
def chunk30 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100010001010000000001000000
]

/-- Chunk 31 of the rows of part 7. -/
def chunk31 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/000000100000000010000000001
]

/-- Chunk 32 of the rows of part 7. -/
def chunk32 : List RingRow := [
  ⟨[4, 4], [0, 0, 2, 0, 0, 0, 0, 2]⟩  -- 4.4/00200002
]

/-- Chunk 33 of the rows of part 7. -/
def chunk33 : List RingRow := [
  ⟨[25], [0]⟩  -- 25/0
]

/-- Chunk 34 of the rows of part 7. -/
def chunk34 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00000010 x 5/0
]

/-- Chunk 35 of the rows of part 7. -/
def chunk35 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000000200000000000000
]

/-- Chunk 36 of the rows of part 7. -/
def chunk36 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000000000000000000000000
]

/-- Chunk 37 of the rows of part 7. -/
def chunk37 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000000000010000200000000
]

/-- Chunk 38 of the rows of part 7. -/
def chunk38 : List RingRow := [
  ⟨[2, 2, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/100000000000010000000000001 x 3/0
]

/-- Chunk 39 of the rows of part 7. -/
def chunk39 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00101001 x 5/1
]

/-- Chunk 40 of the rows of part 7. -/
def chunk40 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000001000010000001000000000101000010000100001
]

/-- Chunk 41 of the rows of part 7. -/
def chunk41 : List RingRow := [
  ⟨[4, 2], [0, 0, 0, 0, 2, 0, 2, 0]⟩  -- 4.2/00002020
]

/-- Chunk 42 of the rows of part 7. -/
def chunk42 : List RingRow := [
  ⟨[5, 5], [0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 5.5/00000010
]

/-- Chunk 43 of the rows of part 7. -/
def chunk43 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/00000001 x 3/0
]

/-- Chunk 44 of the rows of part 7. -/
def chunk44 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 3.3.3/000000000000000100000200000
]

/-- Chunk 45 of the rows of part 7. -/
def chunk45 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001201000201200000000000000
]

/-- Chunk 46 of the rows of part 7. -/
def chunk46 : List RingRow := [
  ⟨[2, 2, 7], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00100001 x 7/0
]

/-- Chunk 47 of the rows of part 7. -/
def chunk47 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00001001 x 5/0
]

/-- Chunk 48 of the rows of part 7. -/
def chunk48 : List RingRow := [
  ⟨[23], [1]⟩  -- 23/1
]

/-- Chunk 49 of the rows of part 7. -/
def chunk49 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000100000010000100001
]

/-- Chunk 50 of the rows of part 7. -/
def chunk50 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000100000100010 x 3/0
]

/-- Chunk 51 of the rows of part 7. -/
def chunk51 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001201000200200000000000000
]

/-- Chunk 52 of the rows of part 7. -/
def chunk52 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000010100001000010000000000010000000000000000100000000
]

/-- Chunk 53 of the rows of part 7. -/
def chunk53 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 0, 0, 0, 2]⟩  -- 4.4/00000002
]

/-- Chunk 54 of the rows of part 7. -/
def chunk54 : List RingRow := [
  ⟨[9, 3], [0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 9.3/01000000
]

/-- Chunk 55 of the rows of part 7. -/
def chunk55 : List RingRow := [
  ⟨[2, 9], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 9/1
]

/-- Chunk 56 of the rows of part 7. -/
def chunk56 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]⟩  -- 2.2.2/000000000000000100000100010
]

/-- Chunk 57 of the rows of part 7. -/
def chunk57 : List RingRow := [
  ⟨[9], [1]⟩  -- 9/1
]

/-- Chunk 58 of the rows of part 7. -/
def chunk58 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001201000001001000000000000
]

/-- Chunk 59 of the rows of part 7. -/
def chunk59 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200000010000200000000
]

/-- Chunk 60 of the rows of part 7. -/
def chunk60 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000001010000000000000000
]

/-- Chunk 61 of the rows of part 7. -/
def chunk61 : List RingRow := [
  ⟨[2, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2/0 x 3.3/01101001
]

/-- Chunk 62 of the rows of part 7. -/
def chunk62 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200000200000000200000
]

/-- Chunk 63 of the rows of part 7. -/
def chunk63 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000000000200000200200000
]

/-- Chunk 64 of the rows of part 7. -/
def chunk64 : List RingRow := [
  ⟨[2, 2, 3], [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/01111110 x 3/1
]

/-- Chunk 65 of the rows of part 7. -/
def chunk65 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001201000201000000000000000
]

/-- Chunk 66 of the rows of part 7. -/
def chunk66 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000200000000000000000
]

/-- Chunk 67 of the rows of part 7. -/
def chunk67 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00100001 x 3/0
]

/-- Chunk 68 of the rows of part 7. -/
def chunk68 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000000000000000000000200
]

/-- Chunk 69 of the rows of part 7. -/
def chunk69 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000010000100000001
]

/-- Chunk 70 of the rows of part 7. -/
def chunk70 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 0, 0, 0, 2, 2]⟩  -- 4.4/02000022
]

/-- Chunk 71 of the rows of part 7. -/
def chunk71 : List RingRow := [
  ⟨[9], [0]⟩  -- 9/0
]

/-- Chunk 72 of the rows of part 7. -/
def chunk72 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200200000000000200000
]

/-- Chunk 73 of the rows of part 7. -/
def chunk73 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000000000200000000200200
]

/-- Chunk 74 of the rows of part 7. -/
def chunk74 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/200000010000000000210000200
]

/-- Chunk 75 of the rows of part 7. -/
def chunk75 : List RingRow := [
  ⟨[4, 4], [0, 1, 1, 1, 1, 1, 1, 2]⟩  -- 4.4/01111112
]

/-- Chunk 76 of the rows of part 7. -/
def chunk76 : List RingRow := [
  ⟨[16], [0]⟩  -- 16/0
]

/-- Chunk 77 of the rows of part 7. -/
def chunk77 : List RingRow := [
  ⟨[8, 2], [1, 0, 0, 1, 0, 1, 0, 0]⟩  -- 8.2/10010100
]

/-- Chunk 78 of the rows of part 7. -/
def chunk78 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000010000000000010000000
]

/-- Chunk 79 of the rows of part 7. -/
def chunk79 : List RingRow := [
  ⟨[5, 5], [0, 0, 1, 0, 1, 0, 0, 1]⟩  -- 5.5/00101001
]

/-- Chunk 80 of the rows of part 7. -/
def chunk80 : List RingRow := [
  ⟨[4], [2]⟩  -- 4/2
]

/-- Chunk 81 of the rows of part 7. -/
def chunk81 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000200000200000200000000
]

/-- Chunk 82 of the rows of part 7. -/
def chunk82 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000200000000000200000000
]

/-- Chunk 83 of the rows of part 7. -/
def chunk83 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/000000100000010000000000001
]

/-- Chunk 84 of the rows of part 7. -/
def chunk84 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000000200000000000000
]

/-- Chunk 85 of the rows of part 7. -/
def chunk85 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000201001000000000000
]

/-- Chunk 86 of the rows of part 7. -/
def chunk86 : List RingRow := [
  ⟨[2, 7], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 7/1
]

/-- Chunk 87 of the rows of part 7. -/
def chunk87 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00101001 x 3/1
]

/-- Chunk 88 of the rows of part 7. -/
def chunk88 : List RingRow := [
  ⟨[2, 3], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 3/1
]

/-- Chunk 89 of the rows of part 7. -/
def chunk89 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001201000000000000000000000
]

/-- Chunk 90 of the rows of part 7. -/
def chunk90 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000100000100100 x 3/1
]

/-- Chunk 91 of the rows of part 7. -/
def chunk91 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000000000000200000200200
]

/-- Chunk 92 of the rows of part 7. -/
def chunk92 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000100000000000000000000001
]

/-- Chunk 93 of the rows of part 7. -/
def chunk93 : List RingRow := [
  ⟨[8, 2], [2, 0, 0, 0, 4, 0, 4, 0]⟩  -- 8.2/20004040
]

/-- Chunk 94 of the rows of part 7. -/
def chunk94 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000101010000000001010101
]

/-- Chunk 95 of the rows of part 7. -/
def chunk95 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 2, 0, 0, 2, 2]⟩  -- 4.4/02020022
]

/-- Chunk 96 of the rows of part 7. -/
def chunk96 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/10000001 x 3/0
]

/-- Chunk 97 of the rows of part 7. -/
def chunk97 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000000010100010001
]

/-- Chunk 98 of the rows of part 7. -/
def chunk98 : List RingRow := [
  ⟨[4, 7], [2, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/2 x 7/1
]

/-- Chunk 99 of the rows of part 7. -/
def chunk99 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/001000100000010000100000001
]

/-- The rows of part 7, in increasing order of the invariant. -/
def rows : List RingRow := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++
    chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++
    chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24
    ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++
    chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41
    ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++
    chunk50 ++ chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58
    ++ chunk59 ++ chunk60 ++ chunk61 ++ chunk62 ++ chunk63 ++ chunk64 ++ chunk65 ++ chunk66 ++
    chunk67 ++ chunk68 ++ chunk69 ++ chunk70 ++ chunk71 ++ chunk72 ++ chunk73 ++ chunk74 ++ chunk75
    ++ chunk76 ++ chunk77 ++ chunk78 ++ chunk79 ++ chunk80 ++ chunk81 ++ chunk82 ++ chunk83 ++
    chunk84 ++ chunk85 ++ chunk86 ++ chunk87 ++ chunk88 ++ chunk89 ++ chunk90 ++ chunk91 ++ chunk92
    ++ chunk93 ++ chunk94 ++ chunk95 ++ chunk96 ++ chunk97 ++ chunk98 ++ chunk99

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 0 pass `RingRow.check`. -/
theorem chunk0_check : chunk0.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 0. -/
theorem chunk0_values : chunk0.map RingRow.invariant = [55415983677187210256] := by
  decide +kernel

/-- The invariant increases along chunk 0 from 55351816055036910416. -/
theorem chunk0_ascending : ascendingOn RingRow.invariant 55351816055036910416 chunk0 = true := by
  rw [ascendingOn_eq_map, chunk0_values]
  decide

/-- The invariant of the last row of chunk 0. -/
theorem chunk0_last : lastOn RingRow.invariant 55351816055036910416 chunk0 = 55415983677187210256 := by
  rw [lastOn_eq_map, chunk0_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 1 pass `RingRow.check`. -/
theorem chunk1_check : chunk1.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 1. -/
theorem chunk1_values : chunk1.map RingRow.invariant = [55429971902888976144] := by
  decide +kernel

/-- The invariant increases along chunk 1 from 55415983677187210256. -/
theorem chunk1_ascending : ascendingOn RingRow.invariant 55415983677187210256 chunk1 = true := by
  rw [ascendingOn_eq_map, chunk1_values]
  decide

/-- The invariant of the last row of chunk 1. -/
theorem chunk1_last : lastOn RingRow.invariant 55415983677187210256 chunk1 = 55429971902888976144 := by
  rw [lastOn_eq_map, chunk1_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 2 pass `RingRow.check`. -/
theorem chunk2_check : chunk2.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 2. -/
theorem chunk2_values : chunk2.map RingRow.invariant = [55622867963206033552] := by
  decide +kernel

/-- The invariant increases along chunk 2 from 55429971902888976144. -/
theorem chunk2_ascending : ascendingOn RingRow.invariant 55429971902888976144 chunk2 = true := by
  rw [ascendingOn_eq_map, chunk2_values]
  decide

/-- The invariant of the last row of chunk 2. -/
theorem chunk2_last : lastOn RingRow.invariant 55429971902888976144 chunk2 = 55622867963206033552 := by
  rw [lastOn_eq_map, chunk2_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 3 pass `RingRow.check`. -/
theorem chunk3_check : chunk3.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 3. -/
theorem chunk3_values : chunk3.map RingRow.invariant = [55708893210309899416] := by
  decide +kernel

/-- The invariant increases along chunk 3 from 55622867963206033552. -/
theorem chunk3_ascending : ascendingOn RingRow.invariant 55622867963206033552 chunk3 = true := by
  rw [ascendingOn_eq_map, chunk3_values]
  decide

/-- The invariant of the last row of chunk 3. -/
theorem chunk3_last : lastOn RingRow.invariant 55622867963206033552 chunk3 = 55708893210309899416 := by
  rw [lastOn_eq_map, chunk3_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 4 pass `RingRow.check`. -/
theorem chunk4_check : chunk4.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 4. -/
theorem chunk4_values : chunk4.map RingRow.invariant = [55727309145618181083] := by
  decide +kernel

/-- The invariant increases along chunk 4 from 55708893210309899416. -/
theorem chunk4_ascending : ascendingOn RingRow.invariant 55708893210309899416 chunk4 = true := by
  rw [ascendingOn_eq_map, chunk4_values]
  decide

/-- The invariant of the last row of chunk 4. -/
theorem chunk4_last : lastOn RingRow.invariant 55708893210309899416 chunk4 = 55727309145618181083 := by
  rw [lastOn_eq_map, chunk4_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 5 pass `RingRow.check`. -/
theorem chunk5_check : chunk5.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 5. -/
theorem chunk5_values : chunk5.map RingRow.invariant = [55819006130655034172] := by
  decide +kernel

/-- The invariant increases along chunk 5 from 55727309145618181083. -/
theorem chunk5_ascending : ascendingOn RingRow.invariant 55727309145618181083 chunk5 = true := by
  rw [ascendingOn_eq_map, chunk5_values]
  decide

/-- The invariant of the last row of chunk 5. -/
theorem chunk5_last : lastOn RingRow.invariant 55727309145618181083 chunk5 = 55819006130655034172 := by
  rw [lastOn_eq_map, chunk5_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 6 pass `RingRow.check`. -/
theorem chunk6_check : chunk6.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 6. -/
theorem chunk6_values : chunk6.map RingRow.invariant = [56151324879052573680] := by
  decide +kernel

/-- The invariant increases along chunk 6 from 55819006130655034172. -/
theorem chunk6_ascending : ascendingOn RingRow.invariant 55819006130655034172 chunk6 = true := by
  rw [ascendingOn_eq_map, chunk6_values]
  decide

/-- The invariant of the last row of chunk 6. -/
theorem chunk6_last : lastOn RingRow.invariant 55819006130655034172 chunk6 = 56151324879052573680 := by
  rw [lastOn_eq_map, chunk6_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 7 pass `RingRow.check`. -/
theorem chunk7_check : chunk7.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 7. -/
theorem chunk7_values : chunk7.map RingRow.invariant = [56368714449572731728] := by
  decide +kernel

/-- The invariant increases along chunk 7 from 56151324879052573680. -/
theorem chunk7_ascending : ascendingOn RingRow.invariant 56151324879052573680 chunk7 = true := by
  rw [ascendingOn_eq_map, chunk7_values]
  decide

/-- The invariant of the last row of chunk 7. -/
theorem chunk7_last : lastOn RingRow.invariant 56151324879052573680 chunk7 = 56368714449572731728 := by
  rw [lastOn_eq_map, chunk7_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 8 pass `RingRow.check`. -/
theorem chunk8_check : chunk8.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 8. -/
theorem chunk8_values : chunk8.map RingRow.invariant = [56427833543892703440] := by
  decide +kernel

/-- The invariant increases along chunk 8 from 56368714449572731728. -/
theorem chunk8_ascending : ascendingOn RingRow.invariant 56368714449572731728 chunk8 = true := by
  rw [ascendingOn_eq_map, chunk8_values]
  decide

/-- The invariant of the last row of chunk 8. -/
theorem chunk8_last : lastOn RingRow.invariant 56368714449572731728 chunk8 = 56427833543892703440 := by
  rw [lastOn_eq_map, chunk8_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 9 pass `RingRow.check`. -/
theorem chunk9_check : chunk9.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 9. -/
theorem chunk9_values : chunk9.map RingRow.invariant = [56474629516019911289] := by
  decide +kernel

/-- The invariant increases along chunk 9 from 56427833543892703440. -/
theorem chunk9_ascending : ascendingOn RingRow.invariant 56427833543892703440 chunk9 = true := by
  rw [ascendingOn_eq_map, chunk9_values]
  decide

/-- The invariant of the last row of chunk 9. -/
theorem chunk9_last : lastOn RingRow.invariant 56427833543892703440 chunk9 = 56474629516019911289 := by
  rw [lastOn_eq_map, chunk9_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 10 pass `RingRow.check`. -/
theorem chunk10_check : chunk10.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 10. -/
theorem chunk10_values : chunk10.map RingRow.invariant = [56504755995449948720] := by
  decide +kernel

/-- The invariant increases along chunk 10 from 56474629516019911289. -/
theorem chunk10_ascending : ascendingOn RingRow.invariant 56474629516019911289 chunk10 = true := by
  rw [ascendingOn_eq_map, chunk10_values]
  decide

/-- The invariant of the last row of chunk 10. -/
theorem chunk10_last : lastOn RingRow.invariant 56474629516019911289 chunk10 = 56504755995449948720 := by
  rw [lastOn_eq_map, chunk10_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 11 pass `RingRow.check`. -/
theorem chunk11_check : chunk11.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 11. -/
theorem chunk11_values : chunk11.map RingRow.invariant = [56634300059003032528] := by
  decide +kernel

/-- The invariant increases along chunk 11 from 56504755995449948720. -/
theorem chunk11_ascending : ascendingOn RingRow.invariant 56504755995449948720 chunk11 = true := by
  rw [ascendingOn_eq_map, chunk11_values]
  decide

/-- The invariant of the last row of chunk 11. -/
theorem chunk11_last : lastOn RingRow.invariant 56504755995449948720 chunk11 = 56634300059003032528 := by
  rw [lastOn_eq_map, chunk11_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 12 pass `RingRow.check`. -/
theorem chunk12_check : chunk12.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 12. -/
theorem chunk12_values : chunk12.map RingRow.invariant = [56682552940442573616] := by
  decide +kernel

/-- The invariant increases along chunk 12 from 56634300059003032528. -/
theorem chunk12_ascending : ascendingOn RingRow.invariant 56634300059003032528 chunk12 = true := by
  rw [ascendingOn_eq_map, chunk12_values]
  decide

/-- The invariant of the last row of chunk 12. -/
theorem chunk12_last : lastOn RingRow.invariant 56634300059003032528 chunk12 = 56682552940442573616 := by
  rw [lastOn_eq_map, chunk12_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 13 pass `RingRow.check`. -/
theorem chunk13_check : chunk13.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 13. -/
theorem chunk13_values : chunk13.map RingRow.invariant = [56963245764420618584] := by
  decide +kernel

/-- The invariant increases along chunk 13 from 56682552940442573616. -/
theorem chunk13_ascending : ascendingOn RingRow.invariant 56682552940442573616 chunk13 = true := by
  rw [ascendingOn_eq_map, chunk13_values]
  decide

/-- The invariant of the last row of chunk 13. -/
theorem chunk13_last : lastOn RingRow.invariant 56682552940442573616 chunk13 = 56963245764420618584 := by
  rw [lastOn_eq_map, chunk13_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 14 pass `RingRow.check`. -/
theorem chunk14_check : chunk14.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 14. -/
theorem chunk14_values : chunk14.map RingRow.invariant = [57128204127973327646] := by
  decide +kernel

/-- The invariant increases along chunk 14 from 56963245764420618584. -/
theorem chunk14_ascending : ascendingOn RingRow.invariant 56963245764420618584 chunk14 = true := by
  rw [ascendingOn_eq_map, chunk14_values]
  decide

/-- The invariant of the last row of chunk 14. -/
theorem chunk14_last : lastOn RingRow.invariant 56963245764420618584 chunk14 = 57128204127973327646 := by
  rw [lastOn_eq_map, chunk14_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 15 pass `RingRow.check`. -/
theorem chunk15_check : chunk15.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 15. -/
theorem chunk15_values : chunk15.map RingRow.invariant = [57132597403630030608] := by
  decide +kernel

/-- The invariant increases along chunk 15 from 57128204127973327646. -/
theorem chunk15_ascending : ascendingOn RingRow.invariant 57128204127973327646 chunk15 = true := by
  rw [ascendingOn_eq_map, chunk15_values]
  decide

/-- The invariant of the last row of chunk 15. -/
theorem chunk15_last : lastOn RingRow.invariant 57128204127973327646 chunk15 = 57132597403630030608 := by
  rw [lastOn_eq_map, chunk15_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 16 pass `RingRow.check`. -/
theorem chunk16_check : chunk16.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 16. -/
theorem chunk16_values : chunk16.map RingRow.invariant = [57354515649831044760] := by
  decide +kernel

/-- The invariant increases along chunk 16 from 57132597403630030608. -/
theorem chunk16_ascending : ascendingOn RingRow.invariant 57132597403630030608 chunk16 = true := by
  rw [ascendingOn_eq_map, chunk16_values]
  decide

/-- The invariant of the last row of chunk 16. -/
theorem chunk16_last : lastOn RingRow.invariant 57132597403630030608 chunk16 = 57354515649831044760 := by
  rw [lastOn_eq_map, chunk16_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 17 pass `RingRow.check`. -/
theorem chunk17_check : chunk17.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 17. -/
theorem chunk17_values : chunk17.map RingRow.invariant = [57476780327835700571] := by
  decide +kernel

/-- The invariant increases along chunk 17 from 57354515649831044760. -/
theorem chunk17_ascending : ascendingOn RingRow.invariant 57354515649831044760 chunk17 = true := by
  rw [ascendingOn_eq_map, chunk17_values]
  decide

/-- The invariant of the last row of chunk 17. -/
theorem chunk17_last : lastOn RingRow.invariant 57354515649831044760 chunk17 = 57476780327835700571 := by
  rw [lastOn_eq_map, chunk17_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 18 pass `RingRow.check`. -/
theorem chunk18_check : chunk18.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 18. -/
theorem chunk18_values : chunk18.map RingRow.invariant = [57479916039682519032] := by
  decide +kernel

/-- The invariant increases along chunk 18 from 57476780327835700571. -/
theorem chunk18_ascending : ascendingOn RingRow.invariant 57476780327835700571 chunk18 = true := by
  rw [ascendingOn_eq_map, chunk18_values]
  decide

/-- The invariant of the last row of chunk 18. -/
theorem chunk18_last : lastOn RingRow.invariant 57476780327835700571 chunk18 = 57479916039682519032 := by
  rw [lastOn_eq_map, chunk18_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 19 pass `RingRow.check`. -/
theorem chunk19_check : chunk19.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 19. -/
theorem chunk19_values : chunk19.map RingRow.invariant = [57672645906988626168] := by
  decide +kernel

/-- The invariant increases along chunk 19 from 57479916039682519032. -/
theorem chunk19_ascending : ascendingOn RingRow.invariant 57479916039682519032 chunk19 = true := by
  rw [ascendingOn_eq_map, chunk19_values]
  decide

/-- The invariant of the last row of chunk 19. -/
theorem chunk19_last : lastOn RingRow.invariant 57479916039682519032 chunk19 = 57672645906988626168 := by
  rw [lastOn_eq_map, chunk19_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 20 pass `RingRow.check`. -/
theorem chunk20_check : chunk20.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 20. -/
theorem chunk20_values : chunk20.map RingRow.invariant = [57835097681299185776] := by
  decide +kernel

/-- The invariant increases along chunk 20 from 57672645906988626168. -/
theorem chunk20_ascending : ascendingOn RingRow.invariant 57672645906988626168 chunk20 = true := by
  rw [ascendingOn_eq_map, chunk20_values]
  decide

/-- The invariant of the last row of chunk 20. -/
theorem chunk20_last : lastOn RingRow.invariant 57672645906988626168 chunk20 = 57835097681299185776 := by
  rw [lastOn_eq_map, chunk20_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 21 pass `RingRow.check`. -/
theorem chunk21_check : chunk21.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 21. -/
theorem chunk21_values : chunk21.map RingRow.invariant = [57956578330884920016] := by
  decide +kernel

/-- The invariant increases along chunk 21 from 57835097681299185776. -/
theorem chunk21_ascending : ascendingOn RingRow.invariant 57835097681299185776 chunk21 = true := by
  rw [ascendingOn_eq_map, chunk21_values]
  decide

/-- The invariant of the last row of chunk 21. -/
theorem chunk21_last : lastOn RingRow.invariant 57835097681299185776 chunk21 = 57956578330884920016 := by
  rw [lastOn_eq_map, chunk21_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 22 pass `RingRow.check`. -/
theorem chunk22_check : chunk22.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 22. -/
theorem chunk22_values : chunk22.map RingRow.invariant = [58057153633769072144] := by
  decide +kernel

/-- The invariant increases along chunk 22 from 57956578330884920016. -/
theorem chunk22_ascending : ascendingOn RingRow.invariant 57956578330884920016 chunk22 = true := by
  rw [ascendingOn_eq_map, chunk22_values]
  decide

/-- The invariant of the last row of chunk 22. -/
theorem chunk22_last : lastOn RingRow.invariant 57956578330884920016 chunk22 = 58057153633769072144 := by
  rw [lastOn_eq_map, chunk22_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 23 pass `RingRow.check`. -/
theorem chunk23_check : chunk23.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 23. -/
theorem chunk23_values : chunk23.map RingRow.invariant = [58137857182588416560] := by
  decide +kernel

/-- The invariant increases along chunk 23 from 58057153633769072144. -/
theorem chunk23_ascending : ascendingOn RingRow.invariant 58057153633769072144 chunk23 = true := by
  rw [ascendingOn_eq_map, chunk23_values]
  decide

/-- The invariant of the last row of chunk 23. -/
theorem chunk23_last : lastOn RingRow.invariant 58057153633769072144 chunk23 = 58137857182588416560 := by
  rw [lastOn_eq_map, chunk23_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 24 pass `RingRow.check`. -/
theorem chunk24_check : chunk24.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 24. -/
theorem chunk24_values : chunk24.map RingRow.invariant = [58213927843624363899] := by
  decide +kernel

/-- The invariant increases along chunk 24 from 58137857182588416560. -/
theorem chunk24_ascending : ascendingOn RingRow.invariant 58137857182588416560 chunk24 = true := by
  rw [ascendingOn_eq_map, chunk24_values]
  decide

/-- The invariant of the last row of chunk 24. -/
theorem chunk24_last : lastOn RingRow.invariant 58137857182588416560 chunk24 = 58213927843624363899 := by
  rw [lastOn_eq_map, chunk24_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 25 pass `RingRow.check`. -/
theorem chunk25_check : chunk25.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 25. -/
theorem chunk25_values : chunk25.map RingRow.invariant = [58257833227570821776] := by
  decide +kernel

/-- The invariant increases along chunk 25 from 58213927843624363899. -/
theorem chunk25_ascending : ascendingOn RingRow.invariant 58213927843624363899 chunk25 = true := by
  rw [ascendingOn_eq_map, chunk25_values]
  decide

/-- The invariant of the last row of chunk 25. -/
theorem chunk25_last : lastOn RingRow.invariant 58213927843624363899 chunk25 = 58257833227570821776 := by
  rw [lastOn_eq_map, chunk25_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 26 pass `RingRow.check`. -/
theorem chunk26_check : chunk26.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 26. -/
theorem chunk26_values : chunk26.map RingRow.invariant = [58273219349326962817] := by
  decide +kernel

/-- The invariant increases along chunk 26 from 58257833227570821776. -/
theorem chunk26_ascending : ascendingOn RingRow.invariant 58257833227570821776 chunk26 = true := by
  rw [ascendingOn_eq_map, chunk26_values]
  decide

/-- The invariant of the last row of chunk 26. -/
theorem chunk26_last : lastOn RingRow.invariant 58257833227570821776 chunk26 = 58273219349326962817 := by
  rw [lastOn_eq_map, chunk26_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 27 pass `RingRow.check`. -/
theorem chunk27_check : chunk27.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 27. -/
theorem chunk27_values : chunk27.map RingRow.invariant = [58467286100388418704] := by
  decide +kernel

/-- The invariant increases along chunk 27 from 58273219349326962817. -/
theorem chunk27_ascending : ascendingOn RingRow.invariant 58273219349326962817 chunk27 = true := by
  rw [ascendingOn_eq_map, chunk27_values]
  decide

/-- The invariant of the last row of chunk 27. -/
theorem chunk27_last : lastOn RingRow.invariant 58273219349326962817 chunk27 = 58467286100388418704 := by
  rw [lastOn_eq_map, chunk27_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 28 pass `RingRow.check`. -/
theorem chunk28_check : chunk28.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 28. -/
theorem chunk28_values : chunk28.map RingRow.invariant = [58732999876519907408] := by
  decide +kernel

/-- The invariant increases along chunk 28 from 58467286100388418704. -/
theorem chunk28_ascending : ascendingOn RingRow.invariant 58467286100388418704 chunk28 = true := by
  rw [ascendingOn_eq_map, chunk28_values]
  decide

/-- The invariant of the last row of chunk 28. -/
theorem chunk28_last : lastOn RingRow.invariant 58467286100388418704 chunk28 = 58732999876519907408 := by
  rw [lastOn_eq_map, chunk28_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 29 pass `RingRow.check`. -/
theorem chunk29_check : chunk29.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 29. -/
theorem chunk29_values : chunk29.map RingRow.invariant = [58859984060433675401] := by
  decide +kernel

/-- The invariant increases along chunk 29 from 58732999876519907408. -/
theorem chunk29_ascending : ascendingOn RingRow.invariant 58732999876519907408 chunk29 = true := by
  rw [ascendingOn_eq_map, chunk29_values]
  decide

/-- The invariant of the last row of chunk 29. -/
theorem chunk29_last : lastOn RingRow.invariant 58732999876519907408 chunk29 = 58859984060433675401 := by
  rw [lastOn_eq_map, chunk29_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 30 pass `RingRow.check`. -/
theorem chunk30_check : chunk30.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 30. -/
theorem chunk30_values : chunk30.map RingRow.invariant = [58999798425260254416] := by
  decide +kernel

/-- The invariant increases along chunk 30 from 58859984060433675401. -/
theorem chunk30_ascending : ascendingOn RingRow.invariant 58859984060433675401 chunk30 = true := by
  rw [ascendingOn_eq_map, chunk30_values]
  decide

/-- The invariant of the last row of chunk 30. -/
theorem chunk30_last : lastOn RingRow.invariant 58859984060433675401 chunk30 = 58999798425260254416 := by
  rw [lastOn_eq_map, chunk30_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 31 pass `RingRow.check`. -/
theorem chunk31_check : chunk31.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 31. -/
theorem chunk31_values : chunk31.map RingRow.invariant = [59017218110276911675] := by
  decide +kernel

/-- The invariant increases along chunk 31 from 58999798425260254416. -/
theorem chunk31_ascending : ascendingOn RingRow.invariant 58999798425260254416 chunk31 = true := by
  rw [ascendingOn_eq_map, chunk31_values]
  decide

/-- The invariant of the last row of chunk 31. -/
theorem chunk31_last : lastOn RingRow.invariant 58999798425260254416 chunk31 = 59017218110276911675 := by
  rw [lastOn_eq_map, chunk31_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 32 pass `RingRow.check`. -/
theorem chunk32_check : chunk32.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 32. -/
theorem chunk32_values : chunk32.map RingRow.invariant = [59044519392843223728] := by
  decide +kernel

/-- The invariant increases along chunk 32 from 59017218110276911675. -/
theorem chunk32_ascending : ascendingOn RingRow.invariant 59017218110276911675 chunk32 = true := by
  rw [ascendingOn_eq_map, chunk32_values]
  decide

/-- The invariant of the last row of chunk 32. -/
theorem chunk32_last : lastOn RingRow.invariant 59017218110276911675 chunk32 = 59044519392843223728 := by
  rw [lastOn_eq_map, chunk32_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 33 pass `RingRow.check`. -/
theorem chunk33_check : chunk33.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 33. -/
theorem chunk33_values : chunk33.map RingRow.invariant = [59061179708342545113] := by
  decide +kernel

/-- The invariant increases along chunk 33 from 59044519392843223728. -/
theorem chunk33_ascending : ascendingOn RingRow.invariant 59044519392843223728 chunk33 = true := by
  rw [ascendingOn_eq_map, chunk33_values]
  decide

/-- The invariant of the last row of chunk 33. -/
theorem chunk33_last : lastOn RingRow.invariant 59044519392843223728 chunk33 = 59061179708342545113 := by
  rw [lastOn_eq_map, chunk33_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 34 pass `RingRow.check`. -/
theorem chunk34_check : chunk34.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 34. -/
theorem chunk34_values : chunk34.map RingRow.invariant = [59110861425183359924] := by
  decide +kernel

/-- The invariant increases along chunk 34 from 59061179708342545113. -/
theorem chunk34_ascending : ascendingOn RingRow.invariant 59061179708342545113 chunk34 = true := by
  rw [ascendingOn_eq_map, chunk34_values]
  decide

/-- The invariant of the last row of chunk 34. -/
theorem chunk34_last : lastOn RingRow.invariant 59061179708342545113 chunk34 = 59110861425183359924 := by
  rw [lastOn_eq_map, chunk34_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 35 pass `RingRow.check`. -/
theorem chunk35_check : chunk35.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 35. -/
theorem chunk35_values : chunk35.map RingRow.invariant = [59290828083407710000] := by
  decide +kernel

/-- The invariant increases along chunk 35 from 59110861425183359924. -/
theorem chunk35_ascending : ascendingOn RingRow.invariant 59110861425183359924 chunk35 = true := by
  rw [ascendingOn_eq_map, chunk35_values]
  decide

/-- The invariant of the last row of chunk 35. -/
theorem chunk35_last : lastOn RingRow.invariant 59110861425183359924 chunk35 = 59290828083407710000 := by
  rw [lastOn_eq_map, chunk35_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 36 pass `RingRow.check`. -/
theorem chunk36_check : chunk36.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 36. -/
theorem chunk36_values : chunk36.map RingRow.invariant = [59491572122752871824] := by
  decide +kernel

/-- The invariant increases along chunk 36 from 59290828083407710000. -/
theorem chunk36_ascending : ascendingOn RingRow.invariant 59290828083407710000 chunk36 = true := by
  rw [ascendingOn_eq_map, chunk36_values]
  decide

/-- The invariant of the last row of chunk 36. -/
theorem chunk36_last : lastOn RingRow.invariant 59290828083407710000 chunk36 = 59491572122752871824 := by
  rw [lastOn_eq_map, chunk36_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 37 pass `RingRow.check`. -/
theorem chunk37_check : chunk37.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 37. -/
theorem chunk37_values : chunk37.map RingRow.invariant = [59755671333614893552] := by
  decide +kernel

/-- The invariant increases along chunk 37 from 59491572122752871824. -/
theorem chunk37_ascending : ascendingOn RingRow.invariant 59491572122752871824 chunk37 = true := by
  rw [ascendingOn_eq_map, chunk37_values]
  decide

/-- The invariant of the last row of chunk 37. -/
theorem chunk37_last : lastOn RingRow.invariant 59491572122752871824 chunk37 = 59755671333614893552 := by
  rw [lastOn_eq_map, chunk37_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 38 pass `RingRow.check`. -/
theorem chunk38_check : chunk38.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 38. -/
theorem chunk38_values : chunk38.map RingRow.invariant = [59775697474018675832] := by
  decide +kernel

/-- The invariant increases along chunk 38 from 59755671333614893552. -/
theorem chunk38_ascending : ascendingOn RingRow.invariant 59755671333614893552 chunk38 = true := by
  rw [ascendingOn_eq_map, chunk38_values]
  decide

/-- The invariant of the last row of chunk 38. -/
theorem chunk38_last : lastOn RingRow.invariant 59755671333614893552 chunk38 = 59775697474018675832 := by
  rw [lastOn_eq_map, chunk38_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 39 pass `RingRow.check`. -/
theorem chunk39_check : chunk39.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 39. -/
theorem chunk39_values : chunk39.map RingRow.invariant = [59848726938579704628] := by
  decide +kernel

/-- The invariant increases along chunk 39 from 59775697474018675832. -/
theorem chunk39_ascending : ascendingOn RingRow.invariant 59775697474018675832 chunk39 = true := by
  rw [ascendingOn_eq_map, chunk39_values]
  decide

/-- The invariant of the last row of chunk 39. -/
theorem chunk39_last : lastOn RingRow.invariant 59775697474018675832 chunk39 = 59848726938579704628 := by
  rw [lastOn_eq_map, chunk39_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 40 pass `RingRow.check`. -/
theorem chunk40_check : chunk40.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 40. -/
theorem chunk40_values : chunk40.map RingRow.invariant = [59888552764101264144] := by
  decide +kernel

/-- The invariant increases along chunk 40 from 59848726938579704628. -/
theorem chunk40_ascending : ascendingOn RingRow.invariant 59848726938579704628 chunk40 = true := by
  rw [ascendingOn_eq_map, chunk40_values]
  decide

/-- The invariant of the last row of chunk 40. -/
theorem chunk40_last : lastOn RingRow.invariant 59848726938579704628 chunk40 = 59888552764101264144 := by
  rw [lastOn_eq_map, chunk40_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 41 pass `RingRow.check`. -/
theorem chunk41_check : chunk41.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 41. -/
theorem chunk41_values : chunk41.map RingRow.invariant = [59909357793778875016] := by
  decide +kernel

/-- The invariant increases along chunk 41 from 59888552764101264144. -/
theorem chunk41_ascending : ascendingOn RingRow.invariant 59888552764101264144 chunk41 = true := by
  rw [ascendingOn_eq_map, chunk41_values]
  decide

/-- The invariant of the last row of chunk 41. -/
theorem chunk41_last : lastOn RingRow.invariant 59888552764101264144 chunk41 = 59909357793778875016 := by
  rw [lastOn_eq_map, chunk41_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 42 pass `RingRow.check`. -/
theorem chunk42_check : chunk42.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 42. -/
theorem chunk42_values : chunk42.map RingRow.invariant = [60091761968293047801] := by
  decide +kernel

/-- The invariant increases along chunk 42 from 59909357793778875016. -/
theorem chunk42_ascending : ascendingOn RingRow.invariant 59909357793778875016 chunk42 = true := by
  rw [ascendingOn_eq_map, chunk42_values]
  decide

/-- The invariant of the last row of chunk 42. -/
theorem chunk42_last : lastOn RingRow.invariant 59909357793778875016 chunk42 = 60091761968293047801 := by
  rw [lastOn_eq_map, chunk42_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 43 pass `RingRow.check`. -/
theorem chunk43_check : chunk43.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 43. -/
theorem chunk43_values : chunk43.map RingRow.invariant = [60264505128287957240] := by
  decide +kernel

/-- The invariant increases along chunk 43 from 60091761968293047801. -/
theorem chunk43_ascending : ascendingOn RingRow.invariant 60091761968293047801 chunk43 = true := by
  rw [ascendingOn_eq_map, chunk43_values]
  decide

/-- The invariant of the last row of chunk 43. -/
theorem chunk43_last : lastOn RingRow.invariant 60091761968293047801 chunk43 = 60264505128287957240 := by
  rw [lastOn_eq_map, chunk43_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 44 pass `RingRow.check`. -/
theorem chunk44_check : chunk44.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 44. -/
theorem chunk44_values : chunk44.map RingRow.invariant = [60324778803196347387] := by
  decide +kernel

/-- The invariant increases along chunk 44 from 60264505128287957240. -/
theorem chunk44_ascending : ascendingOn RingRow.invariant 60264505128287957240 chunk44 = true := by
  rw [ascendingOn_eq_map, chunk44_values]
  decide

/-- The invariant of the last row of chunk 44. -/
theorem chunk44_last : lastOn RingRow.invariant 60264505128287957240 chunk44 = 60324778803196347387 := by
  rw [lastOn_eq_map, chunk44_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 45 pass `RingRow.check`. -/
theorem chunk45_check : chunk45.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 45. -/
theorem chunk45_values : chunk45.map RingRow.invariant = [60434601889873943440] := by
  decide +kernel

/-- The invariant increases along chunk 45 from 60324778803196347387. -/
theorem chunk45_ascending : ascendingOn RingRow.invariant 60324778803196347387 chunk45 = true := by
  rw [ascendingOn_eq_map, chunk45_values]
  decide

/-- The invariant of the last row of chunk 45. -/
theorem chunk45_last : lastOn RingRow.invariant 60324778803196347387 chunk45 = 60434601889873943440 := by
  rw [lastOn_eq_map, chunk45_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 46 pass `RingRow.check`. -/
theorem chunk46_check : chunk46.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 46. -/
theorem chunk46_values : chunk46.map RingRow.invariant = [60455693420160618620] := by
  decide +kernel

/-- The invariant increases along chunk 46 from 60434601889873943440. -/
theorem chunk46_ascending : ascendingOn RingRow.invariant 60434601889873943440 chunk46 = true := by
  rw [ascendingOn_eq_map, chunk46_values]
  decide

/-- The invariant of the last row of chunk 46. -/
theorem chunk46_last : lastOn RingRow.invariant 60434601889873943440 chunk46 = 60455693420160618620 := by
  rw [lastOn_eq_map, chunk46_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 47 pass `RingRow.check`. -/
theorem chunk47_check : chunk47.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 47. -/
theorem chunk47_values : chunk47.map RingRow.invariant = [60491144318952336660] := by
  decide +kernel

/-- The invariant increases along chunk 47 from 60455693420160618620. -/
theorem chunk47_ascending : ascendingOn RingRow.invariant 60455693420160618620 chunk47 = true := by
  rw [ascendingOn_eq_map, chunk47_values]
  decide

/-- The invariant of the last row of chunk 47. -/
theorem chunk47_last : lastOn RingRow.invariant 60455693420160618620 chunk47 = 60491144318952336660 := by
  rw [lastOn_eq_map, chunk47_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 48 pass `RingRow.check`. -/
theorem chunk48_check : chunk48.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 48. -/
theorem chunk48_values : chunk48.map RingRow.invariant = [60577561133023187735] := by
  decide +kernel

/-- The invariant increases along chunk 48 from 60491144318952336660. -/
theorem chunk48_ascending : ascendingOn RingRow.invariant 60491144318952336660 chunk48 = true := by
  rw [ascendingOn_eq_map, chunk48_values]
  decide

/-- The invariant of the last row of chunk 48. -/
theorem chunk48_last : lastOn RingRow.invariant 60491144318952336660 chunk48 = 60577561133023187735 := by
  rw [lastOn_eq_map, chunk48_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 49 pass `RingRow.check`. -/
theorem chunk49_check : chunk49.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 49. -/
theorem chunk49_values : chunk49.map RingRow.invariant = [60804705106758922640] := by
  decide +kernel

/-- The invariant increases along chunk 49 from 60577561133023187735. -/
theorem chunk49_ascending : ascendingOn RingRow.invariant 60577561133023187735 chunk49 = true := by
  rw [ascendingOn_eq_map, chunk49_values]
  decide

/-- The invariant of the last row of chunk 49. -/
theorem chunk49_last : lastOn RingRow.invariant 60577561133023187735 chunk49 = 60804705106758922640 := by
  rw [lastOn_eq_map, chunk49_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 50 pass `RingRow.check`. -/
theorem chunk50_check : chunk50.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 50. -/
theorem chunk50_values : chunk50.map RingRow.invariant = [60891569934168233208] := by
  decide +kernel

/-- The invariant increases along chunk 50 from 60804705106758922640. -/
theorem chunk50_ascending : ascendingOn RingRow.invariant 60804705106758922640 chunk50 = true := by
  rw [ascendingOn_eq_map, chunk50_values]
  decide

/-- The invariant of the last row of chunk 50. -/
theorem chunk50_last : lastOn RingRow.invariant 60804705106758922640 chunk50 = 60891569934168233208 := by
  rw [lastOn_eq_map, chunk50_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 51 pass `RingRow.check`. -/
theorem chunk51_check : chunk51.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 51. -/
theorem chunk51_values : chunk51.map RingRow.invariant = [61034306165289814768] := by
  decide +kernel

/-- The invariant increases along chunk 51 from 60891569934168233208. -/
theorem chunk51_ascending : ascendingOn RingRow.invariant 60891569934168233208 chunk51 = true := by
  rw [ascendingOn_eq_map, chunk51_values]
  decide

/-- The invariant of the last row of chunk 51. -/
theorem chunk51_last : lastOn RingRow.invariant 60891569934168233208 chunk51 = 61034306165289814768 := by
  rw [lastOn_eq_map, chunk51_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 52 pass `RingRow.check`. -/
theorem chunk52_check : chunk52.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 52. -/
theorem chunk52_values : chunk52.map RingRow.invariant = [61120577297487828752] := by
  decide +kernel

/-- The invariant increases along chunk 52 from 61034306165289814768. -/
theorem chunk52_ascending : ascendingOn RingRow.invariant 61034306165289814768 chunk52 = true := by
  rw [ascendingOn_eq_map, chunk52_values]
  decide

/-- The invariant of the last row of chunk 52. -/
theorem chunk52_last : lastOn RingRow.invariant 61034306165289814768 chunk52 = 61120577297487828752 := by
  rw [lastOn_eq_map, chunk52_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 53 pass `RingRow.check`. -/
theorem chunk53_check : chunk53.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 53. -/
theorem chunk53_values : chunk53.map RingRow.invariant = [61164107495411408848] := by
  decide +kernel

/-- The invariant increases along chunk 53 from 61120577297487828752. -/
theorem chunk53_ascending : ascendingOn RingRow.invariant 61120577297487828752 chunk53 = true := by
  rw [ascendingOn_eq_map, chunk53_values]
  decide

/-- The invariant of the last row of chunk 53. -/
theorem chunk53_last : lastOn RingRow.invariant 61120577297487828752 chunk53 = 61164107495411408848 := by
  rw [lastOn_eq_map, chunk53_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 54 pass `RingRow.check`. -/
theorem chunk54_check : chunk54.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 54. -/
theorem chunk54_values : chunk54.map RingRow.invariant = [61521866420761318299] := by
  decide +kernel

/-- The invariant increases along chunk 54 from 61164107495411408848. -/
theorem chunk54_ascending : ascendingOn RingRow.invariant 61164107495411408848 chunk54 = true := by
  rw [ascendingOn_eq_map, chunk54_values]
  decide

/-- The invariant of the last row of chunk 54. -/
theorem chunk54_last : lastOn RingRow.invariant 61164107495411408848 chunk54 = 61521866420761318299 := by
  rw [lastOn_eq_map, chunk54_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 55 pass `RingRow.check`. -/
theorem chunk55_check : chunk55.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 55. -/
theorem chunk55_values : chunk55.map RingRow.invariant = [61538498134481291698] := by
  decide +kernel

/-- The invariant increases along chunk 55 from 61521866420761318299. -/
theorem chunk55_ascending : ascendingOn RingRow.invariant 61521866420761318299 chunk55 = true := by
  rw [ascendingOn_eq_map, chunk55_values]
  decide

/-- The invariant of the last row of chunk 55. -/
theorem chunk55_last : lastOn RingRow.invariant 61521866420761318299 chunk55 = 61538498134481291698 := by
  rw [lastOn_eq_map, chunk55_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 56 pass `RingRow.check`. -/
theorem chunk56_check : chunk56.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 56. -/
theorem chunk56_values : chunk56.map RingRow.invariant = [61558282250329561800] := by
  decide +kernel

/-- The invariant increases along chunk 56 from 61538498134481291698. -/
theorem chunk56_ascending : ascendingOn RingRow.invariant 61538498134481291698 chunk56 = true := by
  rw [ascendingOn_eq_map, chunk56_values]
  decide

/-- The invariant of the last row of chunk 56. -/
theorem chunk56_last : lastOn RingRow.invariant 61538498134481291698 chunk56 = 61558282250329561800 := by
  rw [lastOn_eq_map, chunk56_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 57 pass `RingRow.check`. -/
theorem chunk57_check : chunk57.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 57. -/
theorem chunk57_values : chunk57.map RingRow.invariant = [61577884277288415657] := by
  decide +kernel

/-- The invariant increases along chunk 57 from 61558282250329561800. -/
theorem chunk57_ascending : ascendingOn RingRow.invariant 61558282250329561800 chunk57 = true := by
  rw [ascendingOn_eq_map, chunk57_values]
  decide

/-- The invariant of the last row of chunk 57. -/
theorem chunk57_last : lastOn RingRow.invariant 61558282250329561800 chunk57 = 61577884277288415657 := by
  rw [lastOn_eq_map, chunk57_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 58 pass `RingRow.check`. -/
theorem chunk58_check : chunk58.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 58. -/
theorem chunk58_values : chunk58.map RingRow.invariant = [61633841320992016336] := by
  decide +kernel

/-- The invariant increases along chunk 58 from 61577884277288415657. -/
theorem chunk58_ascending : ascendingOn RingRow.invariant 61577884277288415657 chunk58 = true := by
  rw [ascendingOn_eq_map, chunk58_values]
  decide

/-- The invariant of the last row of chunk 58. -/
theorem chunk58_last : lastOn RingRow.invariant 61577884277288415657 chunk58 = 61633841320992016336 := by
  rw [lastOn_eq_map, chunk58_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 59 pass `RingRow.check`. -/
theorem chunk59_check : chunk59.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 59. -/
theorem chunk59_values : chunk59.map RingRow.invariant = [61784024191822284336] := by
  decide +kernel

/-- The invariant increases along chunk 59 from 61633841320992016336. -/
theorem chunk59_ascending : ascendingOn RingRow.invariant 61633841320992016336 chunk59 = true := by
  rw [ascendingOn_eq_map, chunk59_values]
  decide

/-- The invariant of the last row of chunk 59. -/
theorem chunk59_last : lastOn RingRow.invariant 61633841320992016336 chunk59 = 61784024191822284336 := by
  rw [lastOn_eq_map, chunk59_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 60 pass `RingRow.check`. -/
theorem chunk60_check : chunk60.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 60. -/
theorem chunk60_values : chunk60.map RingRow.invariant = [61795219435099275856] := by
  decide +kernel

/-- The invariant increases along chunk 60 from 61784024191822284336. -/
theorem chunk60_ascending : ascendingOn RingRow.invariant 61784024191822284336 chunk60 = true := by
  rw [ascendingOn_eq_map, chunk60_values]
  decide

/-- The invariant of the last row of chunk 60. -/
theorem chunk60_last : lastOn RingRow.invariant 61784024191822284336 chunk60 = 61795219435099275856 := by
  rw [lastOn_eq_map, chunk60_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 61 pass `RingRow.check`. -/
theorem chunk61_check : chunk61.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 61. -/
theorem chunk61_values : chunk61.map RingRow.invariant = [61819439182009524626] := by
  decide +kernel

/-- The invariant increases along chunk 61 from 61795219435099275856. -/
theorem chunk61_ascending : ascendingOn RingRow.invariant 61795219435099275856 chunk61 = true := by
  rw [ascendingOn_eq_map, chunk61_values]
  decide

/-- The invariant of the last row of chunk 61. -/
theorem chunk61_last : lastOn RingRow.invariant 61795219435099275856 chunk61 = 61819439182009524626 := by
  rw [lastOn_eq_map, chunk61_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 62 pass `RingRow.check`. -/
theorem chunk62_check : chunk62.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 62. -/
theorem chunk62_values : chunk62.map RingRow.invariant = [61828083058929442448] := by
  decide +kernel

/-- The invariant increases along chunk 62 from 61819439182009524626. -/
theorem chunk62_ascending : ascendingOn RingRow.invariant 61819439182009524626 chunk62 = true := by
  rw [ascendingOn_eq_map, chunk62_values]
  decide

/-- The invariant of the last row of chunk 62. -/
theorem chunk62_last : lastOn RingRow.invariant 61819439182009524626 chunk62 = 61828083058929442448 := by
  rw [lastOn_eq_map, chunk62_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 63 pass `RingRow.check`. -/
theorem chunk63_check : chunk63.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 63. -/
theorem chunk63_values : chunk63.map RingRow.invariant = [61828573699360816784] := by
  decide +kernel

/-- The invariant increases along chunk 63 from 61828083058929442448. -/
theorem chunk63_ascending : ascendingOn RingRow.invariant 61828083058929442448 chunk63 = true := by
  rw [ascendingOn_eq_map, chunk63_values]
  decide

/-- The invariant of the last row of chunk 63. -/
theorem chunk63_last : lastOn RingRow.invariant 61828083058929442448 chunk63 = 61828573699360816784 := by
  rw [lastOn_eq_map, chunk63_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 64 pass `RingRow.check`. -/
theorem chunk64_check : chunk64.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 64. -/
theorem chunk64_values : chunk64.map RingRow.invariant = [61968948075082054444] := by
  decide +kernel

/-- The invariant increases along chunk 64 from 61828573699360816784. -/
theorem chunk64_ascending : ascendingOn RingRow.invariant 61828573699360816784 chunk64 = true := by
  rw [ascendingOn_eq_map, chunk64_values]
  decide

/-- The invariant of the last row of chunk 64. -/
theorem chunk64_last : lastOn RingRow.invariant 61828573699360816784 chunk64 = 61968948075082054444 := by
  rw [lastOn_eq_map, chunk64_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 65 pass `RingRow.check`. -/
theorem chunk65_check : chunk65.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 65. -/
theorem chunk65_values : chunk65.map RingRow.invariant = [62133251586687048528] := by
  decide +kernel

/-- The invariant increases along chunk 65 from 61968948075082054444. -/
theorem chunk65_ascending : ascendingOn RingRow.invariant 61968948075082054444 chunk65 = true := by
  rw [ascendingOn_eq_map, chunk65_values]
  decide

/-- The invariant of the last row of chunk 65. -/
theorem chunk65_last : lastOn RingRow.invariant 61968948075082054444 chunk65 = 62133251586687048528 := by
  rw [lastOn_eq_map, chunk65_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 66 pass `RingRow.check`. -/
theorem chunk66_check : chunk66.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 66. -/
theorem chunk66_values : chunk66.map RingRow.invariant = [62170116149439962000] := by
  decide +kernel

/-- The invariant increases along chunk 66 from 62133251586687048528. -/
theorem chunk66_ascending : ascendingOn RingRow.invariant 62133251586687048528 chunk66 = true := by
  rw [ascendingOn_eq_map, chunk66_values]
  decide

/-- The invariant of the last row of chunk 66. -/
theorem chunk66_last : lastOn RingRow.invariant 62133251586687048528 chunk66 = 62170116149439962000 := by
  rw [lastOn_eq_map, chunk66_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 67 pass `RingRow.check`. -/
theorem chunk67_check : chunk67.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 67. -/
theorem chunk67_values : chunk67.map RingRow.invariant = [62299838111863045484] := by
  decide +kernel

/-- The invariant increases along chunk 67 from 62170116149439962000. -/
theorem chunk67_ascending : ascendingOn RingRow.invariant 62170116149439962000 chunk67 = true := by
  rw [ascendingOn_eq_map, chunk67_values]
  decide

/-- The invariant of the last row of chunk 67. -/
theorem chunk67_last : lastOn RingRow.invariant 62170116149439962000 chunk67 = 62299838111863045484 := by
  rw [lastOn_eq_map, chunk67_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 68 pass `RingRow.check`. -/
theorem chunk68_check : chunk68.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 68. -/
theorem chunk68_values : chunk68.map RingRow.invariant = [62463134854663618640] := by
  decide +kernel

/-- The invariant increases along chunk 68 from 62299838111863045484. -/
theorem chunk68_ascending : ascendingOn RingRow.invariant 62299838111863045484 chunk68 = true := by
  rw [ascendingOn_eq_map, chunk68_values]
  decide

/-- The invariant of the last row of chunk 68. -/
theorem chunk68_last : lastOn RingRow.invariant 62299838111863045484 chunk68 = 62463134854663618640 := by
  rw [lastOn_eq_map, chunk68_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 69 pass `RingRow.check`. -/
theorem chunk69_check : chunk69.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 69. -/
theorem chunk69_values : chunk69.map RingRow.invariant = [62501584618123851656] := by
  decide +kernel

/-- The invariant increases along chunk 69 from 62463134854663618640. -/
theorem chunk69_ascending : ascendingOn RingRow.invariant 62463134854663618640 chunk69 = true := by
  rw [ascendingOn_eq_map, chunk69_values]
  decide

/-- The invariant of the last row of chunk 69. -/
theorem chunk69_last : lastOn RingRow.invariant 62463134854663618640 chunk69 = 62501584618123851656 := by
  rw [lastOn_eq_map, chunk69_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 70 pass `RingRow.check`. -/
theorem chunk70_check : chunk70.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 70. -/
theorem chunk70_values : chunk70.map RingRow.invariant = [62569202337437537488] := by
  decide +kernel

/-- The invariant increases along chunk 70 from 62501584618123851656. -/
theorem chunk70_ascending : ascendingOn RingRow.invariant 62501584618123851656 chunk70 = true := by
  rw [ascendingOn_eq_map, chunk70_values]
  decide

/-- The invariant of the last row of chunk 70. -/
theorem chunk70_last : lastOn RingRow.invariant 62501584618123851656 chunk70 = 62569202337437537488 := by
  rw [lastOn_eq_map, chunk70_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 71 pass `RingRow.check`. -/
theorem chunk71_check : chunk71.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 71. -/
theorem chunk71_values : chunk71.map RingRow.invariant = [62873888421295710057] := by
  decide +kernel

/-- The invariant increases along chunk 71 from 62569202337437537488. -/
theorem chunk71_ascending : ascendingOn RingRow.invariant 62569202337437537488 chunk71 = true := by
  rw [ascendingOn_eq_map, chunk71_values]
  decide

/-- The invariant of the last row of chunk 71. -/
theorem chunk71_last : lastOn RingRow.invariant 62569202337437537488 chunk71 = 62873888421295710057 := by
  rw [lastOn_eq_map, chunk71_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 72 pass `RingRow.check`. -/
theorem chunk72_check : chunk72.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 72. -/
theorem chunk72_values : chunk72.map RingRow.invariant = [62904582529291942992] := by
  decide +kernel

/-- The invariant increases along chunk 72 from 62873888421295710057. -/
theorem chunk72_ascending : ascendingOn RingRow.invariant 62873888421295710057 chunk72 = true := by
  rw [ascendingOn_eq_map, chunk72_values]
  decide

/-- The invariant of the last row of chunk 72. -/
theorem chunk72_last : lastOn RingRow.invariant 62873888421295710057 chunk72 = 62904582529291942992 := by
  rw [lastOn_eq_map, chunk72_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 73 pass `RingRow.check`. -/
theorem chunk73_check : chunk73.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 73. -/
theorem chunk73_values : chunk73.map RingRow.invariant = [62946074414658828144] := by
  decide +kernel

/-- The invariant increases along chunk 73 from 62904582529291942992. -/
theorem chunk73_ascending : ascendingOn RingRow.invariant 62904582529291942992 chunk73 = true := by
  rw [ascendingOn_eq_map, chunk73_values]
  decide

/-- The invariant of the last row of chunk 73. -/
theorem chunk73_last : lastOn RingRow.invariant 62904582529291942992 chunk73 = 62946074414658828144 := by
  rw [lastOn_eq_map, chunk73_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 74 pass `RingRow.check`. -/
theorem chunk74_check : chunk74.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 74. -/
theorem chunk74_values : chunk74.map RingRow.invariant = [62956782243885690288] := by
  decide +kernel

/-- The invariant increases along chunk 74 from 62946074414658828144. -/
theorem chunk74_ascending : ascendingOn RingRow.invariant 62946074414658828144 chunk74 = true := by
  rw [ascendingOn_eq_map, chunk74_values]
  decide

/-- The invariant of the last row of chunk 74. -/
theorem chunk74_last : lastOn RingRow.invariant 62946074414658828144 chunk74 = 62956782243885690288 := by
  rw [lastOn_eq_map, chunk74_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 75 pass `RingRow.check`. -/
theorem chunk75_check : chunk75.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 75. -/
theorem chunk75_values : chunk75.map RingRow.invariant = [62978000792507908272] := by
  decide +kernel

/-- The invariant increases along chunk 75 from 62956782243885690288. -/
theorem chunk75_ascending : ascendingOn RingRow.invariant 62956782243885690288 chunk75 = true := by
  rw [ascendingOn_eq_map, chunk75_values]
  decide

/-- The invariant of the last row of chunk 75. -/
theorem chunk75_last : lastOn RingRow.invariant 62956782243885690288 chunk75 = 62978000792507908272 := by
  rw [lastOn_eq_map, chunk75_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 76 pass `RingRow.check`. -/
theorem chunk76_check : chunk76.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 76. -/
theorem chunk76_values : chunk76.map RingRow.invariant = [63094975925795497296] := by
  decide +kernel

/-- The invariant increases along chunk 76 from 62978000792507908272. -/
theorem chunk76_ascending : ascendingOn RingRow.invariant 62978000792507908272 chunk76 = true := by
  rw [ascendingOn_eq_map, chunk76_values]
  decide

/-- The invariant of the last row of chunk 76. -/
theorem chunk76_last : lastOn RingRow.invariant 62978000792507908272 chunk76 = 63094975925795497296 := by
  rw [lastOn_eq_map, chunk76_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 77 pass `RingRow.check`. -/
theorem chunk77_check : chunk77.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 77. -/
theorem chunk77_values : chunk77.map RingRow.invariant = [63270105927446103664] := by
  decide +kernel

/-- The invariant increases along chunk 77 from 63094975925795497296. -/
theorem chunk77_ascending : ascendingOn RingRow.invariant 63094975925795497296 chunk77 = true := by
  rw [ascendingOn_eq_map, chunk77_values]
  decide

/-- The invariant of the last row of chunk 77. -/
theorem chunk77_last : lastOn RingRow.invariant 63094975925795497296 chunk77 = 63270105927446103664 := by
  rw [lastOn_eq_map, chunk77_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 78 pass `RingRow.check`. -/
theorem chunk78_check : chunk78.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 78. -/
theorem chunk78_values : chunk78.map RingRow.invariant = [63284236063919656208] := by
  decide +kernel

/-- The invariant increases along chunk 78 from 63270105927446103664. -/
theorem chunk78_ascending : ascendingOn RingRow.invariant 63270105927446103664 chunk78 = true := by
  rw [ascendingOn_eq_map, chunk78_values]
  decide

/-- The invariant of the last row of chunk 78. -/
theorem chunk78_last : lastOn RingRow.invariant 63270105927446103664 chunk78 = 63284236063919656208 := by
  rw [lastOn_eq_map, chunk78_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 79 pass `RingRow.check`. -/
theorem chunk79_check : chunk79.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 79. -/
theorem chunk79_values : chunk79.map RingRow.invariant = [63454284639738540921] := by
  decide +kernel

/-- The invariant increases along chunk 79 from 63284236063919656208. -/
theorem chunk79_ascending : ascendingOn RingRow.invariant 63284236063919656208 chunk79 = true := by
  rw [ascendingOn_eq_map, chunk79_values]
  decide

/-- The invariant of the last row of chunk 79. -/
theorem chunk79_last : lastOn RingRow.invariant 63284236063919656208 chunk79 = 63454284639738540921 := by
  rw [lastOn_eq_map, chunk79_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 80 pass `RingRow.check`. -/
theorem chunk80_check : chunk80.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 80. -/
theorem chunk80_values : chunk80.map RingRow.invariant = [63562106076543821572] := by
  decide +kernel

/-- The invariant increases along chunk 80 from 63454284639738540921. -/
theorem chunk80_ascending : ascendingOn RingRow.invariant 63454284639738540921 chunk80 = true := by
  rw [ascendingOn_eq_map, chunk80_values]
  decide

/-- The invariant of the last row of chunk 80. -/
theorem chunk80_last : lastOn RingRow.invariant 63454284639738540921 chunk80 = 63562106076543821572 := by
  rw [lastOn_eq_map, chunk80_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 81 pass `RingRow.check`. -/
theorem chunk81_check : chunk81.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 81. -/
theorem chunk81_values : chunk81.map RingRow.invariant = [63579443304632135312] := by
  decide +kernel

/-- The invariant increases along chunk 81 from 63562106076543821572. -/
theorem chunk81_ascending : ascendingOn RingRow.invariant 63562106076543821572 chunk81 = true := by
  rw [ascendingOn_eq_map, chunk81_values]
  decide

/-- The invariant of the last row of chunk 81. -/
theorem chunk81_last : lastOn RingRow.invariant 63562106076543821572 chunk81 = 63579443304632135312 := by
  rw [lastOn_eq_map, chunk81_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 82 pass `RingRow.check`. -/
theorem chunk82_check : chunk82.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 82. -/
theorem chunk82_values : chunk82.map RingRow.invariant = [63620354403450954736] := by
  decide +kernel

/-- The invariant increases along chunk 82 from 63579443304632135312. -/
theorem chunk82_ascending : ascendingOn RingRow.invariant 63579443304632135312 chunk82 = true := by
  rw [ascendingOn_eq_map, chunk82_values]
  decide

/-- The invariant of the last row of chunk 82. -/
theorem chunk82_last : lastOn RingRow.invariant 63579443304632135312 chunk82 = 63620354403450954736 := by
  rw [lastOn_eq_map, chunk82_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 83 pass `RingRow.check`. -/
theorem chunk83_check : chunk83.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 83. -/
theorem chunk83_values : chunk83.map RingRow.invariant = [63782753380457497051] := by
  decide +kernel

/-- The invariant increases along chunk 83 from 63620354403450954736. -/
theorem chunk83_ascending : ascendingOn RingRow.invariant 63620354403450954736 chunk83 = true := by
  rw [ascendingOn_eq_map, chunk83_values]
  decide

/-- The invariant of the last row of chunk 83. -/
theorem chunk83_last : lastOn RingRow.invariant 63620354403450954736 chunk83 = 63782753380457497051 := by
  rw [lastOn_eq_map, chunk83_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 84 pass `RingRow.check`. -/
theorem chunk84_check : chunk84.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 84. -/
theorem chunk84_values : chunk84.map RingRow.invariant = [63868238355346437392] := by
  decide +kernel

/-- The invariant increases along chunk 84 from 63782753380457497051. -/
theorem chunk84_ascending : ascendingOn RingRow.invariant 63782753380457497051 chunk84 = true := by
  rw [ascendingOn_eq_map, chunk84_values]
  decide

/-- The invariant of the last row of chunk 84. -/
theorem chunk84_last : lastOn RingRow.invariant 63782753380457497051 chunk84 = 63868238355346437392 := by
  rw [lastOn_eq_map, chunk84_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 85 pass `RingRow.check`. -/
theorem chunk85_check : chunk85.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 85. -/
theorem chunk85_values : chunk85.map RingRow.invariant = [63975649613462271952] := by
  decide +kernel

/-- The invariant increases along chunk 85 from 63868238355346437392. -/
theorem chunk85_ascending : ascendingOn RingRow.invariant 63868238355346437392 chunk85 = true := by
  rw [ascendingOn_eq_map, chunk85_values]
  decide

/-- The invariant of the last row of chunk 85. -/
theorem chunk85_last : lastOn RingRow.invariant 63868238355346437392 chunk85 = 63975649613462271952 := by
  rw [lastOn_eq_map, chunk85_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 86 pass `RingRow.check`. -/
theorem chunk86_check : chunk86.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 86. -/
theorem chunk86_values : chunk86.map RingRow.invariant = [64218009906245774862] := by
  decide +kernel

/-- The invariant increases along chunk 86 from 63975649613462271952. -/
theorem chunk86_ascending : ascendingOn RingRow.invariant 63975649613462271952 chunk86 = true := by
  rw [ascendingOn_eq_map, chunk86_values]
  decide

/-- The invariant of the last row of chunk 86. -/
theorem chunk86_last : lastOn RingRow.invariant 63975649613462271952 chunk86 = 64218009906245774862 := by
  rw [lastOn_eq_map, chunk86_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 87 pass `RingRow.check`. -/
theorem chunk87_check : chunk87.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 87. -/
theorem chunk87_values : chunk87.map RingRow.invariant = [64229562998768180428] := by
  decide +kernel

/-- The invariant increases along chunk 87 from 64218009906245774862. -/
theorem chunk87_ascending : ascendingOn RingRow.invariant 64218009906245774862 chunk87 = true := by
  rw [ascendingOn_eq_map, chunk87_values]
  decide

/-- The invariant of the last row of chunk 87. -/
theorem chunk87_last : lastOn RingRow.invariant 64218009906245774862 chunk87 = 64229562998768180428 := by
  rw [lastOn_eq_map, chunk87_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 88 pass `RingRow.check`. -/
theorem chunk88_check : chunk88.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 88. -/
theorem chunk88_values : chunk88.map RingRow.invariant = [64290440200393060678] := by
  decide +kernel

/-- The invariant increases along chunk 88 from 64229562998768180428. -/
theorem chunk88_ascending : ascendingOn RingRow.invariant 64229562998768180428 chunk88 = true := by
  rw [ascendingOn_eq_map, chunk88_values]
  decide

/-- The invariant of the last row of chunk 88. -/
theorem chunk88_last : lastOn RingRow.invariant 64229562998768180428 chunk88 = 64290440200393060678 := by
  rw [lastOn_eq_map, chunk88_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 89 pass `RingRow.check`. -/
theorem chunk89_check : chunk89.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 89. -/
theorem chunk89_values : chunk89.map RingRow.invariant = [64538615695045314384] := by
  decide +kernel

/-- The invariant increases along chunk 89 from 64290440200393060678. -/
theorem chunk89_ascending : ascendingOn RingRow.invariant 64290440200393060678 chunk89 = true := by
  rw [ascendingOn_eq_map, chunk89_values]
  decide

/-- The invariant of the last row of chunk 89. -/
theorem chunk89_last : lastOn RingRow.invariant 64290440200393060678 chunk89 = 64538615695045314384 := by
  rw [lastOn_eq_map, chunk89_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 90 pass `RingRow.check`. -/
theorem chunk90_check : chunk90.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 90. -/
theorem chunk90_values : chunk90.map RingRow.invariant = [64563075792318070296] := by
  decide +kernel

/-- The invariant increases along chunk 90 from 64538615695045314384. -/
theorem chunk90_ascending : ascendingOn RingRow.invariant 64538615695045314384 chunk90 = true := by
  rw [ascendingOn_eq_map, chunk90_values]
  decide

/-- The invariant of the last row of chunk 90. -/
theorem chunk90_last : lastOn RingRow.invariant 64538615695045314384 chunk90 = 64563075792318070296 := by
  rw [lastOn_eq_map, chunk90_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 91 pass `RingRow.check`. -/
theorem chunk91_check : chunk91.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 91. -/
theorem chunk91_values : chunk91.map RingRow.invariant = [64686574849358404560] := by
  decide +kernel

/-- The invariant increases along chunk 91 from 64563075792318070296. -/
theorem chunk91_ascending : ascendingOn RingRow.invariant 64563075792318070296 chunk91 = true := by
  rw [ascendingOn_eq_map, chunk91_values]
  decide

/-- The invariant of the last row of chunk 91. -/
theorem chunk91_last : lastOn RingRow.invariant 64563075792318070296 chunk91 = 64686574849358404560 := by
  rw [lastOn_eq_map, chunk91_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 92 pass `RingRow.check`. -/
theorem chunk92_check : chunk92.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 92. -/
theorem chunk92_values : chunk92.map RingRow.invariant = [64691722774807054320] := by
  decide +kernel

/-- The invariant increases along chunk 92 from 64686574849358404560. -/
theorem chunk92_ascending : ascendingOn RingRow.invariant 64686574849358404560 chunk92 = true := by
  rw [ascendingOn_eq_map, chunk92_values]
  decide

/-- The invariant of the last row of chunk 92. -/
theorem chunk92_last : lastOn RingRow.invariant 64686574849358404560 chunk92 = 64691722774807054320 := by
  rw [lastOn_eq_map, chunk92_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 93 pass `RingRow.check`. -/
theorem chunk93_check : chunk93.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 93. -/
theorem chunk93_values : chunk93.map RingRow.invariant = [64692639958520521776] := by
  decide +kernel

/-- The invariant increases along chunk 93 from 64691722774807054320. -/
theorem chunk93_ascending : ascendingOn RingRow.invariant 64691722774807054320 chunk93 = true := by
  rw [ascendingOn_eq_map, chunk93_values]
  decide

/-- The invariant of the last row of chunk 93. -/
theorem chunk93_last : lastOn RingRow.invariant 64691722774807054320 chunk93 = 64692639958520521776 := by
  rw [lastOn_eq_map, chunk93_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 94 pass `RingRow.check`. -/
theorem chunk94_check : chunk94.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 94. -/
theorem chunk94_values : chunk94.map RingRow.invariant = [64723666212578761552] := by
  decide +kernel

/-- The invariant increases along chunk 94 from 64692639958520521776. -/
theorem chunk94_ascending : ascendingOn RingRow.invariant 64692639958520521776 chunk94 = true := by
  rw [ascendingOn_eq_map, chunk94_values]
  decide

/-- The invariant of the last row of chunk 94. -/
theorem chunk94_last : lastOn RingRow.invariant 64692639958520521776 chunk94 = 64723666212578761552 := by
  rw [lastOn_eq_map, chunk94_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 95 pass `RingRow.check`. -/
theorem chunk95_check : chunk95.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 95. -/
theorem chunk95_values : chunk95.map RingRow.invariant = [64909556698953193456] := by
  decide +kernel

/-- The invariant increases along chunk 95 from 64723666212578761552. -/
theorem chunk95_ascending : ascendingOn RingRow.invariant 64723666212578761552 chunk95 = true := by
  rw [ascendingOn_eq_map, chunk95_values]
  decide

/-- The invariant of the last row of chunk 95. -/
theorem chunk95_last : lastOn RingRow.invariant 64723666212578761552 chunk95 = 64909556698953193456 := by
  rw [lastOn_eq_map, chunk95_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 96 pass `RingRow.check`. -/
theorem chunk96_check : chunk96.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 96. -/
theorem chunk96_values : chunk96.map RingRow.invariant = [64928487186239887480] := by
  decide +kernel

/-- The invariant increases along chunk 96 from 64909556698953193456. -/
theorem chunk96_ascending : ascendingOn RingRow.invariant 64909556698953193456 chunk96 = true := by
  rw [ascendingOn_eq_map, chunk96_values]
  decide

/-- The invariant of the last row of chunk 96. -/
theorem chunk96_last : lastOn RingRow.invariant 64909556698953193456 chunk96 = 64928487186239887480 := by
  rw [lastOn_eq_map, chunk96_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 97 pass `RingRow.check`. -/
theorem chunk97_check : chunk97.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 97. -/
theorem chunk97_values : chunk97.map RingRow.invariant = [65083880745385785032] := by
  decide +kernel

/-- The invariant increases along chunk 97 from 64928487186239887480. -/
theorem chunk97_ascending : ascendingOn RingRow.invariant 64928487186239887480 chunk97 = true := by
  rw [ascendingOn_eq_map, chunk97_values]
  decide

/-- The invariant of the last row of chunk 97. -/
theorem chunk97_last : lastOn RingRow.invariant 64928487186239887480 chunk97 = 65083880745385785032 := by
  rw [lastOn_eq_map, chunk97_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 98 pass `RingRow.check`. -/
theorem chunk98_check : chunk98.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 98. -/
theorem chunk98_values : chunk98.map RingRow.invariant = [65166806648891669180] := by
  decide +kernel

/-- The invariant increases along chunk 98 from 65083880745385785032. -/
theorem chunk98_ascending : ascendingOn RingRow.invariant 65083880745385785032 chunk98 = true := by
  rw [ascendingOn_eq_map, chunk98_values]
  decide

/-- The invariant of the last row of chunk 98. -/
theorem chunk98_last : lastOn RingRow.invariant 65083880745385785032 chunk98 = 65166806648891669180 := by
  rw [lastOn_eq_map, chunk98_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 99 pass `RingRow.check`. -/
theorem chunk99_check : chunk99.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 99. -/
theorem chunk99_values : chunk99.map RingRow.invariant = [65235591839522214075] := by
  decide +kernel

/-- The invariant increases along chunk 99 from 65166806648891669180. -/
theorem chunk99_ascending : ascendingOn RingRow.invariant 65166806648891669180 chunk99 = true := by
  rw [ascendingOn_eq_map, chunk99_values]
  decide

/-- The invariant of the last row of chunk 99. -/
theorem chunk99_last : lastOn RingRow.invariant 65166806648891669180 chunk99 = 65235591839522214075 := by
  rw [lastOn_eq_map, chunk99_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- Part 7 has 100 rows. -/
theorem rows_length : rows.length = 100 := by
  decide +kernel

/-- Every row of part 7 passes `RingRow.check`. -/
theorem rows_check : rows.all RingRow.check = true := by
  simp only [rows, List.all_append, chunk0_check, chunk1_check, chunk2_check, chunk3_check,
      chunk4_check, chunk5_check, chunk6_check, chunk7_check, chunk8_check, chunk9_check,
      chunk10_check, chunk11_check, chunk12_check, chunk13_check, chunk14_check, chunk15_check,
      chunk16_check, chunk17_check, chunk18_check, chunk19_check, chunk20_check, chunk21_check,
      chunk22_check, chunk23_check, chunk24_check, chunk25_check, chunk26_check, chunk27_check,
      chunk28_check, chunk29_check, chunk30_check, chunk31_check, chunk32_check, chunk33_check,
      chunk34_check, chunk35_check, chunk36_check, chunk37_check, chunk38_check, chunk39_check,
      chunk40_check, chunk41_check, chunk42_check, chunk43_check, chunk44_check, chunk45_check,
      chunk46_check, chunk47_check, chunk48_check, chunk49_check, chunk50_check, chunk51_check,
      chunk52_check, chunk53_check, chunk54_check, chunk55_check, chunk56_check, chunk57_check,
      chunk58_check, chunk59_check, chunk60_check, chunk61_check, chunk62_check, chunk63_check,
      chunk64_check, chunk65_check, chunk66_check, chunk67_check, chunk68_check, chunk69_check,
      chunk70_check, chunk71_check, chunk72_check, chunk73_check, chunk74_check, chunk75_check,
      chunk76_check, chunk77_check, chunk78_check, chunk79_check, chunk80_check, chunk81_check,
      chunk82_check, chunk83_check, chunk84_check, chunk85_check, chunk86_check, chunk87_check,
      chunk88_check, chunk89_check, chunk90_check, chunk91_check, chunk92_check, chunk93_check,
      chunk94_check, chunk95_check, chunk96_check, chunk97_check, chunk98_check, chunk99_check,
      Bool.and_self]

/-- The invariant increases along part 7 from 55351816055036910416. -/
theorem rows_ascending : ascendingOn RingRow.invariant 55351816055036910416 rows = true := by
  simp only [rows, ascendingOn_append, lastOn_append, chunk0_ascending, chunk0_last,
      chunk1_ascending, chunk1_last, chunk2_ascending, chunk2_last, chunk3_ascending, chunk3_last,
      chunk4_ascending, chunk4_last, chunk5_ascending, chunk5_last, chunk6_ascending, chunk6_last,
      chunk7_ascending, chunk7_last, chunk8_ascending, chunk8_last, chunk9_ascending, chunk9_last,
      chunk10_ascending, chunk10_last, chunk11_ascending, chunk11_last, chunk12_ascending,
      chunk12_last, chunk13_ascending, chunk13_last, chunk14_ascending, chunk14_last,
      chunk15_ascending, chunk15_last, chunk16_ascending, chunk16_last, chunk17_ascending,
      chunk17_last, chunk18_ascending, chunk18_last, chunk19_ascending, chunk19_last,
      chunk20_ascending, chunk20_last, chunk21_ascending, chunk21_last, chunk22_ascending,
      chunk22_last, chunk23_ascending, chunk23_last, chunk24_ascending, chunk24_last,
      chunk25_ascending, chunk25_last, chunk26_ascending, chunk26_last, chunk27_ascending,
      chunk27_last, chunk28_ascending, chunk28_last, chunk29_ascending, chunk29_last,
      chunk30_ascending, chunk30_last, chunk31_ascending, chunk31_last, chunk32_ascending,
      chunk32_last, chunk33_ascending, chunk33_last, chunk34_ascending, chunk34_last,
      chunk35_ascending, chunk35_last, chunk36_ascending, chunk36_last, chunk37_ascending,
      chunk37_last, chunk38_ascending, chunk38_last, chunk39_ascending, chunk39_last,
      chunk40_ascending, chunk40_last, chunk41_ascending, chunk41_last, chunk42_ascending,
      chunk42_last, chunk43_ascending, chunk43_last, chunk44_ascending, chunk44_last,
      chunk45_ascending, chunk45_last, chunk46_ascending, chunk46_last, chunk47_ascending,
      chunk47_last, chunk48_ascending, chunk48_last, chunk49_ascending, chunk49_last,
      chunk50_ascending, chunk50_last, chunk51_ascending, chunk51_last, chunk52_ascending,
      chunk52_last, chunk53_ascending, chunk53_last, chunk54_ascending, chunk54_last,
      chunk55_ascending, chunk55_last, chunk56_ascending, chunk56_last, chunk57_ascending,
      chunk57_last, chunk58_ascending, chunk58_last, chunk59_ascending, chunk59_last,
      chunk60_ascending, chunk60_last, chunk61_ascending, chunk61_last, chunk62_ascending,
      chunk62_last, chunk63_ascending, chunk63_last, chunk64_ascending, chunk64_last,
      chunk65_ascending, chunk65_last, chunk66_ascending, chunk66_last, chunk67_ascending,
      chunk67_last, chunk68_ascending, chunk68_last, chunk69_ascending, chunk69_last,
      chunk70_ascending, chunk70_last, chunk71_ascending, chunk71_last, chunk72_ascending,
      chunk72_last, chunk73_ascending, chunk73_last, chunk74_ascending, chunk74_last,
      chunk75_ascending, chunk75_last, chunk76_ascending, chunk76_last, chunk77_ascending,
      chunk77_last, chunk78_ascending, chunk78_last, chunk79_ascending, chunk79_last,
      chunk80_ascending, chunk80_last, chunk81_ascending, chunk81_last, chunk82_ascending,
      chunk82_last, chunk83_ascending, chunk83_last, chunk84_ascending, chunk84_last,
      chunk85_ascending, chunk85_last, chunk86_ascending, chunk86_last, chunk87_ascending,
      chunk87_last, chunk88_ascending, chunk88_last, chunk89_ascending, chunk89_last,
      chunk90_ascending, chunk90_last, chunk91_ascending, chunk91_last, chunk92_ascending,
      chunk92_last, chunk93_ascending, chunk93_last, chunk94_ascending, chunk94_last,
      chunk95_ascending, chunk95_last, chunk96_ascending, chunk96_last, chunk97_ascending,
      chunk97_last, chunk98_ascending, chunk98_last, chunk99_ascending, Bool.and_self]

/-- The invariant of the last row of part 7. -/
theorem rows_last : lastOn RingRow.invariant 55351816055036910416 rows = 65235591839522214075 := by
  simp only [rows, lastOn_append, chunk0_last, chunk1_last, chunk2_last, chunk3_last, chunk4_last,
      chunk5_last, chunk6_last, chunk7_last, chunk8_last, chunk9_last, chunk10_last, chunk11_last,
      chunk12_last, chunk13_last, chunk14_last, chunk15_last, chunk16_last, chunk17_last,
      chunk18_last, chunk19_last, chunk20_last, chunk21_last, chunk22_last, chunk23_last,
      chunk24_last, chunk25_last, chunk26_last, chunk27_last, chunk28_last, chunk29_last,
      chunk30_last, chunk31_last, chunk32_last, chunk33_last, chunk34_last, chunk35_last,
      chunk36_last, chunk37_last, chunk38_last, chunk39_last, chunk40_last, chunk41_last,
      chunk42_last, chunk43_last, chunk44_last, chunk45_last, chunk46_last, chunk47_last,
      chunk48_last, chunk49_last, chunk50_last, chunk51_last, chunk52_last, chunk53_last,
      chunk54_last, chunk55_last, chunk56_last, chunk57_last, chunk58_last, chunk59_last,
      chunk60_last, chunk61_last, chunk62_last, chunk63_last, chunk64_last, chunk65_last,
      chunk66_last, chunk67_last, chunk68_last, chunk69_last, chunk70_last, chunk71_last,
      chunk72_last, chunk73_last, chunk74_last, chunk75_last, chunk76_last, chunk77_last,
      chunk78_last, chunk79_last, chunk80_last, chunk81_last, chunk82_last, chunk83_last,
      chunk84_last, chunk85_last, chunk86_last, chunk87_last, chunk88_last, chunk89_last,
      chunk90_last, chunk91_last, chunk92_last, chunk93_last, chunk94_last, chunk95_last,
      chunk96_last, chunk97_last, chunk98_last, chunk99_last]

end Catalogue.Census.Rings7
