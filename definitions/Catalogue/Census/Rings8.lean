import Catalogue.Support.CensusRings

/-! Part 8 of 8 of the rings of order at most 31: F000459. This part holds 85 of the 785 rows of the
main list, in increasing order of the invariant `RingRow.invariant`. Each row is a ring given by the
orders of the cyclic factors of its additive group and its structure constants (`Census.RingRow`),
with the census key in a comment. The checks, one theorem for each chunk of at most 1 rows, are that
every row passes `RingRow.check`, which makes it a ring of order the product of its factor orders,
the values of the invariant, and that it increases. -/

namespace Catalogue.Census.Rings8

open Catalogue.Census

/-- Chunk 0 of the rows of part 8. -/
def chunk0 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/000000100000010000100000001
]

/-- Chunk 1 of the rows of part 8. -/
def chunk1 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000000000100010001
]

/-- Chunk 2 of the rows of part 8. -/
def chunk2 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 0, 0, 2, 0, 2]⟩  -- 4.4/02000202
]

/-- Chunk 3 of the rows of part 8. -/
def chunk3 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000000000000000000000
]

/-- Chunk 4 of the rows of part 8. -/
def chunk4 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 2, 0, 2, 0, 2]⟩  -- 4.4/00020202
]

/-- Chunk 5 of the rows of part 8. -/
def chunk5 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000010000100000001
]

/-- Chunk 6 of the rows of part 8. -/
def chunk6 : List RingRow := [
  ⟨[2, 3, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/0 x 3/0 x 5/0
]

/-- Chunk 7 of the rows of part 8. -/
def chunk7 : List RingRow := [
  ⟨[2, 3, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 3.3/00100001
]

/-- Chunk 8 of the rows of part 8. -/
def chunk8 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000000100010001 x 3/1
]

/-- Chunk 9 of the rows of part 8. -/
def chunk9 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 0, 1, 2, 0, 1]⟩  -- 4.2.2/000000000000001201000201201
]

/-- Chunk 10 of the rows of part 8. -/
def chunk10 : List RingRow := [
  ⟨[8, 2], [0, 0, 0, 0, 4, 0, 0, 0]⟩  -- 8.2/00004000
]

/-- Chunk 11 of the rows of part 8. -/
def chunk11 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000100000100000 x 3/1
]

/-- Chunk 12 of the rows of part 8. -/
def chunk12 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 0, 2, 0, 0, 2]⟩  -- 4.4/02002002
]

/-- Chunk 13 of the rows of part 8. -/
def chunk13 : List RingRow := [
  ⟨[2, 2, 7], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00001001 x 7/0
]

/-- Chunk 14 of the rows of part 8. -/
def chunk14 : List RingRow := [
  ⟨[9, 3], [0, 1, 6, 0, 6, 0, 0, 0]⟩  -- 9.3/01606000
]

/-- Chunk 15 of the rows of part 8. -/
def chunk15 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000001000010000100001
]

/-- Chunk 16 of the rows of part 8. -/
def chunk16 : List RingRow := [
  ⟨[2, 13], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/0 x 13/0
]

/-- Chunk 17 of the rows of part 8. -/
def chunk17 : List RingRow := [
  ⟨[4, 7], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/1 x 7/1
]

/-- Chunk 18 of the rows of part 8. -/
def chunk18 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 4.2.2/100000000000000000000000010
]

/-- Chunk 19 of the rows of part 8. -/
def chunk19 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0]⟩  -- 4.2.2/100010001010000200001200010
]

/-- Chunk 20 of the rows of part 8. -/
def chunk20 : List RingRow := [
  ⟨[4, 2], [0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2/00200000
]

/-- Chunk 21 of the rows of part 8. -/
def chunk21 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000010000000001 x 3/1
]

/-- Chunk 22 of the rows of part 8. -/
def chunk22 : List RingRow := [
  ⟨[4, 5], [2, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/2 x 5/1
]

/-- Chunk 23 of the rows of part 8. -/
def chunk23 : List RingRow := [
  ⟨[4], [1]⟩  -- 4/1
]

/-- Chunk 24 of the rows of part 8. -/
def chunk24 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2/001000101000010000101000100
]

/-- Chunk 25 of the rows of part 8. -/
def chunk25 : List RingRow := [
  ⟨[2, 2, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/100000000000010000000000001 x 3/1
]

/-- Chunk 26 of the rows of part 8. -/
def chunk26 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000100001000000000100000010000
]

/-- Chunk 27 of the rows of part 8. -/
def chunk27 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000000010000000000000
]

/-- Chunk 28 of the rows of part 8. -/
def chunk28 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000000000000000000010
]

/-- Chunk 29 of the rows of part 8. -/
def chunk29 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000000000010001 x 3/1
]

/-- Chunk 30 of the rows of part 8. -/
def chunk30 : List RingRow := [
  ⟨[4, 4], [0, 1, 1, 0, 1, 0, 0, 1]⟩  -- 4.4/01101001
]

/-- Chunk 31 of the rows of part 8. -/
def chunk31 : List RingRow := [
  ⟨[8, 2], [0, 0, 4, 0, 0, 0, 0, 0]⟩  -- 8.2/00400000
]

/-- Chunk 32 of the rows of part 8. -/
def chunk32 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000010000010001
]

/-- Chunk 33 of the rows of part 8. -/
def chunk33 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000200000200000200200200
]

/-- Chunk 34 of the rows of part 8. -/
def chunk34 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩  -- 4.2.2/100000001000010000000001000
]

/-- Chunk 35 of the rows of part 8. -/
def chunk35 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010010000000001000000000010000000001
]

/-- Chunk 36 of the rows of part 8. -/
def chunk36 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200200000200000000000
]

/-- Chunk 37 of the rows of part 8. -/
def chunk37 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000001000000000001000000
]

/-- Chunk 38 of the rows of part 8. -/
def chunk38 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000010000000000001
]

/-- Chunk 39 of the rows of part 8. -/
def chunk39 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000000100010001 x 3/0
]

/-- Chunk 40 of the rows of part 8. -/
def chunk40 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000000000100000 x 3/0
]

/-- Chunk 41 of the rows of part 8. -/
def chunk41 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 2, 0, 0, 2]⟩  -- 4.4/00002002
]

/-- Chunk 42 of the rows of part 8. -/
def chunk42 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000010100010001 x 3/0
]

/-- Chunk 43 of the rows of part 8. -/
def chunk43 : List RingRow := [
  ⟨[3, 3], [0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 3.3/00100001
]

/-- Chunk 44 of the rows of part 8. -/
def chunk44 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]⟩  -- 2.2.2.2/0000000000000000000000000000100000000000100001000000100001000010
]

/-- Chunk 45 of the rows of part 8. -/
def chunk45 : List RingRow := [
  ⟨[4, 4], [0, 1, 2, 0, 2, 0, 0, 2]⟩  -- 4.4/01202002
]

/-- Chunk 46 of the rows of part 8. -/
def chunk46 : List RingRow := [
  ⟨[3, 3], [0, 1, 1, 0, 1, 0, 0, 1]⟩  -- 3.3/01101001
]

/-- Chunk 47 of the rows of part 8. -/
def chunk47 : List RingRow := [
  ⟨[3], [1]⟩  -- 3/1
]

/-- Chunk 48 of the rows of part 8. -/
def chunk48 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 3.3.3/000000000000000000000000000
]

/-- Chunk 49 of the rows of part 8. -/
def chunk49 : List RingRow := [
  ⟨[31], [1]⟩  -- 31/1
]

/-- Chunk 50 of the rows of part 8. -/
def chunk50 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2]⟩  -- 3.3.3/001000101000010000101000102
]

/-- Chunk 51 of the rows of part 8. -/
def chunk51 : List RingRow := [
  ⟨[4, 4], [2, 0, 0, 0, 0, 0, 0, 2]⟩  -- 4.4/20000002
]

/-- Chunk 52 of the rows of part 8. -/
def chunk52 : List RingRow := [
  ⟨[4, 4], [0, 2, 2, 0, 2, 0, 2, 2]⟩  -- 4.4/02202022
]

/-- Chunk 53 of the rows of part 8. -/
def chunk53 : List RingRow := [
  ⟨[2, 3, 5], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/1 x 3/0 x 5/0
]

/-- Chunk 54 of the rows of part 8. -/
def chunk54 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000100000000000000001000001000010000000001
]

/-- Chunk 55 of the rows of part 8. -/
def chunk55 : List RingRow := [
  ⟨[8, 2], [1, 0, 0, 1, 0, 1, 4, 0]⟩  -- 8.2/10010140
]

/-- Chunk 56 of the rows of part 8. -/
def chunk56 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000001201000000000000
]

/-- Chunk 57 of the rows of part 8. -/
def chunk57 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000001001100000100111100100000110010
]

/-- Chunk 58 of the rows of part 8. -/
def chunk58 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000001000010000001000100000101000010000100001
]

/-- Chunk 59 of the rows of part 8. -/
def chunk59 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000001010000010001
]

/-- Chunk 60 of the rows of part 8. -/
def chunk60 : List RingRow := [
  ⟨[4, 4], [0, 2, 2, 2, 0, 0, 0, 2]⟩  -- 4.4/02220002
]

/-- Chunk 61 of the rows of part 8. -/
def chunk61 : List RingRow := [
  ⟨[2, 3, 5], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/1 x 3/1 x 5/0
]

/-- Chunk 62 of the rows of part 8. -/
def chunk62 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00000001 x 3/0
]

/-- Chunk 63 of the rows of part 8. -/
def chunk63 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000100000010000100000001 x 3/0
]

/-- Chunk 64 of the rows of part 8. -/
def chunk64 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000100110000000000110010000001000000000000001
]

/-- Chunk 65 of the rows of part 8. -/
def chunk65 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 3.3.3/000000100000000010100010001
]

/-- Chunk 66 of the rows of part 8. -/
def chunk66 : List RingRow := [
  ⟨[2, 2, 5], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/10000001 x 5/0
]

/-- Chunk 67 of the rows of part 8. -/
def chunk67 : List RingRow := [
  ⟨[8, 2], [2, 0, 0, 0, 0, 0, 0, 0]⟩  -- 8.2/20000000
]

/-- Chunk 68 of the rows of part 8. -/
def chunk68 : List RingRow := [
  ⟨[11], [0]⟩  -- 11/0
]

/-- Chunk 69 of the rows of part 8. -/
def chunk69 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000010000000000001 x 3/0
]

/-- Chunk 70 of the rows of part 8. -/
def chunk70 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000000100001000001000000000000001
]

/-- Chunk 71 of the rows of part 8. -/
def chunk71 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000010000001000000000000001
]

/-- Chunk 72 of the rows of part 8. -/
def chunk72 : List RingRow := [
  ⟨[4, 2, 3], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/20000000 x 3/1
]

/-- Chunk 73 of the rows of part 8. -/
def chunk73 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00101001 x 5/0
]

/-- Chunk 74 of the rows of part 8. -/
def chunk74 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200000200000200000000
]

/-- Chunk 75 of the rows of part 8. -/
def chunk75 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000200000200000200000200
]

/-- Chunk 76 of the rows of part 8. -/
def chunk76 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/001011110011100101110101010 x 3/1
]

/-- Chunk 77 of the rows of part 8. -/
def chunk77 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000100000000000010000000001
]

/-- Chunk 78 of the rows of part 8. -/
def chunk78 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000010 x 3/1
]

/-- Chunk 79 of the rows of part 8. -/
def chunk79 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000100000000010000010001 x 3/0
]

/-- Chunk 80 of the rows of part 8. -/
def chunk80 : List RingRow := [
  ⟨[2, 2, 5], [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/01111110 x 5/1
]

/-- Chunk 81 of the rows of part 8. -/
def chunk81 : List RingRow := [
  ⟨[4, 4], [0, 0, 1, 0, 1, 0, 0, 1]⟩  -- 4.4/00101001
]

/-- Chunk 82 of the rows of part 8. -/
def chunk82 : List RingRow := [
  ⟨[4, 2, 3], [0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/01202000 x 3/1
]

/-- Chunk 83 of the rows of part 8. -/
def chunk83 : List RingRow := [
  ⟨[2, 13], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 13/1
]

/-- Chunk 84 of the rows of part 8. -/
def chunk84 : List RingRow := [
  ⟨[29], [0]⟩  -- 29/0
]

/-- The rows of part 8, in increasing order of the invariant. -/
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
    chunk84

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 0 pass `RingRow.check`. -/
theorem chunk0_check : chunk0.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 0. -/
theorem chunk0_values : chunk0.map RingRow.invariant = [65252705531181559259] := by
  decide +kernel

/-- The invariant increases along chunk 0 from 65235591839522214075. -/
theorem chunk0_ascending : ascendingOn RingRow.invariant 65235591839522214075 chunk0 = true := by
  rw [ascendingOn_eq_map, chunk0_values]
  decide

/-- The invariant of the last row of chunk 0. -/
theorem chunk0_last : lastOn RingRow.invariant 65235591839522214075 chunk0 = 65252705531181559259 := by
  rw [lastOn_eq_map, chunk0_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 1 pass `RingRow.check`. -/
theorem chunk1_check : chunk1.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 1. -/
theorem chunk1_values : chunk1.map RingRow.invariant = [65515447215306016315] := by
  decide +kernel

/-- The invariant increases along chunk 1 from 65252705531181559259. -/
theorem chunk1_ascending : ascendingOn RingRow.invariant 65252705531181559259 chunk1 = true := by
  rw [ascendingOn_eq_map, chunk1_values]
  decide

/-- The invariant of the last row of chunk 1. -/
theorem chunk1_last : lastOn RingRow.invariant 65252705531181559259 chunk1 = 65515447215306016315 := by
  rw [lastOn_eq_map, chunk1_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 2 pass `RingRow.check`. -/
theorem chunk2_check : chunk2.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 2. -/
theorem chunk2_values : chunk2.map RingRow.invariant = [65545402057663157424] := by
  decide +kernel

/-- The invariant increases along chunk 2 from 65515447215306016315. -/
theorem chunk2_ascending : ascendingOn RingRow.invariant 65515447215306016315 chunk2 = true := by
  rw [ascendingOn_eq_map, chunk2_values]
  decide

/-- The invariant of the last row of chunk 2. -/
theorem chunk2_last : lastOn RingRow.invariant 65515447215306016315 chunk2 = 65545402057663157424 := by
  rw [lastOn_eq_map, chunk2_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 3 pass `RingRow.check`. -/
theorem chunk3_check : chunk3.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 3. -/
theorem chunk3_values : chunk3.map RingRow.invariant = [65648182758890551632] := by
  decide +kernel

/-- The invariant increases along chunk 3 from 65545402057663157424. -/
theorem chunk3_ascending : ascendingOn RingRow.invariant 65545402057663157424 chunk3 = true := by
  rw [ascendingOn_eq_map, chunk3_values]
  decide

/-- The invariant of the last row of chunk 3. -/
theorem chunk3_last : lastOn RingRow.invariant 65545402057663157424 chunk3 = 65648182758890551632 := by
  rw [lastOn_eq_map, chunk3_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 4 pass `RingRow.check`. -/
theorem chunk4_check : chunk4.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 4. -/
theorem chunk4_values : chunk4.map RingRow.invariant = [65692203147022490512] := by
  decide +kernel

/-- The invariant increases along chunk 4 from 65648182758890551632. -/
theorem chunk4_ascending : ascendingOn RingRow.invariant 65648182758890551632 chunk4 = true := by
  rw [ascendingOn_eq_map, chunk4_values]
  decide

/-- The invariant of the last row of chunk 4. -/
theorem chunk4_last : lastOn RingRow.invariant 65648182758890551632 chunk4 = 65692203147022490512 := by
  rw [lastOn_eq_map, chunk4_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 5 pass `RingRow.check`. -/
theorem chunk5_check : chunk5.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 5. -/
theorem chunk5_values : chunk5.map RingRow.invariant = [65779436445717682728] := by
  decide +kernel

/-- The invariant increases along chunk 5 from 65692203147022490512. -/
theorem chunk5_ascending : ascendingOn RingRow.invariant 65692203147022490512 chunk5 = true := by
  rw [ascendingOn_eq_map, chunk5_values]
  decide

/-- The invariant of the last row of chunk 5. -/
theorem chunk5_last : lastOn RingRow.invariant 65692203147022490512 chunk5 = 65779436445717682728 := by
  rw [lastOn_eq_map, chunk5_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 6 pass `RingRow.check`. -/
theorem chunk6_check : chunk6.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 6. -/
theorem chunk6_values : chunk6.map RingRow.invariant = [65802358532972015678] := by
  decide +kernel

/-- The invariant increases along chunk 6 from 65779436445717682728. -/
theorem chunk6_ascending : ascendingOn RingRow.invariant 65779436445717682728 chunk6 = true := by
  rw [ascendingOn_eq_map, chunk6_values]
  decide

/-- The invariant of the last row of chunk 6. -/
theorem chunk6_last : lastOn RingRow.invariant 65779436445717682728 chunk6 = 65802358532972015678 := by
  rw [lastOn_eq_map, chunk6_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 7 pass `RingRow.check`. -/
theorem chunk7_check : chunk7.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 7. -/
theorem chunk7_values : chunk7.map RingRow.invariant = [65876979846906626322] := by
  decide +kernel

/-- The invariant increases along chunk 7 from 65802358532972015678. -/
theorem chunk7_ascending : ascendingOn RingRow.invariant 65802358532972015678 chunk7 = true := by
  rw [ascendingOn_eq_map, chunk7_values]
  decide

/-- The invariant of the last row of chunk 7. -/
theorem chunk7_last : lastOn RingRow.invariant 65802358532972015678 chunk7 = 65876979846906626322 := by
  rw [lastOn_eq_map, chunk7_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 8 pass `RingRow.check`. -/
theorem chunk8_check : chunk8.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 8. -/
theorem chunk8_values : chunk8.map RingRow.invariant = [65890859648450954520] := by
  decide +kernel

/-- The invariant increases along chunk 8 from 65876979846906626322. -/
theorem chunk8_ascending : ascendingOn RingRow.invariant 65876979846906626322 chunk8 = true := by
  rw [ascendingOn_eq_map, chunk8_values]
  decide

/-- The invariant of the last row of chunk 8. -/
theorem chunk8_last : lastOn RingRow.invariant 65876979846906626322 chunk8 = 65890859648450954520 := by
  rw [lastOn_eq_map, chunk8_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 9 pass `RingRow.check`. -/
theorem chunk9_check : chunk9.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 9. -/
theorem chunk9_values : chunk9.map RingRow.invariant = [66262121767143552656] := by
  decide +kernel

/-- The invariant increases along chunk 9 from 65890859648450954520. -/
theorem chunk9_ascending : ascendingOn RingRow.invariant 65890859648450954520 chunk9 = true := by
  rw [ascendingOn_eq_map, chunk9_values]
  decide

/-- The invariant of the last row of chunk 9. -/
theorem chunk9_last : lastOn RingRow.invariant 65890859648450954520 chunk9 = 66262121767143552656 := by
  rw [lastOn_eq_map, chunk9_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 10 pass `RingRow.check`. -/
theorem chunk10_check : chunk10.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 10. -/
theorem chunk10_values : chunk10.map RingRow.invariant = [66347057398073851984] := by
  decide +kernel

/-- The invariant increases along chunk 10 from 66262121767143552656. -/
theorem chunk10_ascending : ascendingOn RingRow.invariant 66262121767143552656 chunk10 = true := by
  rw [ascendingOn_eq_map, chunk10_values]
  decide

/-- The invariant of the last row of chunk 10. -/
theorem chunk10_last : lastOn RingRow.invariant 66262121767143552656 chunk10 = 66347057398073851984 := by
  rw [lastOn_eq_map, chunk10_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 11 pass `RingRow.check`. -/
theorem chunk11_check : chunk11.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 11. -/
theorem chunk11_values : chunk11.map RingRow.invariant = [66375896221153168120] := by
  decide +kernel

/-- The invariant increases along chunk 11 from 66347057398073851984. -/
theorem chunk11_ascending : ascendingOn RingRow.invariant 66347057398073851984 chunk11 = true := by
  rw [ascendingOn_eq_map, chunk11_values]
  decide

/-- The invariant of the last row of chunk 11. -/
theorem chunk11_last : lastOn RingRow.invariant 66347057398073851984 chunk11 = 66375896221153168120 := by
  rw [lastOn_eq_map, chunk11_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 12 pass `RingRow.check`. -/
theorem chunk12_check : chunk12.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 12. -/
theorem chunk12_values : chunk12.map RingRow.invariant = [66689903673456442320] := by
  decide +kernel

/-- The invariant increases along chunk 12 from 66375896221153168120. -/
theorem chunk12_ascending : ascendingOn RingRow.invariant 66375896221153168120 chunk12 = true := by
  rw [ascendingOn_eq_map, chunk12_values]
  decide

/-- The invariant of the last row of chunk 12. -/
theorem chunk12_last : lastOn RingRow.invariant 66375896221153168120 chunk12 = 66689903673456442320 := by
  rw [lastOn_eq_map, chunk12_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 13 pass `RingRow.check`. -/
theorem chunk13_check : chunk13.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 13. -/
theorem chunk13_values : chunk13.map RingRow.invariant = [67319401658299780188] := by
  decide +kernel

/-- The invariant increases along chunk 13 from 66689903673456442320. -/
theorem chunk13_ascending : ascendingOn RingRow.invariant 66689903673456442320 chunk13 = true := by
  rw [ascendingOn_eq_map, chunk13_values]
  decide

/-- The invariant of the last row of chunk 13. -/
theorem chunk13_last : lastOn RingRow.invariant 66689903673456442320 chunk13 = 67319401658299780188 := by
  rw [lastOn_eq_map, chunk13_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 14 pass `RingRow.check`. -/
theorem chunk14_check : chunk14.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 14. -/
theorem chunk14_values : chunk14.map RingRow.invariant = [67375231233419982651] := by
  decide +kernel

/-- The invariant increases along chunk 14 from 67319401658299780188. -/
theorem chunk14_ascending : ascendingOn RingRow.invariant 67319401658299780188 chunk14 = true := by
  rw [ascendingOn_eq_map, chunk14_values]
  decide

/-- The invariant of the last row of chunk 14. -/
theorem chunk14_last : lastOn RingRow.invariant 67319401658299780188 chunk14 = 67375231233419982651 := by
  rw [lastOn_eq_map, chunk14_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 15 pass `RingRow.check`. -/
theorem chunk15_check : chunk15.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 15. -/
theorem chunk15_values : chunk15.map RingRow.invariant = [67385230823649366576] := by
  decide +kernel

/-- The invariant increases along chunk 15 from 67375231233419982651. -/
theorem chunk15_ascending : ascendingOn RingRow.invariant 67375231233419982651 chunk15 = true := by
  rw [ascendingOn_eq_map, chunk15_values]
  decide

/-- The invariant of the last row of chunk 15. -/
theorem chunk15_last : lastOn RingRow.invariant 67375231233419982651 chunk15 = 67385230823649366576 := by
  rw [lastOn_eq_map, chunk15_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 16 pass `RingRow.check`. -/
theorem chunk16_check : chunk16.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 16. -/
theorem chunk16_values : chunk16.map RingRow.invariant = [67554606801614035610] := by
  decide +kernel

/-- The invariant increases along chunk 16 from 67385230823649366576. -/
theorem chunk16_ascending : ascendingOn RingRow.invariant 67385230823649366576 chunk16 = true := by
  rw [ascendingOn_eq_map, chunk16_values]
  decide

/-- The invariant of the last row of chunk 16. -/
theorem chunk16_last : lastOn RingRow.invariant 67385230823649366576 chunk16 = 67554606801614035610 := by
  rw [lastOn_eq_map, chunk16_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 17 pass `RingRow.check`. -/
theorem chunk17_check : chunk17.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 17. -/
theorem chunk17_values : chunk17.map RingRow.invariant = [67600297262873741244] := by
  decide +kernel

/-- The invariant increases along chunk 17 from 67554606801614035610. -/
theorem chunk17_ascending : ascendingOn RingRow.invariant 67554606801614035610 chunk17 = true := by
  rw [ascendingOn_eq_map, chunk17_values]
  decide

/-- The invariant of the last row of chunk 17. -/
theorem chunk17_last : lastOn RingRow.invariant 67554606801614035610 chunk17 = 67600297262873741244 := by
  rw [lastOn_eq_map, chunk17_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 18 pass `RingRow.check`. -/
theorem chunk18_check : chunk18.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 18. -/
theorem chunk18_values : chunk18.map RingRow.invariant = [67618693502986873616] := by
  decide +kernel

/-- The invariant increases along chunk 18 from 67600297262873741244. -/
theorem chunk18_ascending : ascendingOn RingRow.invariant 67600297262873741244 chunk18 = true := by
  rw [ascendingOn_eq_map, chunk18_values]
  decide

/-- The invariant of the last row of chunk 18. -/
theorem chunk18_last : lastOn RingRow.invariant 67600297262873741244 chunk18 = 67618693502986873616 := by
  rw [lastOn_eq_map, chunk18_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 19 pass `RingRow.check`. -/
theorem chunk19_check : chunk19.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 19. -/
theorem chunk19_values : chunk19.map RingRow.invariant = [67773853295873825904] := by
  decide +kernel

/-- The invariant increases along chunk 19 from 67618693502986873616. -/
theorem chunk19_ascending : ascendingOn RingRow.invariant 67618693502986873616 chunk19 = true := by
  rw [ascendingOn_eq_map, chunk19_values]
  decide

/-- The invariant of the last row of chunk 19. -/
theorem chunk19_last : lastOn RingRow.invariant 67618693502986873616 chunk19 = 67773853295873825904 := by
  rw [lastOn_eq_map, chunk19_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 20 pass `RingRow.check`. -/
theorem chunk20_check : chunk20.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 20. -/
theorem chunk20_values : chunk20.map RingRow.invariant = [67850484867604593800] := by
  decide +kernel

/-- The invariant increases along chunk 20 from 67773853295873825904. -/
theorem chunk20_ascending : ascendingOn RingRow.invariant 67773853295873825904 chunk20 = true := by
  rw [ascendingOn_eq_map, chunk20_values]
  decide

/-- The invariant of the last row of chunk 20. -/
theorem chunk20_last : lastOn RingRow.invariant 67773853295873825904 chunk20 = 67850484867604593800 := by
  rw [lastOn_eq_map, chunk20_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 21 pass `RingRow.check`. -/
theorem chunk21_check : chunk21.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 21. -/
theorem chunk21_values : chunk21.map RingRow.invariant = [67910909041131325560] := by
  decide +kernel

/-- The invariant increases along chunk 21 from 67850484867604593800. -/
theorem chunk21_ascending : ascendingOn RingRow.invariant 67850484867604593800 chunk21 = true := by
  rw [ascendingOn_eq_map, chunk21_values]
  decide

/-- The invariant of the last row of chunk 21. -/
theorem chunk21_last : lastOn RingRow.invariant 67850484867604593800 chunk21 = 67910909041131325560 := by
  rw [lastOn_eq_map, chunk21_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 22 pass `RingRow.check`. -/
theorem chunk22_check : chunk22.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 22. -/
theorem chunk22_values : chunk22.map RingRow.invariant = [68159010942377497492] := by
  decide +kernel

/-- The invariant increases along chunk 22 from 67910909041131325560. -/
theorem chunk22_ascending : ascendingOn RingRow.invariant 67910909041131325560 chunk22 = true := by
  rw [ascendingOn_eq_map, chunk22_values]
  decide

/-- The invariant of the last row of chunk 22. -/
theorem chunk22_last : lastOn RingRow.invariant 67910909041131325560 chunk22 = 68159010942377497492 := by
  rw [lastOn_eq_map, chunk22_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 23 pass `RingRow.check`. -/
theorem chunk23_check : chunk23.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 23. -/
theorem chunk23_values : chunk23.map RingRow.invariant = [68190687399721793348] := by
  decide +kernel

/-- The invariant increases along chunk 23 from 68159010942377497492. -/
theorem chunk23_ascending : ascendingOn RingRow.invariant 68159010942377497492 chunk23 = true := by
  rw [ascendingOn_eq_map, chunk23_values]
  decide

/-- The invariant of the last row of chunk 23. -/
theorem chunk23_last : lastOn RingRow.invariant 68159010942377497492 chunk23 = 68190687399721793348 := by
  rw [lastOn_eq_map, chunk23_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 24 pass `RingRow.check`. -/
theorem chunk24_check : chunk24.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 24. -/
theorem chunk24_values : chunk24.map RingRow.invariant = [68231453510129953352] := by
  decide +kernel

/-- The invariant increases along chunk 24 from 68190687399721793348. -/
theorem chunk24_ascending : ascendingOn RingRow.invariant 68190687399721793348 chunk24 = true := by
  rw [ascendingOn_eq_map, chunk24_values]
  decide

/-- The invariant of the last row of chunk 24. -/
theorem chunk24_last : lastOn RingRow.invariant 68190687399721793348 chunk24 = 68231453510129953352 := by
  rw [lastOn_eq_map, chunk24_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 25 pass `RingRow.check`. -/
theorem chunk25_check : chunk25.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 25. -/
theorem chunk25_values : chunk25.map RingRow.invariant = [68252512157722210936] := by
  decide +kernel

/-- The invariant increases along chunk 25 from 68231453510129953352. -/
theorem chunk25_ascending : ascendingOn RingRow.invariant 68231453510129953352 chunk25 = true := by
  rw [ascendingOn_eq_map, chunk25_values]
  decide

/-- The invariant of the last row of chunk 25. -/
theorem chunk25_last : lastOn RingRow.invariant 68231453510129953352 chunk25 = 68252512157722210936 := by
  rw [lastOn_eq_map, chunk25_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 26 pass `RingRow.check`. -/
theorem chunk26_check : chunk26.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 26. -/
theorem chunk26_values : chunk26.map RingRow.invariant = [68287540071654195120] := by
  decide +kernel

/-- The invariant increases along chunk 26 from 68252512157722210936. -/
theorem chunk26_ascending : ascendingOn RingRow.invariant 68252512157722210936 chunk26 = true := by
  rw [ascendingOn_eq_map, chunk26_values]
  decide

/-- The invariant of the last row of chunk 26. -/
theorem chunk26_last : lastOn RingRow.invariant 68252512157722210936 chunk26 = 68287540071654195120 := by
  rw [lastOn_eq_map, chunk26_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 27 pass `RingRow.check`. -/
theorem chunk27_check : chunk27.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 27. -/
theorem chunk27_values : chunk27.map RingRow.invariant = [68430794201670286096] := by
  decide +kernel

/-- The invariant increases along chunk 27 from 68287540071654195120. -/
theorem chunk27_ascending : ascendingOn RingRow.invariant 68287540071654195120 chunk27 = true := by
  rw [ascendingOn_eq_map, chunk27_values]
  decide

/-- The invariant of the last row of chunk 27. -/
theorem chunk27_last : lastOn RingRow.invariant 68287540071654195120 chunk27 = 68430794201670286096 := by
  rw [lastOn_eq_map, chunk27_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 28 pass `RingRow.check`. -/
theorem chunk28_check : chunk28.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 28. -/
theorem chunk28_values : chunk28.map RingRow.invariant = [68463747402684430928] := by
  decide +kernel

/-- The invariant increases along chunk 28 from 68430794201670286096. -/
theorem chunk28_ascending : ascendingOn RingRow.invariant 68430794201670286096 chunk28 = true := by
  rw [ascendingOn_eq_map, chunk28_values]
  decide

/-- The invariant of the last row of chunk 28. -/
theorem chunk28_last : lastOn RingRow.invariant 68430794201670286096 chunk28 = 68463747402684430928 := by
  rw [lastOn_eq_map, chunk28_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 29 pass `RingRow.check`. -/
theorem chunk29_check : chunk29.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 29. -/
theorem chunk29_values : chunk29.map RingRow.invariant = [68503614559015401048] := by
  decide +kernel

/-- The invariant increases along chunk 29 from 68463747402684430928. -/
theorem chunk29_ascending : ascendingOn RingRow.invariant 68463747402684430928 chunk29 = true := by
  rw [ascendingOn_eq_map, chunk29_values]
  decide

/-- The invariant of the last row of chunk 29. -/
theorem chunk29_last : lastOn RingRow.invariant 68463747402684430928 chunk29 = 68503614559015401048 := by
  rw [lastOn_eq_map, chunk29_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 30 pass `RingRow.check`. -/
theorem chunk30_check : chunk30.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 30. -/
theorem chunk30_values : chunk30.map RingRow.invariant = [68548142096646167472] := by
  decide +kernel

/-- The invariant increases along chunk 30 from 68503614559015401048. -/
theorem chunk30_ascending : ascendingOn RingRow.invariant 68503614559015401048 chunk30 = true := by
  rw [ascendingOn_eq_map, chunk30_values]
  decide

/-- The invariant of the last row of chunk 30. -/
theorem chunk30_last : lastOn RingRow.invariant 68503614559015401048 chunk30 = 68548142096646167472 := by
  rw [lastOn_eq_map, chunk30_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 31 pass `RingRow.check`. -/
theorem chunk31_check : chunk31.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 31. -/
theorem chunk31_values : chunk31.map RingRow.invariant = [68654360541528711248] := by
  decide +kernel

/-- The invariant increases along chunk 31 from 68548142096646167472. -/
theorem chunk31_ascending : ascendingOn RingRow.invariant 68548142096646167472 chunk31 = true := by
  rw [ascendingOn_eq_map, chunk31_values]
  decide

/-- The invariant of the last row of chunk 31. -/
theorem chunk31_last : lastOn RingRow.invariant 68548142096646167472 chunk31 = 68654360541528711248 := by
  rw [lastOn_eq_map, chunk31_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 32 pass `RingRow.check`. -/
theorem chunk32_check : chunk32.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 32. -/
theorem chunk32_values : chunk32.map RingRow.invariant = [68690831563821950504] := by
  decide +kernel

/-- The invariant increases along chunk 32 from 68654360541528711248. -/
theorem chunk32_ascending : ascendingOn RingRow.invariant 68654360541528711248 chunk32 = true := by
  rw [ascendingOn_eq_map, chunk32_values]
  decide

/-- The invariant of the last row of chunk 32. -/
theorem chunk32_last : lastOn RingRow.invariant 68654360541528711248 chunk32 = 68690831563821950504 := by
  rw [lastOn_eq_map, chunk32_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 33 pass `RingRow.check`. -/
theorem chunk33_check : chunk33.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 33. -/
theorem chunk33_values : chunk33.map RingRow.invariant = [68742374933886322160] := by
  decide +kernel

/-- The invariant increases along chunk 33 from 68690831563821950504. -/
theorem chunk33_ascending : ascendingOn RingRow.invariant 68690831563821950504 chunk33 = true := by
  rw [ascendingOn_eq_map, chunk33_values]
  decide

/-- The invariant of the last row of chunk 33. -/
theorem chunk33_last : lastOn RingRow.invariant 68690831563821950504 chunk33 = 68742374933886322160 := by
  rw [lastOn_eq_map, chunk33_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 34 pass `RingRow.check`. -/
theorem chunk34_check : chunk34.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 34. -/
theorem chunk34_values : chunk34.map RingRow.invariant = [68800574343149123728] := by
  decide +kernel

/-- The invariant increases along chunk 34 from 68742374933886322160. -/
theorem chunk34_ascending : ascendingOn RingRow.invariant 68742374933886322160 chunk34 = true := by
  rw [ascendingOn_eq_map, chunk34_values]
  decide

/-- The invariant of the last row of chunk 34. -/
theorem chunk34_last : lastOn RingRow.invariant 68742374933886322160 chunk34 = 68800574343149123728 := by
  rw [lastOn_eq_map, chunk34_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 35 pass `RingRow.check`. -/
theorem chunk35_check : chunk35.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 35. -/
theorem chunk35_values : chunk35.map RingRow.invariant = [68802217038998128112] := by
  decide +kernel

/-- The invariant increases along chunk 35 from 68800574343149123728. -/
theorem chunk35_ascending : ascendingOn RingRow.invariant 68800574343149123728 chunk35 = true := by
  rw [ascendingOn_eq_map, chunk35_values]
  decide

/-- The invariant of the last row of chunk 35. -/
theorem chunk35_last : lastOn RingRow.invariant 68800574343149123728 chunk35 = 68802217038998128112 := by
  rw [lastOn_eq_map, chunk35_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 36 pass `RingRow.check`. -/
theorem chunk36_check : chunk36.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 36. -/
theorem chunk36_values : chunk36.map RingRow.invariant = [68819306064234618640] := by
  decide +kernel

/-- The invariant increases along chunk 36 from 68802217038998128112. -/
theorem chunk36_ascending : ascendingOn RingRow.invariant 68802217038998128112 chunk36 = true := by
  rw [ascendingOn_eq_map, chunk36_values]
  decide

/-- The invariant of the last row of chunk 36. -/
theorem chunk36_last : lastOn RingRow.invariant 68802217038998128112 chunk36 = 68819306064234618640 := by
  rw [lastOn_eq_map, chunk36_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 37 pass `RingRow.check`. -/
theorem chunk37_check : chunk37.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 37. -/
theorem chunk37_values : chunk37.map RingRow.invariant = [68885978904774532560] := by
  decide +kernel

/-- The invariant increases along chunk 37 from 68819306064234618640. -/
theorem chunk37_ascending : ascendingOn RingRow.invariant 68819306064234618640 chunk37 = true := by
  rw [ascendingOn_eq_map, chunk37_values]
  decide

/-- The invariant of the last row of chunk 37. -/
theorem chunk37_last : lastOn RingRow.invariant 68819306064234618640 chunk37 = 68885978904774532560 := by
  rw [lastOn_eq_map, chunk37_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 38 pass `RingRow.check`. -/
theorem chunk38_check : chunk38.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 38. -/
theorem chunk38_values : chunk38.map RingRow.invariant = [68915022138749271272] := by
  decide +kernel

/-- The invariant increases along chunk 38 from 68885978904774532560. -/
theorem chunk38_ascending : ascendingOn RingRow.invariant 68885978904774532560 chunk38 = true := by
  rw [ascendingOn_eq_map, chunk38_values]
  decide

/-- The invariant of the last row of chunk 38. -/
theorem chunk38_last : lastOn RingRow.invariant 68885978904774532560 chunk38 = 68915022138749271272 := by
  rw [lastOn_eq_map, chunk38_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 39 pass `RingRow.check`. -/
theorem chunk39_check : chunk39.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 39. -/
theorem chunk39_values : chunk39.map RingRow.invariant = [69208001094534743544] := by
  decide +kernel

/-- The invariant increases along chunk 39 from 68915022138749271272. -/
theorem chunk39_ascending : ascendingOn RingRow.invariant 68915022138749271272 chunk39 = true := by
  rw [ascendingOn_eq_map, chunk39_values]
  decide

/-- The invariant of the last row of chunk 39. -/
theorem chunk39_last : lastOn RingRow.invariant 68915022138749271272 chunk39 = 69208001094534743544 := by
  rw [lastOn_eq_map, chunk39_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 40 pass `RingRow.check`. -/
theorem chunk40_check : chunk40.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 40. -/
theorem chunk40_values : chunk40.map RingRow.invariant = [69245214785672496280] := by
  decide +kernel

/-- The invariant increases along chunk 40 from 69208001094534743544. -/
theorem chunk40_ascending : ascendingOn RingRow.invariant 69208001094534743544 chunk40 = true := by
  rw [ascendingOn_eq_map, chunk40_values]
  decide

/-- The invariant of the last row of chunk 40. -/
theorem chunk40_last : lastOn RingRow.invariant 69208001094534743544 chunk40 = 69245214785672496280 := by
  rw [lastOn_eq_map, chunk40_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 41 pass `RingRow.check`. -/
theorem chunk41_check : chunk41.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 41. -/
theorem chunk41_values : chunk41.map RingRow.invariant = [69277812005902225168] := by
  decide +kernel

/-- The invariant increases along chunk 41 from 69245214785672496280. -/
theorem chunk41_ascending : ascendingOn RingRow.invariant 69245214785672496280 chunk41 = true := by
  rw [ascendingOn_eq_map, chunk41_values]
  decide

/-- The invariant of the last row of chunk 41. -/
theorem chunk41_last : lastOn RingRow.invariant 69245214785672496280 chunk41 = 69277812005902225168 := by
  rw [lastOn_eq_map, chunk41_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 42 pass `RingRow.check`. -/
theorem chunk42_check : chunk42.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 42. -/
theorem chunk42_values : chunk42.map RingRow.invariant = [69291102561134098712] := by
  decide +kernel

/-- The invariant increases along chunk 42 from 69277812005902225168. -/
theorem chunk42_ascending : ascendingOn RingRow.invariant 69277812005902225168 chunk42 = true := by
  rw [ascendingOn_eq_map, chunk42_values]
  decide

/-- The invariant of the last row of chunk 42. -/
theorem chunk42_last : lastOn RingRow.invariant 69277812005902225168 chunk42 = 69291102561134098712 := by
  rw [lastOn_eq_map, chunk42_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 43 pass `RingRow.check`. -/
theorem chunk43_check : chunk43.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 43. -/
theorem chunk43_values : chunk43.map RingRow.invariant = [69328807455818200073] := by
  decide +kernel

/-- The invariant increases along chunk 43 from 69291102561134098712. -/
theorem chunk43_ascending : ascendingOn RingRow.invariant 69291102561134098712 chunk43 = true := by
  rw [ascendingOn_eq_map, chunk43_values]
  decide

/-- The invariant of the last row of chunk 43. -/
theorem chunk43_last : lastOn RingRow.invariant 69291102561134098712 chunk43 = 69328807455818200073 := by
  rw [lastOn_eq_map, chunk43_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 44 pass `RingRow.check`. -/
theorem chunk44_check : chunk44.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 44. -/
theorem chunk44_values : chunk44.map RingRow.invariant = [69448421252755839056] := by
  decide +kernel

/-- The invariant increases along chunk 44 from 69328807455818200073. -/
theorem chunk44_ascending : ascendingOn RingRow.invariant 69328807455818200073 chunk44 = true := by
  rw [ascendingOn_eq_map, chunk44_values]
  decide

/-- The invariant of the last row of chunk 44. -/
theorem chunk44_last : lastOn RingRow.invariant 69328807455818200073 chunk44 = 69448421252755839056 := by
  rw [lastOn_eq_map, chunk44_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 45 pass `RingRow.check`. -/
theorem chunk45_check : chunk45.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 45. -/
theorem chunk45_values : chunk45.map RingRow.invariant = [69459310592096223344] := by
  decide +kernel

/-- The invariant increases along chunk 45 from 69448421252755839056. -/
theorem chunk45_ascending : ascendingOn RingRow.invariant 69448421252755839056 chunk45 = true := by
  rw [ascendingOn_eq_map, chunk45_values]
  decide

/-- The invariant of the last row of chunk 45. -/
theorem chunk45_last : lastOn RingRow.invariant 69448421252755839056 chunk45 = 69459310592096223344 := by
  rw [lastOn_eq_map, chunk45_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 46 pass `RingRow.check`. -/
theorem chunk46_check : chunk46.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 46. -/
theorem chunk46_values : chunk46.map RingRow.invariant = [69536057592163980841] := by
  decide +kernel

/-- The invariant increases along chunk 46 from 69459310592096223344. -/
theorem chunk46_ascending : ascendingOn RingRow.invariant 69459310592096223344 chunk46 = true := by
  rw [ascendingOn_eq_map, chunk46_values]
  decide

/-- The invariant of the last row of chunk 46. -/
theorem chunk46_last : lastOn RingRow.invariant 69459310592096223344 chunk46 = 69536057592163980841 := by
  rw [lastOn_eq_map, chunk46_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 47 pass `RingRow.check`. -/
theorem chunk47_check : chunk47.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 47. -/
theorem chunk47_values : chunk47.map RingRow.invariant = [69637067719610945443] := by
  decide +kernel

/-- The invariant increases along chunk 47 from 69536057592163980841. -/
theorem chunk47_ascending : ascendingOn RingRow.invariant 69536057592163980841 chunk47 = true := by
  rw [ascendingOn_eq_map, chunk47_values]
  decide

/-- The invariant of the last row of chunk 47. -/
theorem chunk47_last : lastOn RingRow.invariant 69536057592163980841 chunk47 = 69637067719610945443 := by
  rw [lastOn_eq_map, chunk47_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 48 pass `RingRow.check`. -/
theorem chunk48_check : chunk48.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 48. -/
theorem chunk48_values : chunk48.map RingRow.invariant = [70118981573729645979] := by
  decide +kernel

/-- The invariant increases along chunk 48 from 69637067719610945443. -/
theorem chunk48_ascending : ascendingOn RingRow.invariant 69637067719610945443 chunk48 = true := by
  rw [ascendingOn_eq_map, chunk48_values]
  decide

/-- The invariant of the last row of chunk 48. -/
theorem chunk48_last : lastOn RingRow.invariant 69637067719610945443 chunk48 = 70118981573729645979 := by
  rw [lastOn_eq_map, chunk48_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 49 pass `RingRow.check`. -/
theorem chunk49_check : chunk49.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 49. -/
theorem chunk49_values : chunk49.map RingRow.invariant = [70227464518935940607] := by
  decide +kernel

/-- The invariant increases along chunk 49 from 70118981573729645979. -/
theorem chunk49_ascending : ascendingOn RingRow.invariant 70118981573729645979 chunk49 = true := by
  rw [ascendingOn_eq_map, chunk49_values]
  decide

/-- The invariant of the last row of chunk 49. -/
theorem chunk49_last : lastOn RingRow.invariant 70118981573729645979 chunk49 = 70227464518935940607 := by
  rw [lastOn_eq_map, chunk49_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 50 pass `RingRow.check`. -/
theorem chunk50_check : chunk50.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 50. -/
theorem chunk50_values : chunk50.map RingRow.invariant = [70469742488572818907] := by
  decide +kernel

/-- The invariant increases along chunk 50 from 70227464518935940607. -/
theorem chunk50_ascending : ascendingOn RingRow.invariant 70227464518935940607 chunk50 = true := by
  rw [ascendingOn_eq_map, chunk50_values]
  decide

/-- The invariant of the last row of chunk 50. -/
theorem chunk50_last : lastOn RingRow.invariant 70227464518935940607 chunk50 = 70469742488572818907 := by
  rw [lastOn_eq_map, chunk50_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 51 pass `RingRow.check`. -/
theorem chunk51_check : chunk51.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 51. -/
theorem chunk51_values : chunk51.map RingRow.invariant = [70503841122558202096] := by
  decide +kernel

/-- The invariant increases along chunk 51 from 70469742488572818907. -/
theorem chunk51_ascending : ascendingOn RingRow.invariant 70469742488572818907 chunk51 = true := by
  rw [ascendingOn_eq_map, chunk51_values]
  decide

/-- The invariant of the last row of chunk 51. -/
theorem chunk51_last : lastOn RingRow.invariant 70469742488572818907 chunk51 = 70503841122558202096 := by
  rw [lastOn_eq_map, chunk51_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 52 pass `RingRow.check`. -/
theorem chunk52_check : chunk52.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 52. -/
theorem chunk52_values : chunk52.map RingRow.invariant = [70756794941596212400] := by
  decide +kernel

/-- The invariant increases along chunk 52 from 70503841122558202096. -/
theorem chunk52_ascending : ascendingOn RingRow.invariant 70503841122558202096 chunk52 = true := by
  rw [ascendingOn_eq_map, chunk52_values]
  decide

/-- The invariant of the last row of chunk 52. -/
theorem chunk52_last : lastOn RingRow.invariant 70503841122558202096 chunk52 = 70756794941596212400 := by
  rw [lastOn_eq_map, chunk52_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 53 pass `RingRow.check`. -/
theorem chunk53_check : chunk53.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 53. -/
theorem chunk53_values : chunk53.map RingRow.invariant = [70811992463965843582] := by
  decide +kernel

/-- The invariant increases along chunk 53 from 70756794941596212400. -/
theorem chunk53_ascending : ascendingOn RingRow.invariant 70756794941596212400 chunk53 = true := by
  rw [ascendingOn_eq_map, chunk53_values]
  decide

/-- The invariant of the last row of chunk 53. -/
theorem chunk53_last : lastOn RingRow.invariant 70756794941596212400 chunk53 = 70811992463965843582 := by
  rw [lastOn_eq_map, chunk53_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 54 pass `RingRow.check`. -/
theorem chunk54_check : chunk54.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 54. -/
theorem chunk54_values : chunk54.map RingRow.invariant = [70836078875034516624] := by
  decide +kernel

/-- The invariant increases along chunk 54 from 70811992463965843582. -/
theorem chunk54_ascending : ascendingOn RingRow.invariant 70811992463965843582 chunk54 = true := by
  rw [ascendingOn_eq_map, chunk54_values]
  decide

/-- The invariant of the last row of chunk 54. -/
theorem chunk54_last : lastOn RingRow.invariant 70811992463965843582 chunk54 = 70836078875034516624 := by
  rw [lastOn_eq_map, chunk54_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 55 pass `RingRow.check`. -/
theorem chunk55_check : chunk55.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 55. -/
theorem chunk55_values : chunk55.map RingRow.invariant = [71009566893126364944] := by
  decide +kernel

/-- The invariant increases along chunk 55 from 70836078875034516624. -/
theorem chunk55_ascending : ascendingOn RingRow.invariant 70836078875034516624 chunk55 = true := by
  rw [ascendingOn_eq_map, chunk55_values]
  decide

/-- The invariant of the last row of chunk 55. -/
theorem chunk55_last : lastOn RingRow.invariant 70836078875034516624 chunk55 = 71009566893126364944 := by
  rw [lastOn_eq_map, chunk55_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 56 pass `RingRow.check`. -/
theorem chunk56_check : chunk56.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 56. -/
theorem chunk56_values : chunk56.map RingRow.invariant = [71075215718385056752] := by
  decide +kernel

/-- The invariant increases along chunk 56 from 71009566893126364944. -/
theorem chunk56_ascending : ascendingOn RingRow.invariant 71009566893126364944 chunk56 = true := by
  rw [ascendingOn_eq_map, chunk56_values]
  decide

/-- The invariant of the last row of chunk 56. -/
theorem chunk56_last : lastOn RingRow.invariant 71009566893126364944 chunk56 = 71075215718385056752 := by
  rw [lastOn_eq_map, chunk56_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 57 pass `RingRow.check`. -/
theorem chunk57_check : chunk57.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 57. -/
theorem chunk57_values : chunk57.map RingRow.invariant = [71134440152803150384] := by
  decide +kernel

/-- The invariant increases along chunk 57 from 71075215718385056752. -/
theorem chunk57_ascending : ascendingOn RingRow.invariant 71075215718385056752 chunk57 = true := by
  rw [ascendingOn_eq_map, chunk57_values]
  decide

/-- The invariant of the last row of chunk 57. -/
theorem chunk57_last : lastOn RingRow.invariant 71075215718385056752 chunk57 = 71134440152803150384 := by
  rw [lastOn_eq_map, chunk57_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 58 pass `RingRow.check`. -/
theorem chunk58_check : chunk58.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 58. -/
theorem chunk58_values : chunk58.map RingRow.invariant = [71147849705413339024] := by
  decide +kernel

/-- The invariant increases along chunk 58 from 71134440152803150384. -/
theorem chunk58_ascending : ascendingOn RingRow.invariant 71134440152803150384 chunk58 = true := by
  rw [ascendingOn_eq_map, chunk58_values]
  decide

/-- The invariant of the last row of chunk 58. -/
theorem chunk58_last : lastOn RingRow.invariant 71134440152803150384 chunk58 = 71147849705413339024 := by
  rw [lastOn_eq_map, chunk58_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 59 pass `RingRow.check`. -/
theorem chunk59_check : chunk59.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 59. -/
theorem chunk59_values : chunk59.map RingRow.invariant = [71547366673922945947] := by
  decide +kernel

/-- The invariant increases along chunk 59 from 71147849705413339024. -/
theorem chunk59_ascending : ascendingOn RingRow.invariant 71147849705413339024 chunk59 = true := by
  rw [ascendingOn_eq_map, chunk59_values]
  decide

/-- The invariant of the last row of chunk 59. -/
theorem chunk59_last : lastOn RingRow.invariant 71147849705413339024 chunk59 = 71547366673922945947 := by
  rw [lastOn_eq_map, chunk59_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 60 pass `RingRow.check`. -/
theorem chunk60_check : chunk60.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 60. -/
theorem chunk60_values : chunk60.map RingRow.invariant = [71590961047571487632] := by
  decide +kernel

/-- The invariant increases along chunk 60 from 71547366673922945947. -/
theorem chunk60_ascending : ascendingOn RingRow.invariant 71547366673922945947 chunk60 = true := by
  rw [ascendingOn_eq_map, chunk60_values]
  decide

/-- The invariant of the last row of chunk 60. -/
theorem chunk60_last : lastOn RingRow.invariant 71547366673922945947 chunk60 = 71590961047571487632 := by
  rw [lastOn_eq_map, chunk60_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 61 pass `RingRow.check`. -/
theorem chunk61_check : chunk61.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 61. -/
theorem chunk61_values : chunk61.map RingRow.invariant = [71770454902651977918] := by
  decide +kernel

/-- The invariant increases along chunk 61 from 71590961047571487632. -/
theorem chunk61_ascending : ascendingOn RingRow.invariant 71590961047571487632 chunk61 = true := by
  rw [ascendingOn_eq_map, chunk61_values]
  decide

/-- The invariant of the last row of chunk 61. -/
theorem chunk61_last : lastOn RingRow.invariant 71590961047571487632 chunk61 = 71770454902651977918 := by
  rw [lastOn_eq_map, chunk61_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 62 pass `RingRow.check`. -/
theorem chunk62_check : chunk62.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 62. -/
theorem chunk62_values : chunk62.map RingRow.invariant = [71909974315864650348] := by
  decide +kernel

/-- The invariant increases along chunk 62 from 71770454902651977918. -/
theorem chunk62_ascending : ascendingOn RingRow.invariant 71770454902651977918 chunk62 = true := by
  rw [ascendingOn_eq_map, chunk62_values]
  decide

/-- The invariant of the last row of chunk 62. -/
theorem chunk62_last : lastOn RingRow.invariant 71770454902651977918 chunk62 = 71909974315864650348 := by
  rw [lastOn_eq_map, chunk62_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 63 pass `RingRow.check`. -/
theorem chunk63_check : chunk63.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 63. -/
theorem chunk63_values : chunk63.map RingRow.invariant = [71924160648000314904] := by
  decide +kernel

/-- The invariant increases along chunk 63 from 71909974315864650348. -/
theorem chunk63_ascending : ascendingOn RingRow.invariant 71909974315864650348 chunk63 = true := by
  rw [ascendingOn_eq_map, chunk63_values]
  decide

/-- The invariant of the last row of chunk 63. -/
theorem chunk63_last : lastOn RingRow.invariant 71909974315864650348 chunk63 = 71924160648000314904 := by
  rw [lastOn_eq_map, chunk63_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 64 pass `RingRow.check`. -/
theorem chunk64_check : chunk64.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 64. -/
theorem chunk64_values : chunk64.map RingRow.invariant = [71976621206923483056] := by
  decide +kernel

/-- The invariant increases along chunk 64 from 71924160648000314904. -/
theorem chunk64_ascending : ascendingOn RingRow.invariant 71924160648000314904 chunk64 = true := by
  rw [ascendingOn_eq_map, chunk64_values]
  decide

/-- The invariant of the last row of chunk 64. -/
theorem chunk64_last : lastOn RingRow.invariant 71924160648000314904 chunk64 = 71976621206923483056 := by
  rw [lastOn_eq_map, chunk64_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 65 pass `RingRow.check`. -/
theorem chunk65_check : chunk65.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 65. -/
theorem chunk65_values : chunk65.map RingRow.invariant = [72064828176064604251] := by
  decide +kernel

/-- The invariant increases along chunk 65 from 71976621206923483056. -/
theorem chunk65_ascending : ascendingOn RingRow.invariant 71976621206923483056 chunk65 = true := by
  rw [ascendingOn_eq_map, chunk65_values]
  decide

/-- The invariant of the last row of chunk 65. -/
theorem chunk65_last : lastOn RingRow.invariant 71976621206923483056 chunk65 = 72064828176064604251 := by
  rw [lastOn_eq_map, chunk65_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 66 pass `RingRow.check`. -/
theorem chunk66_check : chunk66.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 66. -/
theorem chunk66_values : chunk66.map RingRow.invariant = [72166253790543153236] := by
  decide +kernel

/-- The invariant increases along chunk 66 from 72064828176064604251. -/
theorem chunk66_ascending : ascendingOn RingRow.invariant 72064828176064604251 chunk66 = true := by
  rw [ascendingOn_eq_map, chunk66_values]
  decide

/-- The invariant of the last row of chunk 66. -/
theorem chunk66_last : lastOn RingRow.invariant 72064828176064604251 chunk66 = 72166253790543153236 := by
  rw [lastOn_eq_map, chunk66_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 67 pass `RingRow.check`. -/
theorem chunk67_check : chunk67.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 67. -/
theorem chunk67_values : chunk67.map RingRow.invariant = [72238671357308570576] := by
  decide +kernel

/-- The invariant increases along chunk 67 from 72166253790543153236. -/
theorem chunk67_ascending : ascendingOn RingRow.invariant 72166253790543153236 chunk67 = true := by
  rw [ascendingOn_eq_map, chunk67_values]
  decide

/-- The invariant of the last row of chunk 67. -/
theorem chunk67_last : lastOn RingRow.invariant 72166253790543153236 chunk67 = 72238671357308570576 := by
  rw [lastOn_eq_map, chunk67_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 68 pass `RingRow.check`. -/
theorem chunk68_check : chunk68.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 68. -/
theorem chunk68_values : chunk68.map RingRow.invariant = [72247421565966202955] := by
  decide +kernel

/-- The invariant increases along chunk 68 from 72238671357308570576. -/
theorem chunk68_ascending : ascendingOn RingRow.invariant 72238671357308570576 chunk68 = true := by
  rw [ascendingOn_eq_map, chunk68_values]
  decide

/-- The invariant of the last row of chunk 68. -/
theorem chunk68_last : lastOn RingRow.invariant 72238671357308570576 chunk68 = 72247421565966202955 := by
  rw [lastOn_eq_map, chunk68_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 69 pass `RingRow.check`. -/
theorem chunk69_check : chunk69.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 69. -/
theorem chunk69_values : chunk69.map RingRow.invariant = [72325654313821189528] := by
  decide +kernel

/-- The invariant increases along chunk 69 from 72247421565966202955. -/
theorem chunk69_ascending : ascendingOn RingRow.invariant 72247421565966202955 chunk69 = true := by
  rw [ascendingOn_eq_map, chunk69_values]
  decide

/-- The invariant of the last row of chunk 69. -/
theorem chunk69_last : lastOn RingRow.invariant 72247421565966202955 chunk69 = 72325654313821189528 := by
  rw [lastOn_eq_map, chunk69_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 70 pass `RingRow.check`. -/
theorem chunk70_check : chunk70.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 70. -/
theorem chunk70_values : chunk70.map RingRow.invariant = [72421186663094522864] := by
  decide +kernel

/-- The invariant increases along chunk 70 from 72325654313821189528. -/
theorem chunk70_ascending : ascendingOn RingRow.invariant 72325654313821189528 chunk70 = true := by
  rw [ascendingOn_eq_map, chunk70_values]
  decide

/-- The invariant of the last row of chunk 70. -/
theorem chunk70_last : lastOn RingRow.invariant 72325654313821189528 chunk70 = 72421186663094522864 := by
  rw [lastOn_eq_map, chunk70_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 71 pass `RingRow.check`. -/
theorem chunk71_check : chunk71.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 71. -/
theorem chunk71_values : chunk71.map RingRow.invariant = [72544126709803195152] := by
  decide +kernel

/-- The invariant increases along chunk 71 from 72421186663094522864. -/
theorem chunk71_ascending : ascendingOn RingRow.invariant 72421186663094522864 chunk71 = true := by
  rw [ascendingOn_eq_map, chunk71_values]
  decide

/-- The invariant of the last row of chunk 71. -/
theorem chunk71_last : lastOn RingRow.invariant 72421186663094522864 chunk71 = 72544126709803195152 := by
  rw [lastOn_eq_map, chunk71_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 72 pass `RingRow.check`. -/
theorem chunk72_check : chunk72.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 72. -/
theorem chunk72_values : chunk72.map RingRow.invariant = [72622238792712309496] := by
  decide +kernel

/-- The invariant increases along chunk 72 from 72544126709803195152. -/
theorem chunk72_ascending : ascendingOn RingRow.invariant 72544126709803195152 chunk72 = true := by
  rw [ascendingOn_eq_map, chunk72_values]
  decide

/-- The invariant of the last row of chunk 72. -/
theorem chunk72_last : lastOn RingRow.invariant 72544126709803195152 chunk72 = 72622238792712309496 := by
  rw [lastOn_eq_map, chunk72_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 73 pass `RingRow.check`. -/
theorem chunk73_check : chunk73.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 73. -/
theorem chunk73_values : chunk73.map RingRow.invariant = [72699080824744209908] := by
  decide +kernel

/-- The invariant increases along chunk 73 from 72622238792712309496. -/
theorem chunk73_ascending : ascendingOn RingRow.invariant 72622238792712309496 chunk73 = true := by
  rw [ascendingOn_eq_map, chunk73_values]
  decide

/-- The invariant of the last row of chunk 73. -/
theorem chunk73_last : lastOn RingRow.invariant 72622238792712309496 chunk73 = 72699080824744209908 := by
  rw [lastOn_eq_map, chunk73_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 74 pass `RingRow.check`. -/
theorem chunk74_check : chunk74.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 74. -/
theorem chunk74_values : chunk74.map RingRow.invariant = [72788718377528994384] := by
  decide +kernel

/-- The invariant increases along chunk 74 from 72699080824744209908. -/
theorem chunk74_ascending : ascendingOn RingRow.invariant 72699080824744209908 chunk74 = true := by
  rw [ascendingOn_eq_map, chunk74_values]
  decide

/-- The invariant of the last row of chunk 74. -/
theorem chunk74_last : lastOn RingRow.invariant 72699080824744209908 chunk74 = 72788718377528994384 := by
  rw [lastOn_eq_map, chunk74_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 75 pass `RingRow.check`. -/
theorem chunk75_check : chunk75.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 75. -/
theorem chunk75_values : chunk75.map RingRow.invariant = [72788718377799592528] := by
  decide +kernel

/-- The invariant increases along chunk 75 from 72788718377528994384. -/
theorem chunk75_ascending : ascendingOn RingRow.invariant 72788718377528994384 chunk75 = true := by
  rw [ascendingOn_eq_map, chunk75_values]
  decide

/-- The invariant of the last row of chunk 75. -/
theorem chunk75_last : lastOn RingRow.invariant 72788718377528994384 chunk75 = 72788718377799592528 := by
  rw [lastOn_eq_map, chunk75_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 76 pass `RingRow.check`. -/
theorem chunk76_check : chunk76.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 76. -/
theorem chunk76_values : chunk76.map RingRow.invariant = [72827613533800885400] := by
  decide +kernel

/-- The invariant increases along chunk 76 from 72788718377799592528. -/
theorem chunk76_ascending : ascendingOn RingRow.invariant 72788718377799592528 chunk76 = true := by
  rw [ascendingOn_eq_map, chunk76_values]
  decide

/-- The invariant of the last row of chunk 76. -/
theorem chunk76_last : lastOn RingRow.invariant 72788718377799592528 chunk76 = 72827613533800885400 := by
  rw [lastOn_eq_map, chunk76_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 77 pass `RingRow.check`. -/
theorem chunk77_check : chunk77.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 77. -/
theorem chunk77_values : chunk77.map RingRow.invariant = [72834623221778834928] := by
  decide +kernel

/-- The invariant increases along chunk 77 from 72827613533800885400. -/
theorem chunk77_ascending : ascendingOn RingRow.invariant 72827613533800885400 chunk77 = true := by
  rw [ascendingOn_eq_map, chunk77_values]
  decide

/-- The invariant of the last row of chunk 77. -/
theorem chunk77_last : lastOn RingRow.invariant 72827613533800885400 chunk77 = 72834623221778834928 := by
  rw [lastOn_eq_map, chunk77_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 78 pass `RingRow.check`. -/
theorem chunk78_check : chunk78.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 78. -/
theorem chunk78_values : chunk78.map RingRow.invariant = [73222270777877899660] := by
  decide +kernel

/-- The invariant increases along chunk 78 from 72834623221778834928. -/
theorem chunk78_ascending : ascendingOn RingRow.invariant 72834623221778834928 chunk78 = true := by
  rw [ascendingOn_eq_map, chunk78_values]
  decide

/-- The invariant of the last row of chunk 78. -/
theorem chunk78_last : lastOn RingRow.invariant 72834623221778834928 chunk78 = 73222270777877899660 := by
  rw [lastOn_eq_map, chunk78_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 79 pass `RingRow.check`. -/
theorem chunk79_check : chunk79.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 79. -/
theorem chunk79_values : chunk79.map RingRow.invariant = [73434747820802457848] := by
  decide +kernel

/-- The invariant increases along chunk 79 from 73222270777877899660. -/
theorem chunk79_ascending : ascendingOn RingRow.invariant 73222270777877899660 chunk79 = true := by
  rw [ascendingOn_eq_map, chunk79_values]
  decide

/-- The invariant of the last row of chunk 79. -/
theorem chunk79_last : lastOn RingRow.invariant 73222270777877899660 chunk79 = 73434747820802457848 := by
  rw [lastOn_eq_map, chunk79_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 80 pass `RingRow.check`. -/
theorem chunk80_check : chunk80.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 80. -/
theorem chunk80_values : chunk80.map RingRow.invariant = [73569260455115543092] := by
  decide +kernel

/-- The invariant increases along chunk 80 from 73434747820802457848. -/
theorem chunk80_ascending : ascendingOn RingRow.invariant 73434747820802457848 chunk80 = true := by
  rw [ascendingOn_eq_map, chunk80_values]
  decide

/-- The invariant of the last row of chunk 80. -/
theorem chunk80_last : lastOn RingRow.invariant 73434747820802457848 chunk80 = 73569260455115543092 := by
  rw [lastOn_eq_map, chunk80_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 81 pass `RingRow.check`. -/
theorem chunk81_check : chunk81.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 81. -/
theorem chunk81_values : chunk81.map RingRow.invariant = [73642256105595649296] := by
  decide +kernel

/-- The invariant increases along chunk 81 from 73569260455115543092. -/
theorem chunk81_ascending : ascendingOn RingRow.invariant 73569260455115543092 chunk81 = true := by
  rw [ascendingOn_eq_map, chunk81_values]
  decide

/-- The invariant of the last row of chunk 81. -/
theorem chunk81_last : lastOn RingRow.invariant 73569260455115543092 chunk81 = 73642256105595649296 := by
  rw [lastOn_eq_map, chunk81_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 82 pass `RingRow.check`. -/
theorem chunk82_check : chunk82.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 82. -/
theorem chunk82_values : chunk82.map RingRow.invariant = [73695781756759403160] := by
  decide +kernel

/-- The invariant increases along chunk 82 from 73642256105595649296. -/
theorem chunk82_ascending : ascendingOn RingRow.invariant 73642256105595649296 chunk82 = true := by
  rw [ascendingOn_eq_map, chunk82_values]
  decide

/-- The invariant of the last row of chunk 82. -/
theorem chunk82_last : lastOn RingRow.invariant 73642256105595649296 chunk82 = 73695781756759403160 := by
  rw [lastOn_eq_map, chunk82_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 83 pass `RingRow.check`. -/
theorem chunk83_check : chunk83.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 83. -/
theorem chunk83_values : chunk83.map RingRow.invariant = [73723745137985820698] := by
  decide +kernel

/-- The invariant increases along chunk 83 from 73695781756759403160. -/
theorem chunk83_ascending : ascendingOn RingRow.invariant 73695781756759403160 chunk83 = true := by
  rw [ascendingOn_eq_map, chunk83_values]
  decide

/-- The invariant of the last row of chunk 83. -/
theorem chunk83_last : lastOn RingRow.invariant 73695781756759403160 chunk83 = 73723745137985820698 := by
  rw [lastOn_eq_map, chunk83_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 84 pass `RingRow.check`. -/
theorem chunk84_check : chunk84.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 84. -/
theorem chunk84_values : chunk84.map RingRow.invariant = [73766425279387195229] := by
  decide +kernel

/-- The invariant increases along chunk 84 from 73723745137985820698. -/
theorem chunk84_ascending : ascendingOn RingRow.invariant 73723745137985820698 chunk84 = true := by
  rw [ascendingOn_eq_map, chunk84_values]
  decide

/-- The invariant of the last row of chunk 84. -/
theorem chunk84_last : lastOn RingRow.invariant 73723745137985820698 chunk84 = 73766425279387195229 := by
  rw [lastOn_eq_map, chunk84_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- Part 8 has 85 rows. -/
theorem rows_length : rows.length = 85 := by
  decide +kernel

/-- Every row of part 8 passes `RingRow.check`. -/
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
      chunk82_check, chunk83_check, chunk84_check, Bool.and_self]

/-- The invariant increases along part 8 from 65235591839522214075. -/
theorem rows_ascending : ascendingOn RingRow.invariant 65235591839522214075 rows = true := by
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
      chunk82_last, chunk83_ascending, chunk83_last, chunk84_ascending, Bool.and_self]

/-- The invariant of the last row of part 8. -/
theorem rows_last : lastOn RingRow.invariant 65235591839522214075 rows = 73766425279387195229 := by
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
      chunk84_last]

end Catalogue.Census.Rings8
