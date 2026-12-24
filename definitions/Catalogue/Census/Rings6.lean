import Catalogue.Support.CensusRings

/-! Part 6 of 8 of the rings of order at most 31: F000459. This part holds 100 of the 785 rows of the
main list, in increasing order of the invariant `RingRow.invariant`. Each row is a ring given by the
orders of the cyclic factors of its additive group and its structure constants (`Census.RingRow`),
with the census key in a comment. The checks, one theorem for each chunk of at most 1 rows, are that
every row passes `RingRow.check`, which makes it a ring of order the product of its factor orders,
the values of the invariant, and that it increases. -/

namespace Catalogue.Census.Rings6

open Catalogue.Census

/-- Chunk 0 of the rows of part 6. -/
def chunk0 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000000000000001001000
]

/-- Chunk 1 of the rows of part 6. -/
def chunk1 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000201000000000000000
]

/-- Chunk 2 of the rows of part 6. -/
def chunk2 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000201200000000000000
]

/-- Chunk 3 of the rows of part 6. -/
def chunk3 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000200201000000000000
]

/-- Chunk 4 of the rows of part 6. -/
def chunk4 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000200000000000000000
]

/-- Chunk 5 of the rows of part 6. -/
def chunk5 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000000010000010001
]

/-- Chunk 6 of the rows of part 6. -/
def chunk6 : List RingRow := [
  ⟨[3, 5], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 3/1 x 5/0
]

/-- Chunk 7 of the rows of part 6. -/
def chunk7 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000000201000000000000
]

/-- Chunk 8 of the rows of part 6. -/
def chunk8 : List RingRow := [
  ⟨[8, 2], [4, 0, 0, 0, 4, 0, 4, 0]⟩  -- 8.2/40004040
]

/-- Chunk 9 of the rows of part 6. -/
def chunk9 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000001000000000100000000000
]

/-- Chunk 10 of the rows of part 6. -/
def chunk10 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/00200000 x 3/0
]

/-- Chunk 11 of the rows of part 6. -/
def chunk11 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩  -- 3.3.3/000000000000000100000100000
]

/-- Chunk 12 of the rows of part 6. -/
def chunk12 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2.2/000000000000010000000000001
]

/-- Chunk 13 of the rows of part 6. -/
def chunk13 : List RingRow := [
  ⟨[8], [0]⟩  -- 8/0
]

/-- Chunk 14 of the rows of part 6. -/
def chunk14 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000010000100000001 x 3/0
]

/-- Chunk 15 of the rows of part 6. -/
def chunk15 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]⟩  -- 4.2.2/000000010000000000010000010
]

/-- Chunk 16 of the rows of part 6. -/
def chunk16 : List RingRow := [
  ⟨[4, 4], [0, 1, 2, 1, 2, 1, 2, 3]⟩  -- 4.4/01212123
]

/-- Chunk 17 of the rows of part 6. -/
def chunk17 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000001000000000101000010000100001
]

/-- Chunk 18 of the rows of part 6. -/
def chunk18 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000010000000000000001000100
]

/-- Chunk 19 of the rows of part 6. -/
def chunk19 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000001000000000000000000001
]

/-- Chunk 20 of the rows of part 6. -/
def chunk20 : List RingRow := [
  ⟨[9, 3], [0, 0, 3, 0, 6, 0, 0, 0]⟩  -- 9.3/00306000
]

/-- Chunk 21 of the rows of part 6. -/
def chunk21 : List RingRow := [
  ⟨[8, 3], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 8/1 x 3/0
]

/-- Chunk 22 of the rows of part 6. -/
def chunk22 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00101001 x 3/0
]

/-- Chunk 23 of the rows of part 6. -/
def chunk23 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000201001000000000000
]

/-- Chunk 24 of the rows of part 6. -/
def chunk24 : List RingRow := [
  ⟨[3, 7], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 3/1 x 7/0
]

/-- Chunk 25 of the rows of part 6. -/
def chunk25 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000201201000000000000
]

/-- Chunk 26 of the rows of part 6. -/
def chunk26 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0]⟩  -- 4.2.2/000000000000000000010000210
]

/-- Chunk 27 of the rows of part 6. -/
def chunk27 : List RingRow := [
  ⟨[8], [1]⟩  -- 8/1
]

/-- Chunk 28 of the rows of part 6. -/
def chunk28 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000000000000000100001
]

/-- Chunk 29 of the rows of part 6. -/
def chunk29 : List RingRow := [
  ⟨[2, 2, 5], [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/01111110 x 5/0
]

/-- Chunk 30 of the rows of part 6. -/
def chunk30 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/001000101000010000101000100 x 3/1
]

/-- Chunk 31 of the rows of part 6. -/
def chunk31 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000001201000000000000
]

/-- Chunk 32 of the rows of part 6. -/
def chunk32 : List RingRow := [
  ⟨[2, 3, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2/1 x 3.3/01101001
]

/-- Chunk 33 of the rows of part 6. -/
def chunk33 : List RingRow := [
  ⟨[5, 5], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 5.5/00000000
]

/-- Chunk 34 of the rows of part 6. -/
def chunk34 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000100000010000000001000000000010000000001
]

/-- Chunk 35 of the rows of part 6. -/
def chunk35 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]⟩  -- 4.2.2/000000200000000000010000010
]

/-- Chunk 36 of the rows of part 6. -/
def chunk36 : List RingRow := [
  ⟨[2, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/10000001 x 3/0
]

/-- Chunk 37 of the rows of part 6. -/
def chunk37 : List RingRow := [
  ⟨[2, 3, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 3/1 x 5/1
]

/-- Chunk 38 of the rows of part 6. -/
def chunk38 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000001001000000000000
]

/-- Chunk 39 of the rows of part 6. -/
def chunk39 : List RingRow := [
  ⟨[8], [4]⟩  -- 8/4
]

/-- Chunk 40 of the rows of part 6. -/
def chunk40 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000001001000000000001100010011001000001100101000010000100001
]

/-- Chunk 41 of the rows of part 6. -/
def chunk41 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200200000200000200000
]

/-- Chunk 42 of the rows of part 6. -/
def chunk42 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000000000200000200000200
]

/-- Chunk 43 of the rows of part 6. -/
def chunk43 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000100000000000100000000000100000000000
]

/-- Chunk 44 of the rows of part 6. -/
def chunk44 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2.2/100000000000000010000000001
]

/-- Chunk 45 of the rows of part 6. -/
def chunk45 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000001000010000000000000
]

/-- Chunk 46 of the rows of part 6. -/
def chunk46 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/10000001 x 3/1
]

/-- Chunk 47 of the rows of part 6. -/
def chunk47 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000000010100000001
]

/-- Chunk 48 of the rows of part 6. -/
def chunk48 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000000000100000010000100001
]

/-- Chunk 49 of the rows of part 6. -/
def chunk49 : List RingRow := [
  ⟨[3, 3], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 3.3/00000000
]

/-- Chunk 50 of the rows of part 6. -/
def chunk50 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1]⟩  -- 2.2.2.2/0001001001011011001000111110010101011110011010011011010110011111
]

/-- Chunk 51 of the rows of part 6. -/
def chunk51 : List RingRow := [
  ⟨[8, 2], [2, 0, 4, 0, 0, 0, 0, 0]⟩  -- 8.2/20400000
]

/-- Chunk 52 of the rows of part 6. -/
def chunk52 : List RingRow := [
  ⟨[8, 2], [2, 0, 0, 0, 4, 0, 0, 0]⟩  -- 8.2/20004000
]

/-- Chunk 53 of the rows of part 6. -/
def chunk53 : List RingRow := [
  ⟨[3, 5], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 3/0 x 5/0
]

/-- Chunk 54 of the rows of part 6. -/
def chunk54 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000201001000000000000
]

/-- Chunk 55 of the rows of part 6. -/
def chunk55 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000200200000000200000000
]

/-- Chunk 56 of the rows of part 6. -/
def chunk56 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/10000100 x 3/0
]

/-- Chunk 57 of the rows of part 6. -/
def chunk57 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200000000000000000000
]

/-- Chunk 58 of the rows of part 6. -/
def chunk58 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000000000000000200000000
]

/-- Chunk 59 of the rows of part 6. -/
def chunk59 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000201201000000000000
]

/-- Chunk 60 of the rows of part 6. -/
def chunk60 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000200200000000000000
]

/-- Chunk 61 of the rows of part 6. -/
def chunk61 : List RingRow := [
  ⟨[9, 3], [1, 0, 0, 1, 0, 1, 0, 0]⟩  -- 9.3/10010100
]

/-- Chunk 62 of the rows of part 6. -/
def chunk62 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000200200200000000200200
]

/-- Chunk 63 of the rows of part 6. -/
def chunk63 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000001200000000000000
]

/-- Chunk 64 of the rows of part 6. -/
def chunk64 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000101010010000001010101000101000010000100001
]

/-- Chunk 65 of the rows of part 6. -/
def chunk65 : List RingRow := [
  ⟨[5], [0]⟩  -- 5/0
]

/-- Chunk 66 of the rows of part 6. -/
def chunk66 : List RingRow := [
  ⟨[9, 3], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 9.3/10000000
]

/-- Chunk 67 of the rows of part 6. -/
def chunk67 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000000000000000000000
]

/-- Chunk 68 of the rows of part 6. -/
def chunk68 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 0, 2, 2, 0]⟩  -- 4.4/00000220
]

/-- Chunk 69 of the rows of part 6. -/
def chunk69 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2.2/100000000000000000000000001
]

/-- Chunk 70 of the rows of part 6. -/
def chunk70 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0]⟩  -- 2.2.2.2/0000000000000000000000010011011000000011010001010000011001010010
]

/-- Chunk 71 of the rows of part 6. -/
def chunk71 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000100000000000100000000000100000000100
]

/-- Chunk 72 of the rows of part 6. -/
def chunk72 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 0, 2, 0, 2, 0]⟩  -- 4.4/02002020
]

/-- Chunk 73 of the rows of part 6. -/
def chunk73 : List RingRow := [
  ⟨[2, 2, 7], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000001 x 7/1
]

/-- Chunk 74 of the rows of part 6. -/
def chunk74 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 0, 0, 2, 2, 0]⟩  -- 4.4/02000220
]

/-- Chunk 75 of the rows of part 6. -/
def chunk75 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000001000001000010000000001
]

/-- Chunk 76 of the rows of part 6. -/
def chunk76 : List RingRow := [
  ⟨[3, 3], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3/00000001
]

/-- Chunk 77 of the rows of part 6. -/
def chunk77 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000001000000000001000010
]

/-- Chunk 78 of the rows of part 6. -/
def chunk78 : List RingRow := [
  ⟨[2, 2], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/10000001
]

/-- Chunk 79 of the rows of part 6. -/
def chunk79 : List RingRow := [
  ⟨[16], [1]⟩  -- 16/1
]

/-- Chunk 80 of the rows of part 6. -/
def chunk80 : List RingRow := [
  ⟨[2, 2, 7], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000000 x 7/1
]

/-- Chunk 81 of the rows of part 6. -/
def chunk81 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000000100001000000000000000000001
]

/-- Chunk 82 of the rows of part 6. -/
def chunk82 : List RingRow := [
  ⟨[2, 2, 3], [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/01111110 x 3/0
]

/-- Chunk 83 of the rows of part 6. -/
def chunk83 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001000001000000000000000
]

/-- Chunk 84 of the rows of part 6. -/
def chunk84 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200000000000200000000
]

/-- Chunk 85 of the rows of part 6. -/
def chunk85 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000200200200000200000000
]

/-- Chunk 86 of the rows of part 6. -/
def chunk86 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/100010001010000000001000200
]

/-- Chunk 87 of the rows of part 6. -/
def chunk87 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010010000100001000000000000000000001
]

/-- Chunk 88 of the rows of part 6. -/
def chunk88 : List RingRow := [
  ⟨[2, 2, 7], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/10000001 x 7/0
]

/-- Chunk 89 of the rows of part 6. -/
def chunk89 : List RingRow := [
  ⟨[2, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/10000001 x 3/1
]

/-- Chunk 90 of the rows of part 6. -/
def chunk90 : List RingRow := [
  ⟨[2, 11], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 11/1
]

/-- Chunk 91 of the rows of part 6. -/
def chunk91 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000000000100000 x 3/1
]

/-- Chunk 92 of the rows of part 6. -/
def chunk92 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 2, 2, 2, 2, 0]⟩  -- 4.4/02022220
]

/-- Chunk 93 of the rows of part 6. -/
def chunk93 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 2, 2, 0, 2, 2]⟩  -- 4.4/02022022
]

/-- Chunk 94 of the rows of part 6. -/
def chunk94 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 1, 0, 0, 1]⟩  -- 4.4/00001001
]

/-- Chunk 95 of the rows of part 6. -/
def chunk95 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000010000000000000000001000
]

/-- Chunk 96 of the rows of part 6. -/
def chunk96 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000000000100000000000100001
]

/-- Chunk 97 of the rows of part 6. -/
def chunk97 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 2, 0, 2, 2, 0]⟩  -- 4.4/00020220
]

/-- Chunk 98 of the rows of part 6. -/
def chunk98 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200000200000000000000
]

/-- Chunk 99 of the rows of part 6. -/
def chunk99 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000000000200000200000000
]

/-- The rows of part 6, in increasing order of the invariant. -/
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
theorem chunk0_values : chunk0.map RingRow.invariant = [46146957947327610448] := by
  decide +kernel

/-- The invariant increases along chunk 0 from 46138970625189669744. -/
theorem chunk0_ascending : ascendingOn RingRow.invariant 46138970625189669744 chunk0 = true := by
  rw [ascendingOn_eq_map, chunk0_values]
  decide

/-- The invariant of the last row of chunk 0. -/
theorem chunk0_last : lastOn RingRow.invariant 46138970625189669744 chunk0 = 46146957947327610448 := by
  rw [lastOn_eq_map, chunk0_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 1 pass `RingRow.check`. -/
theorem chunk1_check : chunk1.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 1. -/
theorem chunk1_values : chunk1.map RingRow.invariant = [46263518565228440240] := by
  decide +kernel

/-- The invariant increases along chunk 1 from 46146957947327610448. -/
theorem chunk1_ascending : ascendingOn RingRow.invariant 46146957947327610448 chunk1 = true := by
  rw [ascendingOn_eq_map, chunk1_values]
  decide

/-- The invariant of the last row of chunk 1. -/
theorem chunk1_last : lastOn RingRow.invariant 46146957947327610448 chunk1 = 46263518565228440240 := by
  rw [lastOn_eq_map, chunk1_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 2 pass `RingRow.check`. -/
theorem chunk2_check : chunk2.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 2. -/
theorem chunk2_values : chunk2.map RingRow.invariant = [46835246009088914224] := by
  decide +kernel

/-- The invariant increases along chunk 2 from 46263518565228440240. -/
theorem chunk2_ascending : ascendingOn RingRow.invariant 46263518565228440240 chunk2 = true := by
  rw [ascendingOn_eq_map, chunk2_values]
  decide

/-- The invariant of the last row of chunk 2. -/
theorem chunk2_last : lastOn RingRow.invariant 46263518565228440240 chunk2 = 46835246009088914224 := by
  rw [lastOn_eq_map, chunk2_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 3 pass `RingRow.check`. -/
theorem chunk3_check : chunk3.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 3. -/
theorem chunk3_values : chunk3.map RingRow.invariant = [46835250338147513104] := by
  decide +kernel

/-- The invariant increases along chunk 3 from 46835246009088914224. -/
theorem chunk3_ascending : ascendingOn RingRow.invariant 46835246009088914224 chunk3 = true := by
  rw [ascendingOn_eq_map, chunk3_values]
  decide

/-- The invariant of the last row of chunk 3. -/
theorem chunk3_last : lastOn RingRow.invariant 46835246009088914224 chunk3 = 46835250338147513104 := by
  rw [lastOn_eq_map, chunk3_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 4 pass `RingRow.check`. -/
theorem chunk4_check : chunk4.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 4. -/
theorem chunk4_values : chunk4.map RingRow.invariant = [47007610426067098448] := by
  decide +kernel

/-- The invariant increases along chunk 4 from 46835250338147513104. -/
theorem chunk4_ascending : ascendingOn RingRow.invariant 46835250338147513104 chunk4 = true := by
  rw [ascendingOn_eq_map, chunk4_values]
  decide

/-- The invariant of the last row of chunk 4. -/
theorem chunk4_last : lastOn RingRow.invariant 46835250338147513104 chunk4 = 47007610426067098448 := by
  rw [lastOn_eq_map, chunk4_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 5 pass `RingRow.check`. -/
theorem chunk5_check : chunk5.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 5. -/
theorem chunk5_values : chunk5.map RingRow.invariant = [47082687830986602600] := by
  decide +kernel

/-- The invariant increases along chunk 5 from 47007610426067098448. -/
theorem chunk5_ascending : ascendingOn RingRow.invariant 47007610426067098448 chunk5 = true := by
  rw [ascendingOn_eq_map, chunk5_values]
  decide

/-- The invariant of the last row of chunk 5. -/
theorem chunk5_last : lastOn RingRow.invariant 47007610426067098448 chunk5 = 47082687830986602600 := by
  rw [lastOn_eq_map, chunk5_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 6 pass `RingRow.check`. -/
theorem chunk6_check : chunk6.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 6. -/
theorem chunk6_values : chunk6.map RingRow.invariant = [47402662637582558351] := by
  decide +kernel

/-- The invariant increases along chunk 6 from 47082687830986602600. -/
theorem chunk6_ascending : ascendingOn RingRow.invariant 47082687830986602600 chunk6 = true := by
  rw [ascendingOn_eq_map, chunk6_values]
  decide

/-- The invariant of the last row of chunk 6. -/
theorem chunk6_last : lastOn RingRow.invariant 47082687830986602600 chunk6 = 47402662637582558351 := by
  rw [lastOn_eq_map, chunk6_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 7 pass `RingRow.check`. -/
theorem chunk7_check : chunk7.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 7. -/
theorem chunk7_values : chunk7.map RingRow.invariant = [47435343959886634960] := by
  decide +kernel

/-- The invariant increases along chunk 7 from 47402662637582558351. -/
theorem chunk7_ascending : ascendingOn RingRow.invariant 47402662637582558351 chunk7 = true := by
  rw [ascendingOn_eq_map, chunk7_values]
  decide

/-- The invariant of the last row of chunk 7. -/
theorem chunk7_last : lastOn RingRow.invariant 47402662637582558351 chunk7 = 47435343959886634960 := by
  rw [lastOn_eq_map, chunk7_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 8 pass `RingRow.check`. -/
theorem chunk8_check : chunk8.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 8. -/
theorem chunk8_values : chunk8.map RingRow.invariant = [47437992040807504400] := by
  decide +kernel

/-- The invariant increases along chunk 8 from 47435343959886634960. -/
theorem chunk8_ascending : ascendingOn RingRow.invariant 47435343959886634960 chunk8 = true := by
  rw [ascendingOn_eq_map, chunk8_values]
  decide

/-- The invariant of the last row of chunk 8. -/
theorem chunk8_last : lastOn RingRow.invariant 47435343959886634960 chunk8 = 47437992040807504400 := by
  rw [lastOn_eq_map, chunk8_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 9 pass `RingRow.check`. -/
theorem chunk9_check : chunk9.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 9. -/
theorem chunk9_values : chunk9.map RingRow.invariant = [47750224963417953456] := by
  decide +kernel

/-- The invariant increases along chunk 9 from 47437992040807504400. -/
theorem chunk9_ascending : ascendingOn RingRow.invariant 47437992040807504400 chunk9 = true := by
  rw [ascendingOn_eq_map, chunk9_values]
  decide

/-- The invariant of the last row of chunk 9. -/
theorem chunk9_last : lastOn RingRow.invariant 47437992040807504400 chunk9 = 47750224963417953456 := by
  rw [lastOn_eq_map, chunk9_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 10 pass `RingRow.check`. -/
theorem chunk10_check : chunk10.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 10. -/
theorem chunk10_values : chunk10.map RingRow.invariant = [47844856334237855256] := by
  decide +kernel

/-- The invariant increases along chunk 10 from 47750224963417953456. -/
theorem chunk10_ascending : ascendingOn RingRow.invariant 47750224963417953456 chunk10 = true := by
  rw [ascendingOn_eq_map, chunk10_values]
  decide

/-- The invariant of the last row of chunk 10. -/
theorem chunk10_last : lastOn RingRow.invariant 47750224963417953456 chunk10 = 47844856334237855256 := by
  rw [lastOn_eq_map, chunk10_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 11 pass `RingRow.check`. -/
theorem chunk11_check : chunk11.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 11. -/
theorem chunk11_values : chunk11.map RingRow.invariant = [48016965783280563643] := by
  decide +kernel

/-- The invariant increases along chunk 11 from 47844856334237855256. -/
theorem chunk11_ascending : ascendingOn RingRow.invariant 47844856334237855256 chunk11 = true := by
  rw [ascendingOn_eq_map, chunk11_values]
  decide

/-- The invariant of the last row of chunk 11. -/
theorem chunk11_last : lastOn RingRow.invariant 47844856334237855256 chunk11 = 48016965783280563643 := by
  rw [lastOn_eq_map, chunk11_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 12 pass `RingRow.check`. -/
theorem chunk12_check : chunk12.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 12. -/
theorem chunk12_values : chunk12.map RingRow.invariant = [48053888879305789968] := by
  decide +kernel

/-- The invariant increases along chunk 12 from 48016965783280563643. -/
theorem chunk12_ascending : ascendingOn RingRow.invariant 48016965783280563643 chunk12 = true := by
  rw [ascendingOn_eq_map, chunk12_values]
  decide

/-- The invariant of the last row of chunk 12. -/
theorem chunk12_last : lastOn RingRow.invariant 48016965783280563643 chunk12 = 48053888879305789968 := by
  rw [lastOn_eq_map, chunk12_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 13 pass `RingRow.check`. -/
theorem chunk13_check : chunk13.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 13. -/
theorem chunk13_values : chunk13.map RingRow.invariant = [48075089257634243240] := by
  decide +kernel

/-- The invariant increases along chunk 13 from 48053888879305789968. -/
theorem chunk13_ascending : ascendingOn RingRow.invariant 48053888879305789968 chunk13 = true := by
  rw [ascendingOn_eq_map, chunk13_values]
  decide

/-- The invariant of the last row of chunk 13. -/
theorem chunk13_last : lastOn RingRow.invariant 48053888879305789968 chunk13 = 48075089257634243240 := by
  rw [lastOn_eq_map, chunk13_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 14 pass `RingRow.check`. -/
theorem chunk14_check : chunk14.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 14. -/
theorem chunk14_values : chunk14.map RingRow.invariant = [48151416506780842680] := by
  decide +kernel

/-- The invariant increases along chunk 14 from 48075089257634243240. -/
theorem chunk14_ascending : ascendingOn RingRow.invariant 48075089257634243240 chunk14 = true := by
  rw [ascendingOn_eq_map, chunk14_values]
  decide

/-- The invariant of the last row of chunk 14. -/
theorem chunk14_last : lastOn RingRow.invariant 48075089257634243240 chunk14 = 48151416506780842680 := by
  rw [lastOn_eq_map, chunk14_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 15 pass `RingRow.check`. -/
theorem chunk15_check : chunk15.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 15. -/
theorem chunk15_values : chunk15.map RingRow.invariant = [48163041390918292304] := by
  decide +kernel

/-- The invariant increases along chunk 15 from 48151416506780842680. -/
theorem chunk15_ascending : ascendingOn RingRow.invariant 48151416506780842680 chunk15 = true := by
  rw [ascendingOn_eq_map, chunk15_values]
  decide

/-- The invariant of the last row of chunk 15. -/
theorem chunk15_last : lastOn RingRow.invariant 48151416506780842680 chunk15 = 48163041390918292304 := by
  rw [lastOn_eq_map, chunk15_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 16 pass `RingRow.check`. -/
theorem chunk16_check : chunk16.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 16. -/
theorem chunk16_values : chunk16.map RingRow.invariant = [48249823964274502928] := by
  decide +kernel

/-- The invariant increases along chunk 16 from 48163041390918292304. -/
theorem chunk16_ascending : ascendingOn RingRow.invariant 48163041390918292304 chunk16 = true := by
  rw [ascendingOn_eq_map, chunk16_values]
  decide

/-- The invariant of the last row of chunk 16. -/
theorem chunk16_last : lastOn RingRow.invariant 48163041390918292304 chunk16 = 48249823964274502928 := by
  rw [lastOn_eq_map, chunk16_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 17 pass `RingRow.check`. -/
theorem chunk17_check : chunk17.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 17. -/
theorem chunk17_values : chunk17.map RingRow.invariant = [48358867841017471472] := by
  decide +kernel

/-- The invariant increases along chunk 17 from 48249823964274502928. -/
theorem chunk17_ascending : ascendingOn RingRow.invariant 48249823964274502928 chunk17 = true := by
  rw [ascendingOn_eq_map, chunk17_values]
  decide

/-- The invariant of the last row of chunk 17. -/
theorem chunk17_last : lastOn RingRow.invariant 48249823964274502928 chunk17 = 48358867841017471472 := by
  rw [lastOn_eq_map, chunk17_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 18 pass `RingRow.check`. -/
theorem chunk18_check : chunk18.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 18. -/
theorem chunk18_values : chunk18.map RingRow.invariant = [48417055031042984944] := by
  decide +kernel

/-- The invariant increases along chunk 18 from 48358867841017471472. -/
theorem chunk18_ascending : ascendingOn RingRow.invariant 48358867841017471472 chunk18 = true := by
  rw [ascendingOn_eq_map, chunk18_values]
  decide

/-- The invariant of the last row of chunk 18. -/
theorem chunk18_last : lastOn RingRow.invariant 48358867841017471472 chunk18 = 48417055031042984944 := by
  rw [lastOn_eq_map, chunk18_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 19 pass `RingRow.check`. -/
theorem chunk19_check : chunk19.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 19. -/
theorem chunk19_values : chunk19.map RingRow.invariant = [48494212128477209424] := by
  decide +kernel

/-- The invariant increases along chunk 19 from 48417055031042984944. -/
theorem chunk19_ascending : ascendingOn RingRow.invariant 48417055031042984944 chunk19 = true := by
  rw [ascendingOn_eq_map, chunk19_values]
  decide

/-- The invariant of the last row of chunk 19. -/
theorem chunk19_last : lastOn RingRow.invariant 48417055031042984944 chunk19 = 48494212128477209424 := by
  rw [lastOn_eq_map, chunk19_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 20 pass `RingRow.check`. -/
theorem chunk20_check : chunk20.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 20. -/
theorem chunk20_values : chunk20.map RingRow.invariant = [48519728326662573211] := by
  decide +kernel

/-- The invariant increases along chunk 20 from 48494212128477209424. -/
theorem chunk20_ascending : ascendingOn RingRow.invariant 48494212128477209424 chunk20 = true := by
  rw [ascendingOn_eq_map, chunk20_values]
  decide

/-- The invariant of the last row of chunk 20. -/
theorem chunk20_last : lastOn RingRow.invariant 48494212128477209424 chunk20 = 48519728326662573211 := by
  rw [lastOn_eq_map, chunk20_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 21 pass `RingRow.check`. -/
theorem chunk21_check : chunk21.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 21. -/
theorem chunk21_values : chunk21.map RingRow.invariant = [48525070038573105464] := by
  decide +kernel

/-- The invariant increases along chunk 21 from 48519728326662573211. -/
theorem chunk21_ascending : ascendingOn RingRow.invariant 48519728326662573211 chunk21 = true := by
  rw [ascendingOn_eq_map, chunk21_values]
  decide

/-- The invariant of the last row of chunk 21. -/
theorem chunk21_last : lastOn RingRow.invariant 48519728326662573211 chunk21 = 48525070038573105464 := by
  rw [lastOn_eq_map, chunk21_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 22 pass `RingRow.check`. -/
theorem chunk22_check : chunk22.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 22. -/
theorem chunk22_values : chunk22.map RingRow.invariant = [48525571262319555820] := by
  decide +kernel

/-- The invariant increases along chunk 22 from 48525070038573105464. -/
theorem chunk22_ascending : ascendingOn RingRow.invariant 48525070038573105464 chunk22 = true := by
  rw [ascendingOn_eq_map, chunk22_values]
  decide

/-- The invariant of the last row of chunk 22. -/
theorem chunk22_last : lastOn RingRow.invariant 48525070038573105464 chunk22 = 48525571262319555820 := by
  rw [lastOn_eq_map, chunk22_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 23 pass `RingRow.check`. -/
theorem chunk23_check : chunk23.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 23. -/
theorem chunk23_values : chunk23.map RingRow.invariant = [48579005496959817424] := by
  decide +kernel

/-- The invariant increases along chunk 23 from 48525571262319555820. -/
theorem chunk23_ascending : ascendingOn RingRow.invariant 48525571262319555820 chunk23 = true := by
  rw [ascendingOn_eq_map, chunk23_values]
  decide

/-- The invariant of the last row of chunk 23. -/
theorem chunk23_last : lastOn RingRow.invariant 48525571262319555820 chunk23 = 48579005496959817424 := by
  rw [lastOn_eq_map, chunk23_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 24 pass `RingRow.check`. -/
theorem chunk24_check : chunk24.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 24. -/
theorem chunk24_values : chunk24.map RingRow.invariant = [49039994572571247925] := by
  decide +kernel

/-- The invariant increases along chunk 24 from 48579005496959817424. -/
theorem chunk24_ascending : ascendingOn RingRow.invariant 48579005496959817424 chunk24 = true := by
  rw [ascendingOn_eq_map, chunk24_values]
  decide

/-- The invariant of the last row of chunk 24. -/
theorem chunk24_last : lastOn RingRow.invariant 48579005496959817424 chunk24 = 49039994572571247925 := by
  rw [lastOn_eq_map, chunk24_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 25 pass `RingRow.check`. -/
theorem chunk25_check : chunk25.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 25. -/
theorem chunk25_values : chunk25.map RingRow.invariant = [49178817712441705392] := by
  decide +kernel

/-- The invariant increases along chunk 25 from 49039994572571247925. -/
theorem chunk25_ascending : ascendingOn RingRow.invariant 49039994572571247925 chunk25 = true := by
  rw [ascendingOn_eq_map, chunk25_values]
  decide

/-- The invariant of the last row of chunk 25. -/
theorem chunk25_last : lastOn RingRow.invariant 49039994572571247925 chunk25 = 49178817712441705392 := by
  rw [lastOn_eq_map, chunk25_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 26 pass `RingRow.check`. -/
theorem chunk26_check : chunk26.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 26. -/
theorem chunk26_values : chunk26.map RingRow.invariant = [49404229478411929168] := by
  decide +kernel

/-- The invariant increases along chunk 26 from 49178817712441705392. -/
theorem chunk26_ascending : ascendingOn RingRow.invariant 49178817712441705392 chunk26 = true := by
  rw [ascendingOn_eq_map, chunk26_values]
  decide

/-- The invariant of the last row of chunk 26. -/
theorem chunk26_last : lastOn RingRow.invariant 49178817712441705392 chunk26 = 49404229478411929168 := by
  rw [lastOn_eq_map, chunk26_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 27 pass `RingRow.check`. -/
theorem chunk27_check : chunk27.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 27. -/
theorem chunk27_values : chunk27.map RingRow.invariant = [49550383261261812648] := by
  decide +kernel

/-- The invariant increases along chunk 27 from 49404229478411929168. -/
theorem chunk27_ascending : ascendingOn RingRow.invariant 49404229478411929168 chunk27 = true := by
  rw [ascendingOn_eq_map, chunk27_values]
  decide

/-- The invariant of the last row of chunk 27. -/
theorem chunk27_last : lastOn RingRow.invariant 49404229478411929168 chunk27 = 49550383261261812648 := by
  rw [lastOn_eq_map, chunk27_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 28 pass `RingRow.check`. -/
theorem chunk28_check : chunk28.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 28. -/
theorem chunk28_values : chunk28.map RingRow.invariant = [49589751506496952816] := by
  decide +kernel

/-- The invariant increases along chunk 28 from 49550383261261812648. -/
theorem chunk28_ascending : ascendingOn RingRow.invariant 49550383261261812648 chunk28 = true := by
  rw [ascendingOn_eq_map, chunk28_values]
  decide

/-- The invariant of the last row of chunk 28. -/
theorem chunk28_last : lastOn RingRow.invariant 49550383261261812648 chunk28 = 49589751506496952816 := by
  rw [lastOn_eq_map, chunk28_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 29 pass `RingRow.check`. -/
theorem chunk29_check : chunk29.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 29. -/
theorem chunk29_values : chunk29.map RingRow.invariant = [49635394497260229684] := by
  decide +kernel

/-- The invariant increases along chunk 29 from 49589751506496952816. -/
theorem chunk29_ascending : ascendingOn RingRow.invariant 49589751506496952816 chunk29 = true := by
  rw [ascendingOn_eq_map, chunk29_values]
  decide

/-- The invariant of the last row of chunk 29. -/
theorem chunk29_last : lastOn RingRow.invariant 49589751506496952816 chunk29 = 49635394497260229684 := by
  rw [lastOn_eq_map, chunk29_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 30 pass `RingRow.check`. -/
theorem chunk30_check : chunk30.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 30. -/
theorem chunk30_values : chunk30.map RingRow.invariant = [49684888468004994232] := by
  decide +kernel

/-- The invariant increases along chunk 30 from 49635394497260229684. -/
theorem chunk30_ascending : ascendingOn RingRow.invariant 49635394497260229684 chunk30 = true := by
  rw [ascendingOn_eq_map, chunk30_values]
  decide

/-- The invariant of the last row of chunk 30. -/
theorem chunk30_last : lastOn RingRow.invariant 49635394497260229684 chunk30 = 49684888468004994232 := by
  rw [lastOn_eq_map, chunk30_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 31 pass `RingRow.check`. -/
theorem chunk31_check : chunk31.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 31. -/
theorem chunk31_values : chunk31.map RingRow.invariant = [49722264631899230160] := by
  decide +kernel

/-- The invariant increases along chunk 31 from 49684888468004994232. -/
theorem chunk31_ascending : ascendingOn RingRow.invariant 49684888468004994232 chunk31 = true := by
  rw [ascendingOn_eq_map, chunk31_values]
  decide

/-- The invariant of the last row of chunk 31. -/
theorem chunk31_last : lastOn RingRow.invariant 49684888468004994232 chunk31 = 49722264631899230160 := by
  rw [lastOn_eq_map, chunk31_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 32 pass `RingRow.check`. -/
theorem chunk32_check : chunk32.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 32. -/
theorem chunk32_values : chunk32.map RingRow.invariant = [49772810458823504850] := by
  decide +kernel

/-- The invariant increases along chunk 32 from 49722264631899230160. -/
theorem chunk32_ascending : ascendingOn RingRow.invariant 49722264631899230160 chunk32 = true := by
  rw [ascendingOn_eq_map, chunk32_values]
  decide

/-- The invariant of the last row of chunk 32. -/
theorem chunk32_last : lastOn RingRow.invariant 49722264631899230160 chunk32 = 49772810458823504850 := by
  rw [lastOn_eq_map, chunk32_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 33 pass `RingRow.check`. -/
theorem chunk33_check : chunk33.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 33. -/
theorem chunk33_values : chunk33.map RingRow.invariant = [49815474009299334009] := by
  decide +kernel

/-- The invariant increases along chunk 33 from 49772810458823504850. -/
theorem chunk33_ascending : ascendingOn RingRow.invariant 49772810458823504850 chunk33 = true := by
  rw [ascendingOn_eq_map, chunk33_values]
  decide

/-- The invariant of the last row of chunk 33. -/
theorem chunk33_last : lastOn RingRow.invariant 49772810458823504850 chunk33 = 49815474009299334009 := by
  rw [lastOn_eq_map, chunk33_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 34 pass `RingRow.check`. -/
theorem chunk34_check : chunk34.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 34. -/
theorem chunk34_values : chunk34.map RingRow.invariant = [49963608727709516400] := by
  decide +kernel

/-- The invariant increases along chunk 34 from 49815474009299334009. -/
theorem chunk34_ascending : ascendingOn RingRow.invariant 49815474009299334009 chunk34 = true := by
  rw [ascendingOn_eq_map, chunk34_values]
  decide

/-- The invariant of the last row of chunk 34. -/
theorem chunk34_last : lastOn RingRow.invariant 49815474009299334009 chunk34 = 49963608727709516400 := by
  rw [lastOn_eq_map, chunk34_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 35 pass `RingRow.check`. -/
theorem chunk35_check : chunk35.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 35. -/
theorem chunk35_values : chunk35.map RingRow.invariant = [50031441384804991536] := by
  decide +kernel

/-- The invariant increases along chunk 35 from 49963608727709516400. -/
theorem chunk35_ascending : ascendingOn RingRow.invariant 49963608727709516400 chunk35 = true := by
  rw [ascendingOn_eq_map, chunk35_values]
  decide

/-- The invariant of the last row of chunk 35. -/
theorem chunk35_last : lastOn RingRow.invariant 49963608727709516400 chunk35 = 50031441384804991536 := by
  rw [lastOn_eq_map, chunk35_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 36 pass `RingRow.check`. -/
theorem chunk36_check : chunk36.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 36. -/
theorem chunk36_values : chunk36.map RingRow.invariant = [50216090128424633676] := by
  decide +kernel

/-- The invariant increases along chunk 36 from 50031441384804991536. -/
theorem chunk36_ascending : ascendingOn RingRow.invariant 50031441384804991536 chunk36 = true := by
  rw [ascendingOn_eq_map, chunk36_values]
  decide

/-- The invariant of the last row of chunk 36. -/
theorem chunk36_last : lastOn RingRow.invariant 50031441384804991536 chunk36 = 50216090128424633676 := by
  rw [lastOn_eq_map, chunk36_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 37 pass `RingRow.check`. -/
theorem chunk37_check : chunk37.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 37. -/
theorem chunk37_values : chunk37.map RingRow.invariant = [50319548202981273182] := by
  decide +kernel

/-- The invariant increases along chunk 37 from 50216090128424633676. -/
theorem chunk37_ascending : ascendingOn RingRow.invariant 50216090128424633676 chunk37 = true := by
  rw [ascendingOn_eq_map, chunk37_values]
  decide

/-- The invariant of the last row of chunk 37. -/
theorem chunk37_last : lastOn RingRow.invariant 50216090128424633676 chunk37 = 50319548202981273182 := by
  rw [lastOn_eq_map, chunk37_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 38 pass `RingRow.check`. -/
theorem chunk38_check : chunk38.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 38. -/
theorem chunk38_values : chunk38.map RingRow.invariant = [50322085506035190896] := by
  decide +kernel

/-- The invariant increases along chunk 38 from 50319548202981273182. -/
theorem chunk38_ascending : ascendingOn RingRow.invariant 50319548202981273182 chunk38 = true := by
  rw [ascendingOn_eq_map, chunk38_values]
  decide

/-- The invariant of the last row of chunk 38. -/
theorem chunk38_last : lastOn RingRow.invariant 50319548202981273182 chunk38 = 50322085506035190896 := by
  rw [lastOn_eq_map, chunk38_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 39 pass `RingRow.check`. -/
theorem chunk39_check : chunk39.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 39. -/
theorem chunk39_values : chunk39.map RingRow.invariant = [50416189260634171208] := by
  decide +kernel

/-- The invariant increases along chunk 39 from 50322085506035190896. -/
theorem chunk39_ascending : ascendingOn RingRow.invariant 50322085506035190896 chunk39 = true := by
  rw [ascendingOn_eq_map, chunk39_values]
  decide

/-- The invariant of the last row of chunk 39. -/
theorem chunk39_last : lastOn RingRow.invariant 50322085506035190896 chunk39 = 50416189260634171208 := by
  rw [lastOn_eq_map, chunk39_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 40 pass `RingRow.check`. -/
theorem chunk40_check : chunk40.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 40. -/
theorem chunk40_values : chunk40.map RingRow.invariant = [50518308119313995664] := by
  decide +kernel

/-- The invariant increases along chunk 40 from 50416189260634171208. -/
theorem chunk40_ascending : ascendingOn RingRow.invariant 50416189260634171208 chunk40 = true := by
  rw [ascendingOn_eq_map, chunk40_values]
  decide

/-- The invariant of the last row of chunk 40. -/
theorem chunk40_last : lastOn RingRow.invariant 50416189260634171208 chunk40 = 50518308119313995664 := by
  rw [lastOn_eq_map, chunk40_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 41 pass `RingRow.check`. -/
theorem chunk41_check : chunk41.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 41. -/
theorem chunk41_values : chunk41.map RingRow.invariant = [50590041119973136176] := by
  decide +kernel

/-- The invariant increases along chunk 41 from 50518308119313995664. -/
theorem chunk41_ascending : ascendingOn RingRow.invariant 50518308119313995664 chunk41 = true := by
  rw [ascendingOn_eq_map, chunk41_values]
  decide

/-- The invariant of the last row of chunk 41. -/
theorem chunk41_last : lastOn RingRow.invariant 50518308119313995664 chunk41 = 50590041119973136176 := by
  rw [lastOn_eq_map, chunk41_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 42 pass `RingRow.check`. -/
theorem chunk42_check : chunk42.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 42. -/
theorem chunk42_values : chunk42.map RingRow.invariant = [50666444717870094992] := by
  decide +kernel

/-- The invariant increases along chunk 42 from 50590041119973136176. -/
theorem chunk42_ascending : ascendingOn RingRow.invariant 50590041119973136176 chunk42 = true := by
  rw [ascendingOn_eq_map, chunk42_values]
  decide

/-- The invariant of the last row of chunk 42. -/
theorem chunk42_last : lastOn RingRow.invariant 50590041119973136176 chunk42 = 50666444717870094992 := by
  rw [lastOn_eq_map, chunk42_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 43 pass `RingRow.check`. -/
theorem chunk43_check : chunk43.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 43. -/
theorem chunk43_values : chunk43.map RingRow.invariant = [50719576387162333328] := by
  decide +kernel

/-- The invariant increases along chunk 43 from 50666444717870094992. -/
theorem chunk43_ascending : ascendingOn RingRow.invariant 50666444717870094992 chunk43 = true := by
  rw [ascendingOn_eq_map, chunk43_values]
  decide

/-- The invariant of the last row of chunk 43. -/
theorem chunk43_last : lastOn RingRow.invariant 50666444717870094992 chunk43 = 50719576387162333328 := by
  rw [lastOn_eq_map, chunk43_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 44 pass `RingRow.check`. -/
theorem chunk44_check : chunk44.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 44. -/
theorem chunk44_values : chunk44.map RingRow.invariant = [50726260914348538928] := by
  decide +kernel

/-- The invariant increases along chunk 44 from 50719576387162333328. -/
theorem chunk44_ascending : ascendingOn RingRow.invariant 50719576387162333328 chunk44 = true := by
  rw [ascendingOn_eq_map, chunk44_values]
  decide

/-- The invariant of the last row of chunk 44. -/
theorem chunk44_last : lastOn RingRow.invariant 50719576387162333328 chunk44 = 50726260914348538928 := by
  rw [lastOn_eq_map, chunk44_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 45 pass `RingRow.check`. -/
theorem chunk45_check : chunk45.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 45. -/
theorem chunk45_values : chunk45.map RingRow.invariant = [50923229293228632592] := by
  decide +kernel

/-- The invariant increases along chunk 45 from 50726260914348538928. -/
theorem chunk45_ascending : ascendingOn RingRow.invariant 50726260914348538928 chunk45 = true := by
  rw [ascendingOn_eq_map, chunk45_values]
  decide

/-- The invariant of the last row of chunk 45. -/
theorem chunk45_last : lastOn RingRow.invariant 50726260914348538928 chunk45 = 50923229293228632592 := by
  rw [lastOn_eq_map, chunk45_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 46 pass `RingRow.check`. -/
theorem chunk46_check : chunk46.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 46. -/
theorem chunk46_values : chunk46.map RingRow.invariant = [50925490974198397432] := by
  decide +kernel

/-- The invariant increases along chunk 46 from 50923229293228632592. -/
theorem chunk46_ascending : ascendingOn RingRow.invariant 50923229293228632592 chunk46 = true := by
  rw [ascendingOn_eq_map, chunk46_values]
  decide

/-- The invariant of the last row of chunk 46. -/
theorem chunk46_last : lastOn RingRow.invariant 50923229293228632592 chunk46 = 50925490974198397432 := by
  rw [lastOn_eq_map, chunk46_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 47 pass `RingRow.check`. -/
theorem chunk47_check : chunk47.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 47. -/
theorem chunk47_values : chunk47.map RingRow.invariant = [50998237642848085947] := by
  decide +kernel

/-- The invariant increases along chunk 47 from 50925490974198397432. -/
theorem chunk47_ascending : ascendingOn RingRow.invariant 50925490974198397432 chunk47 = true := by
  rw [ascendingOn_eq_map, chunk47_values]
  decide

/-- The invariant of the last row of chunk 47. -/
theorem chunk47_last : lastOn RingRow.invariant 50925490974198397432 chunk47 = 50998237642848085947 := by
  rw [lastOn_eq_map, chunk47_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 48 pass `RingRow.check`. -/
theorem chunk48_check : chunk48.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 48. -/
theorem chunk48_values : chunk48.map RingRow.invariant = [51060528138816885296] := by
  decide +kernel

/-- The invariant increases along chunk 48 from 50998237642848085947. -/
theorem chunk48_ascending : ascendingOn RingRow.invariant 50998237642848085947 chunk48 = true := by
  rw [ascendingOn_eq_map, chunk48_values]
  decide

/-- The invariant of the last row of chunk 48. -/
theorem chunk48_last : lastOn RingRow.invariant 50998237642848085947 chunk48 = 51060528138816885296 := by
  rw [lastOn_eq_map, chunk48_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 49 pass `RingRow.check`. -/
theorem chunk49_check : chunk49.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 49. -/
theorem chunk49_values : chunk49.map RingRow.invariant = [51151314388297005225] := by
  decide +kernel

/-- The invariant increases along chunk 49 from 51060528138816885296. -/
theorem chunk49_ascending : ascendingOn RingRow.invariant 51060528138816885296 chunk49 = true := by
  rw [ascendingOn_eq_map, chunk49_values]
  decide

/-- The invariant of the last row of chunk 49. -/
theorem chunk49_last : lastOn RingRow.invariant 51060528138816885296 chunk49 = 51151314388297005225 := by
  rw [lastOn_eq_map, chunk49_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 50 pass `RingRow.check`. -/
theorem chunk50_check : chunk50.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 50. -/
theorem chunk50_values : chunk50.map RingRow.invariant = [51262845575558365904] := by
  decide +kernel

/-- The invariant increases along chunk 50 from 51151314388297005225. -/
theorem chunk50_ascending : ascendingOn RingRow.invariant 51151314388297005225 chunk50 = true := by
  rw [ascendingOn_eq_map, chunk50_values]
  decide

/-- The invariant of the last row of chunk 50. -/
theorem chunk50_last : lastOn RingRow.invariant 51151314388297005225 chunk50 = 51262845575558365904 := by
  rw [lastOn_eq_map, chunk50_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 51 pass `RingRow.check`. -/
theorem chunk51_check : chunk51.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 51. -/
theorem chunk51_values : chunk51.map RingRow.invariant = [51265580185201302864] := by
  decide +kernel

/-- The invariant increases along chunk 51 from 51262845575558365904. -/
theorem chunk51_ascending : ascendingOn RingRow.invariant 51262845575558365904 chunk51 = true := by
  rw [ascendingOn_eq_map, chunk51_values]
  decide

/-- The invariant of the last row of chunk 51. -/
theorem chunk51_last : lastOn RingRow.invariant 51262845575558365904 chunk51 = 51265580185201302864 := by
  rw [lastOn_eq_map, chunk51_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 52 pass `RingRow.check`. -/
theorem chunk52_check : chunk52.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 52. -/
theorem chunk52_values : chunk52.map RingRow.invariant = [51338119487491362064] := by
  decide +kernel

/-- The invariant increases along chunk 52 from 51265580185201302864. -/
theorem chunk52_ascending : ascendingOn RingRow.invariant 51265580185201302864 chunk52 = true := by
  rw [ascendingOn_eq_map, chunk52_values]
  decide

/-- The invariant of the last row of chunk 52. -/
theorem chunk52_last : lastOn RingRow.invariant 51265580185201302864 chunk52 = 51338119487491362064 := by
  rw [lastOn_eq_map, chunk52_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 53 pass `RingRow.check`. -/
theorem chunk53_check : chunk53.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 53. -/
theorem chunk53_values : chunk53.map RingRow.invariant = [51370454773056043503] := by
  decide +kernel

/-- The invariant increases along chunk 53 from 51338119487491362064. -/
theorem chunk53_ascending : ascendingOn RingRow.invariant 51338119487491362064 chunk53 = true := by
  rw [ascendingOn_eq_map, chunk53_values]
  decide

/-- The invariant of the last row of chunk 53. -/
theorem chunk53_last : lastOn RingRow.invariant 51338119487491362064 chunk53 = 51370454773056043503 := by
  rw [lastOn_eq_map, chunk53_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 54 pass `RingRow.check`. -/
theorem chunk54_check : chunk54.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 54. -/
theorem chunk54_values : chunk54.map RingRow.invariant = [51465747043108369264] := by
  decide +kernel

/-- The invariant increases along chunk 54 from 51370454773056043503. -/
theorem chunk54_ascending : ascendingOn RingRow.invariant 51370454773056043503 chunk54 = true := by
  rw [ascendingOn_eq_map, chunk54_values]
  decide

/-- The invariant of the last row of chunk 54. -/
theorem chunk54_last : lastOn RingRow.invariant 51370454773056043503 chunk54 = 51465747043108369264 := by
  rw [lastOn_eq_map, chunk54_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 55 pass `RingRow.check`. -/
theorem chunk55_check : chunk55.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 55. -/
theorem chunk55_values : chunk55.map RingRow.invariant = [51836235221600206576] := by
  decide +kernel

/-- The invariant increases along chunk 55 from 51465747043108369264. -/
theorem chunk55_ascending : ascendingOn RingRow.invariant 51465747043108369264 chunk55 = true := by
  rw [ascendingOn_eq_map, chunk55_values]
  decide

/-- The invariant of the last row of chunk 55. -/
theorem chunk55_last : lastOn RingRow.invariant 51465747043108369264 chunk55 = 51836235221600206576 := by
  rw [lastOn_eq_map, chunk55_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 56 pass `RingRow.check`. -/
theorem chunk56_check : chunk56.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 56. -/
theorem chunk56_values : chunk56.map RingRow.invariant = [51962436920812662968] := by
  decide +kernel

/-- The invariant increases along chunk 56 from 51836235221600206576. -/
theorem chunk56_ascending : ascendingOn RingRow.invariant 51836235221600206576 chunk56 = true := by
  rw [ascendingOn_eq_map, chunk56_values]
  decide

/-- The invariant of the last row of chunk 56. -/
theorem chunk56_last : lastOn RingRow.invariant 51836235221600206576 chunk56 = 51962436920812662968 := by
  rw [lastOn_eq_map, chunk56_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 57 pass `RingRow.check`. -/
theorem chunk57_check : chunk57.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 57. -/
theorem chunk57_values : chunk57.map RingRow.invariant = [52009902703239646896] := by
  decide +kernel

/-- The invariant increases along chunk 57 from 51962436920812662968. -/
theorem chunk57_ascending : ascendingOn RingRow.invariant 51962436920812662968 chunk57 = true := by
  rw [ascendingOn_eq_map, chunk57_values]
  decide

/-- The invariant of the last row of chunk 57. -/
theorem chunk57_last : lastOn RingRow.invariant 51962436920812662968 chunk57 = 52009902703239646896 := by
  rw [lastOn_eq_map, chunk57_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 58 pass `RingRow.check`. -/
theorem chunk58_check : chunk58.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 58. -/
theorem chunk58_values : chunk58.map RingRow.invariant = [52010866666794258224] := by
  decide +kernel

/-- The invariant increases along chunk 58 from 52009902703239646896. -/
theorem chunk58_ascending : ascendingOn RingRow.invariant 52009902703239646896 chunk58 = true := by
  rw [ascendingOn_eq_map, chunk58_values]
  decide

/-- The invariant of the last row of chunk 58. -/
theorem chunk58_last : lastOn RingRow.invariant 52009902703239646896 chunk58 = 52010866666794258224 := by
  rw [lastOn_eq_map, chunk58_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 59 pass `RingRow.check`. -/
theorem chunk59_check : chunk59.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 59. -/
theorem chunk59_values : chunk59.map RingRow.invariant = [52065286510987096112] := by
  decide +kernel

/-- The invariant increases along chunk 59 from 52010866666794258224. -/
theorem chunk59_ascending : ascendingOn RingRow.invariant 52010866666794258224 chunk59 = true := by
  rw [ascendingOn_eq_map, chunk59_values]
  decide

/-- The invariant of the last row of chunk 59. -/
theorem chunk59_last : lastOn RingRow.invariant 52010866666794258224 chunk59 = 52065286510987096112 := by
  rw [lastOn_eq_map, chunk59_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 60 pass `RingRow.check`. -/
theorem chunk60_check : chunk60.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 60. -/
theorem chunk60_values : chunk60.map RingRow.invariant = [52083300909228142640] := by
  decide +kernel

/-- The invariant increases along chunk 60 from 52065286510987096112. -/
theorem chunk60_ascending : ascendingOn RingRow.invariant 52065286510987096112 chunk60 = true := by
  rw [ascendingOn_eq_map, chunk60_values]
  decide

/-- The invariant of the last row of chunk 60. -/
theorem chunk60_last : lastOn RingRow.invariant 52065286510987096112 chunk60 = 52083300909228142640 := by
  rw [lastOn_eq_map, chunk60_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 61 pass `RingRow.check`. -/
theorem chunk61_check : chunk61.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 61. -/
theorem chunk61_values : chunk61.map RingRow.invariant = [52213355923554478971] := by
  decide +kernel

/-- The invariant increases along chunk 61 from 52083300909228142640. -/
theorem chunk61_ascending : ascendingOn RingRow.invariant 52083300909228142640 chunk61 = true := by
  rw [ascendingOn_eq_map, chunk61_values]
  decide

/-- The invariant of the last row of chunk 61. -/
theorem chunk61_last : lastOn RingRow.invariant 52083300909228142640 chunk61 = 52213355923554478971 := by
  rw [lastOn_eq_map, chunk61_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 62 pass `RingRow.check`. -/
theorem chunk62_check : chunk62.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 62. -/
theorem chunk62_values : chunk62.map RingRow.invariant = [52256929762701718864] := by
  decide +kernel

/-- The invariant increases along chunk 62 from 52213355923554478971. -/
theorem chunk62_ascending : ascendingOn RingRow.invariant 52213355923554478971 chunk62 = true := by
  rw [ascendingOn_eq_map, chunk62_values]
  decide

/-- The invariant of the last row of chunk 62. -/
theorem chunk62_last : lastOn RingRow.invariant 52213355923554478971 chunk62 = 52256929762701718864 := by
  rw [lastOn_eq_map, chunk62_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 63 pass `RingRow.check`. -/
theorem chunk63_check : chunk63.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 63. -/
theorem chunk63_values : chunk63.map RingRow.invariant = [52265028013551784848] := by
  decide +kernel

/-- The invariant increases along chunk 63 from 52256929762701718864. -/
theorem chunk63_ascending : ascendingOn RingRow.invariant 52256929762701718864 chunk63 = true := by
  rw [ascendingOn_eq_map, chunk63_values]
  decide

/-- The invariant of the last row of chunk 63. -/
theorem chunk63_last : lastOn RingRow.invariant 52256929762701718864 chunk63 = 52265028013551784848 := by
  rw [lastOn_eq_map, chunk63_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 64 pass `RingRow.check`. -/
theorem chunk64_check : chunk64.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 64. -/
theorem chunk64_values : chunk64.map RingRow.invariant = [52268547433456019024] := by
  decide +kernel

/-- The invariant increases along chunk 64 from 52265028013551784848. -/
theorem chunk64_ascending : ascendingOn RingRow.invariant 52265028013551784848 chunk64 = true := by
  rw [ascendingOn_eq_map, chunk64_values]
  decide

/-- The invariant of the last row of chunk 64. -/
theorem chunk64_last : lastOn RingRow.invariant 52265028013551784848 chunk64 = 52268547433456019024 := by
  rw [lastOn_eq_map, chunk64_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 65 pass `RingRow.check`. -/
theorem chunk65_check : chunk65.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 65. -/
theorem chunk65_values : chunk65.map RingRow.invariant = [52505108841101104389] := by
  decide +kernel

/-- The invariant increases along chunk 65 from 52268547433456019024. -/
theorem chunk65_ascending : ascendingOn RingRow.invariant 52268547433456019024 chunk65 = true := by
  rw [ascendingOn_eq_map, chunk65_values]
  decide

/-- The invariant of the last row of chunk 65. -/
theorem chunk65_last : lastOn RingRow.invariant 52268547433456019024 chunk65 = 52505108841101104389 := by
  rw [lastOn_eq_map, chunk65_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 66 pass `RingRow.check`. -/
theorem chunk66_check : chunk66.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 66. -/
theorem chunk66_values : chunk66.map RingRow.invariant = [52596880314361573659] := by
  decide +kernel

/-- The invariant increases along chunk 66 from 52505108841101104389. -/
theorem chunk66_ascending : ascendingOn RingRow.invariant 52505108841101104389 chunk66 = true := by
  rw [ascendingOn_eq_map, chunk66_values]
  decide

/-- The invariant of the last row of chunk 66. -/
theorem chunk66_last : lastOn RingRow.invariant 52505108841101104389 chunk66 = 52596880314361573659 := by
  rw [lastOn_eq_map, chunk66_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 67 pass `RingRow.check`. -/
theorem chunk67_check : chunk67.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 67. -/
theorem chunk67_values : chunk67.map RingRow.invariant = [52701150299092320208] := by
  decide +kernel

/-- The invariant increases along chunk 67 from 52596880314361573659. -/
theorem chunk67_ascending : ascendingOn RingRow.invariant 52596880314361573659 chunk67 = true := by
  rw [ascendingOn_eq_map, chunk67_values]
  decide

/-- The invariant of the last row of chunk 67. -/
theorem chunk67_last : lastOn RingRow.invariant 52596880314361573659 chunk67 = 52701150299092320208 := by
  rw [lastOn_eq_map, chunk67_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 68 pass `RingRow.check`. -/
theorem chunk68_check : chunk68.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 68. -/
theorem chunk68_values : chunk68.map RingRow.invariant = [52790080617207449360] := by
  decide +kernel

/-- The invariant increases along chunk 68 from 52701150299092320208. -/
theorem chunk68_ascending : ascendingOn RingRow.invariant 52701150299092320208 chunk68 = true := by
  rw [ascendingOn_eq_map, chunk68_values]
  decide

/-- The invariant of the last row of chunk 68. -/
theorem chunk68_last : lastOn RingRow.invariant 52701150299092320208 chunk68 = 52790080617207449360 := by
  rw [lastOn_eq_map, chunk68_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 69 pass `RingRow.check`. -/
theorem chunk69_check : chunk69.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 69. -/
theorem chunk69_values : chunk69.map RingRow.invariant = [52892156759476681136] := by
  decide +kernel

/-- The invariant increases along chunk 69 from 52790080617207449360. -/
theorem chunk69_ascending : ascendingOn RingRow.invariant 52790080617207449360 chunk69 = true := by
  rw [ascendingOn_eq_map, chunk69_values]
  decide

/-- The invariant of the last row of chunk 69. -/
theorem chunk69_last : lastOn RingRow.invariant 52790080617207449360 chunk69 = 52892156759476681136 := by
  rw [lastOn_eq_map, chunk69_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 70 pass `RingRow.check`. -/
theorem chunk70_check : chunk70.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 70. -/
theorem chunk70_values : chunk70.map RingRow.invariant = [53043860684517800976] := by
  decide +kernel

/-- The invariant increases along chunk 70 from 52892156759476681136. -/
theorem chunk70_ascending : ascendingOn RingRow.invariant 52892156759476681136 chunk70 = true := by
  rw [ascendingOn_eq_map, chunk70_values]
  decide

/-- The invariant of the last row of chunk 70. -/
theorem chunk70_last : lastOn RingRow.invariant 52892156759476681136 chunk70 = 53043860684517800976 := by
  rw [lastOn_eq_map, chunk70_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 71 pass `RingRow.check`. -/
theorem chunk71_check : chunk71.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 71. -/
theorem chunk71_values : chunk71.map RingRow.invariant = [53050362274984453744] := by
  decide +kernel

/-- The invariant increases along chunk 71 from 53043860684517800976. -/
theorem chunk71_ascending : ascendingOn RingRow.invariant 53043860684517800976 chunk71 = true := by
  rw [ascendingOn_eq_map, chunk71_values]
  decide

/-- The invariant of the last row of chunk 71. -/
theorem chunk71_last : lastOn RingRow.invariant 53043860684517800976 chunk71 = 53050362274984453744 := by
  rw [lastOn_eq_map, chunk71_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 72 pass `RingRow.check`. -/
theorem chunk72_check : chunk72.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 72. -/
theorem chunk72_values : chunk72.map RingRow.invariant = [53090101372182646928] := by
  decide +kernel

/-- The invariant increases along chunk 72 from 53050362274984453744. -/
theorem chunk72_ascending : ascendingOn RingRow.invariant 53050362274984453744 chunk72 = true := by
  rw [ascendingOn_eq_map, chunk72_values]
  decide

/-- The invariant of the last row of chunk 72. -/
theorem chunk72_last : lastOn RingRow.invariant 53050362274984453744 chunk72 = 53090101372182646928 := by
  rw [lastOn_eq_map, chunk72_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 73 pass `RingRow.check`. -/
theorem chunk73_check : chunk73.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 73. -/
theorem chunk73_values : chunk73.map RingRow.invariant = [53099600759291470044] := by
  decide +kernel

/-- The invariant increases along chunk 73 from 53090101372182646928. -/
theorem chunk73_ascending : ascendingOn RingRow.invariant 53090101372182646928 chunk73 = true := by
  rw [ascendingOn_eq_map, chunk73_values]
  decide

/-- The invariant of the last row of chunk 73. -/
theorem chunk73_last : lastOn RingRow.invariant 53090101372182646928 chunk73 = 53099600759291470044 := by
  rw [lastOn_eq_map, chunk73_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 74 pass `RingRow.check`. -/
theorem chunk74_check : chunk74.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 74. -/
theorem chunk74_values : chunk74.map RingRow.invariant = [53108115770692128912] := by
  decide +kernel

/-- The invariant increases along chunk 74 from 53099600759291470044. -/
theorem chunk74_ascending : ascendingOn RingRow.invariant 53099600759291470044 chunk74 = true := by
  rw [ascendingOn_eq_map, chunk74_values]
  decide

/-- The invariant of the last row of chunk 74. -/
theorem chunk74_last : lastOn RingRow.invariant 53099600759291470044 chunk74 = 53108115770692128912 := by
  rw [lastOn_eq_map, chunk74_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 75 pass `RingRow.check`. -/
theorem chunk75_check : chunk75.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 75. -/
theorem chunk75_values : chunk75.map RingRow.invariant = [53110270894413852624] := by
  decide +kernel

/-- The invariant increases along chunk 75 from 53108115770692128912. -/
theorem chunk75_ascending : ascendingOn RingRow.invariant 53108115770692128912 chunk75 = true := by
  rw [ascendingOn_eq_map, chunk75_values]
  decide

/-- The invariant of the last row of chunk 75. -/
theorem chunk75_last : lastOn RingRow.invariant 53108115770692128912 chunk75 = 53110270894413852624 := by
  rw [lastOn_eq_map, chunk75_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 76 pass `RingRow.check`. -/
theorem chunk76_check : chunk76.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 76. -/
theorem chunk76_values : chunk76.map RingRow.invariant = [53122218940699017673] := by
  decide +kernel

/-- The invariant increases along chunk 76 from 53110270894413852624. -/
theorem chunk76_ascending : ascendingOn RingRow.invariant 53110270894413852624 chunk76 = true := by
  rw [ascendingOn_eq_map, chunk76_values]
  decide

/-- The invariant of the last row of chunk 76. -/
theorem chunk76_last : lastOn RingRow.invariant 53110270894413852624 chunk76 = 53122218940699017673 := by
  rw [lastOn_eq_map, chunk76_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 77 pass `RingRow.check`. -/
theorem chunk77_check : chunk77.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 77. -/
theorem chunk77_values : chunk77.map RingRow.invariant = [53127293512168168464] := by
  decide +kernel

/-- The invariant increases along chunk 77 from 53122218940699017673. -/
theorem chunk77_ascending : ascendingOn RingRow.invariant 53122218940699017673 chunk77 = true := by
  rw [ascendingOn_eq_map, chunk77_values]
  decide

/-- The invariant of the last row of chunk 77. -/
theorem chunk77_last : lastOn RingRow.invariant 53122218940699017673 chunk77 = 53127293512168168464 := by
  rw [lastOn_eq_map, chunk77_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 78 pass `RingRow.check`. -/
theorem chunk78_check : chunk78.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 78. -/
theorem chunk78_values : chunk78.map RingRow.invariant = [53212865653202507300] := by
  decide +kernel

/-- The invariant increases along chunk 78 from 53127293512168168464. -/
theorem chunk78_ascending : ascendingOn RingRow.invariant 53127293512168168464 chunk78 = true := by
  rw [ascendingOn_eq_map, chunk78_values]
  decide

/-- The invariant of the last row of chunk 78. -/
theorem chunk78_last : lastOn RingRow.invariant 53127293512168168464 chunk78 = 53212865653202507300 := by
  rw [lastOn_eq_map, chunk78_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 79 pass `RingRow.check`. -/
theorem chunk79_check : chunk79.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 79. -/
theorem chunk79_values : chunk79.map RingRow.invariant = [53401965277786661584] := by
  decide +kernel

/-- The invariant increases along chunk 79 from 53212865653202507300. -/
theorem chunk79_ascending : ascendingOn RingRow.invariant 53212865653202507300 chunk79 = true := by
  rw [ascendingOn_eq_map, chunk79_values]
  decide

/-- The invariant of the last row of chunk 79. -/
theorem chunk79_last : lastOn RingRow.invariant 53212865653202507300 chunk79 = 53401965277786661584 := by
  rw [lastOn_eq_map, chunk79_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 80 pass `RingRow.check`. -/
theorem chunk80_check : chunk80.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 80. -/
theorem chunk80_values : chunk80.map RingRow.invariant = [53582035137006211356] := by
  decide +kernel

/-- The invariant increases along chunk 80 from 53401965277786661584. -/
theorem chunk80_ascending : ascendingOn RingRow.invariant 53401965277786661584 chunk80 = true := by
  rw [ascendingOn_eq_map, chunk80_values]
  decide

/-- The invariant of the last row of chunk 80. -/
theorem chunk80_last : lastOn RingRow.invariant 53401965277786661584 chunk80 = 53582035137006211356 := by
  rw [lastOn_eq_map, chunk80_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 81 pass `RingRow.check`. -/
theorem chunk81_check : chunk81.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 81. -/
theorem chunk81_values : chunk81.map RingRow.invariant = [53706435796087837456] := by
  decide +kernel

/-- The invariant increases along chunk 81 from 53582035137006211356. -/
theorem chunk81_ascending : ascendingOn RingRow.invariant 53582035137006211356 chunk81 = true := by
  rw [ascendingOn_eq_map, chunk81_values]
  decide

/-- The invariant of the last row of chunk 81. -/
theorem chunk81_last : lastOn RingRow.invariant 53582035137006211356 chunk81 = 53706435796087837456 := by
  rw [lastOn_eq_map, chunk81_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 82 pass `RingRow.check`. -/
theorem chunk82_check : chunk82.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 82. -/
theorem chunk82_values : chunk82.map RingRow.invariant = [53900460785201943468] := by
  decide +kernel

/-- The invariant increases along chunk 82 from 53706435796087837456. -/
theorem chunk82_ascending : ascendingOn RingRow.invariant 53706435796087837456 chunk82 = true := by
  rw [ascendingOn_eq_map, chunk82_values]
  decide

/-- The invariant of the last row of chunk 82. -/
theorem chunk82_last : lastOn RingRow.invariant 53706435796087837456 chunk82 = 53900460785201943468 := by
  rw [lastOn_eq_map, chunk82_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 83 pass `RingRow.check`. -/
theorem chunk83_check : chunk83.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 83. -/
theorem chunk83_values : chunk83.map RingRow.invariant = [53963677710364889936] := by
  decide +kernel

/-- The invariant increases along chunk 83 from 53900460785201943468. -/
theorem chunk83_ascending : ascendingOn RingRow.invariant 53900460785201943468 chunk83 = true := by
  rw [ascendingOn_eq_map, chunk83_values]
  decide

/-- The invariant of the last row of chunk 83. -/
theorem chunk83_last : lastOn RingRow.invariant 53900460785201943468 chunk83 = 53963677710364889936 := by
  rw [lastOn_eq_map, chunk83_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 84 pass `RingRow.check`. -/
theorem chunk84_check : chunk84.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 84. -/
theorem chunk84_values : chunk84.map RingRow.invariant = [54038341269374409488] := by
  decide +kernel

/-- The invariant increases along chunk 84 from 53963677710364889936. -/
theorem chunk84_ascending : ascendingOn RingRow.invariant 53963677710364889936 chunk84 = true := by
  rw [ascendingOn_eq_map, chunk84_values]
  decide

/-- The invariant of the last row of chunk 84. -/
theorem chunk84_last : lastOn RingRow.invariant 53963677710364889936 chunk84 = 54038341269374409488 := by
  rw [lastOn_eq_map, chunk84_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 85 pass `RingRow.check`. -/
theorem chunk85_check : chunk85.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 85. -/
theorem chunk85_values : chunk85.map RingRow.invariant = [54065155768248639888] := by
  decide +kernel

/-- The invariant increases along chunk 85 from 54038341269374409488. -/
theorem chunk85_ascending : ascendingOn RingRow.invariant 54038341269374409488 chunk85 = true := by
  rw [ascendingOn_eq_map, chunk85_values]
  decide

/-- The invariant of the last row of chunk 85. -/
theorem chunk85_last : lastOn RingRow.invariant 54038341269374409488 chunk85 = 54065155768248639888 := by
  rw [lastOn_eq_map, chunk85_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 86 pass `RingRow.check`. -/
theorem chunk86_check : chunk86.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 86. -/
theorem chunk86_values : chunk86.map RingRow.invariant = [54200753351052461488] := by
  decide +kernel

/-- The invariant increases along chunk 86 from 54065155768248639888. -/
theorem chunk86_ascending : ascendingOn RingRow.invariant 54065155768248639888 chunk86 = true := by
  rw [ascendingOn_eq_map, chunk86_values]
  decide

/-- The invariant of the last row of chunk 86. -/
theorem chunk86_last : lastOn RingRow.invariant 54065155768248639888 chunk86 = 54200753351052461488 := by
  rw [lastOn_eq_map, chunk86_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 87 pass `RingRow.check`. -/
theorem chunk87_check : chunk87.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 87. -/
theorem chunk87_values : chunk87.map RingRow.invariant = [54224305717304069968] := by
  decide +kernel

/-- The invariant increases along chunk 87 from 54200753351052461488. -/
theorem chunk87_ascending : ascendingOn RingRow.invariant 54200753351052461488 chunk87 = true := by
  rw [ascendingOn_eq_map, chunk87_values]
  decide

/-- The invariant of the last row of chunk 87. -/
theorem chunk87_last : lastOn RingRow.invariant 54200753351052461488 chunk87 = 54224305717304069968 := by
  rw [lastOn_eq_map, chunk87_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 88 pass `RingRow.check`. -/
theorem chunk88_check : chunk88.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 88. -/
theorem chunk88_values : chunk88.map RingRow.invariant = [54443403252962940732] := by
  decide +kernel

/-- The invariant increases along chunk 88 from 54224305717304069968. -/
theorem chunk88_ascending : ascendingOn RingRow.invariant 54224305717304069968 chunk88 = true := by
  rw [ascendingOn_eq_map, chunk88_values]
  decide

/-- The invariant of the last row of chunk 88. -/
theorem chunk88_last : lastOn RingRow.invariant 54224305717304069968 chunk88 = 54443403252962940732 := by
  rw [lastOn_eq_map, chunk88_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 89 pass `RingRow.check`. -/
theorem chunk89_check : chunk89.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 89. -/
theorem chunk89_values : chunk89.map RingRow.invariant = [54581651150668497708] := by
  decide +kernel

/-- The invariant increases along chunk 89 from 54443403252962940732. -/
theorem chunk89_ascending : ascendingOn RingRow.invariant 54443403252962940732 chunk89 = true := by
  rw [ascendingOn_eq_map, chunk89_values]
  decide

/-- The invariant of the last row of chunk 89. -/
theorem chunk89_last : lastOn RingRow.invariant 54443403252962940732 chunk89 = 54581651150668497708 := by
  rw [lastOn_eq_map, chunk89_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 90 pass `RingRow.check`. -/
theorem chunk90_check : chunk90.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 90. -/
theorem chunk90_values : chunk90.map RingRow.invariant = [54614432547475229494] := by
  decide +kernel

/-- The invariant increases along chunk 90 from 54581651150668497708. -/
theorem chunk90_ascending : ascendingOn RingRow.invariant 54581651150668497708 chunk90 = true := by
  rw [ascendingOn_eq_map, chunk90_values]
  decide

/-- The invariant of the last row of chunk 90. -/
theorem chunk90_last : lastOn RingRow.invariant 54581651150668497708 chunk90 = 54614432547475229494 := by
  rw [lastOn_eq_map, chunk90_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 91 pass `RingRow.check`. -/
theorem chunk91_check : chunk91.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 91. -/
theorem chunk91_values : chunk91.map RingRow.invariant = [54803072772398159288] := by
  decide +kernel

/-- The invariant increases along chunk 91 from 54614432547475229494. -/
theorem chunk91_ascending : ascendingOn RingRow.invariant 54614432547475229494 chunk91 = true := by
  rw [ascendingOn_eq_map, chunk91_values]
  decide

/-- The invariant of the last row of chunk 91. -/
theorem chunk91_last : lastOn RingRow.invariant 54614432547475229494 chunk91 = 54803072772398159288 := by
  rw [lastOn_eq_map, chunk91_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 92 pass `RingRow.check`. -/
theorem chunk92_check : chunk92.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 92. -/
theorem chunk92_values : chunk92.map RingRow.invariant = [54833579454064751696] := by
  decide +kernel

/-- The invariant increases along chunk 92 from 54803072772398159288. -/
theorem chunk92_ascending : ascendingOn RingRow.invariant 54803072772398159288 chunk92 = true := by
  rw [ascendingOn_eq_map, chunk92_values]
  decide

/-- The invariant of the last row of chunk 92. -/
theorem chunk92_last : lastOn RingRow.invariant 54803072772398159288 chunk92 = 54833579454064751696 := by
  rw [lastOn_eq_map, chunk92_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 93 pass `RingRow.check`. -/
theorem chunk93_check : chunk93.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 93. -/
theorem chunk93_values : chunk93.map RingRow.invariant = [54833583783391786032] := by
  decide +kernel

/-- The invariant increases along chunk 93 from 54833579454064751696. -/
theorem chunk93_ascending : ascendingOn RingRow.invariant 54833579454064751696 chunk93 = true := by
  rw [ascendingOn_eq_map, chunk93_values]
  decide

/-- The invariant of the last row of chunk 93. -/
theorem chunk93_last : lastOn RingRow.invariant 54833579454064751696 chunk93 = 54833583783391786032 := by
  rw [lastOn_eq_map, chunk93_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 94 pass `RingRow.check`. -/
theorem chunk94_check : chunk94.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 94. -/
theorem chunk94_values : chunk94.map RingRow.invariant = [54916652675848973648] := by
  decide +kernel

/-- The invariant increases along chunk 94 from 54833583783391786032. -/
theorem chunk94_ascending : ascendingOn RingRow.invariant 54833583783391786032 chunk94 = true := by
  rw [ascendingOn_eq_map, chunk94_values]
  decide

/-- The invariant of the last row of chunk 94. -/
theorem chunk94_last : lastOn RingRow.invariant 54833583783391786032 chunk94 = 54916652675848973648 := by
  rw [lastOn_eq_map, chunk94_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 95 pass `RingRow.check`. -/
theorem chunk95_check : chunk95.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 95. -/
theorem chunk95_values : chunk95.map RingRow.invariant = [54935650362189927440] := by
  decide +kernel

/-- The invariant increases along chunk 95 from 54916652675848973648. -/
theorem chunk95_ascending : ascendingOn RingRow.invariant 54916652675848973648 chunk95 = true := by
  rw [ascendingOn_eq_map, chunk95_values]
  decide

/-- The invariant of the last row of chunk 95. -/
theorem chunk95_last : lastOn RingRow.invariant 54916652675848973648 chunk95 = 54935650362189927440 := by
  rw [lastOn_eq_map, chunk95_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 96 pass `RingRow.check`. -/
theorem chunk96_check : chunk96.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 96. -/
theorem chunk96_values : chunk96.map RingRow.invariant = [54985361472357497584] := by
  decide +kernel

/-- The invariant increases along chunk 96 from 54935650362189927440. -/
theorem chunk96_ascending : ascendingOn RingRow.invariant 54935650362189927440 chunk96 = true := by
  rw [ascendingOn_eq_map, chunk96_values]
  decide

/-- The invariant of the last row of chunk 96. -/
theorem chunk96_last : lastOn RingRow.invariant 54935650362189927440 chunk96 = 54985361472357497584 := by
  rw [lastOn_eq_map, chunk96_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 97 pass `RingRow.check`. -/
theorem chunk97_check : chunk97.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 97. -/
theorem chunk97_values : chunk97.map RingRow.invariant = [55051589318242941744] := by
  decide +kernel

/-- The invariant increases along chunk 97 from 54985361472357497584. -/
theorem chunk97_ascending : ascendingOn RingRow.invariant 54985361472357497584 chunk97 = true := by
  rw [ascendingOn_eq_map, chunk97_values]
  decide

/-- The invariant of the last row of chunk 97. -/
theorem chunk97_last : lastOn RingRow.invariant 54985361472357497584 chunk97 = 55051589318242941744 := by
  rw [lastOn_eq_map, chunk97_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 98 pass `RingRow.check`. -/
theorem chunk98_check : chunk98.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 98. -/
theorem chunk98_values : chunk98.map RingRow.invariant = [55351334073259604752] := by
  decide +kernel

/-- The invariant increases along chunk 98 from 55051589318242941744. -/
theorem chunk98_ascending : ascendingOn RingRow.invariant 55051589318242941744 chunk98 = true := by
  rw [ascendingOn_eq_map, chunk98_values]
  decide

/-- The invariant of the last row of chunk 98. -/
theorem chunk98_last : lastOn RingRow.invariant 55051589318242941744 chunk98 = 55351334073259604752 := by
  rw [lastOn_eq_map, chunk98_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 99 pass `RingRow.check`. -/
theorem chunk99_check : chunk99.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 99. -/
theorem chunk99_values : chunk99.map RingRow.invariant = [55351816055036910416] := by
  decide +kernel

/-- The invariant increases along chunk 99 from 55351334073259604752. -/
theorem chunk99_ascending : ascendingOn RingRow.invariant 55351334073259604752 chunk99 = true := by
  rw [ascendingOn_eq_map, chunk99_values]
  decide

/-- The invariant of the last row of chunk 99. -/
theorem chunk99_last : lastOn RingRow.invariant 55351334073259604752 chunk99 = 55351816055036910416 := by
  rw [lastOn_eq_map, chunk99_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- Part 6 has 100 rows. -/
theorem rows_length : rows.length = 100 := by
  decide +kernel

/-- Every row of part 6 passes `RingRow.check`. -/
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

/-- The invariant increases along part 6 from 46138970625189669744. -/
theorem rows_ascending : ascendingOn RingRow.invariant 46138970625189669744 rows = true := by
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

/-- The invariant of the last row of part 6. -/
theorem rows_last : lastOn RingRow.invariant 46138970625189669744 rows = 55351816055036910416 := by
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

end Catalogue.Census.Rings6
