import Catalogue.Support.CensusRings

/-! Part 2 of 8 of the rings of order at most 31: F000459. This part holds 100 of the 785 rows of the
main list, in increasing order of the invariant `RingRow.invariant`. Each row is a ring given by the
orders of the cyclic factors of its additive group and its structure constants (`Census.RingRow`),
with the census key in a comment. The checks, one theorem for each chunk of at most 1 rows, are that
every row passes `RingRow.check`, which makes it a ring of order the product of its factor orders,
the values of the invariant, and that it increases. -/

namespace Catalogue.Census.Rings2

open Catalogue.Census

/-- Chunk 0 of the rows of part 2. -/
def chunk0 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/00202020 x 3/1
]

/-- Chunk 1 of the rows of part 2. -/
def chunk1 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000100000000000001000000000100000000000
]

/-- Chunk 2 of the rows of part 2. -/
def chunk2 : List RingRow := [
  ⟨[8, 2], [0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 8.2/01000000
]

/-- Chunk 3 of the rows of part 2. -/
def chunk3 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.4/00000000
]

/-- Chunk 4 of the rows of part 2. -/
def chunk4 : List RingRow := [
  ⟨[2, 7], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/1 x 7/0
]

/-- Chunk 5 of the rows of part 2. -/
def chunk5 : List RingRow := [
  ⟨[16], [4]⟩  -- 16/4
]

/-- Chunk 6 of the rows of part 2. -/
def chunk6 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 2, 0, 0, 2, 0]⟩  -- 4.4/00020020
]

/-- Chunk 7 of the rows of part 2. -/
def chunk7 : List RingRow := [
  ⟨[8, 2], [2, 1, 4, 0, 4, 0, 0, 0]⟩  -- 8.2/21404000
]

/-- Chunk 8 of the rows of part 2. -/
def chunk8 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000001000000000010000000001
]

/-- Chunk 9 of the rows of part 2. -/
def chunk9 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000001001000000000001100010000000000001100100000000000100001
]

/-- Chunk 10 of the rows of part 2. -/
def chunk10 : List RingRow := [
  ⟨[2, 7], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 7/1
]

/-- Chunk 11 of the rows of part 2. -/
def chunk11 : List RingRow := [
  ⟨[4, 2], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/00000001
]

/-- Chunk 12 of the rows of part 2. -/
def chunk12 : List RingRow := [
  ⟨[4, 2, 3], [2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/20202000 x 3/0
]

/-- Chunk 13 of the rows of part 2. -/
def chunk13 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/00002000 x 3/0
]

/-- Chunk 14 of the rows of part 2. -/
def chunk14 : List RingRow := [
  ⟨[4, 2], [1, 0, 0, 1, 0, 1, 2, 0]⟩  -- 4.2/10010120
]

/-- Chunk 15 of the rows of part 2. -/
def chunk15 : List RingRow := [
  ⟨[7], [0]⟩  -- 7/0
]

/-- Chunk 16 of the rows of part 2. -/
def chunk16 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010010000000001000000000000000000001
]

/-- Chunk 17 of the rows of part 2. -/
def chunk17 : List RingRow := [
  ⟨[3, 3], [0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 3.3/00000010
]

/-- Chunk 18 of the rows of part 2. -/
def chunk18 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000000010000000001000000
]

/-- Chunk 19 of the rows of part 2. -/
def chunk19 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/100010001010000200001200200
]

/-- Chunk 20 of the rows of part 2. -/
def chunk20 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000010000100000010000100001
]

/-- Chunk 21 of the rows of part 2. -/
def chunk21 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/00202020 x 3/0
]

/-- Chunk 22 of the rows of part 2. -/
def chunk22 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000001000010000001000010000101000010000100001
]

/-- Chunk 23 of the rows of part 2. -/
def chunk23 : List RingRow := [
  ⟨[8, 2], [0, 0, 0, 0, 0, 0, 4, 0]⟩  -- 8.2/00000040
]

/-- Chunk 24 of the rows of part 2. -/
def chunk24 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/200000000000000200000200000
]

/-- Chunk 25 of the rows of part 2. -/
def chunk25 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0]⟩  -- 4.2.2/000000000000000200000200010
]

/-- Chunk 26 of the rows of part 2. -/
def chunk26 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000000 x 3/1
]

/-- Chunk 27 of the rows of part 2. -/
def chunk27 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/001000101000010000101000100 x 3/0
]

/-- Chunk 28 of the rows of part 2. -/
def chunk28 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000010100000001
]

/-- Chunk 29 of the rows of part 2. -/
def chunk29 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000010000100100000000001000000000100100001001
]

/-- Chunk 30 of the rows of part 2. -/
def chunk30 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000100001000010100000000000000
]

/-- Chunk 31 of the rows of part 2. -/
def chunk31 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/10010100 x 3/1
]

/-- Chunk 32 of the rows of part 2. -/
def chunk32 : List RingRow := [
  ⟨[8, 2], [0, 1, 4, 0, 4, 0, 0, 0]⟩  -- 8.2/01404000
]

/-- Chunk 33 of the rows of part 2. -/
def chunk33 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000100110000000000110010
]

/-- Chunk 34 of the rows of part 2. -/
def chunk34 : List RingRow := [
  ⟨[19], [1]⟩  -- 19/1
]

/-- Chunk 35 of the rows of part 2. -/
def chunk35 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/10010000 x 3/0
]

/-- Chunk 36 of the rows of part 2. -/
def chunk36 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000000000000001 x 3/0
]

/-- Chunk 37 of the rows of part 2. -/
def chunk37 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000000000000000001
]

/-- Chunk 38 of the rows of part 2. -/
def chunk38 : List RingRow := [
  ⟨[4, 2], [1, 0, 0, 0, 0, 1, 0, 0]⟩  -- 4.2/10000100
]

/-- Chunk 39 of the rows of part 2. -/
def chunk39 : List RingRow := [
  ⟨[4, 2, 3], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/20000000 x 3/0
]

/-- Chunk 40 of the rows of part 2. -/
def chunk40 : List RingRow := [
  ⟨[2, 2, 7], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00000001 x 7/0
]

/-- Chunk 41 of the rows of part 2. -/
def chunk41 : List RingRow := [
  ⟨[2, 3, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 3.3/00000001
]

/-- Chunk 42 of the rows of part 2. -/
def chunk42 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 4.2.2/100000000000000010000010001
]

/-- Chunk 43 of the rows of part 2. -/
def chunk43 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000010000010110000000001000000000010100000100
]

/-- Chunk 44 of the rows of part 2. -/
def chunk44 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00001001 x 3/1
]

/-- Chunk 45 of the rows of part 2. -/
def chunk45 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000010000000000001 x 3/1
]

/-- Chunk 46 of the rows of part 2. -/
def chunk46 : List RingRow := [
  ⟨[2, 3, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/1 x 3.3/00000000
]

/-- Chunk 47 of the rows of part 2. -/
def chunk47 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100100010000000000001 x 3/1
]

/-- Chunk 48 of the rows of part 2. -/
def chunk48 : List RingRow := [
  ⟨[4, 2], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/10000001
]

/-- Chunk 49 of the rows of part 2. -/
def chunk49 : List RingRow := [
  ⟨[4, 4], [0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 4.4/00100001
]

/-- Chunk 50 of the rows of part 2. -/
def chunk50 : List RingRow := [
  ⟨[4, 2], [0, 1, 2, 0, 2, 0, 0, 0]⟩  -- 4.2/01202000
]

/-- Chunk 51 of the rows of part 2. -/
def chunk51 : List RingRow := [
  ⟨[4, 2], [0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/01000000
]

/-- Chunk 52 of the rows of part 2. -/
def chunk52 : List RingRow := [
  ⟨[27], [0]⟩  -- 27/0
]

/-- Chunk 53 of the rows of part 2. -/
def chunk53 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000010000000000010000200
]

/-- Chunk 54 of the rows of part 2. -/
def chunk54 : List RingRow := [
  ⟨[9, 3], [0, 0, 0, 0, 0, 0, 3, 0]⟩  -- 9.3/00000030
]

/-- Chunk 55 of the rows of part 2. -/
def chunk55 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000000010000000001
]

/-- Chunk 56 of the rows of part 2. -/
def chunk56 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 4.2.2/000000010000000000200000010
]

/-- Chunk 57 of the rows of part 2. -/
def chunk57 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/00002000 x 3/1
]

/-- Chunk 58 of the rows of part 2. -/
def chunk58 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00000010 x 3/0
]

/-- Chunk 59 of the rows of part 2. -/
def chunk59 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000010000100000001
]

/-- Chunk 60 of the rows of part 2. -/
def chunk60 : List RingRow := [
  ⟨[2, 7], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/0 x 7/0
]

/-- Chunk 61 of the rows of part 2. -/
def chunk61 : List RingRow := [
  ⟨[4, 2], [0, 0, 0, 0, 0, 0, 2, 0]⟩  -- 4.2/00000020
]

/-- Chunk 62 of the rows of part 2. -/
def chunk62 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000100000000000001000000000100000001000
]

/-- Chunk 63 of the rows of part 2. -/
def chunk63 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0]⟩  -- 2.2.2/000000000000001011000011010
]

/-- Chunk 64 of the rows of part 2. -/
def chunk64 : List RingRow := [
  ⟨[2, 3], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/0 x 3/0
]

/-- Chunk 65 of the rows of part 2. -/
def chunk65 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 2, 0, 0, 2, 0, 0, 2, 1, 1, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/001011211011200200211200200
]

/-- Chunk 66 of the rows of part 2. -/
def chunk66 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000100000000000100001000001000000000000001
]

/-- Chunk 67 of the rows of part 2. -/
def chunk67 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/10000000 x 3/0
]

/-- Chunk 68 of the rows of part 2. -/
def chunk68 : List RingRow := [
  ⟨[8, 2], [0, 0, 4, 0, 4, 0, 4, 0]⟩  -- 8.2/00404040
]

/-- Chunk 69 of the rows of part 2. -/
def chunk69 : List RingRow := [
  ⟨[4, 4], [0, 0, 2, 0, 0, 2, 0, 2]⟩  -- 4.4/00200202
]

/-- Chunk 70 of the rows of part 2. -/
def chunk70 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000100000000100100 x 3/1
]

/-- Chunk 71 of the rows of part 2. -/
def chunk71 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000000000010001 x 3/0
]

/-- Chunk 72 of the rows of part 2. -/
def chunk72 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000001000000000000000000001000001000000000000001
]

/-- Chunk 73 of the rows of part 2. -/
def chunk73 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000010000000010000001000100000101000010000100001
]

/-- Chunk 74 of the rows of part 2. -/
def chunk74 : List RingRow := [
  ⟨[8, 3], [4, 0, 0, 0, 0, 0, 0, 0]⟩  -- 8/4 x 3/0
]

/-- Chunk 75 of the rows of part 2. -/
def chunk75 : List RingRow := [
  ⟨[4, 2, 3], [0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/01212121 x 3/1
]

/-- Chunk 76 of the rows of part 2. -/
def chunk76 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 0, 0, 1, 2]⟩  -- 4.4/00000012
]

/-- Chunk 77 of the rows of part 2. -/
def chunk77 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000100000100100 x 3/0
]

/-- Chunk 78 of the rows of part 2. -/
def chunk78 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 4.2.2/000000000000000010000010001
]

/-- Chunk 79 of the rows of part 2. -/
def chunk79 : List RingRow := [
  ⟨[4, 2], [0, 0, 2, 0, 2, 0, 2, 0]⟩  -- 4.2/00202020
]

/-- Chunk 80 of the rows of part 2. -/
def chunk80 : List RingRow := [
  ⟨[2, 2], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000001
]

/-- Chunk 81 of the rows of part 2. -/
def chunk81 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/200000200000000000200000000
]

/-- Chunk 82 of the rows of part 2. -/
def chunk82 : List RingRow := [
  ⟨[8], [2]⟩  -- 8/2
]

/-- Chunk 83 of the rows of part 2. -/
def chunk83 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000101000010000100001
]

/-- Chunk 84 of the rows of part 2. -/
def chunk84 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 1]⟩  -- 4.2.2/001000201000000000201000201
]

/-- Chunk 85 of the rows of part 2. -/
def chunk85 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000010000010100000000001000000000010100000100
]

/-- Chunk 86 of the rows of part 2. -/
def chunk86 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000001000000000000000
]

/-- Chunk 87 of the rows of part 2. -/
def chunk87 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100010001000000000000000000
]

/-- Chunk 88 of the rows of part 2. -/
def chunk88 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100010001000000000001000000
]

/-- Chunk 89 of the rows of part 2. -/
def chunk89 : List RingRow := [
  ⟨[8, 2], [2, 0, 0, 0, 0, 0, 0, 1]⟩  -- 8.2/20000001
]

/-- Chunk 90 of the rows of part 2. -/
def chunk90 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000001010000000000200000
]

/-- Chunk 91 of the rows of part 2. -/
def chunk91 : List RingRow := [
  ⟨[2, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2/0 x 3.3/00101001
]

/-- Chunk 92 of the rows of part 2. -/
def chunk92 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000000001000000000000
]

/-- Chunk 93 of the rows of part 2. -/
def chunk93 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000000000101000000000000001
]

/-- Chunk 94 of the rows of part 2. -/
def chunk94 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000201000000000000000
]

/-- Chunk 95 of the rows of part 2. -/
def chunk95 : List RingRow := [
  ⟨[31], [0]⟩  -- 31/0
]

/-- Chunk 96 of the rows of part 2. -/
def chunk96 : List RingRow := [
  ⟨[4, 3], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4/1 x 3/0
]

/-- Chunk 97 of the rows of part 2. -/
def chunk97 : List RingRow := [
  ⟨[2, 3, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 2]⟩  -- 2/1 x 3.3/01111112
]

/-- Chunk 98 of the rows of part 2. -/
def chunk98 : List RingRow := [
  ⟨[4, 5], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/1 x 5/1
]

/-- Chunk 99 of the rows of part 2. -/
def chunk99 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000000000100000
]

/-- The rows of part 2, in increasing order of the invariant. -/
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
theorem chunk0_values : chunk0.map RingRow.invariant = [9980417859588120344] := by
  decide +kernel

/-- The invariant increases along chunk 0 from 9941491258058537176. -/
theorem chunk0_ascending : ascendingOn RingRow.invariant 9941491258058537176 chunk0 = true := by
  rw [ascendingOn_eq_map, chunk0_values]
  decide

/-- The invariant of the last row of chunk 0. -/
theorem chunk0_last : lastOn RingRow.invariant 9941491258058537176 chunk0 = 9980417859588120344 := by
  rw [lastOn_eq_map, chunk0_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 1 pass `RingRow.check`. -/
theorem chunk1_check : chunk1.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 1. -/
theorem chunk1_values : chunk1.map RingRow.invariant = [10001345524611914768] := by
  decide +kernel

/-- The invariant increases along chunk 1 from 9980417859588120344. -/
theorem chunk1_ascending : ascendingOn RingRow.invariant 9980417859588120344 chunk1 = true := by
  rw [ascendingOn_eq_map, chunk1_values]
  decide

/-- The invariant of the last row of chunk 1. -/
theorem chunk1_last : lastOn RingRow.invariant 9980417859588120344 chunk1 = 10001345524611914768 := by
  rw [lastOn_eq_map, chunk1_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 2 pass `RingRow.check`. -/
theorem chunk2_check : chunk2.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 2. -/
theorem chunk2_values : chunk2.map RingRow.invariant = [10090717069773702000] := by
  decide +kernel

/-- The invariant increases along chunk 2 from 10001345524611914768. -/
theorem chunk2_ascending : ascendingOn RingRow.invariant 10001345524611914768 chunk2 = true := by
  rw [ascendingOn_eq_map, chunk2_values]
  decide

/-- The invariant of the last row of chunk 2. -/
theorem chunk2_last : lastOn RingRow.invariant 10001345524611914768 chunk2 = 10090717069773702000 := by
  rw [lastOn_eq_map, chunk2_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 3 pass `RingRow.check`. -/
theorem chunk3_check : chunk3.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 3. -/
theorem chunk3_values : chunk3.map RingRow.invariant = [10110947300212704400] := by
  decide +kernel

/-- The invariant increases along chunk 3 from 10090717069773702000. -/
theorem chunk3_ascending : ascendingOn RingRow.invariant 10090717069773702000 chunk3 = true := by
  rw [ascendingOn_eq_map, chunk3_values]
  decide

/-- The invariant of the last row of chunk 3. -/
theorem chunk3_last : lastOn RingRow.invariant 10090717069773702000 chunk3 = 10110947300212704400 := by
  rw [lastOn_eq_map, chunk3_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 4 pass `RingRow.check`. -/
theorem chunk4_check : chunk4.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 4. -/
theorem chunk4_values : chunk4.map RingRow.invariant = [10143575477780576238] := by
  decide +kernel

/-- The invariant increases along chunk 4 from 10110947300212704400. -/
theorem chunk4_ascending : ascendingOn RingRow.invariant 10110947300212704400 chunk4 = true := by
  rw [ascendingOn_eq_map, chunk4_values]
  decide

/-- The invariant of the last row of chunk 4. -/
theorem chunk4_last : lastOn RingRow.invariant 10110947300212704400 chunk4 = 10143575477780576238 := by
  rw [lastOn_eq_map, chunk4_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 5 pass `RingRow.check`. -/
theorem chunk5_check : chunk5.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 5. -/
theorem chunk5_values : chunk5.map RingRow.invariant = [10157585372657110768] := by
  decide +kernel

/-- The invariant increases along chunk 5 from 10143575477780576238. -/
theorem chunk5_ascending : ascendingOn RingRow.invariant 10143575477780576238 chunk5 = true := by
  rw [ascendingOn_eq_map, chunk5_values]
  decide

/-- The invariant of the last row of chunk 5. -/
theorem chunk5_last : lastOn RingRow.invariant 10143575477780576238 chunk5 = 10157585372657110768 := by
  rw [lastOn_eq_map, chunk5_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 6 pass `RingRow.check`. -/
theorem chunk6_check : chunk6.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 6. -/
theorem chunk6_values : chunk6.map RingRow.invariant = [10240620107973482160] := by
  decide +kernel

/-- The invariant increases along chunk 6 from 10157585372657110768. -/
theorem chunk6_ascending : ascendingOn RingRow.invariant 10157585372657110768 chunk6 = true := by
  rw [ascendingOn_eq_map, chunk6_values]
  decide

/-- The invariant of the last row of chunk 6. -/
theorem chunk6_last : lastOn RingRow.invariant 10157585372657110768 chunk6 = 10240620107973482160 := by
  rw [lastOn_eq_map, chunk6_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 7 pass `RingRow.check`. -/
theorem chunk7_check : chunk7.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 7. -/
theorem chunk7_values : chunk7.map RingRow.invariant = [10285852706808183312] := by
  decide +kernel

/-- The invariant increases along chunk 7 from 10240620107973482160. -/
theorem chunk7_ascending : ascendingOn RingRow.invariant 10240620107973482160 chunk7 = true := by
  rw [ascendingOn_eq_map, chunk7_values]
  decide

/-- The invariant of the last row of chunk 7. -/
theorem chunk7_last : lastOn RingRow.invariant 10240620107973482160 chunk7 = 10285852706808183312 := by
  rw [lastOn_eq_map, chunk7_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 8 pass `RingRow.check`. -/
theorem chunk8_check : chunk8.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 8. -/
theorem chunk8_values : chunk8.map RingRow.invariant = [10444216131119683536] := by
  decide +kernel

/-- The invariant increases along chunk 8 from 10285852706808183312. -/
theorem chunk8_ascending : ascendingOn RingRow.invariant 10285852706808183312 chunk8 = true := by
  rw [ascendingOn_eq_map, chunk8_values]
  decide

/-- The invariant of the last row of chunk 8. -/
theorem chunk8_last : lastOn RingRow.invariant 10285852706808183312 chunk8 = 10444216131119683536 := by
  rw [lastOn_eq_map, chunk8_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 9 pass `RingRow.check`. -/
theorem chunk9_check : chunk9.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 9. -/
theorem chunk9_values : chunk9.map RingRow.invariant = [10486826922281766640] := by
  decide +kernel

/-- The invariant increases along chunk 9 from 10444216131119683536. -/
theorem chunk9_ascending : ascendingOn RingRow.invariant 10444216131119683536 chunk9 = true := by
  rw [ascendingOn_eq_map, chunk9_values]
  decide

/-- The invariant of the last row of chunk 9. -/
theorem chunk9_last : lastOn RingRow.invariant 10444216131119683536 chunk9 = 10486826922281766640 := by
  rw [lastOn_eq_map, chunk9_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 10 pass `RingRow.check`. -/
theorem chunk10_check : chunk10.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 10. -/
theorem chunk10_values : chunk10.map RingRow.invariant = [10508206283525570094] := by
  decide +kernel

/-- The invariant increases along chunk 10 from 10486826922281766640. -/
theorem chunk10_ascending : ascendingOn RingRow.invariant 10486826922281766640 chunk10 = true := by
  rw [ascendingOn_eq_map, chunk10_values]
  decide

/-- The invariant of the last row of chunk 10. -/
theorem chunk10_last : lastOn RingRow.invariant 10486826922281766640 chunk10 = 10508206283525570094 := by
  rw [lastOn_eq_map, chunk10_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 11 pass `RingRow.check`. -/
theorem chunk11_check : chunk11.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 11. -/
theorem chunk11_values : chunk11.map RingRow.invariant = [10664017975358906728] := by
  decide +kernel

/-- The invariant increases along chunk 11 from 10508206283525570094. -/
theorem chunk11_ascending : ascendingOn RingRow.invariant 10508206283525570094 chunk11 = true := by
  rw [ascendingOn_eq_map, chunk11_values]
  decide

/-- The invariant of the last row of chunk 11. -/
theorem chunk11_last : lastOn RingRow.invariant 10508206283525570094 chunk11 = 10664017975358906728 := by
  rw [lastOn_eq_map, chunk11_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 12 pass `RingRow.check`. -/
theorem chunk12_check : chunk12.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 12. -/
theorem chunk12_values : chunk12.map RingRow.invariant = [10800190690806149496] := by
  decide +kernel

/-- The invariant increases along chunk 12 from 10664017975358906728. -/
theorem chunk12_ascending : ascendingOn RingRow.invariant 10664017975358906728 chunk12 = true := by
  rw [ascendingOn_eq_map, chunk12_values]
  decide

/-- The invariant of the last row of chunk 12. -/
theorem chunk12_last : lastOn RingRow.invariant 10664017975358906728 chunk12 = 10800190690806149496 := by
  rw [lastOn_eq_map, chunk12_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 13 pass `RingRow.check`. -/
theorem chunk13_check : chunk13.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 13. -/
theorem chunk13_values : chunk13.map RingRow.invariant = [10949333998287005368] := by
  decide +kernel

/-- The invariant increases along chunk 13 from 10800190690806149496. -/
theorem chunk13_ascending : ascendingOn RingRow.invariant 10800190690806149496 chunk13 = true := by
  rw [ascendingOn_eq_map, chunk13_values]
  decide

/-- The invariant of the last row of chunk 13. -/
theorem chunk13_last : lastOn RingRow.invariant 10800190690806149496 chunk13 = 10949333998287005368 := by
  rw [lastOn_eq_map, chunk13_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 14 pass `RingRow.check`. -/
theorem chunk14_check : chunk14.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 14. -/
theorem chunk14_values : chunk14.map RingRow.invariant = [11009806644667429704] := by
  decide +kernel

/-- The invariant increases along chunk 14 from 10949333998287005368. -/
theorem chunk14_ascending : ascendingOn RingRow.invariant 10949333998287005368 chunk14 = true := by
  rw [ascendingOn_eq_map, chunk14_values]
  decide

/-- The invariant of the last row of chunk 14. -/
theorem chunk14_last : lastOn RingRow.invariant 10949333998287005368 chunk14 = 11009806644667429704 := by
  rw [lastOn_eq_map, chunk14_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 15 pass `RingRow.check`. -/
theorem chunk15_check : chunk15.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 15. -/
theorem chunk15_values : chunk15.map RingRow.invariant = [11013934400011330087] := by
  decide +kernel

/-- The invariant increases along chunk 15 from 11009806644667429704. -/
theorem chunk15_ascending : ascendingOn RingRow.invariant 11009806644667429704 chunk15 = true := by
  rw [ascendingOn_eq_map, chunk15_values]
  decide

/-- The invariant of the last row of chunk 15. -/
theorem chunk15_last : lastOn RingRow.invariant 11009806644667429704 chunk15 = 11013934400011330087 := by
  rw [lastOn_eq_map, chunk15_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 16 pass `RingRow.check`. -/
theorem chunk16_check : chunk16.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 16. -/
theorem chunk16_values : chunk16.map RingRow.invariant = [11014880515334706448] := by
  decide +kernel

/-- The invariant increases along chunk 16 from 11013934400011330087. -/
theorem chunk16_ascending : ascendingOn RingRow.invariant 11013934400011330087 chunk16 = true := by
  rw [ascendingOn_eq_map, chunk16_values]
  decide

/-- The invariant of the last row of chunk 16. -/
theorem chunk16_last : lastOn RingRow.invariant 11013934400011330087 chunk16 = 11014880515334706448 := by
  rw [lastOn_eq_map, chunk16_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 17 pass `RingRow.check`. -/
theorem chunk17_check : chunk17.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 17. -/
theorem chunk17_values : chunk17.map RingRow.invariant = [11368259713180645129] := by
  decide +kernel

/-- The invariant increases along chunk 17 from 11014880515334706448. -/
theorem chunk17_ascending : ascendingOn RingRow.invariant 11014880515334706448 chunk17 = true := by
  rw [ascendingOn_eq_map, chunk17_values]
  decide

/-- The invariant of the last row of chunk 17. -/
theorem chunk17_last : lastOn RingRow.invariant 11014880515334706448 chunk17 = 11368259713180645129 := by
  rw [lastOn_eq_map, chunk17_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 18 pass `RingRow.check`. -/
theorem chunk18_check : chunk18.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 18. -/
theorem chunk18_values : chunk18.map RingRow.invariant = [11388334790610861168] := by
  decide +kernel

/-- The invariant increases along chunk 18 from 11368259713180645129. -/
theorem chunk18_ascending : ascendingOn RingRow.invariant 11368259713180645129 chunk18 = true := by
  rw [ascendingOn_eq_map, chunk18_values]
  decide

/-- The invariant of the last row of chunk 18. -/
theorem chunk18_last : lastOn RingRow.invariant 11368259713180645129 chunk18 = 11388334790610861168 := by
  rw [lastOn_eq_map, chunk18_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 19 pass `RingRow.check`. -/
theorem chunk19_check : chunk19.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 19. -/
theorem chunk19_values : chunk19.map RingRow.invariant = [11626269635146806288] := by
  decide +kernel

/-- The invariant increases along chunk 19 from 11388334790610861168. -/
theorem chunk19_ascending : ascendingOn RingRow.invariant 11388334790610861168 chunk19 = true := by
  rw [ascendingOn_eq_map, chunk19_values]
  decide

/-- The invariant of the last row of chunk 19. -/
theorem chunk19_last : lastOn RingRow.invariant 11388334790610861168 chunk19 = 11626269635146806288 := by
  rw [lastOn_eq_map, chunk19_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 20 pass `RingRow.check`. -/
theorem chunk20_check : chunk20.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 20. -/
theorem chunk20_values : chunk20.map RingRow.invariant = [11642824218510837936] := by
  decide +kernel

/-- The invariant increases along chunk 20 from 11626269635146806288. -/
theorem chunk20_ascending : ascendingOn RingRow.invariant 11626269635146806288 chunk20 = true := by
  rw [ascendingOn_eq_map, chunk20_values]
  decide

/-- The invariant of the last row of chunk 20. -/
theorem chunk20_last : lastOn RingRow.invariant 11626269635146806288 chunk20 = 11642824218510837936 := by
  rw [lastOn_eq_map, chunk20_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 21 pass `RingRow.check`. -/
theorem chunk21_check : chunk21.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 21. -/
theorem chunk21_values : chunk21.map RingRow.invariant = [11845281662745043672] := by
  decide +kernel

/-- The invariant increases along chunk 21 from 11642824218510837936. -/
theorem chunk21_ascending : ascendingOn RingRow.invariant 11642824218510837936 chunk21 = true := by
  rw [ascendingOn_eq_map, chunk21_values]
  decide

/-- The invariant of the last row of chunk 21. -/
theorem chunk21_last : lastOn RingRow.invariant 11642824218510837936 chunk21 = 11845281662745043672 := by
  rw [lastOn_eq_map, chunk21_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 22 pass `RingRow.check`. -/
theorem chunk22_check : chunk22.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 22. -/
theorem chunk22_values : chunk22.map RingRow.invariant = [11901470060913749712] := by
  decide +kernel

/-- The invariant increases along chunk 22 from 11845281662745043672. -/
theorem chunk22_ascending : ascendingOn RingRow.invariant 11845281662745043672 chunk22 = true := by
  rw [ascendingOn_eq_map, chunk22_values]
  decide

/-- The invariant of the last row of chunk 22. -/
theorem chunk22_last : lastOn RingRow.invariant 11845281662745043672 chunk22 = 11901470060913749712 := by
  rw [lastOn_eq_map, chunk22_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 23 pass `RingRow.check`. -/
theorem chunk23_check : chunk23.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 23. -/
theorem chunk23_values : chunk23.map RingRow.invariant = [11942672563795138064] := by
  decide +kernel

/-- The invariant increases along chunk 23 from 11901470060913749712. -/
theorem chunk23_ascending : ascendingOn RingRow.invariant 11901470060913749712 chunk23 = true := by
  rw [ascendingOn_eq_map, chunk23_values]
  decide

/-- The invariant of the last row of chunk 23. -/
theorem chunk23_last : lastOn RingRow.invariant 11901470060913749712 chunk23 = 11942672563795138064 := by
  rw [lastOn_eq_map, chunk23_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 24 pass `RingRow.check`. -/
theorem chunk24_check : chunk24.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 24. -/
theorem chunk24_values : chunk24.map RingRow.invariant = [11955237855277805936] := by
  decide +kernel

/-- The invariant increases along chunk 24 from 11942672563795138064. -/
theorem chunk24_ascending : ascendingOn RingRow.invariant 11942672563795138064 chunk24 = true := by
  rw [ascendingOn_eq_map, chunk24_values]
  decide

/-- The invariant of the last row of chunk 24. -/
theorem chunk24_last : lastOn RingRow.invariant 11942672563795138064 chunk24 = 11955237855277805936 := by
  rw [lastOn_eq_map, chunk24_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 25 pass `RingRow.check`. -/
theorem chunk25_check : chunk25.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 25. -/
theorem chunk25_values : chunk25.map RingRow.invariant = [12039301788586737616] := by
  decide +kernel

/-- The invariant increases along chunk 25 from 11955237855277805936. -/
theorem chunk25_ascending : ascendingOn RingRow.invariant 11955237855277805936 chunk25 = true := by
  rw [ascendingOn_eq_map, chunk25_values]
  decide

/-- The invariant of the last row of chunk 25. -/
theorem chunk25_last : lastOn RingRow.invariant 11955237855277805936 chunk25 = 12039301788586737616 := by
  rw [lastOn_eq_map, chunk25_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 26 pass `RingRow.check`. -/
theorem chunk26_check : chunk26.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 26. -/
theorem chunk26_values : chunk26.map RingRow.invariant = [12075542133542959468] := by
  decide +kernel

/-- The invariant increases along chunk 26 from 12039301788586737616. -/
theorem chunk26_ascending : ascendingOn RingRow.invariant 12039301788586737616 chunk26 = true := by
  rw [ascendingOn_eq_map, chunk26_values]
  decide

/-- The invariant of the last row of chunk 26. -/
theorem chunk26_last : lastOn RingRow.invariant 12039301788586737616 chunk26 = 12075542133542959468 := by
  rw [lastOn_eq_map, chunk26_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 27 pass `RingRow.check`. -/
theorem chunk27_check : chunk27.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 27. -/
theorem chunk27_values : chunk27.map RingRow.invariant = [12107754671856752184] := by
  decide +kernel

/-- The invariant increases along chunk 27 from 12075542133542959468. -/
theorem chunk27_ascending : ascendingOn RingRow.invariant 12075542133542959468 chunk27 = true := by
  rw [ascendingOn_eq_map, chunk27_values]
  decide

/-- The invariant of the last row of chunk 27. -/
theorem chunk27_last : lastOn RingRow.invariant 12075542133542959468 chunk27 = 12107754671856752184 := by
  rw [lastOn_eq_map, chunk27_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 28 pass `RingRow.check`. -/
theorem chunk28_check : chunk28.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 28. -/
theorem chunk28_values : chunk28.map RingRow.invariant = [12436779303998506664] := by
  decide +kernel

/-- The invariant increases along chunk 28 from 12107754671856752184. -/
theorem chunk28_ascending : ascendingOn RingRow.invariant 12107754671856752184 chunk28 = true := by
  rw [ascendingOn_eq_map, chunk28_values]
  decide

/-- The invariant of the last row of chunk 28. -/
theorem chunk28_last : lastOn RingRow.invariant 12107754671856752184 chunk28 = 12436779303998506664 := by
  rw [lastOn_eq_map, chunk28_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 29 pass `RingRow.check`. -/
theorem chunk29_check : chunk29.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 29. -/
theorem chunk29_values : chunk29.map RingRow.invariant = [12466950179402395312] := by
  decide +kernel

/-- The invariant increases along chunk 29 from 12436779303998506664. -/
theorem chunk29_ascending : ascendingOn RingRow.invariant 12436779303998506664 chunk29 = true := by
  rw [ascendingOn_eq_map, chunk29_values]
  decide

/-- The invariant of the last row of chunk 29. -/
theorem chunk29_last : lastOn RingRow.invariant 12436779303998506664 chunk29 = 12466950179402395312 := by
  rw [lastOn_eq_map, chunk29_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 30 pass `RingRow.check`. -/
theorem chunk30_check : chunk30.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 30. -/
theorem chunk30_values : chunk30.map RingRow.invariant = [12681591322212872272] := by
  decide +kernel

/-- The invariant increases along chunk 30 from 12466950179402395312. -/
theorem chunk30_ascending : ascendingOn RingRow.invariant 12466950179402395312 chunk30 = true := by
  rw [ascendingOn_eq_map, chunk30_values]
  decide

/-- The invariant of the last row of chunk 30. -/
theorem chunk30_last : lastOn RingRow.invariant 12466950179402395312 chunk30 = 12681591322212872272 := by
  rw [lastOn_eq_map, chunk30_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 31 pass `RingRow.check`. -/
theorem chunk31_check : chunk31.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 31. -/
theorem chunk31_values : chunk31.map RingRow.invariant = [12788666857004240632] := by
  decide +kernel

/-- The invariant increases along chunk 31 from 12681591322212872272. -/
theorem chunk31_ascending : ascendingOn RingRow.invariant 12681591322212872272 chunk31 = true := by
  rw [ascendingOn_eq_map, chunk31_values]
  decide

/-- The invariant of the last row of chunk 31. -/
theorem chunk31_last : lastOn RingRow.invariant 12681591322212872272 chunk31 = 12788666857004240632 := by
  rw [lastOn_eq_map, chunk31_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 32 pass `RingRow.check`. -/
theorem chunk32_check : chunk32.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 32. -/
theorem chunk32_values : chunk32.map RingRow.invariant = [12951009694996833968] := by
  decide +kernel

/-- The invariant increases along chunk 32 from 12788666857004240632. -/
theorem chunk32_ascending : ascendingOn RingRow.invariant 12788666857004240632 chunk32 = true := by
  rw [ascendingOn_eq_map, chunk32_values]
  decide

/-- The invariant of the last row of chunk 32. -/
theorem chunk32_last : lastOn RingRow.invariant 12788666857004240632 chunk32 = 12951009694996833968 := by
  rw [lastOn_eq_map, chunk32_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 33 pass `RingRow.check`. -/
theorem chunk33_check : chunk33.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 33. -/
theorem chunk33_values : chunk33.map RingRow.invariant = [13046051230431441776] := by
  decide +kernel

/-- The invariant increases along chunk 33 from 12951009694996833968. -/
theorem chunk33_ascending : ascendingOn RingRow.invariant 12951009694996833968 chunk33 = true := by
  rw [ascendingOn_eq_map, chunk33_values]
  decide

/-- The invariant of the last row of chunk 33. -/
theorem chunk33_last : lastOn RingRow.invariant 12951009694996833968 chunk33 = 13046051230431441776 := by
  rw [lastOn_eq_map, chunk33_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 34 pass `RingRow.check`. -/
theorem chunk34_check : chunk34.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 34. -/
theorem chunk34_values : chunk34.map RingRow.invariant = [13151168853729041491] := by
  decide +kernel

/-- The invariant increases along chunk 34 from 13046051230431441776. -/
theorem chunk34_ascending : ascendingOn RingRow.invariant 13046051230431441776 chunk34 = true := by
  rw [ascendingOn_eq_map, chunk34_values]
  decide

/-- The invariant of the last row of chunk 34. -/
theorem chunk34_last : lastOn RingRow.invariant 13046051230431441776 chunk34 = 13151168853729041491 := by
  rw [lastOn_eq_map, chunk34_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 35 pass `RingRow.check`. -/
theorem chunk35_check : chunk35.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 35. -/
theorem chunk35_values : chunk35.map RingRow.invariant = [13174438008653035288] := by
  decide +kernel

/-- The invariant increases along chunk 35 from 13151168853729041491. -/
theorem chunk35_ascending : ascendingOn RingRow.invariant 13151168853729041491 chunk35 = true := by
  rw [ascendingOn_eq_map, chunk35_values]
  decide

/-- The invariant of the last row of chunk 35. -/
theorem chunk35_last : lastOn RingRow.invariant 13151168853729041491 chunk35 = 13174438008653035288 := by
  rw [lastOn_eq_map, chunk35_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 36 pass `RingRow.check`. -/
theorem chunk36_check : chunk36.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 36. -/
theorem chunk36_values : chunk36.map RingRow.invariant = [13175549407202432632] := by
  decide +kernel

/-- The invariant increases along chunk 36 from 13174438008653035288. -/
theorem chunk36_ascending : ascendingOn RingRow.invariant 13174438008653035288 chunk36 = true := by
  rw [ascendingOn_eq_map, chunk36_values]
  decide

/-- The invariant of the last row of chunk 36. -/
theorem chunk36_last : lastOn RingRow.invariant 13174438008653035288 chunk36 = 13175549407202432632 := by
  rw [lastOn_eq_map, chunk36_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 37 pass `RingRow.check`. -/
theorem chunk37_check : chunk37.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 37. -/
theorem chunk37_values : chunk37.map RingRow.invariant = [13224799321515059483] := by
  decide +kernel

/-- The invariant increases along chunk 37 from 13175549407202432632. -/
theorem chunk37_ascending : ascendingOn RingRow.invariant 13175549407202432632 chunk37 = true := by
  rw [ascendingOn_eq_map, chunk37_values]
  decide

/-- The invariant of the last row of chunk 37. -/
theorem chunk37_last : lastOn RingRow.invariant 13175549407202432632 chunk37 = 13224799321515059483 := by
  rw [lastOn_eq_map, chunk37_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 38 pass `RingRow.check`. -/
theorem chunk38_check : chunk38.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 38. -/
theorem chunk38_values : chunk38.map RingRow.invariant = [13526988148274450376] := by
  decide +kernel

/-- The invariant increases along chunk 38 from 13224799321515059483. -/
theorem chunk38_ascending : ascendingOn RingRow.invariant 13224799321515059483 chunk38 = true := by
  rw [ascendingOn_eq_map, chunk38_values]
  decide

/-- The invariant of the last row of chunk 38. -/
theorem chunk38_last : lastOn RingRow.invariant 13224799321515059483 chunk38 = 13526988148274450376 := by
  rw [lastOn_eq_map, chunk38_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 39 pass `RingRow.check`. -/
theorem chunk39_check : chunk39.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 39. -/
theorem chunk39_values : chunk39.map RingRow.invariant = [13760072662501091512] := by
  decide +kernel

/-- The invariant increases along chunk 39 from 13526988148274450376. -/
theorem chunk39_ascending : ascendingOn RingRow.invariant 13526988148274450376 chunk39 = true := by
  rw [ascendingOn_eq_map, chunk39_values]
  decide

/-- The invariant of the last row of chunk 39. -/
theorem chunk39_last : lastOn RingRow.invariant 13526988148274450376 chunk39 = 13760072662501091512 := by
  rw [lastOn_eq_map, chunk39_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 40 pass `RingRow.check`. -/
theorem chunk40_check : chunk40.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 40. -/
theorem chunk40_values : chunk40.map RingRow.invariant = [13774640198558966716] := by
  decide +kernel

/-- The invariant increases along chunk 40 from 13760072662501091512. -/
theorem chunk40_ascending : ascendingOn RingRow.invariant 13760072662501091512 chunk40 = true := by
  rw [ascendingOn_eq_map, chunk40_values]
  decide

/-- The invariant of the last row of chunk 40. -/
theorem chunk40_last : lastOn RingRow.invariant 13760072662501091512 chunk40 = 13774640198558966716 := by
  rw [lastOn_eq_map, chunk40_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 41 pass `RingRow.check`. -/
theorem chunk41_check : chunk41.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 41. -/
theorem chunk41_values : chunk41.map RingRow.invariant = [13836840844177575666] := by
  decide +kernel

/-- The invariant increases along chunk 41 from 13774640198558966716. -/
theorem chunk41_ascending : ascendingOn RingRow.invariant 13774640198558966716 chunk41 = true := by
  rw [ascendingOn_eq_map, chunk41_values]
  decide

/-- The invariant of the last row of chunk 41. -/
theorem chunk41_last : lastOn RingRow.invariant 13774640198558966716 chunk41 = 13836840844177575666 := by
  rw [lastOn_eq_map, chunk41_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 42 pass `RingRow.check`. -/
theorem chunk42_check : chunk42.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 42. -/
theorem chunk42_values : chunk42.map RingRow.invariant = [13903724977730786448] := by
  decide +kernel

/-- The invariant increases along chunk 42 from 13836840844177575666. -/
theorem chunk42_ascending : ascendingOn RingRow.invariant 13836840844177575666 chunk42 = true := by
  rw [ascendingOn_eq_map, chunk42_values]
  decide

/-- The invariant of the last row of chunk 42. -/
theorem chunk42_last : lastOn RingRow.invariant 13836840844177575666 chunk42 = 13903724977730786448 := by
  rw [lastOn_eq_map, chunk42_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 43 pass `RingRow.check`. -/
theorem chunk43_check : chunk43.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 43. -/
theorem chunk43_values : chunk43.map RingRow.invariant = [13949551313509760592] := by
  decide +kernel

/-- The invariant increases along chunk 43 from 13903724977730786448. -/
theorem chunk43_ascending : ascendingOn RingRow.invariant 13903724977730786448 chunk43 = true := by
  rw [ascendingOn_eq_map, chunk43_values]
  decide

/-- The invariant of the last row of chunk 43. -/
theorem chunk43_last : lastOn RingRow.invariant 13903724977730786448 chunk43 = 13949551313509760592 := by
  rw [lastOn_eq_map, chunk43_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 44 pass `RingRow.check`. -/
theorem chunk44_check : chunk44.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 44. -/
theorem chunk44_values : chunk44.map RingRow.invariant = [14165253393927434540] := by
  decide +kernel

/-- The invariant increases along chunk 44 from 13949551313509760592. -/
theorem chunk44_ascending : ascendingOn RingRow.invariant 13949551313509760592 chunk44 = true := by
  rw [ascendingOn_eq_map, chunk44_values]
  decide

/-- The invariant of the last row of chunk 44. -/
theorem chunk44_last : lastOn RingRow.invariant 13949551313509760592 chunk44 = 14165253393927434540 := by
  rw [lastOn_eq_map, chunk44_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 45 pass `RingRow.check`. -/
theorem chunk45_check : chunk45.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 45. -/
theorem chunk45_values : chunk45.map RingRow.invariant = [14423957178035256696] := by
  decide +kernel

/-- The invariant increases along chunk 45 from 14165253393927434540. -/
theorem chunk45_ascending : ascendingOn RingRow.invariant 14165253393927434540 chunk45 = true := by
  rw [ascendingOn_eq_map, chunk45_values]
  decide

/-- The invariant of the last row of chunk 45. -/
theorem chunk45_last : lastOn RingRow.invariant 14165253393927434540 chunk45 = 14423957178035256696 := by
  rw [lastOn_eq_map, chunk45_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 46 pass `RingRow.check`. -/
theorem chunk46_check : chunk46.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 46. -/
theorem chunk46_values : chunk46.map RingRow.invariant = [14483890541904171410] := by
  decide +kernel

/-- The invariant increases along chunk 46 from 14423957178035256696. -/
theorem chunk46_ascending : ascendingOn RingRow.invariant 14423957178035256696 chunk46 = true := by
  rw [ascendingOn_eq_map, chunk46_values]
  decide

/-- The invariant of the last row of chunk 46. -/
theorem chunk46_last : lastOn RingRow.invariant 14423957178035256696 chunk46 = 14483890541904171410 := by
  rw [lastOn_eq_map, chunk46_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 47 pass `RingRow.check`. -/
theorem chunk47_check : chunk47.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 47. -/
theorem chunk47_values : chunk47.map RingRow.invariant = [14513058151423488824] := by
  decide +kernel

/-- The invariant increases along chunk 47 from 14483890541904171410. -/
theorem chunk47_ascending : ascendingOn RingRow.invariant 14483890541904171410 chunk47 = true := by
  rw [ascendingOn_eq_map, chunk47_values]
  decide

/-- The invariant of the last row of chunk 47. -/
theorem chunk47_last : lastOn RingRow.invariant 14483890541904171410 chunk47 = 14513058151423488824 := by
  rw [lastOn_eq_map, chunk47_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 48 pass `RingRow.check`. -/
theorem chunk48_check : chunk48.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 48. -/
theorem chunk48_values : chunk48.map RingRow.invariant = [14620269341264498600] := by
  decide +kernel

/-- The invariant increases along chunk 48 from 14513058151423488824. -/
theorem chunk48_ascending : ascendingOn RingRow.invariant 14513058151423488824 chunk48 = true := by
  rw [ascendingOn_eq_map, chunk48_values]
  decide

/-- The invariant of the last row of chunk 48. -/
theorem chunk48_last : lastOn RingRow.invariant 14513058151423488824 chunk48 = 14620269341264498600 := by
  rw [lastOn_eq_map, chunk48_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 49 pass `RingRow.check`. -/
theorem chunk49_check : chunk49.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 49. -/
theorem chunk49_values : chunk49.map RingRow.invariant = [14704203054766440176] := by
  decide +kernel

/-- The invariant increases along chunk 49 from 14620269341264498600. -/
theorem chunk49_ascending : ascendingOn RingRow.invariant 14620269341264498600 chunk49 = true := by
  rw [ascendingOn_eq_map, chunk49_values]
  decide

/-- The invariant of the last row of chunk 49. -/
theorem chunk49_last : lastOn RingRow.invariant 14620269341264498600 chunk49 = 14704203054766440176 := by
  rw [lastOn_eq_map, chunk49_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 50 pass `RingRow.check`. -/
theorem chunk50_check : chunk50.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 50. -/
theorem chunk50_values : chunk50.map RingRow.invariant = [14707190169530783240] := by
  decide +kernel

/-- The invariant increases along chunk 50 from 14704203054766440176. -/
theorem chunk50_ascending : ascendingOn RingRow.invariant 14704203054766440176 chunk50 = true := by
  rw [ascendingOn_eq_map, chunk50_values]
  decide

/-- The invariant of the last row of chunk 50. -/
theorem chunk50_last : lastOn RingRow.invariant 14704203054766440176 chunk50 = 14707190169530783240 := by
  rw [lastOn_eq_map, chunk50_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 51 pass `RingRow.check`. -/
theorem chunk51_check : chunk51.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 51. -/
theorem chunk51_values : chunk51.map RingRow.invariant = [14707366928316766504] := by
  decide +kernel

/-- The invariant increases along chunk 51 from 14707190169530783240. -/
theorem chunk51_ascending : ascendingOn RingRow.invariant 14707190169530783240 chunk51 = true := by
  rw [ascendingOn_eq_map, chunk51_values]
  decide

/-- The invariant of the last row of chunk 51. -/
theorem chunk51_last : lastOn RingRow.invariant 14707190169530783240 chunk51 = 14707366928316766504 := by
  rw [lastOn_eq_map, chunk51_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 52 pass `RingRow.check`. -/
theorem chunk52_check : chunk52.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 52. -/
theorem chunk52_values : chunk52.map RingRow.invariant = [14824392322695399195] := by
  decide +kernel

/-- The invariant increases along chunk 52 from 14707366928316766504. -/
theorem chunk52_ascending : ascendingOn RingRow.invariant 14707366928316766504 chunk52 = true := by
  rw [ascendingOn_eq_map, chunk52_values]
  decide

/-- The invariant of the last row of chunk 52. -/
theorem chunk52_last : lastOn RingRow.invariant 14707366928316766504 chunk52 = 14824392322695399195 := by
  rw [lastOn_eq_map, chunk52_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 53 pass `RingRow.check`. -/
theorem chunk53_check : chunk53.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 53. -/
theorem chunk53_values : chunk53.map RingRow.invariant = [15042815216511329648] := by
  decide +kernel

/-- The invariant increases along chunk 53 from 14824392322695399195. -/
theorem chunk53_ascending : ascendingOn RingRow.invariant 14824392322695399195 chunk53 = true := by
  rw [ascendingOn_eq_map, chunk53_values]
  decide

/-- The invariant of the last row of chunk 53. -/
theorem chunk53_last : lastOn RingRow.invariant 14824392322695399195 chunk53 = 15042815216511329648 := by
  rw [lastOn_eq_map, chunk53_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 54 pass `RingRow.check`. -/
theorem chunk54_check : chunk54.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 54. -/
theorem chunk54_values : chunk54.map RingRow.invariant = [15121179992271211771] := by
  decide +kernel

/-- The invariant increases along chunk 54 from 15042815216511329648. -/
theorem chunk54_ascending : ascendingOn RingRow.invariant 15042815216511329648 chunk54 = true := by
  rw [ascendingOn_eq_map, chunk54_values]
  decide

/-- The invariant of the last row of chunk 54. -/
theorem chunk54_last : lastOn RingRow.invariant 15042815216511329648 chunk54 = 15121179992271211771 := by
  rw [lastOn_eq_map, chunk54_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 55 pass `RingRow.check`. -/
theorem chunk55_check : chunk55.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 55. -/
theorem chunk55_values : chunk55.map RingRow.invariant = [15451360450466199451] := by
  decide +kernel

/-- The invariant increases along chunk 55 from 15121179992271211771. -/
theorem chunk55_ascending : ascendingOn RingRow.invariant 15121179992271211771 chunk55 = true := by
  rw [ascendingOn_eq_map, chunk55_values]
  decide

/-- The invariant of the last row of chunk 55. -/
theorem chunk55_last : lastOn RingRow.invariant 15121179992271211771 chunk55 = 15451360450466199451 := by
  rw [lastOn_eq_map, chunk55_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 56 pass `RingRow.check`. -/
theorem chunk56_check : chunk56.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 56. -/
theorem chunk56_values : chunk56.map RingRow.invariant = [15480328792265524816] := by
  decide +kernel

/-- The invariant increases along chunk 56 from 15451360450466199451. -/
theorem chunk56_ascending : ascendingOn RingRow.invariant 15451360450466199451 chunk56 = true := by
  rw [ascendingOn_eq_map, chunk56_values]
  decide

/-- The invariant of the last row of chunk 56. -/
theorem chunk56_last : lastOn RingRow.invariant 15451360450466199451 chunk56 = 15480328792265524816 := by
  rw [lastOn_eq_map, chunk56_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 57 pass `RingRow.check`. -/
theorem chunk57_check : chunk57.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 57. -/
theorem chunk57_values : chunk57.map RingRow.invariant = [15521577110421470392] := by
  decide +kernel

/-- The invariant increases along chunk 57 from 15480328792265524816. -/
theorem chunk57_ascending : ascendingOn RingRow.invariant 15480328792265524816 chunk57 = true := by
  rw [ascendingOn_eq_map, chunk57_values]
  decide

/-- The invariant of the last row of chunk 57. -/
theorem chunk57_last : lastOn RingRow.invariant 15480328792265524816 chunk57 = 15521577110421470392 := by
  rw [lastOn_eq_map, chunk57_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 58 pass `RingRow.check`. -/
theorem chunk58_check : chunk58.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 58. -/
theorem chunk58_values : chunk58.map RingRow.invariant = [15610174309546267500] := by
  decide +kernel

/-- The invariant increases along chunk 58 from 15521577110421470392. -/
theorem chunk58_ascending : ascendingOn RingRow.invariant 15521577110421470392 chunk58 = true := by
  rw [ascendingOn_eq_map, chunk58_values]
  decide

/-- The invariant of the last row of chunk 58. -/
theorem chunk58_last : lastOn RingRow.invariant 15521577110421470392 chunk58 = 15610174309546267500 := by
  rw [lastOn_eq_map, chunk58_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 59 pass `RingRow.check`. -/
theorem chunk59_check : chunk59.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 59. -/
theorem chunk59_values : chunk59.map RingRow.invariant = [15665569471926189691] := by
  decide +kernel

/-- The invariant increases along chunk 59 from 15610174309546267500. -/
theorem chunk59_ascending : ascendingOn RingRow.invariant 15610174309546267500 chunk59 = true := by
  rw [ascendingOn_eq_map, chunk59_values]
  decide

/-- The invariant of the last row of chunk 59. -/
theorem chunk59_last : lastOn RingRow.invariant 15610174309546267500 chunk59 = 15665569471926189691 := by
  rw [lastOn_eq_map, chunk59_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 60 pass `RingRow.check`. -/
theorem chunk60_check : chunk60.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 60. -/
theorem chunk60_values : chunk60.map RingRow.invariant = [15679254893327935246] := by
  decide +kernel

/-- The invariant increases along chunk 60 from 15665569471926189691. -/
theorem chunk60_ascending : ascendingOn RingRow.invariant 15665569471926189691 chunk60 = true := by
  rw [ascendingOn_eq_map, chunk60_values]
  decide

/-- The invariant of the last row of chunk 60. -/
theorem chunk60_last : lastOn RingRow.invariant 15665569471926189691 chunk60 = 15679254893327935246 := by
  rw [lastOn_eq_map, chunk60_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 61 pass `RingRow.check`. -/
theorem chunk61_check : chunk61.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 61. -/
theorem chunk61_values : chunk61.map RingRow.invariant = [15712975847191546632] := by
  decide +kernel

/-- The invariant increases along chunk 61 from 15679254893327935246. -/
theorem chunk61_ascending : ascendingOn RingRow.invariant 15679254893327935246 chunk61 = true := by
  rw [ascendingOn_eq_map, chunk61_values]
  decide

/-- The invariant of the last row of chunk 61. -/
theorem chunk61_last : lastOn RingRow.invariant 15679254893327935246 chunk61 = 15712975847191546632 := by
  rw [lastOn_eq_map, chunk61_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 62 pass `RingRow.check`. -/
theorem chunk62_check : chunk62.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 62. -/
theorem chunk62_values : chunk62.map RingRow.invariant = [15839137959268899248] := by
  decide +kernel

/-- The invariant increases along chunk 62 from 15712975847191546632. -/
theorem chunk62_ascending : ascendingOn RingRow.invariant 15712975847191546632 chunk62 = true := by
  rw [ascendingOn_eq_map, chunk62_values]
  decide

/-- The invariant of the last row of chunk 62. -/
theorem chunk62_last : lastOn RingRow.invariant 15712975847191546632 chunk62 = 15839137959268899248 := by
  rw [lastOn_eq_map, chunk62_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 63 pass `RingRow.check`. -/
theorem chunk63_check : chunk63.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 63. -/
theorem chunk63_values : chunk63.map RingRow.invariant = [15899230512238675208] := by
  decide +kernel

/-- The invariant increases along chunk 63 from 15839137959268899248. -/
theorem chunk63_ascending : ascendingOn RingRow.invariant 15839137959268899248 chunk63 = true := by
  rw [ascendingOn_eq_map, chunk63_values]
  decide

/-- The invariant of the last row of chunk 63. -/
theorem chunk63_last : lastOn RingRow.invariant 15839137959268899248 chunk63 = 15899230512238675208 := by
  rw [lastOn_eq_map, chunk63_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 64 pass `RingRow.check`. -/
theorem chunk64_check : chunk64.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 64. -/
theorem chunk64_values : chunk64.map RingRow.invariant = [16154088950694108422] := by
  decide +kernel

/-- The invariant increases along chunk 64 from 15899230512238675208. -/
theorem chunk64_ascending : ascendingOn RingRow.invariant 15899230512238675208 chunk64 = true := by
  rw [ascendingOn_eq_map, chunk64_values]
  decide

/-- The invariant of the last row of chunk 64. -/
theorem chunk64_last : lastOn RingRow.invariant 15899230512238675208 chunk64 = 16154088950694108422 := by
  rw [lastOn_eq_map, chunk64_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 65 pass `RingRow.check`. -/
theorem chunk65_check : chunk65.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 65. -/
theorem chunk65_values : chunk65.map RingRow.invariant = [16342123860490246960] := by
  decide +kernel

/-- The invariant increases along chunk 65 from 16154088950694108422. -/
theorem chunk65_ascending : ascendingOn RingRow.invariant 16154088950694108422 chunk65 = true := by
  rw [ascendingOn_eq_map, chunk65_values]
  decide

/-- The invariant of the last row of chunk 65. -/
theorem chunk65_last : lastOn RingRow.invariant 16154088950694108422 chunk65 = 16342123860490246960 := by
  rw [lastOn_eq_map, chunk65_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 66 pass `RingRow.check`. -/
theorem chunk66_check : chunk66.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 66. -/
theorem chunk66_values : chunk66.map RingRow.invariant = [16425378395281719568] := by
  decide +kernel

/-- The invariant increases along chunk 66 from 16342123860490246960. -/
theorem chunk66_ascending : ascendingOn RingRow.invariant 16342123860490246960 chunk66 = true := by
  rw [ascendingOn_eq_map, chunk66_values]
  decide

/-- The invariant of the last row of chunk 66. -/
theorem chunk66_last : lastOn RingRow.invariant 16342123860490246960 chunk66 = 16425378395281719568 := by
  rw [lastOn_eq_map, chunk66_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 67 pass `RingRow.check`. -/
theorem chunk67_check : chunk67.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 67. -/
theorem chunk67_values : chunk67.map RingRow.invariant = [16461812306099895544] := by
  decide +kernel

/-- The invariant increases along chunk 67 from 16425378395281719568. -/
theorem chunk67_ascending : ascendingOn RingRow.invariant 16425378395281719568 chunk67 = true := by
  rw [ascendingOn_eq_map, chunk67_values]
  decide

/-- The invariant of the last row of chunk 67. -/
theorem chunk67_last : lastOn RingRow.invariant 16425378395281719568 chunk67 = 16461812306099895544 := by
  rw [lastOn_eq_map, chunk67_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 68 pass `RingRow.check`. -/
theorem chunk68_check : chunk68.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 68. -/
theorem chunk68_values : chunk68.map RingRow.invariant = [16470486740448645584] := by
  decide +kernel

/-- The invariant increases along chunk 68 from 16461812306099895544. -/
theorem chunk68_ascending : ascendingOn RingRow.invariant 16461812306099895544 chunk68 = true := by
  rw [ascendingOn_eq_map, chunk68_values]
  decide

/-- The invariant of the last row of chunk 68. -/
theorem chunk68_last : lastOn RingRow.invariant 16461812306099895544 chunk68 = 16470486740448645584 := by
  rw [lastOn_eq_map, chunk68_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 69 pass `RingRow.check`. -/
theorem chunk69_check : chunk69.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 69. -/
theorem chunk69_values : chunk69.map RingRow.invariant = [16505724075400062800] := by
  decide +kernel

/-- The invariant increases along chunk 69 from 16470486740448645584. -/
theorem chunk69_ascending : ascendingOn RingRow.invariant 16470486740448645584 chunk69 = true := by
  rw [ascendingOn_eq_map, chunk69_values]
  decide

/-- The invariant of the last row of chunk 69. -/
theorem chunk69_last : lastOn RingRow.invariant 16470486740448645584 chunk69 = 16505724075400062800 := by
  rw [lastOn_eq_map, chunk69_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 70 pass `RingRow.check`. -/
theorem chunk70_check : chunk70.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 70. -/
theorem chunk70_values : chunk70.map RingRow.invariant = [16550068971790260184] := by
  decide +kernel

/-- The invariant increases along chunk 70 from 16505724075400062800. -/
theorem chunk70_ascending : ascendingOn RingRow.invariant 16505724075400062800 chunk70 = true := by
  rw [ascendingOn_eq_map, chunk70_values]
  decide

/-- The invariant of the last row of chunk 70. -/
theorem chunk70_last : lastOn RingRow.invariant 16505724075400062800 chunk70 = 16550068971790260184 := by
  rw [lastOn_eq_map, chunk70_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 71 pass `RingRow.check`. -/
theorem chunk71_check : chunk71.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 71. -/
theorem chunk71_values : chunk71.map RingRow.invariant = [16553968008114803832] := by
  decide +kernel

/-- The invariant increases along chunk 71 from 16550068971790260184. -/
theorem chunk71_ascending : ascendingOn RingRow.invariant 16550068971790260184 chunk71 = true := by
  rw [ascendingOn_eq_map, chunk71_values]
  decide

/-- The invariant of the last row of chunk 71. -/
theorem chunk71_last : lastOn RingRow.invariant 16550068971790260184 chunk71 = 16553968008114803832 := by
  rw [lastOn_eq_map, chunk71_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 72 pass `RingRow.check`. -/
theorem chunk72_check : chunk72.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 72. -/
theorem chunk72_values : chunk72.map RingRow.invariant = [16582858926725695760] := by
  decide +kernel

/-- The invariant increases along chunk 72 from 16553968008114803832. -/
theorem chunk72_ascending : ascendingOn RingRow.invariant 16553968008114803832 chunk72 = true := by
  rw [ascendingOn_eq_map, chunk72_values]
  decide

/-- The invariant of the last row of chunk 72. -/
theorem chunk72_last : lastOn RingRow.invariant 16553968008114803832 chunk72 = 16582858926725695760 := by
  rw [lastOn_eq_map, chunk72_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 73 pass `RingRow.check`. -/
theorem chunk73_check : chunk73.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 73. -/
theorem chunk73_values : chunk73.map RingRow.invariant = [16679346972977074032] := by
  decide +kernel

/-- The invariant increases along chunk 73 from 16582858926725695760. -/
theorem chunk73_ascending : ascendingOn RingRow.invariant 16582858926725695760 chunk73 = true := by
  rw [ascendingOn_eq_map, chunk73_values]
  decide

/-- The invariant of the last row of chunk 73. -/
theorem chunk73_last : lastOn RingRow.invariant 16582858926725695760 chunk73 = 16679346972977074032 := by
  rw [lastOn_eq_map, chunk73_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 74 pass `RingRow.check`. -/
theorem chunk74_check : chunk74.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 74. -/
theorem chunk74_values : chunk74.map RingRow.invariant = [16757986435648585592] := by
  decide +kernel

/-- The invariant increases along chunk 74 from 16679346972977074032. -/
theorem chunk74_ascending : ascendingOn RingRow.invariant 16679346972977074032 chunk74 = true := by
  rw [ascendingOn_eq_map, chunk74_values]
  decide

/-- The invariant of the last row of chunk 74. -/
theorem chunk74_last : lastOn RingRow.invariant 16679346972977074032 chunk74 = 16757986435648585592 := by
  rw [lastOn_eq_map, chunk74_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 75 pass `RingRow.check`. -/
theorem chunk75_check : chunk75.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 75. -/
theorem chunk75_values : chunk75.map RingRow.invariant = [17172064592455680120] := by
  decide +kernel

/-- The invariant increases along chunk 75 from 16757986435648585592. -/
theorem chunk75_ascending : ascendingOn RingRow.invariant 16757986435648585592 chunk75 = true := by
  rw [ascendingOn_eq_map, chunk75_values]
  decide

/-- The invariant of the last row of chunk 75. -/
theorem chunk75_last : lastOn RingRow.invariant 16757986435648585592 chunk75 = 17172064592455680120 := by
  rw [lastOn_eq_map, chunk75_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 76 pass `RingRow.check`. -/
theorem chunk76_check : chunk76.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 76. -/
theorem chunk76_values : chunk76.map RingRow.invariant = [17276336808395140848] := by
  decide +kernel

/-- The invariant increases along chunk 76 from 17172064592455680120. -/
theorem chunk76_ascending : ascendingOn RingRow.invariant 17172064592455680120 chunk76 = true := by
  rw [ascendingOn_eq_map, chunk76_values]
  decide

/-- The invariant of the last row of chunk 76. -/
theorem chunk76_last : lastOn RingRow.invariant 17172064592455680120 chunk76 = 17276336808395140848 := by
  rw [lastOn_eq_map, chunk76_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 77 pass `RingRow.check`. -/
theorem chunk77_check : chunk77.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 77. -/
theorem chunk77_values : chunk77.map RingRow.invariant = [17599543806661703736] := by
  decide +kernel

/-- The invariant increases along chunk 77 from 17276336808395140848. -/
theorem chunk77_ascending : ascendingOn RingRow.invariant 17276336808395140848 chunk77 = true := by
  rw [ascendingOn_eq_map, chunk77_values]
  decide

/-- The invariant of the last row of chunk 77. -/
theorem chunk77_last : lastOn RingRow.invariant 17276336808395140848 chunk77 = 17599543806661703736 := by
  rw [lastOn_eq_map, chunk77_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 78 pass `RingRow.check`. -/
theorem chunk78_check : chunk78.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 78. -/
theorem chunk78_values : chunk78.map RingRow.invariant = [17668969085668188624] := by
  decide +kernel

/-- The invariant increases along chunk 78 from 17599543806661703736. -/
theorem chunk78_ascending : ascendingOn RingRow.invariant 17599543806661703736 chunk78 = true := by
  rw [ascendingOn_eq_map, chunk78_values]
  decide

/-- The invariant of the last row of chunk 78. -/
theorem chunk78_last : lastOn RingRow.invariant 17599543806661703736 chunk78 = 17668969085668188624 := by
  rw [lastOn_eq_map, chunk78_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 79 pass `RingRow.check`. -/
theorem chunk79_check : chunk79.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 79. -/
theorem chunk79_values : chunk79.map RingRow.invariant = [17737350795583737384] := by
  decide +kernel

/-- The invariant increases along chunk 79 from 17668969085668188624. -/
theorem chunk79_ascending : ascendingOn RingRow.invariant 17668969085668188624 chunk79 = true := by
  rw [ascendingOn_eq_map, chunk79_values]
  decide

/-- The invariant of the last row of chunk 79. -/
theorem chunk79_last : lastOn RingRow.invariant 17668969085668188624 chunk79 = 17737350795583737384 := by
  rw [lastOn_eq_map, chunk79_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 80 pass `RingRow.check`. -/
theorem chunk80_check : chunk80.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 80. -/
theorem chunk80_values : chunk80.map RingRow.invariant = [17830934354181728420] := by
  decide +kernel

/-- The invariant increases along chunk 80 from 17737350795583737384. -/
theorem chunk80_ascending : ascendingOn RingRow.invariant 17737350795583737384 chunk80 = true := by
  rw [ascendingOn_eq_map, chunk80_values]
  decide

/-- The invariant of the last row of chunk 80. -/
theorem chunk80_last : lastOn RingRow.invariant 17737350795583737384 chunk80 = 17830934354181728420 := by
  rw [lastOn_eq_map, chunk80_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 81 pass `RingRow.check`. -/
theorem chunk81_check : chunk81.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 81. -/
theorem chunk81_values : chunk81.map RingRow.invariant = [17833941388483011696] := by
  decide +kernel

/-- The invariant increases along chunk 81 from 17830934354181728420. -/
theorem chunk81_ascending : ascendingOn RingRow.invariant 17830934354181728420 chunk81 = true := by
  rw [ascendingOn_eq_map, chunk81_values]
  decide

/-- The invariant of the last row of chunk 81. -/
theorem chunk81_last : lastOn RingRow.invariant 17830934354181728420 chunk81 = 17833941388483011696 := by
  rw [lastOn_eq_map, chunk81_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 82 pass `RingRow.check`. -/
theorem chunk82_check : chunk82.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 82. -/
theorem chunk82_values : chunk82.map RingRow.invariant = [18229027485282760680] := by
  decide +kernel

/-- The invariant increases along chunk 82 from 17833941388483011696. -/
theorem chunk82_ascending : ascendingOn RingRow.invariant 17833941388483011696 chunk82 = true := by
  rw [ascendingOn_eq_map, chunk82_values]
  decide

/-- The invariant of the last row of chunk 82. -/
theorem chunk82_last : lastOn RingRow.invariant 17833941388483011696 chunk82 = 18229027485282760680 := by
  rw [lastOn_eq_map, chunk82_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 83 pass `RingRow.check`. -/
theorem chunk83_check : chunk83.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 83. -/
theorem chunk83_values : chunk83.map RingRow.invariant = [18244763756075497264] := by
  decide +kernel

/-- The invariant increases along chunk 83 from 18229027485282760680. -/
theorem chunk83_ascending : ascendingOn RingRow.invariant 18229027485282760680 chunk83 = true := by
  rw [ascendingOn_eq_map, chunk83_values]
  decide

/-- The invariant of the last row of chunk 83. -/
theorem chunk83_last : lastOn RingRow.invariant 18229027485282760680 chunk83 = 18244763756075497264 := by
  rw [lastOn_eq_map, chunk83_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 84 pass `RingRow.check`. -/
theorem chunk84_check : chunk84.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 84. -/
theorem chunk84_values : chunk84.map RingRow.invariant = [18734351037701753936] := by
  decide +kernel

/-- The invariant increases along chunk 84 from 18244763756075497264. -/
theorem chunk84_ascending : ascendingOn RingRow.invariant 18244763756075497264 chunk84 = true := by
  rw [ascendingOn_eq_map, chunk84_values]
  decide

/-- The invariant of the last row of chunk 84. -/
theorem chunk84_last : lastOn RingRow.invariant 18244763756075497264 chunk84 = 18734351037701753936 := by
  rw [lastOn_eq_map, chunk84_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 85 pass `RingRow.check`. -/
theorem chunk85_check : chunk85.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 85. -/
theorem chunk85_values : chunk85.map RingRow.invariant = [18877581589353603856] := by
  decide +kernel

/-- The invariant increases along chunk 85 from 18734351037701753936. -/
theorem chunk85_ascending : ascendingOn RingRow.invariant 18734351037701753936 chunk85 = true := by
  rw [ascendingOn_eq_map, chunk85_values]
  decide

/-- The invariant of the last row of chunk 85. -/
theorem chunk85_last : lastOn RingRow.invariant 18734351037701753936 chunk85 = 18877581589353603856 := by
  rw [lastOn_eq_map, chunk85_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 86 pass `RingRow.check`. -/
theorem chunk86_check : chunk86.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 86. -/
theorem chunk86_values : chunk86.map RingRow.invariant = [18920509239477872272] := by
  decide +kernel

/-- The invariant increases along chunk 86 from 18877581589353603856. -/
theorem chunk86_ascending : ascendingOn RingRow.invariant 18877581589353603856 chunk86 = true := by
  rw [ascendingOn_eq_map, chunk86_values]
  decide

/-- The invariant of the last row of chunk 86. -/
theorem chunk86_last : lastOn RingRow.invariant 18877581589353603856 chunk86 = 18920509239477872272 := by
  rw [lastOn_eq_map, chunk86_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 87 pass `RingRow.check`. -/
theorem chunk87_check : chunk87.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 87. -/
theorem chunk87_values : chunk87.map RingRow.invariant = [18975826615764513520] := by
  decide +kernel

/-- The invariant increases along chunk 87 from 18920509239477872272. -/
theorem chunk87_ascending : ascendingOn RingRow.invariant 18920509239477872272 chunk87 = true := by
  rw [ascendingOn_eq_map, chunk87_values]
  decide

/-- The invariant of the last row of chunk 87. -/
theorem chunk87_last : lastOn RingRow.invariant 18920509239477872272 chunk87 = 18975826615764513520 := by
  rw [lastOn_eq_map, chunk87_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 88 pass `RingRow.check`. -/
theorem chunk88_check : chunk88.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 88. -/
theorem chunk88_values : chunk88.map RingRow.invariant = [19036861560858371888] := by
  decide +kernel

/-- The invariant increases along chunk 88 from 18975826615764513520. -/
theorem chunk88_ascending : ascendingOn RingRow.invariant 18975826615764513520 chunk88 = true := by
  rw [ascendingOn_eq_map, chunk88_values]
  decide

/-- The invariant of the last row of chunk 88. -/
theorem chunk88_last : lastOn RingRow.invariant 18975826615764513520 chunk88 = 19036861560858371888 := by
  rw [lastOn_eq_map, chunk88_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 89 pass `RingRow.check`. -/
theorem chunk89_check : chunk89.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 89. -/
theorem chunk89_values : chunk89.map RingRow.invariant = [19038535815369161936] := by
  decide +kernel

/-- The invariant increases along chunk 89 from 19036861560858371888. -/
theorem chunk89_ascending : ascendingOn RingRow.invariant 19036861560858371888 chunk89 = true := by
  rw [ascendingOn_eq_map, chunk89_values]
  decide

/-- The invariant of the last row of chunk 89. -/
theorem chunk89_last : lastOn RingRow.invariant 19036861560858371888 chunk89 = 19038535815369161936 := by
  rw [lastOn_eq_map, chunk89_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 90 pass `RingRow.check`. -/
theorem chunk90_check : chunk90.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 90. -/
theorem chunk90_values : chunk90.map RingRow.invariant = [19266053847167238128] := by
  decide +kernel

/-- The invariant increases along chunk 90 from 19038535815369161936. -/
theorem chunk90_ascending : ascendingOn RingRow.invariant 19038535815369161936 chunk90 = true := by
  rw [ascendingOn_eq_map, chunk90_values]
  decide

/-- The invariant of the last row of chunk 90. -/
theorem chunk90_last : lastOn RingRow.invariant 19038535815369161936 chunk90 = 19266053847167238128 := by
  rw [lastOn_eq_map, chunk90_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 91 pass `RingRow.check`. -/
theorem chunk91_check : chunk91.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 91. -/
theorem chunk91_values : chunk91.map RingRow.invariant = [19274896411571933394] := by
  decide +kernel

/-- The invariant increases along chunk 91 from 19266053847167238128. -/
theorem chunk91_ascending : ascendingOn RingRow.invariant 19266053847167238128 chunk91 = true := by
  rw [ascendingOn_eq_map, chunk91_values]
  decide

/-- The invariant of the last row of chunk 91. -/
theorem chunk91_last : lastOn RingRow.invariant 19266053847167238128 chunk91 = 19274896411571933394 := by
  rw [lastOn_eq_map, chunk91_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 92 pass `RingRow.check`. -/
theorem chunk92_check : chunk92.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 92. -/
theorem chunk92_values : chunk92.map RingRow.invariant = [19474222267678355216] := by
  decide +kernel

/-- The invariant increases along chunk 92 from 19274896411571933394. -/
theorem chunk92_ascending : ascendingOn RingRow.invariant 19274896411571933394 chunk92 = true := by
  rw [ascendingOn_eq_map, chunk92_values]
  decide

/-- The invariant of the last row of chunk 92. -/
theorem chunk92_last : lastOn RingRow.invariant 19274896411571933394 chunk92 = 19474222267678355216 := by
  rw [lastOn_eq_map, chunk92_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 93 pass `RingRow.check`. -/
theorem chunk93_check : chunk93.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 93. -/
theorem chunk93_values : chunk93.map RingRow.invariant = [19554723390640366608] := by
  decide +kernel

/-- The invariant increases along chunk 93 from 19474222267678355216. -/
theorem chunk93_ascending : ascendingOn RingRow.invariant 19474222267678355216 chunk93 = true := by
  rw [ascendingOn_eq_map, chunk93_values]
  decide

/-- The invariant of the last row of chunk 93. -/
theorem chunk93_last : lastOn RingRow.invariant 19474222267678355216 chunk93 = 19554723390640366608 := by
  rw [lastOn_eq_map, chunk93_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 94 pass `RingRow.check`. -/
theorem chunk94_check : chunk94.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 94. -/
theorem chunk94_values : chunk94.map RingRow.invariant = [19682637146002380432] := by
  decide +kernel

/-- The invariant increases along chunk 94 from 19554723390640366608. -/
theorem chunk94_ascending : ascendingOn RingRow.invariant 19554723390640366608 chunk94 = true := by
  rw [ascendingOn_eq_map, chunk94_values]
  decide

/-- The invariant of the last row of chunk 94. -/
theorem chunk94_last : lastOn RingRow.invariant 19554723390640366608 chunk94 = 19682637146002380432 := by
  rw [lastOn_eq_map, chunk94_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 95 pass `RingRow.check`. -/
theorem chunk95_check : chunk95.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 95. -/
theorem chunk95_values : chunk95.map RingRow.invariant = [19700189337624685567] := by
  decide +kernel

/-- The invariant increases along chunk 95 from 19682637146002380432. -/
theorem chunk95_ascending : ascendingOn RingRow.invariant 19682637146002380432 chunk95 = true := by
  rw [ascendingOn_eq_map, chunk95_values]
  decide

/-- The invariant of the last row of chunk 95. -/
theorem chunk95_last : lastOn RingRow.invariant 19682637146002380432 chunk95 = 19700189337624685567 := by
  rw [lastOn_eq_map, chunk95_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 96 pass `RingRow.check`. -/
theorem chunk96_check : chunk96.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 96. -/
theorem chunk96_values : chunk96.map RingRow.invariant = [19769615978458455692] := by
  decide +kernel

/-- The invariant increases along chunk 96 from 19700189337624685567. -/
theorem chunk96_ascending : ascendingOn RingRow.invariant 19700189337624685567 chunk96 = true := by
  rw [ascendingOn_eq_map, chunk96_values]
  decide

/-- The invariant of the last row of chunk 96. -/
theorem chunk96_last : lastOn RingRow.invariant 19700189337624685567 chunk96 = 19769615978458455692 := by
  rw [lastOn_eq_map, chunk96_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 97 pass `RingRow.check`. -/
theorem chunk97_check : chunk97.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 97. -/
theorem chunk97_values : chunk97.map RingRow.invariant = [20700316531408496914] := by
  decide +kernel

/-- The invariant increases along chunk 97 from 19769615978458455692. -/
theorem chunk97_ascending : ascendingOn RingRow.invariant 19769615978458455692 chunk97 = true := by
  rw [ascendingOn_eq_map, chunk97_values]
  decide

/-- The invariant of the last row of chunk 97. -/
theorem chunk97_last : lastOn RingRow.invariant 19769615978458455692 chunk97 = 20700316531408496914 := by
  rw [lastOn_eq_map, chunk97_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 98 pass `RingRow.check`. -/
theorem chunk98_check : chunk98.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 98. -/
theorem chunk98_values : chunk98.map RingRow.invariant = [20994582622613483412] := by
  decide +kernel

/-- The invariant increases along chunk 98 from 20700316531408496914. -/
theorem chunk98_ascending : ascendingOn RingRow.invariant 20700316531408496914 chunk98 = true := by
  rw [ascendingOn_eq_map, chunk98_values]
  decide

/-- The invariant of the last row of chunk 98. -/
theorem chunk98_last : lastOn RingRow.invariant 20700316531408496914 chunk98 = 20994582622613483412 := by
  rw [lastOn_eq_map, chunk98_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 99 pass `RingRow.check`. -/
theorem chunk99_check : chunk99.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 99. -/
theorem chunk99_values : chunk99.map RingRow.invariant = [21341207944370749800] := by
  decide +kernel

/-- The invariant increases along chunk 99 from 20994582622613483412. -/
theorem chunk99_ascending : ascendingOn RingRow.invariant 20994582622613483412 chunk99 = true := by
  rw [ascendingOn_eq_map, chunk99_values]
  decide

/-- The invariant of the last row of chunk 99. -/
theorem chunk99_last : lastOn RingRow.invariant 20994582622613483412 chunk99 = 21341207944370749800 := by
  rw [lastOn_eq_map, chunk99_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- Part 2 has 100 rows. -/
theorem rows_length : rows.length = 100 := by
  decide +kernel

/-- Every row of part 2 passes `RingRow.check`. -/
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

/-- The invariant increases along part 2 from 9941491258058537176. -/
theorem rows_ascending : ascendingOn RingRow.invariant 9941491258058537176 rows = true := by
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

/-- The invariant of the last row of part 2. -/
theorem rows_last : lastOn RingRow.invariant 9941491258058537176 rows = 21341207944370749800 := by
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

end Catalogue.Census.Rings2
