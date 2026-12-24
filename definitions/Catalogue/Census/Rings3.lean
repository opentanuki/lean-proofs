import Catalogue.Support.CensusRings

/-! Part 3 of 8 of the rings of order at most 31: F000459. This part holds 100 of the 785 rows of the
main list, in increasing order of the invariant `RingRow.invariant`. Each row is a ring given by the
orders of the cyclic factors of its additive group and its structure constants (`Census.RingRow`),
with the census key in a comment. The checks, one theorem for each chunk of at most 1 rows, are that
every row passes `RingRow.check`, which makes it a ring of order the product of its factor orders,
the values of the invariant, and that it increases. -/

namespace Catalogue.Census.Rings3

open Catalogue.Census

/-- Chunk 0 of the rows of part 3. -/
def chunk0 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010010000100001000000000000000000001
]

/-- Chunk 1 of the rows of part 3. -/
def chunk1 : List RingRow := [
  ⟨[2, 3], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/1 x 3/0
]

/-- Chunk 2 of the rows of part 3. -/
def chunk2 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000010 x 5/1
]

/-- Chunk 3 of the rows of part 3. -/
def chunk3 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000001000000000000000000001
]

/-- Chunk 4 of the rows of part 3. -/
def chunk4 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000200000010000000000000
]

/-- Chunk 5 of the rows of part 3. -/
def chunk5 : List RingRow := [
  ⟨[13], [1]⟩  -- 13/1
]

/-- Chunk 6 of the rows of part 3. -/
def chunk6 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000200001000000000000
]

/-- Chunk 7 of the rows of part 3. -/
def chunk7 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000010000000000210000200
]

/-- Chunk 8 of the rows of part 3. -/
def chunk8 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]⟩  -- 4.2.2/100010001010000000001000010
]

/-- Chunk 9 of the rows of part 3. -/
def chunk9 : List RingRow := [
  ⟨[9, 3], [0, 1, 3, 0, 3, 0, 0, 0]⟩  -- 9.3/01303000
]

/-- Chunk 10 of the rows of part 3. -/
def chunk10 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]⟩  -- 3.3.3/000000000000000100000100010
]

/-- Chunk 11 of the rows of part 3. -/
def chunk11 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001000000001200000000000000
]

/-- Chunk 12 of the rows of part 3. -/
def chunk12 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 3.3.3/000000100000000010000010001
]

/-- Chunk 13 of the rows of part 3. -/
def chunk13 : List RingRow := [
  ⟨[2, 11], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 11/1
]

/-- Chunk 14 of the rows of part 3. -/
def chunk14 : List RingRow := [
  ⟨[4, 7], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4/0 x 7/0
]

/-- Chunk 15 of the rows of part 3. -/
def chunk15 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]⟩  -- 4.2.2/000000000000000000010000010
]

/-- Chunk 16 of the rows of part 3. -/
def chunk16 : List RingRow := [
  ⟨[8, 3], [4, 0, 0, 0, 0, 0, 0, 1]⟩  -- 8/4 x 3/1
]

/-- Chunk 17 of the rows of part 3. -/
def chunk17 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000100000000000000001000001000000000000001
]

/-- Chunk 18 of the rows of part 3. -/
def chunk18 : List RingRow := [
  ⟨[4, 4], [0, 1, 1, 2, 1, 2, 2, 1]⟩  -- 4.4/01121221
]

/-- Chunk 19 of the rows of part 3. -/
def chunk19 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000000000000001 x 3/1
]

/-- Chunk 20 of the rows of part 3. -/
def chunk20 : List RingRow := [
  ⟨[9], [3]⟩  -- 9/3
]

/-- Chunk 21 of the rows of part 3. -/
def chunk21 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000000 x 5/1
]

/-- Chunk 22 of the rows of part 3. -/
def chunk22 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000010100000001 x 3/1
]

/-- Chunk 23 of the rows of part 3. -/
def chunk23 : List RingRow := [
  ⟨[9, 3], [1, 0, 0, 1, 0, 1, 6, 0]⟩  -- 9.3/10010160
]

/-- Chunk 24 of the rows of part 3. -/
def chunk24 : List RingRow := [
  ⟨[9, 3], [1, 0, 0, 1, 0, 1, 3, 0]⟩  -- 9.3/10010130
]

/-- Chunk 25 of the rows of part 3. -/
def chunk25 : List RingRow := [
  ⟨[5, 5], [0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 5.5/00100001
]

/-- Chunk 26 of the rows of part 3. -/
def chunk26 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000010000000000001 x 3/1
]

/-- Chunk 27 of the rows of part 3. -/
def chunk27 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000201200000000000000
]

/-- Chunk 28 of the rows of part 3. -/
def chunk28 : List RingRow := [
  ⟨[29], [1]⟩  -- 29/1
]

/-- Chunk 29 of the rows of part 3. -/
def chunk29 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/00000000 x 3/1
]

/-- Chunk 30 of the rows of part 3. -/
def chunk30 : List RingRow := [
  ⟨[11], [1]⟩  -- 11/1
]

/-- Chunk 31 of the rows of part 3. -/
def chunk31 : List RingRow := [
  ⟨[4, 2], [2, 0, 2, 0, 2, 0, 0, 0]⟩  -- 4.2/20202000
]

/-- Chunk 32 of the rows of part 3. -/
def chunk32 : List RingRow := [
  ⟨[4, 3], [2, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4/2 x 3/0
]

/-- Chunk 33 of the rows of part 3. -/
def chunk33 : List RingRow := [
  ⟨[2, 2], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00000000
]

/-- Chunk 34 of the rows of part 3. -/
def chunk34 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1]⟩  -- 4.2.2/001010201010211010201010201
]

/-- Chunk 35 of the rows of part 3. -/
def chunk35 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 3.3.3/000000000000000000000000010
]

/-- Chunk 36 of the rows of part 3. -/
def chunk36 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0]⟩  -- 2.2.2/001011110011100101110101010
]

/-- Chunk 37 of the rows of part 3. -/
def chunk37 : List RingRow := [
  ⟨[2, 3, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 3/0 x 5/1
]

/-- Chunk 38 of the rows of part 3. -/
def chunk38 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/00000000 x 3/0
]

/-- Chunk 39 of the rows of part 3. -/
def chunk39 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 2, 0, 2, 2, 2]⟩  -- 4.4/00020222
]

/-- Chunk 40 of the rows of part 3. -/
def chunk40 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]⟩  -- 2.2.2/000000000000100000000100100
]

/-- Chunk 41 of the rows of part 3. -/
def chunk41 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 0, 0, 2, 2, 2]⟩  -- 4.4/02000222
]

/-- Chunk 42 of the rows of part 3. -/
def chunk42 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2.2/000000000000000010000000001
]

/-- Chunk 43 of the rows of part 3. -/
def chunk43 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000001000000000100000010000000001
]

/-- Chunk 44 of the rows of part 3. -/
def chunk44 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000010100010001 x 3/1
]

/-- Chunk 45 of the rows of part 3. -/
def chunk45 : List RingRow := [
  ⟨[4, 2], [2, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/20000000
]

/-- Chunk 46 of the rows of part 3. -/
def chunk46 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 2, 2, 2, 0, 2]⟩  -- 4.4/00022202
]

/-- Chunk 47 of the rows of part 3. -/
def chunk47 : List RingRow := [
  ⟨[4], [0]⟩  -- 4/0
]

/-- Chunk 48 of the rows of part 3. -/
def chunk48 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.4/00000200
]

/-- Chunk 49 of the rows of part 3. -/
def chunk49 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000100000000000001000000000100000000100
]

/-- Chunk 50 of the rows of part 3. -/
def chunk50 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100010001010000000001200000
]

/-- Chunk 51 of the rows of part 3. -/
def chunk51 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000010000010001 x 3/1
]

/-- Chunk 52 of the rows of part 3. -/
def chunk52 : List RingRow := [
  ⟨[9, 3], [0, 0, 3, 0, 0, 0, 0, 0]⟩  -- 9.3/00300000
]

/-- Chunk 53 of the rows of part 3. -/
def chunk53 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]⟩  -- 3.3.3/000000000000001101000101101
]

/-- Chunk 54 of the rows of part 3. -/
def chunk54 : List RingRow := [
  ⟨[8, 2], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 8.2/10000000
]

/-- Chunk 55 of the rows of part 3. -/
def chunk55 : List RingRow := [
  ⟨[4, 3], [2, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/2 x 3/1
]

/-- Chunk 56 of the rows of part 3. -/
def chunk56 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1]⟩  -- 4.2.2/001010201010000010201010201
]

/-- Chunk 57 of the rows of part 3. -/
def chunk57 : List RingRow := [
  ⟨[4, 4], [0, 2, 2, 0, 2, 2, 0, 2]⟩  -- 4.4/02202202
]

/-- Chunk 58 of the rows of part 3. -/
def chunk58 : List RingRow := [
  ⟨[4, 4], [0, 2, 2, 2, 2, 0, 0, 2]⟩  -- 4.4/02222002
]

/-- Chunk 59 of the rows of part 3. -/
def chunk59 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001001200201001200200200000
]

/-- Chunk 60 of the rows of part 3. -/
def chunk60 : List RingRow := [
  ⟨[8, 2], [2, 1, 0, 0, 0, 0, 0, 0]⟩  -- 8.2/21000000
]

/-- Chunk 61 of the rows of part 3. -/
def chunk61 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000010000010001 x 3/0
]

/-- Chunk 62 of the rows of part 3. -/
def chunk62 : List RingRow := [
  ⟨[2, 13], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 13/1
]

/-- Chunk 63 of the rows of part 3. -/
def chunk63 : List RingRow := [
  ⟨[13], [0]⟩  -- 13/0
]

/-- Chunk 64 of the rows of part 3. -/
def chunk64 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 1]⟩  -- 4.2.2/001000201000010000201000201
]

/-- Chunk 65 of the rows of part 3. -/
def chunk65 : List RingRow := [
  ⟨[4, 4], [0, 2, 2, 0, 0, 0, 0, 2]⟩  -- 4.4/02200002
]

/-- Chunk 66 of the rows of part 3. -/
def chunk66 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/100000001000000000001000200
]

/-- Chunk 67 of the rows of part 3. -/
def chunk67 : List RingRow := [
  ⟨[3, 7], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3/1 x 7/1
]

/-- Chunk 68 of the rows of part 3. -/
def chunk68 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000100000000010000000001 x 3/0
]

/-- Chunk 69 of the rows of part 3. -/
def chunk69 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000100000000000100001
]

/-- Chunk 70 of the rows of part 3. -/
def chunk70 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0]⟩  -- 4.2.2/100000000000001011000011010
]

/-- Chunk 71 of the rows of part 3. -/
def chunk71 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000010000010100000000100000000000010100000100
]

/-- Chunk 72 of the rows of part 3. -/
def chunk72 : List RingRow := [
  ⟨[27], [3]⟩  -- 27/3
]

/-- Chunk 73 of the rows of part 3. -/
def chunk73 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 2, 0, 0, 0]⟩  -- 4.4/00002000
]

/-- Chunk 74 of the rows of part 3. -/
def chunk74 : List RingRow := [
  ⟨[8, 2], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 8.2/00000000
]

/-- Chunk 75 of the rows of part 3. -/
def chunk75 : List RingRow := [
  ⟨[2, 5], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 5/1
]

/-- Chunk 76 of the rows of part 3. -/
def chunk76 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000010000100000001 x 3/1
]

/-- Chunk 77 of the rows of part 3. -/
def chunk77 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/100010001010200000001200200
]

/-- Chunk 78 of the rows of part 3. -/
def chunk78 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0]⟩  -- 4.2.2/000000010000000000200000210
]

/-- Chunk 79 of the rows of part 3. -/
def chunk79 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩  -- 3.3.3/000000000000000000000100000
]

/-- Chunk 80 of the rows of part 3. -/
def chunk80 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/00200000 x 3/1
]

/-- Chunk 81 of the rows of part 3. -/
def chunk81 : List RingRow := [
  ⟨[8, 2], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 8.2/10000001
]

/-- Chunk 82 of the rows of part 3. -/
def chunk82 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/200000000000000000000000000
]

/-- Chunk 83 of the rows of part 3. -/
def chunk83 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000000000000000200000200
]

/-- Chunk 84 of the rows of part 3. -/
def chunk84 : List RingRow := [
  ⟨[5], [1]⟩  -- 5/1
]

/-- Chunk 85 of the rows of part 3. -/
def chunk85 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000000000101000000000100001
]

/-- Chunk 86 of the rows of part 3. -/
def chunk86 : List RingRow := [
  ⟨[2, 9], [0, 0, 0, 0, 0, 0, 0, 3]⟩  -- 2/0 x 9/3
]

/-- Chunk 87 of the rows of part 3. -/
def chunk87 : List RingRow := [
  ⟨[4, 2, 3], [2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/20002020 x 3/0
]

/-- Chunk 88 of the rows of part 3. -/
def chunk88 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000000000010000100000010000100001
]

/-- Chunk 89 of the rows of part 3. -/
def chunk89 : List RingRow := [
  ⟨[4, 5], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4/1 x 5/0
]

/-- Chunk 90 of the rows of part 3. -/
def chunk90 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/001011110011100101110101010 x 3/0
]

/-- Chunk 91 of the rows of part 3. -/
def chunk91 : List RingRow := [
  ⟨[3, 7], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 3/0 x 7/0
]

/-- Chunk 92 of the rows of part 3. -/
def chunk92 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001200000200201000000000000
]

/-- Chunk 93 of the rows of part 3. -/
def chunk93 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000010000000000010000000
]

/-- Chunk 94 of the rows of part 3. -/
def chunk94 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 0, 1, 2, 1, 0, 1, 2]⟩  -- 3.3.3/001011110011122121110121012
]

/-- Chunk 95 of the rows of part 3. -/
def chunk95 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000100000000000100000000000100010000000
]

/-- Chunk 96 of the rows of part 3. -/
def chunk96 : List RingRow := [
  ⟨[3, 5], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3/0 x 5/1
]

/-- Chunk 97 of the rows of part 3. -/
def chunk97 : List RingRow := [
  ⟨[2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00000001 x 3/1
]

/-- Chunk 98 of the rows of part 3. -/
def chunk98 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000000010000000001
]

/-- Chunk 99 of the rows of part 3. -/
def chunk99 : List RingRow := [
  ⟨[4, 2], [0, 0, 0, 0, 2, 0, 0, 0]⟩  -- 4.2/00002000
]

/-- The rows of part 3, in increasing order of the invariant. -/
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
theorem chunk0_values : chunk0.map RingRow.invariant = [21485140707891218256] := by
  decide +kernel

/-- The invariant increases along chunk 0 from 21341207944370749800. -/
theorem chunk0_ascending : ascendingOn RingRow.invariant 21341207944370749800 chunk0 = true := by
  rw [ascendingOn_eq_map, chunk0_values]
  decide

/-- The invariant of the last row of chunk 0. -/
theorem chunk0_last : lastOn RingRow.invariant 21341207944370749800 chunk0 = 21485140707891218256 := by
  rw [lastOn_eq_map, chunk0_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 1 pass `RingRow.check`. -/
theorem chunk1_check : chunk1.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 1. -/
theorem chunk1_values : chunk1.map RingRow.invariant = [21548294185382519046] := by
  decide +kernel

/-- The invariant increases along chunk 1 from 21485140707891218256. -/
theorem chunk1_ascending : ascendingOn RingRow.invariant 21485140707891218256 chunk1 = true := by
  rw [ascendingOn_eq_map, chunk1_values]
  decide

/-- The invariant of the last row of chunk 1. -/
theorem chunk1_last : lastOn RingRow.invariant 21485140707891218256 chunk1 = 21548294185382519046 := by
  rw [lastOn_eq_map, chunk1_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 2 pass `RingRow.check`. -/
theorem chunk2_check : chunk2.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 2. -/
theorem chunk2_values : chunk2.map RingRow.invariant = [21549709730812152564] := by
  decide +kernel

/-- The invariant increases along chunk 2 from 21548294185382519046. -/
theorem chunk2_ascending : ascendingOn RingRow.invariant 21548294185382519046 chunk2 = true := by
  rw [ascendingOn_eq_map, chunk2_values]
  decide

/-- The invariant of the last row of chunk 2. -/
theorem chunk2_last : lastOn RingRow.invariant 21548294185382519046 chunk2 = 21549709730812152564 := by
  rw [lastOn_eq_map, chunk2_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 3 pass `RingRow.check`. -/
theorem chunk3_check : chunk3.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 3. -/
theorem chunk3_values : chunk3.map RingRow.invariant = [21635163761745323056] := by
  decide +kernel

/-- The invariant increases along chunk 3 from 21549709730812152564. -/
theorem chunk3_ascending : ascendingOn RingRow.invariant 21549709730812152564 chunk3 = true := by
  rw [ascendingOn_eq_map, chunk3_values]
  decide

/-- The invariant of the last row of chunk 3. -/
theorem chunk3_last : lastOn RingRow.invariant 21549709730812152564 chunk3 = 21635163761745323056 := by
  rw [lastOn_eq_map, chunk3_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 4 pass `RingRow.check`. -/
theorem chunk4_check : chunk4.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 4. -/
theorem chunk4_values : chunk4.map RingRow.invariant = [21709232586826203600] := by
  decide +kernel

/-- The invariant increases along chunk 4 from 21635163761745323056. -/
theorem chunk4_ascending : ascendingOn RingRow.invariant 21635163761745323056 chunk4 = true := by
  rw [ascendingOn_eq_map, chunk4_values]
  decide

/-- The invariant of the last row of chunk 4. -/
theorem chunk4_last : lastOn RingRow.invariant 21635163761745323056 chunk4 = 21709232586826203600 := by
  rw [lastOn_eq_map, chunk4_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 5 pass `RingRow.check`. -/
theorem chunk5_check : chunk5.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 5. -/
theorem chunk5_values : chunk5.map RingRow.invariant = [21712479455514834477] := by
  decide +kernel

/-- The invariant increases along chunk 5 from 21709232586826203600. -/
theorem chunk5_ascending : ascendingOn RingRow.invariant 21709232586826203600 chunk5 = true := by
  rw [ascendingOn_eq_map, chunk5_values]
  decide

/-- The invariant of the last row of chunk 5. -/
theorem chunk5_last : lastOn RingRow.invariant 21709232586826203600 chunk5 = 21712479455514834477 := by
  rw [lastOn_eq_map, chunk5_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 6 pass `RingRow.check`. -/
theorem chunk6_check : chunk6.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 6. -/
theorem chunk6_values : chunk6.map RingRow.invariant = [21761147269017984752] := by
  decide +kernel

/-- The invariant increases along chunk 6 from 21712479455514834477. -/
theorem chunk6_ascending : ascendingOn RingRow.invariant 21712479455514834477 chunk6 = true := by
  rw [ascendingOn_eq_map, chunk6_values]
  decide

/-- The invariant of the last row of chunk 6. -/
theorem chunk6_last : lastOn RingRow.invariant 21712479455514834477 chunk6 = 21761147269017984752 := by
  rw [lastOn_eq_map, chunk6_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 7 pass `RingRow.check`. -/
theorem chunk7_check : chunk7.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 7. -/
theorem chunk7_values : chunk7.map RingRow.invariant = [21887249461707605008] := by
  decide +kernel

/-- The invariant increases along chunk 7 from 21761147269017984752. -/
theorem chunk7_ascending : ascendingOn RingRow.invariant 21761147269017984752 chunk7 = true := by
  rw [ascendingOn_eq_map, chunk7_values]
  decide

/-- The invariant of the last row of chunk 7. -/
theorem chunk7_last : lastOn RingRow.invariant 21761147269017984752 chunk7 = 21887249461707605008 := by
  rw [lastOn_eq_map, chunk7_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 8 pass `RingRow.check`. -/
theorem chunk8_check : chunk8.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 8. -/
theorem chunk8_values : chunk8.map RingRow.invariant = [22020768463575460112] := by
  decide +kernel

/-- The invariant increases along chunk 8 from 21887249461707605008. -/
theorem chunk8_ascending : ascendingOn RingRow.invariant 21887249461707605008 chunk8 = true := by
  rw [ascendingOn_eq_map, chunk8_values]
  decide

/-- The invariant of the last row of chunk 8. -/
theorem chunk8_last : lastOn RingRow.invariant 21887249461707605008 chunk8 = 22020768463575460112 := by
  rw [lastOn_eq_map, chunk8_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 9 pass `RingRow.check`. -/
theorem chunk9_check : chunk9.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 9. -/
theorem chunk9_values : chunk9.map RingRow.invariant = [22270430070098660923] := by
  decide +kernel

/-- The invariant increases along chunk 9 from 22020768463575460112. -/
theorem chunk9_ascending : ascendingOn RingRow.invariant 22020768463575460112 chunk9 = true := by
  rw [ascendingOn_eq_map, chunk9_values]
  decide

/-- The invariant of the last row of chunk 9. -/
theorem chunk9_last : lastOn RingRow.invariant 22020768463575460112 chunk9 = 22270430070098660923 := by
  rw [lastOn_eq_map, chunk9_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 10 pass `RingRow.check`. -/
theorem chunk10_check : chunk10.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 10. -/
theorem chunk10_values : chunk10.map RingRow.invariant = [22359140628707692027] := by
  decide +kernel

/-- The invariant increases along chunk 10 from 22270430070098660923. -/
theorem chunk10_ascending : ascendingOn RingRow.invariant 22270430070098660923 chunk10 = true := by
  rw [ascendingOn_eq_map, chunk10_values]
  decide

/-- The invariant of the last row of chunk 10. -/
theorem chunk10_last : lastOn RingRow.invariant 22270430070098660923 chunk10 = 22359140628707692027 := by
  rw [lastOn_eq_map, chunk10_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 11 pass `RingRow.check`. -/
theorem chunk11_check : chunk11.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 11. -/
theorem chunk11_values : chunk11.map RingRow.invariant = [22379255306417097648] := by
  decide +kernel

/-- The invariant increases along chunk 11 from 22359140628707692027. -/
theorem chunk11_ascending : ascendingOn RingRow.invariant 22359140628707692027 chunk11 = true := by
  rw [ascendingOn_eq_map, chunk11_values]
  decide

/-- The invariant of the last row of chunk 11. -/
theorem chunk11_last : lastOn RingRow.invariant 22359140628707692027 chunk11 = 22379255306417097648 := by
  rw [lastOn_eq_map, chunk11_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 12 pass `RingRow.check`. -/
theorem chunk12_check : chunk12.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 12. -/
theorem chunk12_values : chunk12.map RingRow.invariant = [22418188113342243387] := by
  decide +kernel

/-- The invariant increases along chunk 12 from 22379255306417097648. -/
theorem chunk12_ascending : ascendingOn RingRow.invariant 22379255306417097648 chunk12 = true := by
  rw [ascendingOn_eq_map, chunk12_values]
  decide

/-- The invariant of the last row of chunk 12. -/
theorem chunk12_last : lastOn RingRow.invariant 22379255306417097648 chunk12 = 22418188113342243387 := by
  rw [lastOn_eq_map, chunk12_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 13 pass `RingRow.check`. -/
theorem chunk13_check : chunk13.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 13. -/
theorem chunk13_values : chunk13.map RingRow.invariant = [22445897639563586902] := by
  decide +kernel

/-- The invariant increases along chunk 13 from 22418188113342243387. -/
theorem chunk13_ascending : ascendingOn RingRow.invariant 22418188113342243387 chunk13 = true := by
  rw [ascendingOn_eq_map, chunk13_values]
  decide

/-- The invariant of the last row of chunk 13. -/
theorem chunk13_last : lastOn RingRow.invariant 22418188113342243387 chunk13 = 22445897639563586902 := by
  rw [lastOn_eq_map, chunk13_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 14 pass `RingRow.check`. -/
theorem chunk14_check : chunk14.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 14. -/
theorem chunk14_values : chunk14.map RingRow.invariant = [22475770202063358812] := by
  decide +kernel

/-- The invariant increases along chunk 14 from 22445897639563586902. -/
theorem chunk14_ascending : ascendingOn RingRow.invariant 22445897639563586902 chunk14 = true := by
  rw [ascendingOn_eq_map, chunk14_values]
  decide

/-- The invariant of the last row of chunk 14. -/
theorem chunk14_last : lastOn RingRow.invariant 22445897639563586902 chunk14 = 22475770202063358812 := by
  rw [lastOn_eq_map, chunk14_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 15 pass `RingRow.check`. -/
theorem chunk15_check : chunk15.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 15. -/
theorem chunk15_values : chunk15.map RingRow.invariant = [22660121676792989040] := by
  decide +kernel

/-- The invariant increases along chunk 15 from 22475770202063358812. -/
theorem chunk15_ascending : ascendingOn RingRow.invariant 22475770202063358812 chunk15 = true := by
  rw [ascendingOn_eq_map, chunk15_values]
  decide

/-- The invariant of the last row of chunk 15. -/
theorem chunk15_last : lastOn RingRow.invariant 22475770202063358812 chunk15 = 22660121676792989040 := by
  rw [lastOn_eq_map, chunk15_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 16 pass `RingRow.check`. -/
theorem chunk16_check : chunk16.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 16. -/
theorem chunk16_values : chunk16.map RingRow.invariant = [22747213578495795544] := by
  decide +kernel

/-- The invariant increases along chunk 16 from 22660121676792989040. -/
theorem chunk16_ascending : ascendingOn RingRow.invariant 22660121676792989040 chunk16 = true := by
  rw [ascendingOn_eq_map, chunk16_values]
  decide

/-- The invariant of the last row of chunk 16. -/
theorem chunk16_last : lastOn RingRow.invariant 22660121676792989040 chunk16 = 22747213578495795544 := by
  rw [lastOn_eq_map, chunk16_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 17 pass `RingRow.check`. -/
theorem chunk17_check : chunk17.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 17. -/
theorem chunk17_values : chunk17.map RingRow.invariant = [22759231200474794064] := by
  decide +kernel

/-- The invariant increases along chunk 17 from 22747213578495795544. -/
theorem chunk17_ascending : ascendingOn RingRow.invariant 22747213578495795544 chunk17 = true := by
  rw [ascendingOn_eq_map, chunk17_values]
  decide

/-- The invariant of the last row of chunk 17. -/
theorem chunk17_last : lastOn RingRow.invariant 22747213578495795544 chunk17 = 22759231200474794064 := by
  rw [lastOn_eq_map, chunk17_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 18 pass `RingRow.check`. -/
theorem chunk18_check : chunk18.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 18. -/
theorem chunk18_values : chunk18.map RingRow.invariant = [22940293923699976592] := by
  decide +kernel

/-- The invariant increases along chunk 18 from 22759231200474794064. -/
theorem chunk18_ascending : ascendingOn RingRow.invariant 22759231200474794064 chunk18 = true := by
  rw [ascendingOn_eq_map, chunk18_values]
  decide

/-- The invariant of the last row of chunk 18. -/
theorem chunk18_last : lastOn RingRow.invariant 22759231200474794064 chunk18 = 22940293923699976592 := by
  rw [lastOn_eq_map, chunk18_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 19 pass `RingRow.check`. -/
theorem chunk19_check : chunk19.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 19. -/
theorem chunk19_values : chunk19.map RingRow.invariant = [23526357630796003576] := by
  decide +kernel

/-- The invariant increases along chunk 19 from 22940293923699976592. -/
theorem chunk19_ascending : ascendingOn RingRow.invariant 22940293923699976592 chunk19 = true := by
  rw [ascendingOn_eq_map, chunk19_values]
  decide

/-- The invariant of the last row of chunk 19. -/
theorem chunk19_last : lastOn RingRow.invariant 22940293923699976592 chunk19 = 23526357630796003576 := by
  rw [lastOn_eq_map, chunk19_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 20 pass `RingRow.check`. -/
theorem chunk20_check : chunk20.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 20. -/
theorem chunk20_values : chunk20.map RingRow.invariant = [23585117820324730569] := by
  decide +kernel

/-- The invariant increases along chunk 20 from 23526357630796003576. -/
theorem chunk20_ascending : ascendingOn RingRow.invariant 23526357630796003576 chunk20 = true := by
  rw [ascendingOn_eq_map, chunk20_values]
  decide

/-- The invariant of the last row of chunk 20. -/
theorem chunk20_last : lastOn RingRow.invariant 23526357630796003576 chunk20 = 23585117820324730569 := by
  rw [lastOn_eq_map, chunk20_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 21 pass `RingRow.check`. -/
theorem chunk21_check : chunk21.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 21. -/
theorem chunk21_values : chunk21.map RingRow.invariant = [23600344064045652148] := by
  decide +kernel

/-- The invariant increases along chunk 21 from 23585117820324730569. -/
theorem chunk21_ascending : ascendingOn RingRow.invariant 23585117820324730569 chunk21 = true := by
  rw [ascendingOn_eq_map, chunk21_values]
  decide

/-- The invariant of the last row of chunk 21. -/
theorem chunk21_last : lastOn RingRow.invariant 23585117820324730569 chunk21 = 23600344064045652148 := by
  rw [lastOn_eq_map, chunk21_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 22 pass `RingRow.check`. -/
theorem chunk22_check : chunk22.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 22. -/
theorem chunk22_values : chunk22.map RingRow.invariant = [23685795915204523960] := by
  decide +kernel

/-- The invariant increases along chunk 22 from 23600344064045652148. -/
theorem chunk22_ascending : ascendingOn RingRow.invariant 23600344064045652148 chunk22 = true := by
  rw [ascendingOn_eq_map, chunk22_values]
  decide

/-- The invariant of the last row of chunk 22. -/
theorem chunk22_last : lastOn RingRow.invariant 23600344064045652148 chunk22 = 23685795915204523960 := by
  rw [lastOn_eq_map, chunk22_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 23 pass `RingRow.check`. -/
theorem chunk23_check : chunk23.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 23. -/
theorem chunk23_values : chunk23.map RingRow.invariant = [23755743971835592923] := by
  decide +kernel

/-- The invariant increases along chunk 23 from 23685795915204523960. -/
theorem chunk23_ascending : ascendingOn RingRow.invariant 23685795915204523960 chunk23 = true := by
  rw [ascendingOn_eq_map, chunk23_values]
  decide

/-- The invariant of the last row of chunk 23. -/
theorem chunk23_last : lastOn RingRow.invariant 23685795915204523960 chunk23 = 23755743971835592923 := by
  rw [lastOn_eq_map, chunk23_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 24 pass `RingRow.check`. -/
theorem chunk24_check : chunk24.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 24. -/
theorem chunk24_values : chunk24.map RingRow.invariant = [23755743971835596379] := by
  decide +kernel

/-- The invariant increases along chunk 24 from 23755743971835592923. -/
theorem chunk24_ascending : ascendingOn RingRow.invariant 23755743971835592923 chunk24 = true := by
  rw [ascendingOn_eq_map, chunk24_values]
  decide

/-- The invariant of the last row of chunk 24. -/
theorem chunk24_last : lastOn RingRow.invariant 23755743971835592923 chunk24 = 23755743971835596379 := by
  rw [lastOn_eq_map, chunk24_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 25 pass `RingRow.check`. -/
theorem chunk25_check : chunk25.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 25. -/
theorem chunk25_values : chunk25.map RingRow.invariant = [23760993266930173369] := by
  decide +kernel

/-- The invariant increases along chunk 25 from 23755743971835596379. -/
theorem chunk25_ascending : ascendingOn RingRow.invariant 23755743971835596379 chunk25 = true := by
  rw [ascendingOn_eq_map, chunk25_values]
  decide

/-- The invariant of the last row of chunk 25. -/
theorem chunk25_last : lastOn RingRow.invariant 23755743971835596379 chunk25 = 23760993266930173369 := by
  rw [lastOn_eq_map, chunk25_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 26 pass `RingRow.check`. -/
theorem chunk26_check : chunk26.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 26. -/
theorem chunk26_values : chunk26.map RingRow.invariant = [24001864515095728728] := by
  decide +kernel

/-- The invariant increases along chunk 26 from 23760993266930173369. -/
theorem chunk26_ascending : ascendingOn RingRow.invariant 23760993266930173369 chunk26 = true := by
  rw [ascendingOn_eq_map, chunk26_values]
  decide

/-- The invariant of the last row of chunk 26. -/
theorem chunk26_last : lastOn RingRow.invariant 23760993266930173369 chunk26 = 24001864515095728728 := by
  rw [lastOn_eq_map, chunk26_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 27 pass `RingRow.check`. -/
theorem chunk27_check : chunk27.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 27. -/
theorem chunk27_values : chunk27.map RingRow.invariant = [24177625338083897168] := by
  decide +kernel

/-- The invariant increases along chunk 27 from 24001864515095728728. -/
theorem chunk27_ascending : ascendingOn RingRow.invariant 24001864515095728728 chunk27 = true := by
  rw [ascendingOn_eq_map, chunk27_values]
  decide

/-- The invariant of the last row of chunk 27. -/
theorem chunk27_last : lastOn RingRow.invariant 24001864515095728728 chunk27 = 24177625338083897168 := by
  rw [lastOn_eq_map, chunk27_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 28 pass `RingRow.check`. -/
theorem chunk28_check : chunk28.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 28. -/
theorem chunk28_values : chunk28.map RingRow.invariant = [24202896000030938461] := by
  decide +kernel

/-- The invariant increases along chunk 28 from 24177625338083897168. -/
theorem chunk28_ascending : ascendingOn RingRow.invariant 24177625338083897168 chunk28 = true := by
  rw [ascendingOn_eq_map, chunk28_values]
  decide

/-- The invariant of the last row of chunk 28. -/
theorem chunk28_last : lastOn RingRow.invariant 24177625338083897168 chunk28 = 24202896000030938461 := by
  rw [lastOn_eq_map, chunk28_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 29 pass `RingRow.check`. -/
theorem chunk29_check : chunk29.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 29. -/
theorem chunk29_values : chunk29.map RingRow.invariant = [24283772033867591896] := by
  decide +kernel

/-- The invariant increases along chunk 29 from 24202896000030938461. -/
theorem chunk29_ascending : ascendingOn RingRow.invariant 24202896000030938461 chunk29 = true := by
  rw [ascendingOn_eq_map, chunk29_values]
  decide

/-- The invariant of the last row of chunk 29. -/
theorem chunk29_last : lastOn RingRow.invariant 24202896000030938461 chunk29 = 24283772033867591896 := by
  rw [lastOn_eq_map, chunk29_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 30 pass `RingRow.check`. -/
theorem chunk30_check : chunk30.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 30. -/
theorem chunk30_values : chunk30.map RingRow.invariant = [24338541636856653707] := by
  decide +kernel

/-- The invariant increases along chunk 30 from 24283772033867591896. -/
theorem chunk30_ascending : ascendingOn RingRow.invariant 24283772033867591896 chunk30 = true := by
  rw [ascendingOn_eq_map, chunk30_values]
  decide

/-- The invariant of the last row of chunk 30. -/
theorem chunk30_last : lastOn RingRow.invariant 24283772033867591896 chunk30 = 24338541636856653707 := by
  rw [lastOn_eq_map, chunk30_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 31 pass `RingRow.check`. -/
theorem chunk31_check : chunk31.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 31. -/
theorem chunk31_values : chunk31.map RingRow.invariant = [24507254967316301832] := by
  decide +kernel

/-- The invariant increases along chunk 31 from 24338541636856653707. -/
theorem chunk31_ascending : ascendingOn RingRow.invariant 24338541636856653707 chunk31 = true := by
  rw [ascendingOn_eq_map, chunk31_values]
  decide

/-- The invariant of the last row of chunk 31. -/
theorem chunk31_last : lastOn RingRow.invariant 24338541636856653707 chunk31 = 24507254967316301832 := by
  rw [lastOn_eq_map, chunk31_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 32 pass `RingRow.check`. -/
theorem chunk32_check : chunk32.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 32. -/
theorem chunk32_values : chunk32.map RingRow.invariant = [24525703290786013132] := by
  decide +kernel

/-- The invariant increases along chunk 32 from 24507254967316301832. -/
theorem chunk32_ascending : ascendingOn RingRow.invariant 24507254967316301832 chunk32 = true := by
  rw [ascendingOn_eq_map, chunk32_values]
  decide

/-- The invariant of the last row of chunk 32. -/
theorem chunk32_last : lastOn RingRow.invariant 24507254967316301832 chunk32 = 24525703290786013132 := by
  rw [lastOn_eq_map, chunk32_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 33 pass `RingRow.check`. -/
theorem chunk33_check : chunk33.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 33. -/
theorem chunk33_values : chunk33.map RingRow.invariant = [24563265186805008676] := by
  decide +kernel

/-- The invariant increases along chunk 33 from 24525703290786013132. -/
theorem chunk33_ascending : ascendingOn RingRow.invariant 24525703290786013132 chunk33 = true := by
  rw [ascendingOn_eq_map, chunk33_values]
  decide

/-- The invariant of the last row of chunk 33. -/
theorem chunk33_last : lastOn RingRow.invariant 24525703290786013132 chunk33 = 24563265186805008676 := by
  rw [lastOn_eq_map, chunk33_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 34 pass `RingRow.check`. -/
theorem chunk34_check : chunk34.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 34. -/
theorem chunk34_values : chunk34.map RingRow.invariant = [24587018153106426992] := by
  decide +kernel

/-- The invariant increases along chunk 34 from 24563265186805008676. -/
theorem chunk34_ascending : ascendingOn RingRow.invariant 24563265186805008676 chunk34 = true := by
  rw [ascendingOn_eq_map, chunk34_values]
  decide

/-- The invariant of the last row of chunk 34. -/
theorem chunk34_last : lastOn RingRow.invariant 24563265186805008676 chunk34 = 24587018153106426992 := by
  rw [lastOn_eq_map, chunk34_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 35 pass `RingRow.check`. -/
theorem chunk35_check : chunk35.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 35. -/
theorem chunk35_values : chunk35.map RingRow.invariant = [24802229099173601755] := by
  decide +kernel

/-- The invariant increases along chunk 35 from 24587018153106426992. -/
theorem chunk35_ascending : ascendingOn RingRow.invariant 24587018153106426992 chunk35 = true := by
  rw [ascendingOn_eq_map, chunk35_values]
  decide

/-- The invariant of the last row of chunk 35. -/
theorem chunk35_last : lastOn RingRow.invariant 24587018153106426992 chunk35 = 24802229099173601755 := by
  rw [lastOn_eq_map, chunk35_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 36 pass `RingRow.check`. -/
theorem chunk36_check : chunk36.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 36. -/
theorem chunk36_values : chunk36.map RingRow.invariant = [24805542391140946344] := by
  decide +kernel

/-- The invariant increases along chunk 36 from 24802229099173601755. -/
theorem chunk36_ascending : ascendingOn RingRow.invariant 24802229099173601755 chunk36 = true := by
  rw [ascendingOn_eq_map, chunk36_values]
  decide

/-- The invariant of the last row of chunk 36. -/
theorem chunk36_last : lastOn RingRow.invariant 24802229099173601755 chunk36 = 24805542391140946344 := by
  rw [lastOn_eq_map, chunk36_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 37 pass `RingRow.check`. -/
theorem chunk37_check : chunk37.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 37. -/
theorem chunk37_values : chunk37.map RingRow.invariant = [24927922875378493278] := by
  decide +kernel

/-- The invariant increases along chunk 37 from 24805542391140946344. -/
theorem chunk37_ascending : ascendingOn RingRow.invariant 24805542391140946344 chunk37 = true := by
  rw [ascendingOn_eq_map, chunk37_values]
  decide

/-- The invariant of the last row of chunk 37. -/
theorem chunk37_last : lastOn RingRow.invariant 24805542391140946344 chunk37 = 24927922875378493278 := by
  rw [lastOn_eq_map, chunk37_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 38 pass `RingRow.check`. -/
theorem chunk38_check : chunk38.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 38. -/
theorem chunk38_values : chunk38.map RingRow.invariant = [25336955283250833432] := by
  decide +kernel

/-- The invariant increases along chunk 38 from 24927922875378493278. -/
theorem chunk38_ascending : ascendingOn RingRow.invariant 24927922875378493278 chunk38 = true := by
  rw [ascendingOn_eq_map, chunk38_values]
  decide

/-- The invariant of the last row of chunk 38. -/
theorem chunk38_last : lastOn RingRow.invariant 24927922875378493278 chunk38 = 25336955283250833432 := by
  rw [lastOn_eq_map, chunk38_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 39 pass `RingRow.check`. -/
theorem chunk39_check : chunk39.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 39. -/
theorem chunk39_values : chunk39.map RingRow.invariant = [25346989540394460848] := by
  decide +kernel

/-- The invariant increases along chunk 39 from 25336955283250833432. -/
theorem chunk39_ascending : ascendingOn RingRow.invariant 25336955283250833432 chunk39 = true := by
  rw [ascendingOn_eq_map, chunk39_values]
  decide

/-- The invariant of the last row of chunk 39. -/
theorem chunk39_last : lastOn RingRow.invariant 25336955283250833432 chunk39 = 25346989540394460848 := by
  rw [lastOn_eq_map, chunk39_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 40 pass `RingRow.check`. -/
theorem chunk40_check : chunk40.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 40. -/
theorem chunk40_values : chunk40.map RingRow.invariant = [25680315969567312648] := by
  decide +kernel

/-- The invariant increases along chunk 40 from 25346989540394460848. -/
theorem chunk40_ascending : ascendingOn RingRow.invariant 25346989540394460848 chunk40 = true := by
  rw [ascendingOn_eq_map, chunk40_values]
  decide

/-- The invariant of the last row of chunk 40. -/
theorem chunk40_last : lastOn RingRow.invariant 25346989540394460848 chunk40 = 25680315969567312648 := by
  rw [lastOn_eq_map, chunk40_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 41 pass `RingRow.check`. -/
theorem chunk41_check : chunk41.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 41. -/
theorem chunk41_values : chunk41.map RingRow.invariant = [25765106444941560944] := by
  decide +kernel

/-- The invariant increases along chunk 41 from 25680315969567312648. -/
theorem chunk41_ascending : ascendingOn RingRow.invariant 25680315969567312648 chunk41 = true := by
  rw [ascendingOn_eq_map, chunk41_values]
  decide

/-- The invariant of the last row of chunk 41. -/
theorem chunk41_last : lastOn RingRow.invariant 25680315969567312648 chunk41 = 25765106444941560944 := by
  rw [lastOn_eq_map, chunk41_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 42 pass `RingRow.check`. -/
theorem chunk42_check : chunk42.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 42. -/
theorem chunk42_values : chunk42.map RingRow.invariant = [25868771206266032912] := by
  decide +kernel

/-- The invariant increases along chunk 42 from 25765106444941560944. -/
theorem chunk42_ascending : ascendingOn RingRow.invariant 25765106444941560944 chunk42 = true := by
  rw [ascendingOn_eq_map, chunk42_values]
  decide

/-- The invariant of the last row of chunk 42. -/
theorem chunk42_last : lastOn RingRow.invariant 25765106444941560944 chunk42 = 25868771206266032912 := by
  rw [lastOn_eq_map, chunk42_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 43 pass `RingRow.check`. -/
theorem chunk43_check : chunk43.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 43. -/
theorem chunk43_values : chunk43.map RingRow.invariant = [25953007922605700688] := by
  decide +kernel

/-- The invariant increases along chunk 43 from 25868771206266032912. -/
theorem chunk43_ascending : ascendingOn RingRow.invariant 25868771206266032912 chunk43 = true := by
  rw [ascendingOn_eq_map, chunk43_values]
  decide

/-- The invariant of the last row of chunk 43. -/
theorem chunk43_last : lastOn RingRow.invariant 25868771206266032912 chunk43 = 25953007922605700688 := by
  rw [lastOn_eq_map, chunk43_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 44 pass `RingRow.check`. -/
theorem chunk44_check : chunk44.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 44. -/
theorem chunk44_values : chunk44.map RingRow.invariant = [25969303359830789272] := by
  decide +kernel

/-- The invariant increases along chunk 44 from 25953007922605700688. -/
theorem chunk44_ascending : ascendingOn RingRow.invariant 25953007922605700688 chunk44 = true := by
  rw [ascendingOn_eq_map, chunk44_values]
  decide

/-- The invariant of the last row of chunk 44. -/
theorem chunk44_last : lastOn RingRow.invariant 25953007922605700688 chunk44 = 25969303359830789272 := by
  rw [lastOn_eq_map, chunk44_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 45 pass `RingRow.check`. -/
theorem chunk45_check : chunk45.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 45. -/
theorem chunk45_values : chunk45.map RingRow.invariant = [25978074763989620040] := by
  decide +kernel

/-- The invariant increases along chunk 45 from 25969303359830789272. -/
theorem chunk45_ascending : ascendingOn RingRow.invariant 25969303359830789272 chunk45 = true := by
  rw [ascendingOn_eq_map, chunk45_values]
  decide

/-- The invariant of the last row of chunk 45. -/
theorem chunk45_last : lastOn RingRow.invariant 25969303359830789272 chunk45 = 25978074763989620040 := by
  rw [lastOn_eq_map, chunk45_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 46 pass `RingRow.check`. -/
theorem chunk46_check : chunk46.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 46. -/
theorem chunk46_values : chunk46.map RingRow.invariant = [25982157506504232528] := by
  decide +kernel

/-- The invariant increases along chunk 46 from 25978074763989620040. -/
theorem chunk46_ascending : ascendingOn RingRow.invariant 25978074763989620040 chunk46 = true := by
  rw [ascendingOn_eq_map, chunk46_values]
  decide

/-- The invariant of the last row of chunk 46. -/
theorem chunk46_last : lastOn RingRow.invariant 25978074763989620040 chunk46 = 25982157506504232528 := by
  rw [lastOn_eq_map, chunk46_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 47 pass `RingRow.check`. -/
theorem chunk47_check : chunk47.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 47. -/
theorem chunk47_values : chunk47.map RingRow.invariant = [25990833030847784388] := by
  decide +kernel

/-- The invariant increases along chunk 47 from 25982157506504232528. -/
theorem chunk47_ascending : ascendingOn RingRow.invariant 25982157506504232528 chunk47 = true := by
  rw [ascendingOn_eq_map, chunk47_values]
  decide

/-- The invariant of the last row of chunk 47. -/
theorem chunk47_last : lastOn RingRow.invariant 25982157506504232528 chunk47 = 25990833030847784388 := by
  rw [lastOn_eq_map, chunk47_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 48 pass `RingRow.check`. -/
theorem chunk48_check : chunk48.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 48. -/
theorem chunk48_values : chunk48.map RingRow.invariant = [26044864524443608624] := by
  decide +kernel

/-- The invariant increases along chunk 48 from 25990833030847784388. -/
theorem chunk48_ascending : ascendingOn RingRow.invariant 25990833030847784388 chunk48 = true := by
  rw [ascendingOn_eq_map, chunk48_values]
  decide

/-- The invariant of the last row of chunk 48. -/
theorem chunk48_last : lastOn RingRow.invariant 25990833030847784388 chunk48 = 26044864524443608624 := by
  rw [lastOn_eq_map, chunk48_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 49 pass `RingRow.check`. -/
theorem chunk49_check : chunk49.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 49. -/
theorem chunk49_values : chunk49.map RingRow.invariant = [26050632882444891504] := by
  decide +kernel

/-- The invariant increases along chunk 49 from 26044864524443608624. -/
theorem chunk49_ascending : ascendingOn RingRow.invariant 26044864524443608624 chunk49 = true := by
  rw [ascendingOn_eq_map, chunk49_values]
  decide

/-- The invariant of the last row of chunk 49. -/
theorem chunk49_last : lastOn RingRow.invariant 26044864524443608624 chunk49 = 26050632882444891504 := by
  rw [lastOn_eq_map, chunk49_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 50 pass `RingRow.check`. -/
theorem chunk50_check : chunk50.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 50. -/
theorem chunk50_values : chunk50.map RingRow.invariant = [26092895856631680560] := by
  decide +kernel

/-- The invariant increases along chunk 50 from 26050632882444891504. -/
theorem chunk50_ascending : ascendingOn RingRow.invariant 26050632882444891504 chunk50 = true := by
  rw [ascendingOn_eq_map, chunk50_values]
  decide

/-- The invariant of the last row of chunk 50. -/
theorem chunk50_last : lastOn RingRow.invariant 26050632882444891504 chunk50 = 26092895856631680560 := by
  rw [lastOn_eq_map, chunk50_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 51 pass `RingRow.check`. -/
theorem chunk51_check : chunk51.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 51. -/
theorem chunk51_values : chunk51.map RingRow.invariant = [26224835776543554232] := by
  decide +kernel

/-- The invariant increases along chunk 51 from 26092895856631680560. -/
theorem chunk51_ascending : ascendingOn RingRow.invariant 26092895856631680560 chunk51 = true := by
  rw [ascendingOn_eq_map, chunk51_values]
  decide

/-- The invariant of the last row of chunk 51. -/
theorem chunk51_last : lastOn RingRow.invariant 26092895856631680560 chunk51 = 26224835776543554232 := by
  rw [lastOn_eq_map, chunk51_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 52 pass `RingRow.check`. -/
theorem chunk52_check : chunk52.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 52. -/
theorem chunk52_values : chunk52.map RingRow.invariant = [26250179251549535771] := by
  decide +kernel

/-- The invariant increases along chunk 52 from 26224835776543554232. -/
theorem chunk52_ascending : ascendingOn RingRow.invariant 26224835776543554232 chunk52 = true := by
  rw [ascendingOn_eq_map, chunk52_values]
  decide

/-- The invariant of the last row of chunk 52. -/
theorem chunk52_last : lastOn RingRow.invariant 26224835776543554232 chunk52 = 26250179251549535771 := by
  rw [lastOn_eq_map, chunk52_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 53 pass `RingRow.check`. -/
theorem chunk53_check : chunk53.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 53. -/
theorem chunk53_values : chunk53.map RingRow.invariant = [26426711877072215707] := by
  decide +kernel

/-- The invariant increases along chunk 53 from 26250179251549535771. -/
theorem chunk53_ascending : ascendingOn RingRow.invariant 26250179251549535771 chunk53 = true := by
  rw [ascendingOn_eq_map, chunk53_values]
  decide

/-- The invariant of the last row of chunk 53. -/
theorem chunk53_last : lastOn RingRow.invariant 26250179251549535771 chunk53 = 26426711877072215707 := by
  rw [lastOn_eq_map, chunk53_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 54 pass `RingRow.check`. -/
theorem chunk54_check : chunk54.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 54. -/
theorem chunk54_values : chunk54.map RingRow.invariant = [26741271820366564592] := by
  decide +kernel

/-- The invariant increases along chunk 54 from 26426711877072215707. -/
theorem chunk54_ascending : ascendingOn RingRow.invariant 26426711877072215707 chunk54 = true := by
  rw [ascendingOn_eq_map, chunk54_values]
  decide

/-- The invariant of the last row of chunk 54. -/
theorem chunk54_last : lastOn RingRow.invariant 26426711877072215707 chunk54 = 26741271820366564592 := by
  rw [lastOn_eq_map, chunk54_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 55 pass `RingRow.check`. -/
theorem chunk55_check : chunk55.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 55. -/
theorem chunk55_values : chunk55.map RingRow.invariant = [26788345978613462412] := by
  decide +kernel

/-- The invariant increases along chunk 55 from 26741271820366564592. -/
theorem chunk55_ascending : ascendingOn RingRow.invariant 26741271820366564592 chunk55 = true := by
  rw [ascendingOn_eq_map, chunk55_values]
  decide

/-- The invariant of the last row of chunk 55. -/
theorem chunk55_last : lastOn RingRow.invariant 26741271820366564592 chunk55 = 26788345978613462412 := by
  rw [lastOn_eq_map, chunk55_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 56 pass `RingRow.check`. -/
theorem chunk56_check : chunk56.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 56. -/
theorem chunk56_values : chunk56.map RingRow.invariant = [26885759276737239408] := by
  decide +kernel

/-- The invariant increases along chunk 56 from 26788345978613462412. -/
theorem chunk56_ascending : ascendingOn RingRow.invariant 26788345978613462412 chunk56 = true := by
  rw [ascendingOn_eq_map, chunk56_values]
  decide

/-- The invariant of the last row of chunk 56. -/
theorem chunk56_last : lastOn RingRow.invariant 26788345978613462412 chunk56 = 26885759276737239408 := by
  rw [lastOn_eq_map, chunk56_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 57 pass `RingRow.check`. -/
theorem chunk57_check : chunk57.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 57. -/
theorem chunk57_values : chunk57.map RingRow.invariant = [26890753566623187824] := by
  decide +kernel

/-- The invariant increases along chunk 57 from 26885759276737239408. -/
theorem chunk57_ascending : ascendingOn RingRow.invariant 26885759276737239408 chunk57 = true := by
  rw [ascendingOn_eq_map, chunk57_values]
  decide

/-- The invariant of the last row of chunk 57. -/
theorem chunk57_last : lastOn RingRow.invariant 26885759276737239408 chunk57 = 26890753566623187824 := by
  rw [lastOn_eq_map, chunk57_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 58 pass `RingRow.check`. -/
theorem chunk58_check : chunk58.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 58. -/
theorem chunk58_values : chunk58.map RingRow.invariant = [26891597991552402288] := by
  decide +kernel

/-- The invariant increases along chunk 58 from 26890753566623187824. -/
theorem chunk58_ascending : ascendingOn RingRow.invariant 26890753566623187824 chunk58 = true := by
  rw [ascendingOn_eq_map, chunk58_values]
  decide

/-- The invariant of the last row of chunk 58. -/
theorem chunk58_last : lastOn RingRow.invariant 26890753566623187824 chunk58 = 26891597991552402288 := by
  rw [lastOn_eq_map, chunk58_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 59 pass `RingRow.check`. -/
theorem chunk59_check : chunk59.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 59. -/
theorem chunk59_values : chunk59.map RingRow.invariant = [27112602982103516656] := by
  decide +kernel

/-- The invariant increases along chunk 59 from 26891597991552402288. -/
theorem chunk59_ascending : ascendingOn RingRow.invariant 26891597991552402288 chunk59 = true := by
  rw [ascendingOn_eq_map, chunk59_values]
  decide

/-- The invariant of the last row of chunk 59. -/
theorem chunk59_last : lastOn RingRow.invariant 26891597991552402288 chunk59 = 27112602982103516656 := by
  rw [lastOn_eq_map, chunk59_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 60 pass `RingRow.check`. -/
theorem chunk60_check : chunk60.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 60. -/
theorem chunk60_values : chunk60.map RingRow.invariant = [27148449275797707664] := by
  decide +kernel

/-- The invariant increases along chunk 60 from 27112602982103516656. -/
theorem chunk60_ascending : ascendingOn RingRow.invariant 27112602982103516656 chunk60 = true := by
  rw [ascendingOn_eq_map, chunk60_values]
  decide

/-- The invariant of the last row of chunk 60. -/
theorem chunk60_last : lastOn RingRow.invariant 27112602982103516656 chunk60 = 27148449275797707664 := by
  rw [lastOn_eq_map, chunk60_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 61 pass `RingRow.check`. -/
theorem chunk61_check : chunk61.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 61. -/
theorem chunk61_values : chunk61.map RingRow.invariant = [27194049661188496440] := by
  decide +kernel

/-- The invariant increases along chunk 61 from 27148449275797707664. -/
theorem chunk61_ascending : ascendingOn RingRow.invariant 27148449275797707664 chunk61 = true := by
  rw [ascendingOn_eq_map, chunk61_values]
  decide

/-- The invariant of the last row of chunk 61. -/
theorem chunk61_last : lastOn RingRow.invariant 27148449275797707664 chunk61 = 27194049661188496440 := by
  rw [lastOn_eq_map, chunk61_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 62 pass `RingRow.check`. -/
theorem chunk62_check : chunk62.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 62. -/
theorem chunk62_values : chunk62.map RingRow.invariant = [27386131767209106010] := by
  decide +kernel

/-- The invariant increases along chunk 62 from 27194049661188496440. -/
theorem chunk62_ascending : ascendingOn RingRow.invariant 27194049661188496440 chunk62 = true := by
  rw [ascendingOn_eq_map, chunk62_values]
  decide

/-- The invariant of the last row of chunk 62. -/
theorem chunk62_last : lastOn RingRow.invariant 27194049661188496440 chunk62 = 27386131767209106010 := by
  rw [lastOn_eq_map, chunk62_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 63 pass `RingRow.check`. -/
theorem chunk63_check : chunk63.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 63. -/
theorem chunk63_values : chunk63.map RingRow.invariant = [27425788798350412429] := by
  decide +kernel

/-- The invariant increases along chunk 63 from 27386131767209106010. -/
theorem chunk63_ascending : ascendingOn RingRow.invariant 27386131767209106010 chunk63 = true := by
  rw [ascendingOn_eq_map, chunk63_values]
  decide

/-- The invariant of the last row of chunk 63. -/
theorem chunk63_last : lastOn RingRow.invariant 27386131767209106010 chunk63 = 27425788798350412429 := by
  rw [lastOn_eq_map, chunk63_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 64 pass `RingRow.check`. -/
theorem chunk64_check : chunk64.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 64. -/
theorem chunk64_values : chunk64.map RingRow.invariant = [27489515678215944080] := by
  decide +kernel

/-- The invariant increases along chunk 64 from 27425788798350412429. -/
theorem chunk64_ascending : ascendingOn RingRow.invariant 27425788798350412429 chunk64 = true := by
  rw [ascendingOn_eq_map, chunk64_values]
  decide

/-- The invariant of the last row of chunk 64. -/
theorem chunk64_last : lastOn RingRow.invariant 27425788798350412429 chunk64 = 27489515678215944080 := by
  rw [lastOn_eq_map, chunk64_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 65 pass `RingRow.check`. -/
theorem chunk65_check : chunk65.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 65. -/
theorem chunk65_values : chunk65.map RingRow.invariant = [27508580197496631376] := by
  decide +kernel

/-- The invariant increases along chunk 65 from 27489515678215944080. -/
theorem chunk65_ascending : ascendingOn RingRow.invariant 27489515678215944080 chunk65 = true := by
  rw [ascendingOn_eq_map, chunk65_values]
  decide

/-- The invariant of the last row of chunk 65. -/
theorem chunk65_last : lastOn RingRow.invariant 27489515678215944080 chunk65 = 27508580197496631376 := by
  rw [lastOn_eq_map, chunk65_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 66 pass `RingRow.check`. -/
theorem chunk66_check : chunk66.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 66. -/
theorem chunk66_values : chunk66.map RingRow.invariant = [27588469509251724016] := by
  decide +kernel

/-- The invariant increases along chunk 66 from 27508580197496631376. -/
theorem chunk66_ascending : ascendingOn RingRow.invariant 27508580197496631376 chunk66 = true := by
  rw [ascendingOn_eq_map, chunk66_values]
  decide

/-- The invariant of the last row of chunk 66. -/
theorem chunk66_last : lastOn RingRow.invariant 27508580197496631376 chunk66 = 27588469509251724016 := by
  rw [lastOn_eq_map, chunk66_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 67 pass `RingRow.check`. -/
theorem chunk67_check : chunk67.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 67. -/
theorem chunk67_values : chunk67.map RingRow.invariant = [27650987866787764565] := by
  decide +kernel

/-- The invariant increases along chunk 67 from 27588469509251724016. -/
theorem chunk67_ascending : ascendingOn RingRow.invariant 27588469509251724016 chunk67 = true := by
  rw [ascendingOn_eq_map, chunk67_values]
  decide

/-- The invariant of the last row of chunk 67. -/
theorem chunk67_last : lastOn RingRow.invariant 27588469509251724016 chunk67 = 27650987866787764565 := by
  rw [lastOn_eq_map, chunk67_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 68 pass `RingRow.check`. -/
theorem chunk68_check : chunk68.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 68. -/
theorem chunk68_values : chunk68.map RingRow.invariant = [27779193983437163288] := by
  decide +kernel

/-- The invariant increases along chunk 68 from 27650987866787764565. -/
theorem chunk68_ascending : ascendingOn RingRow.invariant 27650987866787764565 chunk68 = true := by
  rw [ascendingOn_eq_map, chunk68_values]
  decide

/-- The invariant of the last row of chunk 68. -/
theorem chunk68_last : lastOn RingRow.invariant 27650987866787764565 chunk68 = 27779193983437163288 := by
  rw [lastOn_eq_map, chunk68_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 69 pass `RingRow.check`. -/
theorem chunk69_check : chunk69.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 69. -/
theorem chunk69_values : chunk69.map RingRow.invariant = [27823541538712380080] := by
  decide +kernel

/-- The invariant increases along chunk 69 from 27779193983437163288. -/
theorem chunk69_ascending : ascendingOn RingRow.invariant 27779193983437163288 chunk69 = true := by
  rw [ascendingOn_eq_map, chunk69_values]
  decide

/-- The invariant of the last row of chunk 69. -/
theorem chunk69_last : lastOn RingRow.invariant 27779193983437163288 chunk69 = 27823541538712380080 := by
  rw [lastOn_eq_map, chunk69_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 70 pass `RingRow.check`. -/
theorem chunk70_check : chunk70.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 70. -/
theorem chunk70_values : chunk70.map RingRow.invariant = [27957302062737696016] := by
  decide +kernel

/-- The invariant increases along chunk 70 from 27823541538712380080. -/
theorem chunk70_ascending : ascendingOn RingRow.invariant 27823541538712380080 chunk70 = true := by
  rw [ascendingOn_eq_map, chunk70_values]
  decide

/-- The invariant of the last row of chunk 70. -/
theorem chunk70_last : lastOn RingRow.invariant 27823541538712380080 chunk70 = 27957302062737696016 := by
  rw [lastOn_eq_map, chunk70_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 71 pass `RingRow.check`. -/
theorem chunk71_check : chunk71.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 71. -/
theorem chunk71_values : chunk71.map RingRow.invariant = [27997721070809371248] := by
  decide +kernel

/-- The invariant increases along chunk 71 from 27957302062737696016. -/
theorem chunk71_ascending : ascendingOn RingRow.invariant 27957302062737696016 chunk71 = true := by
  rw [ascendingOn_eq_map, chunk71_values]
  decide

/-- The invariant of the last row of chunk 71. -/
theorem chunk71_last : lastOn RingRow.invariant 27957302062737696016 chunk71 = 27997721070809371248 := by
  rw [lastOn_eq_map, chunk71_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 72 pass `RingRow.check`. -/
theorem chunk72_check : chunk72.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 72. -/
theorem chunk72_values : chunk72.map RingRow.invariant = [28241136234321789595] := by
  decide +kernel

/-- The invariant increases along chunk 72 from 27997721070809371248. -/
theorem chunk72_ascending : ascendingOn RingRow.invariant 27997721070809371248 chunk72 = true := by
  rw [ascendingOn_eq_map, chunk72_values]
  decide

/-- The invariant of the last row of chunk 72. -/
theorem chunk72_last : lastOn RingRow.invariant 27997721070809371248 chunk72 = 28241136234321789595 := by
  rw [lastOn_eq_map, chunk72_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 73 pass `RingRow.check`. -/
theorem chunk73_check : chunk73.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 73. -/
theorem chunk73_values : chunk73.map RingRow.invariant = [28315494953035376240] := by
  decide +kernel

/-- The invariant increases along chunk 73 from 28241136234321789595. -/
theorem chunk73_ascending : ascendingOn RingRow.invariant 28241136234321789595 chunk73 = true := by
  rw [ascendingOn_eq_map, chunk73_values]
  decide

/-- The invariant of the last row of chunk 73. -/
theorem chunk73_last : lastOn RingRow.invariant 28241136234321789595 chunk73 = 28315494953035376240 := by
  rw [lastOn_eq_map, chunk73_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 74 pass `RingRow.check`. -/
theorem chunk74_check : chunk74.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 74. -/
theorem chunk74_values : chunk74.map RingRow.invariant = [28558835004461846672] := by
  decide +kernel

/-- The invariant increases along chunk 74 from 28315494953035376240. -/
theorem chunk74_ascending : ascendingOn RingRow.invariant 28315494953035376240 chunk74 = true := by
  rw [ascendingOn_eq_map, chunk74_values]
  decide

/-- The invariant of the last row of chunk 74. -/
theorem chunk74_last : lastOn RingRow.invariant 28315494953035376240 chunk74 = 28558835004461846672 := by
  rw [lastOn_eq_map, chunk74_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 75 pass `RingRow.check`. -/
theorem chunk75_check : chunk75.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 75. -/
theorem chunk75_values : chunk75.map RingRow.invariant = [28567830882687169290] := by
  decide +kernel

/-- The invariant increases along chunk 75 from 28558835004461846672. -/
theorem chunk75_ascending : ascendingOn RingRow.invariant 28558835004461846672 chunk75 = true := by
  rw [ascendingOn_eq_map, chunk75_values]
  decide

/-- The invariant of the last row of chunk 75. -/
theorem chunk75_last : lastOn RingRow.invariant 28558835004461846672 chunk75 = 28567830882687169290 := by
  rw [lastOn_eq_map, chunk75_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 76 pass `RingRow.check`. -/
theorem chunk76_check : chunk76.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 76. -/
theorem chunk76_values : chunk76.map RingRow.invariant = [28673820427045907032] := by
  decide +kernel

/-- The invariant increases along chunk 76 from 28567830882687169290. -/
theorem chunk76_ascending : ascendingOn RingRow.invariant 28567830882687169290 chunk76 = true := by
  rw [ascendingOn_eq_map, chunk76_values]
  decide

/-- The invariant of the last row of chunk 76. -/
theorem chunk76_last : lastOn RingRow.invariant 28567830882687169290 chunk76 = 28673820427045907032 := by
  rw [lastOn_eq_map, chunk76_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 77 pass `RingRow.check`. -/
theorem chunk77_check : chunk77.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 77. -/
theorem chunk77_values : chunk77.map RingRow.invariant = [28704650799339554032] := by
  decide +kernel

/-- The invariant increases along chunk 77 from 28673820427045907032. -/
theorem chunk77_ascending : ascendingOn RingRow.invariant 28673820427045907032 chunk77 = true := by
  rw [ascendingOn_eq_map, chunk77_values]
  decide

/-- The invariant of the last row of chunk 77. -/
theorem chunk77_last : lastOn RingRow.invariant 28673820427045907032 chunk77 = 28704650799339554032 := by
  rw [lastOn_eq_map, chunk77_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 78 pass `RingRow.check`. -/
theorem chunk78_check : chunk78.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 78. -/
theorem chunk78_values : chunk78.map RingRow.invariant = [28896862898493138160] := by
  decide +kernel

/-- The invariant increases along chunk 78 from 28704650799339554032. -/
theorem chunk78_ascending : ascendingOn RingRow.invariant 28704650799339554032 chunk78 = true := by
  rw [ascendingOn_eq_map, chunk78_values]
  decide

/-- The invariant of the last row of chunk 78. -/
theorem chunk78_last : lastOn RingRow.invariant 28704650799339554032 chunk78 = 28896862898493138160 := by
  rw [lastOn_eq_map, chunk78_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 79 pass `RingRow.check`. -/
theorem chunk79_check : chunk79.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 79. -/
theorem chunk79_values : chunk79.map RingRow.invariant = [29136372130167849691] := by
  decide +kernel

/-- The invariant increases along chunk 79 from 28896862898493138160. -/
theorem chunk79_ascending : ascendingOn RingRow.invariant 28896862898493138160 chunk79 = true := by
  rw [ascendingOn_eq_map, chunk79_values]
  decide

/-- The invariant of the last row of chunk 79. -/
theorem chunk79_last : lastOn RingRow.invariant 28896862898493138160 chunk79 = 29136372130167849691 := by
  rw [lastOn_eq_map, chunk79_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 80 pass `RingRow.check`. -/
theorem chunk80_check : chunk80.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 80. -/
theorem chunk80_values : chunk80.map RingRow.invariant = [29423705836397940440] := by
  decide +kernel

/-- The invariant increases along chunk 80 from 29136372130167849691. -/
theorem chunk80_ascending : ascendingOn RingRow.invariant 29136372130167849691 chunk80 = true := by
  rw [ascendingOn_eq_map, chunk80_values]
  decide

/-- The invariant of the last row of chunk 80. -/
theorem chunk80_last : lastOn RingRow.invariant 29136372130167849691 chunk80 = 29423705836397940440 := by
  rw [lastOn_eq_map, chunk80_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 81 pass `RingRow.check`. -/
theorem chunk81_check : chunk81.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 81. -/
theorem chunk81_values : chunk81.map RingRow.invariant = [29535742281652325232] := by
  decide +kernel

/-- The invariant increases along chunk 81 from 29423705836397940440. -/
theorem chunk81_ascending : ascendingOn RingRow.invariant 29423705836397940440 chunk81 = true := by
  rw [ascendingOn_eq_map, chunk81_values]
  decide

/-- The invariant of the last row of chunk 81. -/
theorem chunk81_last : lastOn RingRow.invariant 29423705836397940440 chunk81 = 29535742281652325232 := by
  rw [lastOn_eq_map, chunk81_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 82 pass `RingRow.check`. -/
theorem chunk82_check : chunk82.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 82. -/
theorem chunk82_values : chunk82.map RingRow.invariant = [29591348456517012080] := by
  decide +kernel

/-- The invariant increases along chunk 82 from 29535742281652325232. -/
theorem chunk82_ascending : ascendingOn RingRow.invariant 29535742281652325232 chunk82 = true := by
  rw [ascendingOn_eq_map, chunk82_values]
  decide

/-- The invariant of the last row of chunk 82. -/
theorem chunk82_last : lastOn RingRow.invariant 29535742281652325232 chunk82 = 29591348456517012080 := by
  rw [lastOn_eq_map, chunk82_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 83 pass `RingRow.check`. -/
theorem chunk83_check : chunk83.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 83. -/
theorem chunk83_values : chunk83.map RingRow.invariant = [29686628216386111152] := by
  decide +kernel

/-- The invariant increases along chunk 83 from 29591348456517012080. -/
theorem chunk83_ascending : ascendingOn RingRow.invariant 29591348456517012080 chunk83 = true := by
  rw [ascendingOn_eq_map, chunk83_values]
  decide

/-- The invariant of the last row of chunk 83. -/
theorem chunk83_last : lastOn RingRow.invariant 29591348456517012080 chunk83 = 29686628216386111152 := by
  rw [lastOn_eq_map, chunk83_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 84 pass `RingRow.check`. -/
theorem chunk84_check : chunk84.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 84. -/
theorem chunk84_values : chunk84.map RingRow.invariant = [29712943776292882885] := by
  decide +kernel

/-- The invariant increases along chunk 84 from 29686628216386111152. -/
theorem chunk84_ascending : ascendingOn RingRow.invariant 29686628216386111152 chunk84 = true := by
  rw [ascendingOn_eq_map, chunk84_values]
  decide

/-- The invariant of the last row of chunk 84. -/
theorem chunk84_last : lastOn RingRow.invariant 29686628216386111152 chunk84 = 29712943776292882885 := by
  rw [lastOn_eq_map, chunk84_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 85 pass `RingRow.check`. -/
theorem chunk85_check : chunk85.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 85. -/
theorem chunk85_values : chunk85.map RingRow.invariant = [29880780989092190608] := by
  decide +kernel

/-- The invariant increases along chunk 85 from 29712943776292882885. -/
theorem chunk85_ascending : ascendingOn RingRow.invariant 29712943776292882885 chunk85 = true := by
  rw [ascendingOn_eq_map, chunk85_values]
  decide

/-- The invariant of the last row of chunk 85. -/
theorem chunk85_last : lastOn RingRow.invariant 29712943776292882885 chunk85 = 29880780989092190608 := by
  rw [lastOn_eq_map, chunk85_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 86 pass `RingRow.check`. -/
theorem chunk86_check : chunk86.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 86. -/
theorem chunk86_values : chunk86.map RingRow.invariant = [29886741565118136882] := by
  decide +kernel

/-- The invariant increases along chunk 86 from 29880780989092190608. -/
theorem chunk86_ascending : ascendingOn RingRow.invariant 29880780989092190608 chunk86 = true := by
  rw [ascendingOn_eq_map, chunk86_values]
  decide

/-- The invariant of the last row of chunk 86. -/
theorem chunk86_last : lastOn RingRow.invariant 29880780989092190608 chunk86 = 29886741565118136882 := by
  rw [lastOn_eq_map, chunk86_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 87 pass `RingRow.check`. -/
theorem chunk87_check : chunk87.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 87. -/
theorem chunk87_values : chunk87.map RingRow.invariant = [30069596469776153144] := by
  decide +kernel

/-- The invariant increases along chunk 87 from 29886741565118136882. -/
theorem chunk87_ascending : ascendingOn RingRow.invariant 29886741565118136882 chunk87 = true := by
  rw [ascendingOn_eq_map, chunk87_values]
  decide

/-- The invariant of the last row of chunk 87. -/
theorem chunk87_last : lastOn RingRow.invariant 29886741565118136882 chunk87 = 30069596469776153144 := by
  rw [lastOn_eq_map, chunk87_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 88 pass `RingRow.check`. -/
theorem chunk88_check : chunk88.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 88. -/
theorem chunk88_values : chunk88.map RingRow.invariant = [30129913304199681840] := by
  decide +kernel

/-- The invariant increases along chunk 88 from 30069596469776153144. -/
theorem chunk88_ascending : ascendingOn RingRow.invariant 30069596469776153144 chunk88 = true := by
  rw [ascendingOn_eq_map, chunk88_values]
  decide

/-- The invariant of the last row of chunk 88. -/
theorem chunk88_last : lastOn RingRow.invariant 30069596469776153144 chunk88 = 30129913304199681840 := by
  rw [lastOn_eq_map, chunk88_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 89 pass `RingRow.check`. -/
theorem chunk89_check : chunk89.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 89. -/
theorem chunk89_values : chunk89.map RingRow.invariant = [30167263548839084500] := by
  decide +kernel

/-- The invariant increases along chunk 89 from 30129913304199681840. -/
theorem chunk89_ascending : ascendingOn RingRow.invariant 30129913304199681840 chunk89 = true := by
  rw [ascendingOn_eq_map, chunk89_values]
  decide

/-- The invariant of the last row of chunk 89. -/
theorem chunk89_last : lastOn RingRow.invariant 30129913304199681840 chunk89 = 30167263548839084500 := by
  rw [lastOn_eq_map, chunk89_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 90 pass `RingRow.check`. -/
theorem chunk90_check : chunk90.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 90. -/
theorem chunk90_values : chunk90.map RingRow.invariant = [30361916184613635384] := by
  decide +kernel

/-- The invariant increases along chunk 90 from 30167263548839084500. -/
theorem chunk90_ascending : ascendingOn RingRow.invariant 30167263548839084500 chunk90 = true := by
  rw [ascendingOn_eq_map, chunk90_values]
  decide

/-- The invariant of the last row of chunk 90. -/
theorem chunk90_last : lastOn RingRow.invariant 30167263548839084500 chunk90 = 30361916184613635384 := by
  rw [lastOn_eq_map, chunk90_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 91 pass `RingRow.check`. -/
theorem chunk91_check : chunk91.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 91. -/
theorem chunk91_values : chunk91.map RingRow.invariant = [30617379277786726741] := by
  decide +kernel

/-- The invariant increases along chunk 91 from 30361916184613635384. -/
theorem chunk91_ascending : ascendingOn RingRow.invariant 30361916184613635384 chunk91 = true := by
  rw [ascendingOn_eq_map, chunk91_values]
  decide

/-- The invariant of the last row of chunk 91. -/
theorem chunk91_last : lastOn RingRow.invariant 30361916184613635384 chunk91 = 30617379277786726741 := by
  rw [lastOn_eq_map, chunk91_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 92 pass `RingRow.check`. -/
theorem chunk92_check : chunk92.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 92. -/
theorem chunk92_values : chunk92.map RingRow.invariant = [30730002111757027088] := by
  decide +kernel

/-- The invariant increases along chunk 92 from 30617379277786726741. -/
theorem chunk92_ascending : ascendingOn RingRow.invariant 30617379277786726741 chunk92 = true := by
  rw [ascendingOn_eq_map, chunk92_values]
  decide

/-- The invariant of the last row of chunk 92. -/
theorem chunk92_last : lastOn RingRow.invariant 30617379277786726741 chunk92 = 30730002111757027088 := by
  rw [lastOn_eq_map, chunk92_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 93 pass `RingRow.check`. -/
theorem chunk93_check : chunk93.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 93. -/
theorem chunk93_values : chunk93.map RingRow.invariant = [30758877795658782736] := by
  decide +kernel

/-- The invariant increases along chunk 93 from 30730002111757027088. -/
theorem chunk93_ascending : ascendingOn RingRow.invariant 30730002111757027088 chunk93 = true := by
  rw [ascendingOn_eq_map, chunk93_values]
  decide

/-- The invariant of the last row of chunk 93. -/
theorem chunk93_last : lastOn RingRow.invariant 30730002111757027088 chunk93 = 30758877795658782736 := by
  rw [lastOn_eq_map, chunk93_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 94 pass `RingRow.check`. -/
theorem chunk94_check : chunk94.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 94. -/
theorem chunk94_values : chunk94.map RingRow.invariant = [30765253597832775931] := by
  decide +kernel

/-- The invariant increases along chunk 94 from 30758877795658782736. -/
theorem chunk94_ascending : ascendingOn RingRow.invariant 30758877795658782736 chunk94 = true := by
  rw [ascendingOn_eq_map, chunk94_values]
  decide

/-- The invariant of the last row of chunk 94. -/
theorem chunk94_last : lastOn RingRow.invariant 30758877795658782736 chunk94 = 30765253597832775931 := by
  rw [lastOn_eq_map, chunk94_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 95 pass `RingRow.check`. -/
theorem chunk95_check : chunk95.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 95. -/
theorem chunk95_values : chunk95.map RingRow.invariant = [30826746532837985648] := by
  decide +kernel

/-- The invariant increases along chunk 95 from 30765253597832775931. -/
theorem chunk95_ascending : ascendingOn RingRow.invariant 30765253597832775931 chunk95 = true := by
  rw [ascendingOn_eq_map, chunk95_values]
  decide

/-- The invariant of the last row of chunk 95. -/
theorem chunk95_last : lastOn RingRow.invariant 30765253597832775931 chunk95 = 30826746532837985648 := by
  rw [lastOn_eq_map, chunk95_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 96 pass `RingRow.check`. -/
theorem chunk96_check : chunk96.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 96. -/
theorem chunk96_values : chunk96.map RingRow.invariant = [30851550844902102639] := by
  decide +kernel

/-- The invariant increases along chunk 96 from 30826746532837985648. -/
theorem chunk96_ascending : ascendingOn RingRow.invariant 30826746532837985648 chunk96 = true := by
  rw [ascendingOn_eq_map, chunk96_values]
  decide

/-- The invariant of the last row of chunk 96. -/
theorem chunk96_last : lastOn RingRow.invariant 30826746532837985648 chunk96 = 30851550844902102639 := by
  rw [lastOn_eq_map, chunk96_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 97 pass `RingRow.check`. -/
theorem chunk97_check : chunk97.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 97. -/
theorem chunk97_values : chunk97.map RingRow.invariant = [30879343883761291500] := by
  decide +kernel

/-- The invariant increases along chunk 97 from 30851550844902102639. -/
theorem chunk97_ascending : ascendingOn RingRow.invariant 30851550844902102639 chunk97 = true := by
  rw [ascendingOn_eq_map, chunk97_values]
  decide

/-- The invariant of the last row of chunk 97. -/
theorem chunk97_last : lastOn RingRow.invariant 30851550844902102639 chunk97 = 30879343883761291500 := by
  rw [lastOn_eq_map, chunk97_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 98 pass `RingRow.check`. -/
theorem chunk98_check : chunk98.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 98. -/
theorem chunk98_values : chunk98.map RingRow.invariant = [30909901623407446312] := by
  decide +kernel

/-- The invariant increases along chunk 98 from 30879343883761291500. -/
theorem chunk98_ascending : ascendingOn RingRow.invariant 30879343883761291500 chunk98 = true := by
  rw [ascendingOn_eq_map, chunk98_values]
  decide

/-- The invariant of the last row of chunk 98. -/
theorem chunk98_last : lastOn RingRow.invariant 30879343883761291500 chunk98 = 30909901623407446312 := by
  rw [lastOn_eq_map, chunk98_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 99 pass `RingRow.check`. -/
theorem chunk99_check : chunk99.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 99. -/
theorem chunk99_values : chunk99.map RingRow.invariant = [30957099069529830568] := by
  decide +kernel

/-- The invariant increases along chunk 99 from 30909901623407446312. -/
theorem chunk99_ascending : ascendingOn RingRow.invariant 30909901623407446312 chunk99 = true := by
  rw [ascendingOn_eq_map, chunk99_values]
  decide

/-- The invariant of the last row of chunk 99. -/
theorem chunk99_last : lastOn RingRow.invariant 30909901623407446312 chunk99 = 30957099069529830568 := by
  rw [lastOn_eq_map, chunk99_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- Part 3 has 100 rows. -/
theorem rows_length : rows.length = 100 := by
  decide +kernel

/-- Every row of part 3 passes `RingRow.check`. -/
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

/-- The invariant increases along part 3 from 21341207944370749800. -/
theorem rows_ascending : ascendingOn RingRow.invariant 21341207944370749800 rows = true := by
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

/-- The invariant of the last row of part 3. -/
theorem rows_last : lastOn RingRow.invariant 21341207944370749800 rows = 30957099069529830568 := by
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

end Catalogue.Census.Rings3
