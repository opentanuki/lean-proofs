import Catalogue.Support.CensusRings

/-! Part 1 of 8 of the rings of order at most 31: F000459. This part holds 100 of the 785 rows of the
main list, in increasing order of the invariant `RingRow.invariant`. Each row is a ring given by the
orders of the cyclic factors of its additive group and its structure constants (`Census.RingRow`),
with the census key in a comment. The checks, one theorem for each chunk of at most 1 rows, are that
every row passes `RingRow.check`, which makes it a ring of order the product of its factor orders,
the values of the invariant, and that it increases. -/

namespace Catalogue.Census.Rings1

open Catalogue.Census

/-- Chunk 0 of the rows of part 1. -/
def chunk0 : List RingRow := [
  ⟨[3, 5], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 3/1 x 5/1
]

/-- Chunk 1 of the rows of part 1. -/
def chunk1 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000000010000010001 x 3/1
]

/-- Chunk 2 of the rows of part 1. -/
def chunk2 : List RingRow := [
  ⟨[25], [1]⟩  -- 25/1
]

/-- Chunk 3 of the rows of part 1. -/
def chunk3 : List RingRow := [
  ⟨[2, 2], [0, 1, 1, 1, 1, 1, 1, 0]⟩  -- 2.2/01111110
]

/-- Chunk 4 of the rows of part 1. -/
def chunk4 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000010000000000001
]

/-- Chunk 5 of the rows of part 1. -/
def chunk5 : List RingRow := [
  ⟨[8, 2], [1, 0, 0, 1, 0, 0, 0, 0]⟩  -- 8.2/10010000
]

/-- Chunk 6 of the rows of part 1. -/
def chunk6 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000000100010001
]

/-- Chunk 7 of the rows of part 1. -/
def chunk7 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000200000010000200000200
]

/-- Chunk 8 of the rows of part 1. -/
def chunk8 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000100000010000000001
]

/-- Chunk 9 of the rows of part 1. -/
def chunk9 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000001000010000001000000
]

/-- Chunk 10 of the rows of part 1. -/
def chunk10 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000000000101000010000100001
]

/-- Chunk 11 of the rows of part 1. -/
def chunk11 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000000010000000001 x 3/1
]

/-- Chunk 12 of the rows of part 1. -/
def chunk12 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000000000000000 x 3/1
]

/-- Chunk 13 of the rows of part 1. -/
def chunk13 : List RingRow := [
  ⟨[4, 2, 3], [2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/20002020 x 3/1
]

/-- Chunk 14 of the rows of part 1. -/
def chunk14 : List RingRow := [
  ⟨[8, 3], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 8/0 x 3/0
]

/-- Chunk 15 of the rows of part 1. -/
def chunk15 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000100000100000
]

/-- Chunk 16 of the rows of part 1. -/
def chunk16 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0]⟩  -- 4.2.2/200000000000000200200200200
]

/-- Chunk 17 of the rows of part 1. -/
def chunk17 : List RingRow := [
  ⟨[2, 3], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 3/1
]

/-- Chunk 18 of the rows of part 1. -/
def chunk18 : List RingRow := [
  ⟨[4, 4], [0, 1, 3, 0, 3, 0, 0, 3]⟩  -- 4.4/01303003
]

/-- Chunk 19 of the rows of part 1. -/
def chunk19 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000001000000000000000000001000000000000000000001
]

/-- Chunk 20 of the rows of part 1. -/
def chunk20 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000000000100000000000000001
]

/-- Chunk 21 of the rows of part 1. -/
def chunk21 : List RingRow := [
  ⟨[8, 2], [0, 1, 4, 1, 4, 1, 4, 1]⟩  -- 8.2/01414141
]

/-- Chunk 22 of the rows of part 1. -/
def chunk22 : List RingRow := [
  ⟨[8, 2], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 8.2/00000001
]

/-- Chunk 23 of the rows of part 1. -/
def chunk23 : List RingRow := [
  ⟨[2, 2, 7], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/10000001 x 7/1
]

/-- Chunk 24 of the rows of part 1. -/
def chunk24 : List RingRow := [
  ⟨[4, 7], [2, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4/2 x 7/0
]

/-- Chunk 25 of the rows of part 1. -/
def chunk25 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000100000000000000001000000000000000000001
]

/-- Chunk 26 of the rows of part 1. -/
def chunk26 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00100001 x 5/1
]

/-- Chunk 27 of the rows of part 1. -/
def chunk27 : List RingRow := [
  ⟨[16], [2]⟩  -- 16/2
]

/-- Chunk 28 of the rows of part 1. -/
def chunk28 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000100010100010001
]

/-- Chunk 29 of the rows of part 1. -/
def chunk29 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 0]⟩  -- 4.2.2/000000000000000200200200010
]

/-- Chunk 30 of the rows of part 1. -/
def chunk30 : List RingRow := [
  ⟨[9, 3], [0, 0, 3, 0, 6, 0, 3, 0]⟩  -- 9.3/00306030
]

/-- Chunk 31 of the rows of part 1. -/
def chunk31 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/200000010000000000010000000
]

/-- Chunk 32 of the rows of part 1. -/
def chunk32 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000001011000011010 x 3/1
]

/-- Chunk 33 of the rows of part 1. -/
def chunk33 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000000000000010001
]

/-- Chunk 34 of the rows of part 1. -/
def chunk34 : List RingRow := [
  ⟨[4, 5], [2, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4/2 x 5/0
]

/-- Chunk 35 of the rows of part 1. -/
def chunk35 : List RingRow := [
  ⟨[2, 2, 7], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00000010 x 7/0
]

/-- Chunk 36 of the rows of part 1. -/
def chunk36 : List RingRow := [
  ⟨[4, 2], [0, 1, 2, 1, 2, 1, 2, 1]⟩  -- 4.2/01212121
]

/-- Chunk 37 of the rows of part 1. -/
def chunk37 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/200000200200200000200000000
]

/-- Chunk 38 of the rows of part 1. -/
def chunk38 : List RingRow := [
  ⟨[9, 3], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 9.3/00000001
]

/-- Chunk 39 of the rows of part 1. -/
def chunk39 : List RingRow := [
  ⟨[2, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 2]⟩  -- 2/0 x 3.3/01111112
]

/-- Chunk 40 of the rows of part 1. -/
def chunk40 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0]⟩  -- 4.2.2/000000010000000000000000210
]

/-- Chunk 41 of the rows of part 1. -/
def chunk41 : List RingRow := [
  ⟨[4, 2, 3], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4.2/10000100 x 3/1
]

/-- Chunk 42 of the rows of part 1. -/
def chunk42 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000100000100010100010001 x 3/1
]

/-- Chunk 43 of the rows of part 1. -/
def chunk43 : List RingRow := [
  ⟨[9, 3], [0, 0, 0, 0, 3, 0, 0, 0]⟩  -- 9.3/00003000
]

/-- Chunk 44 of the rows of part 1. -/
def chunk44 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000200000000000200000200
]

/-- Chunk 45 of the rows of part 1. -/
def chunk45 : List RingRow := [
  ⟨[4, 4], [0, 0, 2, 0, 0, 2, 0, 0]⟩  -- 4.4/00200200
]

/-- Chunk 46 of the rows of part 1. -/
def chunk46 : List RingRow := [
  ⟨[8, 2], [2, 0, 0, 0, 0, 0, 4, 0]⟩  -- 8.2/20000040
]

/-- Chunk 47 of the rows of part 1. -/
def chunk47 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/000000010000000000210000000
]

/-- Chunk 48 of the rows of part 1. -/
def chunk48 : List RingRow := [
  ⟨[4, 2, 2], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/200000000000000000200000200
]

/-- Chunk 49 of the rows of part 1. -/
def chunk49 : List RingRow := [
  ⟨[9, 3], [3, 0, 3, 0, 6, 0, 0, 0]⟩  -- 9.3/30306000
]

/-- Chunk 50 of the rows of part 1. -/
def chunk50 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100010001010000200001200000
]

/-- Chunk 51 of the rows of part 1. -/
def chunk51 : List RingRow := [
  ⟨[4, 2, 3], [0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2/00202000 x 3/0
]

/-- Chunk 52 of the rows of part 1. -/
def chunk52 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 2, 2, 0, 0, 2]⟩  -- 4.4/02022002
]

/-- Chunk 53 of the rows of part 1. -/
def chunk53 : List RingRow := [
  ⟨[3, 3], [0, 0, 1, 0, 1, 0, 0, 1]⟩  -- 3.3/00101001
]

/-- Chunk 54 of the rows of part 1. -/
def chunk54 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 4.4/00000010
]

/-- Chunk 55 of the rows of part 1. -/
def chunk55 : List RingRow := [
  ⟨[2, 3, 5], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/1 x 3/1 x 5/1
]

/-- Chunk 56 of the rows of part 1. -/
def chunk56 : List RingRow := [
  ⟨[4, 7], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4/1 x 7/0
]

/-- Chunk 57 of the rows of part 1. -/
def chunk57 : List RingRow := [
  ⟨[2, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/0 x 3.3/00000000
]

/-- Chunk 58 of the rows of part 1. -/
def chunk58 : List RingRow := [
  ⟨[4, 5], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/0 x 5/1
]

/-- Chunk 59 of the rows of part 1. -/
def chunk59 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000100001000000000000000000001
]

/-- Chunk 60 of the rows of part 1. -/
def chunk60 : List RingRow := [
  ⟨[4, 2], [2, 0, 0, 0, 2, 0, 2, 0]⟩  -- 4.2/20002020
]

/-- Chunk 61 of the rows of part 1. -/
def chunk61 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000000000000000000000
]

/-- Chunk 62 of the rows of part 1. -/
def chunk62 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]⟩  -- 4.2.2/001001201001201201201201201
]

/-- Chunk 63 of the rows of part 1. -/
def chunk63 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000101000010000000001
]

/-- Chunk 64 of the rows of part 1. -/
def chunk64 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000001011000011010 x 3/0
]

/-- Chunk 65 of the rows of part 1. -/
def chunk65 : List RingRow := [
  ⟨[9, 3], [1, 0, 0, 0, 0, 1, 0, 0]⟩  -- 9.3/10000100
]

/-- Chunk 66 of the rows of part 1. -/
def chunk66 : List RingRow := [
  ⟨[2, 5], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/0 x 5/0
]

/-- Chunk 67 of the rows of part 1. -/
def chunk67 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000010100000001 x 3/0
]

/-- Chunk 68 of the rows of part 1. -/
def chunk68 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000100000000000000001000000000010000000001
]

/-- Chunk 69 of the rows of part 1. -/
def chunk69 : List RingRow := [
  ⟨[2, 11], [1, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/1 x 11/0
]

/-- Chunk 70 of the rows of part 1. -/
def chunk70 : List RingRow := [
  ⟨[4, 4], [0, 2, 0, 2, 0, 2, 2, 0]⟩  -- 4.4/02020220
]

/-- Chunk 71 of the rows of part 1. -/
def chunk71 : List RingRow := [
  ⟨[16], [8]⟩  -- 16/8
]

/-- Chunk 72 of the rows of part 1. -/
def chunk72 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000000000001000001000010000000001
]

/-- Chunk 73 of the rows of part 1. -/
def chunk73 : List RingRow := [
  ⟨[2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 2.2.2/000000000000000000000000010
]

/-- Chunk 74 of the rows of part 1. -/
def chunk74 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000010000000001 x 3/0
]

/-- Chunk 75 of the rows of part 1. -/
def chunk75 : List RingRow := [
  ⟨[7], [1]⟩  -- 7/1
]

/-- Chunk 76 of the rows of part 1. -/
def chunk76 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/100010001000000000001000200
]

/-- Chunk 77 of the rows of part 1. -/
def chunk77 : List RingRow := [
  ⟨[4, 3], [1, 0, 0, 0, 0, 0, 0, 1]⟩  -- 4/1 x 3/1
]

/-- Chunk 78 of the rows of part 1. -/
def chunk78 : List RingRow := [
  ⟨[2, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 3.3/00100001
]

/-- Chunk 79 of the rows of part 1. -/
def chunk79 : List RingRow := [
  ⟨[2, 2], [0, 0, 0, 0, 0, 0, 1, 0]⟩  -- 2.2/00000010
]

/-- Chunk 80 of the rows of part 1. -/
def chunk80 : List RingRow := [
  ⟨[17], [0]⟩  -- 17/0
]

/-- Chunk 81 of the rows of part 1. -/
def chunk81 : List RingRow := [
  ⟨[23], [0]⟩  -- 23/0
]

/-- Chunk 82 of the rows of part 1. -/
def chunk82 : List RingRow := [
  ⟨[2, 2, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2/00000000 x 5/0
]

/-- Chunk 83 of the rows of part 1. -/
def chunk83 : List RingRow := [
  ⟨[4, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/100000001000000000000000000
]

/-- Chunk 84 of the rows of part 1. -/
def chunk84 : List RingRow := [
  ⟨[2, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2/0 x 3.3/00000001
]

/-- Chunk 85 of the rows of part 1. -/
def chunk85 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 4.2.2/001201000201201000000000000
]

/-- Chunk 86 of the rows of part 1. -/
def chunk86 : List RingRow := [
  ⟨[2, 11], [0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2/0 x 11/0
]

/-- Chunk 87 of the rows of part 1. -/
def chunk87 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000001001000000000001100010001001100001100101000010000100001
]

/-- Chunk 88 of the rows of part 1. -/
def chunk88 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000000000000000000000000000000000000001
]

/-- Chunk 89 of the rows of part 1. -/
def chunk89 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000000000001000000000010000000001
]

/-- Chunk 90 of the rows of part 1. -/
def chunk90 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000000000000000000000010000000000010000101000010000100001
]

/-- Chunk 91 of the rows of part 1. -/
def chunk91 : List RingRow := [
  ⟨[2, 2, 7], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2/00101001 x 7/1
]

/-- Chunk 92 of the rows of part 1. -/
def chunk92 : List RingRow := [
  ⟨[2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]⟩  -- 2.2.2.2/0000000000001000000000000000010000001000000000101000010000100001
]

/-- Chunk 93 of the rows of part 1. -/
def chunk93 : List RingRow := [
  ⟨[4, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩  -- 4.2.2/000000000000010000200000200
]

/-- Chunk 94 of the rows of part 1. -/
def chunk94 : List RingRow := [
  ⟨[2, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 2/0 x 3.3/00001001
]

/-- Chunk 95 of the rows of part 1. -/
def chunk95 : List RingRow := [
  ⟨[4, 4], [0, 0, 0, 2, 2, 0, 0, 0]⟩  -- 4.4/00022000
]

/-- Chunk 96 of the rows of part 1. -/
def chunk96 : List RingRow := [
  ⟨[3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]⟩  -- 3.3.3/000000000000000010000010001
]

/-- Chunk 97 of the rows of part 1. -/
def chunk97 : List RingRow := [
  ⟨[5, 5], [0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 5.5/00000001
]

/-- Chunk 98 of the rows of part 1. -/
def chunk98 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩  -- 2.2.2/000000000000000100000100000 x 3/0
]

/-- Chunk 99 of the rows of part 1. -/
def chunk99 : List RingRow := [
  ⟨[2, 2, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩  -- 2.2.2/000000000000001101000101101 x 3/1
]

/-- The rows of part 1, in increasing order of the invariant. -/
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
theorem chunk0_values : chunk0.map RingRow.invariant = [842535920630191] := by
  decide +kernel

/-- The invariant increases along chunk 0 from 0. -/
theorem chunk0_ascending : ascendingOn RingRow.invariant 0 chunk0 = true := by
  rw [ascendingOn_eq_map, chunk0_values]
  decide

/-- The invariant of the last row of chunk 0. -/
theorem chunk0_last : lastOn RingRow.invariant 0 chunk0 = 842535920630191 := by
  rw [lastOn_eq_map, chunk0_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 1 pass `RingRow.check`. -/
theorem chunk1_check : chunk1.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 1. -/
theorem chunk1_values : chunk1.map RingRow.invariant = [22813308670394232] := by
  decide +kernel

/-- The invariant increases along chunk 1 from 842535920630191. -/
theorem chunk1_ascending : ascendingOn RingRow.invariant 842535920630191 chunk1 = true := by
  rw [ascendingOn_eq_map, chunk1_values]
  decide

/-- The invariant of the last row of chunk 1. -/
theorem chunk1_last : lastOn RingRow.invariant 842535920630191 chunk1 = 22813308670394232 := by
  rw [lastOn_eq_map, chunk1_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 2 pass `RingRow.check`. -/
theorem chunk2_check : chunk2.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 2. -/
theorem chunk2_values : chunk2.map RingRow.invariant = [59060315571752793] := by
  decide +kernel

/-- The invariant increases along chunk 2 from 22813308670394232. -/
theorem chunk2_ascending : ascendingOn RingRow.invariant 22813308670394232 chunk2 = true := by
  rw [ascendingOn_eq_map, chunk2_values]
  decide

/-- The invariant of the last row of chunk 2. -/
theorem chunk2_last : lastOn RingRow.invariant 22813308670394232 chunk2 = 59060315571752793 := by
  rw [lastOn_eq_map, chunk2_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 3 pass `RingRow.check`. -/
theorem chunk3_check : chunk3.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 3. -/
theorem chunk3_values : chunk3.map RingRow.invariant = [86646943189702660] := by
  decide +kernel

/-- The invariant increases along chunk 3 from 59060315571752793. -/
theorem chunk3_ascending : ascendingOn RingRow.invariant 59060315571752793 chunk3 = true := by
  rw [ascendingOn_eq_map, chunk3_values]
  decide

/-- The invariant of the last row of chunk 3. -/
theorem chunk3_last : lastOn RingRow.invariant 59060315571752793 chunk3 = 86646943189702660 := by
  rw [lastOn_eq_map, chunk3_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 4 pass `RingRow.check`. -/
theorem chunk4_check : chunk4.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 4. -/
theorem chunk4_values : chunk4.map RingRow.invariant = [119920053095748712] := by
  decide +kernel

/-- The invariant increases along chunk 4 from 86646943189702660. -/
theorem chunk4_ascending : ascendingOn RingRow.invariant 86646943189702660 chunk4 = true := by
  rw [ascendingOn_eq_map, chunk4_values]
  decide

/-- The invariant of the last row of chunk 4. -/
theorem chunk4_last : lastOn RingRow.invariant 86646943189702660 chunk4 = 119920053095748712 := by
  rw [lastOn_eq_map, chunk4_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 5 pass `RingRow.check`. -/
theorem chunk5_check : chunk5.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 5. -/
theorem chunk5_values : chunk5.map RingRow.invariant = [187803356543347760] := by
  decide +kernel

/-- The invariant increases along chunk 5 from 119920053095748712. -/
theorem chunk5_ascending : ascendingOn RingRow.invariant 119920053095748712 chunk5 = true := by
  rw [ascendingOn_eq_map, chunk5_values]
  decide

/-- The invariant of the last row of chunk 5. -/
theorem chunk5_last : lastOn RingRow.invariant 119920053095748712 chunk5 = 187803356543347760 := by
  rw [lastOn_eq_map, chunk5_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 6 pass `RingRow.check`. -/
theorem chunk6_check : chunk6.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 6. -/
theorem chunk6_values : chunk6.map RingRow.invariant = [266092770374650952] := by
  decide +kernel

/-- The invariant increases along chunk 6 from 187803356543347760. -/
theorem chunk6_ascending : ascendingOn RingRow.invariant 187803356543347760 chunk6 = true := by
  rw [ascendingOn_eq_map, chunk6_values]
  decide

/-- The invariant of the last row of chunk 6. -/
theorem chunk6_last : lastOn RingRow.invariant 187803356543347760 chunk6 = 266092770374650952 := by
  rw [lastOn_eq_map, chunk6_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 7 pass `RingRow.check`. -/
theorem chunk7_check : chunk7.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 7. -/
theorem chunk7_values : chunk7.map RingRow.invariant = [311588218204088176] := by
  decide +kernel

/-- The invariant increases along chunk 7 from 266092770374650952. -/
theorem chunk7_ascending : ascendingOn RingRow.invariant 266092770374650952 chunk7 = true := by
  rw [ascendingOn_eq_map, chunk7_values]
  decide

/-- The invariant of the last row of chunk 7. -/
theorem chunk7_last : lastOn RingRow.invariant 266092770374650952 chunk7 = 311588218204088176 := by
  rw [lastOn_eq_map, chunk7_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 8 pass `RingRow.check`. -/
theorem chunk8_check : chunk8.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 8. -/
theorem chunk8_values : chunk8.map RingRow.invariant = [369938188084007568] := by
  decide +kernel

/-- The invariant increases along chunk 8 from 311588218204088176. -/
theorem chunk8_ascending : ascendingOn RingRow.invariant 311588218204088176 chunk8 = true := by
  rw [ascendingOn_eq_map, chunk8_values]
  decide

/-- The invariant of the last row of chunk 8. -/
theorem chunk8_last : lastOn RingRow.invariant 311588218204088176 chunk8 = 369938188084007568 := by
  rw [lastOn_eq_map, chunk8_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 9 pass `RingRow.check`. -/
theorem chunk9_check : chunk9.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 9. -/
theorem chunk9_values : chunk9.map RingRow.invariant = [650099354792721104] := by
  decide +kernel

/-- The invariant increases along chunk 9 from 369938188084007568. -/
theorem chunk9_ascending : ascendingOn RingRow.invariant 369938188084007568 chunk9 = true := by
  rw [ascendingOn_eq_map, chunk9_values]
  decide

/-- The invariant of the last row of chunk 9. -/
theorem chunk9_last : lastOn RingRow.invariant 369938188084007568 chunk9 = 650099354792721104 := by
  rw [lastOn_eq_map, chunk9_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 10 pass `RingRow.check`. -/
theorem chunk10_check : chunk10.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 10. -/
theorem chunk10_values : chunk10.map RingRow.invariant = [699644682158606480] := by
  decide +kernel

/-- The invariant increases along chunk 10 from 650099354792721104. -/
theorem chunk10_ascending : ascendingOn RingRow.invariant 650099354792721104 chunk10 = true := by
  rw [ascendingOn_eq_map, chunk10_values]
  decide

/-- The invariant of the last row of chunk 10. -/
theorem chunk10_last : lastOn RingRow.invariant 650099354792721104 chunk10 = 699644682158606480 := by
  rw [lastOn_eq_map, chunk10_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 11 pass `RingRow.check`. -/
theorem chunk11_check : chunk11.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 11. -/
theorem chunk11_values : chunk11.map RingRow.invariant = [707769630729542808] := by
  decide +kernel

/-- The invariant increases along chunk 11 from 699644682158606480. -/
theorem chunk11_ascending : ascendingOn RingRow.invariant 699644682158606480 chunk11 = true := by
  rw [ascendingOn_eq_map, chunk11_values]
  decide

/-- The invariant of the last row of chunk 11. -/
theorem chunk11_last : lastOn RingRow.invariant 699644682158606480 chunk11 = 707769630729542808 := by
  rw [lastOn_eq_map, chunk11_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 12 pass `RingRow.check`. -/
theorem chunk12_check : chunk12.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 12. -/
theorem chunk12_values : chunk12.map RingRow.invariant = [736693851651578104] := by
  decide +kernel

/-- The invariant increases along chunk 12 from 707769630729542808. -/
theorem chunk12_ascending : ascendingOn RingRow.invariant 707769630729542808 chunk12 = true := by
  rw [ascendingOn_eq_map, chunk12_values]
  decide

/-- The invariant of the last row of chunk 12. -/
theorem chunk12_last : lastOn RingRow.invariant 707769630729542808 chunk12 = 736693851651578104 := by
  rw [lastOn_eq_map, chunk12_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 13 pass `RingRow.check`. -/
theorem chunk13_check : chunk13.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 13. -/
theorem chunk13_values : chunk13.map RingRow.invariant = [1012704737277758136] := by
  decide +kernel

/-- The invariant increases along chunk 13 from 736693851651578104. -/
theorem chunk13_ascending : ascendingOn RingRow.invariant 736693851651578104 chunk13 = true := by
  rw [ascendingOn_eq_map, chunk13_values]
  decide

/-- The invariant of the last row of chunk 13. -/
theorem chunk13_last : lastOn RingRow.invariant 736693851651578104 chunk13 = 1012704737277758136 := by
  rw [lastOn_eq_map, chunk13_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 14 pass `RingRow.check`. -/
theorem chunk14_check : chunk14.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 14. -/
theorem chunk14_values : chunk14.map RingRow.invariant = [1051168810137383928] := by
  decide +kernel

/-- The invariant increases along chunk 14 from 1012704737277758136. -/
theorem chunk14_ascending : ascendingOn RingRow.invariant 1012704737277758136 chunk14 = true := by
  rw [ascendingOn_eq_map, chunk14_values]
  decide

/-- The invariant of the last row of chunk 14. -/
theorem chunk14_last : lastOn RingRow.invariant 1012704737277758136 chunk14 = 1051168810137383928 := by
  rw [lastOn_eq_map, chunk14_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 15 pass `RingRow.check`. -/
theorem chunk15_check : chunk15.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 15. -/
theorem chunk15_values : chunk15.map RingRow.invariant = [1113286275093103624] := by
  decide +kernel

/-- The invariant increases along chunk 15 from 1051168810137383928. -/
theorem chunk15_ascending : ascendingOn RingRow.invariant 1051168810137383928 chunk15 = true := by
  rw [ascendingOn_eq_map, chunk15_values]
  decide

/-- The invariant of the last row of chunk 15. -/
theorem chunk15_last : lastOn RingRow.invariant 1051168810137383928 chunk15 = 1113286275093103624 := by
  rw [lastOn_eq_map, chunk15_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 16 pass `RingRow.check`. -/
theorem chunk16_check : chunk16.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 16. -/
theorem chunk16_values : chunk16.map RingRow.invariant = [1432145427573746064] := by
  decide +kernel

/-- The invariant increases along chunk 16 from 1113286275093103624. -/
theorem chunk16_ascending : ascendingOn RingRow.invariant 1113286275093103624 chunk16 = true := by
  rw [ascendingOn_eq_map, chunk16_values]
  decide

/-- The invariant of the last row of chunk 16. -/
theorem chunk16_last : lastOn RingRow.invariant 1113286275093103624 chunk16 = 1432145427573746064 := by
  rw [lastOn_eq_map, chunk16_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 17 pass `RingRow.check`. -/
theorem chunk17_check : chunk17.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 17. -/
theorem chunk17_values : chunk17.map RingRow.invariant = [1497167827469588230] := by
  decide +kernel

/-- The invariant increases along chunk 17 from 1432145427573746064. -/
theorem chunk17_ascending : ascendingOn RingRow.invariant 1432145427573746064 chunk17 = true := by
  rw [ascendingOn_eq_map, chunk17_values]
  decide

/-- The invariant of the last row of chunk 17. -/
theorem chunk17_last : lastOn RingRow.invariant 1432145427573746064 chunk17 = 1497167827469588230 := by
  rw [lastOn_eq_map, chunk17_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 18 pass `RingRow.check`. -/
theorem chunk18_check : chunk18.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 18. -/
theorem chunk18_values : chunk18.map RingRow.invariant = [1653544035031926448] := by
  decide +kernel

/-- The invariant increases along chunk 18 from 1497167827469588230. -/
theorem chunk18_ascending : ascendingOn RingRow.invariant 1497167827469588230 chunk18 = true := by
  rw [ascendingOn_eq_map, chunk18_values]
  decide

/-- The invariant of the last row of chunk 18. -/
theorem chunk18_last : lastOn RingRow.invariant 1497167827469588230 chunk18 = 1653544035031926448 := by
  rw [lastOn_eq_map, chunk18_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 19 pass `RingRow.check`. -/
theorem chunk19_check : chunk19.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 19. -/
theorem chunk19_values : chunk19.map RingRow.invariant = [1683735909862222224] := by
  decide +kernel

/-- The invariant increases along chunk 19 from 1653544035031926448. -/
theorem chunk19_ascending : ascendingOn RingRow.invariant 1653544035031926448 chunk19 = true := by
  rw [ascendingOn_eq_map, chunk19_values]
  decide

/-- The invariant of the last row of chunk 19. -/
theorem chunk19_last : lastOn RingRow.invariant 1653544035031926448 chunk19 = 1683735909862222224 := by
  rw [lastOn_eq_map, chunk19_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 20 pass `RingRow.check`. -/
theorem chunk20_check : chunk20.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 20. -/
theorem chunk20_values : chunk20.map RingRow.invariant = [1984869572168258448] := by
  decide +kernel

/-- The invariant increases along chunk 20 from 1683735909862222224. -/
theorem chunk20_ascending : ascendingOn RingRow.invariant 1683735909862222224 chunk20 = true := by
  rw [ascendingOn_eq_map, chunk20_values]
  decide

/-- The invariant of the last row of chunk 20. -/
theorem chunk20_last : lastOn RingRow.invariant 1683735909862222224 chunk20 = 1984869572168258448 := by
  rw [lastOn_eq_map, chunk20_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 21 pass `RingRow.check`. -/
theorem chunk21_check : chunk21.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 21. -/
theorem chunk21_values : chunk21.map RingRow.invariant = [2031991144429664560] := by
  decide +kernel

/-- The invariant increases along chunk 21 from 1984869572168258448. -/
theorem chunk21_ascending : ascendingOn RingRow.invariant 1984869572168258448 chunk21 = true := by
  rw [ascendingOn_eq_map, chunk21_values]
  decide

/-- The invariant of the last row of chunk 21. -/
theorem chunk21_last : lastOn RingRow.invariant 1984869572168258448 chunk21 = 2031991144429664560 := by
  rw [lastOn_eq_map, chunk21_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 22 pass `RingRow.check`. -/
theorem chunk22_check : chunk22.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 22. -/
theorem chunk22_values : chunk22.map RingRow.invariant = [2049643696396637360] := by
  decide +kernel

/-- The invariant increases along chunk 22 from 2031991144429664560. -/
theorem chunk22_ascending : ascendingOn RingRow.invariant 2031991144429664560 chunk22 = true := by
  rw [ascendingOn_eq_map, chunk22_values]
  decide

/-- The invariant of the last row of chunk 22. -/
theorem chunk22_last : lastOn RingRow.invariant 2031991144429664560 chunk22 = 2049643696396637360 := by
  rw [lastOn_eq_map, chunk22_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 23 pass `RingRow.check`. -/
theorem chunk23_check : chunk23.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 23. -/
theorem chunk23_values : chunk23.map RingRow.invariant = [2161053512667864924] := by
  decide +kernel

/-- The invariant increases along chunk 23 from 2049643696396637360. -/
theorem chunk23_ascending : ascendingOn RingRow.invariant 2049643696396637360 chunk23 = true := by
  rw [ascendingOn_eq_map, chunk23_values]
  decide

/-- The invariant of the last row of chunk 23. -/
theorem chunk23_last : lastOn RingRow.invariant 2049643696396637360 chunk23 = 2161053512667864924 := by
  rw [lastOn_eq_map, chunk23_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 24 pass `RingRow.check`. -/
theorem chunk24_check : chunk24.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 24. -/
theorem chunk24_values : chunk24.map RingRow.invariant = [2359763106090500412] := by
  decide +kernel

/-- The invariant increases along chunk 24 from 2161053512667864924. -/
theorem chunk24_ascending : ascendingOn RingRow.invariant 2161053512667864924 chunk24 = true := by
  rw [ascendingOn_eq_map, chunk24_values]
  decide

/-- The invariant of the last row of chunk 24. -/
theorem chunk24_last : lastOn RingRow.invariant 2161053512667864924 chunk24 = 2359763106090500412 := by
  rw [lastOn_eq_map, chunk24_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 25 pass `RingRow.check`. -/
theorem chunk25_check : chunk25.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 25. -/
theorem chunk25_values : chunk25.map RingRow.invariant = [2407762562459355856] := by
  decide +kernel

/-- The invariant increases along chunk 25 from 2359763106090500412. -/
theorem chunk25_ascending : ascendingOn RingRow.invariant 2359763106090500412 chunk25 = true := by
  rw [ascendingOn_eq_map, chunk25_values]
  decide

/-- The invariant of the last row of chunk 25. -/
theorem chunk25_last : lastOn RingRow.invariant 2359763106090500412 chunk25 = 2407762562459355856 := by
  rw [lastOn_eq_map, chunk25_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 26 pass `RingRow.check`. -/
theorem chunk26_check : chunk26.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 26. -/
theorem chunk26_values : chunk26.map RingRow.invariant = [2415512721833602612] := by
  decide +kernel

/-- The invariant increases along chunk 26 from 2407762562459355856. -/
theorem chunk26_ascending : ascendingOn RingRow.invariant 2407762562459355856 chunk26 = true := by
  rw [ascendingOn_eq_map, chunk26_values]
  decide

/-- The invariant of the last row of chunk 26. -/
theorem chunk26_last : lastOn RingRow.invariant 2407762562459355856 chunk26 = 2415512721833602612 := by
  rw [lastOn_eq_map, chunk26_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 27 pass `RingRow.check`. -/
theorem chunk27_check : chunk27.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 27. -/
theorem chunk27_values : chunk27.map RingRow.invariant = [2447634930038475760] := by
  decide +kernel

/-- The invariant increases along chunk 27 from 2415512721833602612. -/
theorem chunk27_ascending : ascendingOn RingRow.invariant 2415512721833602612 chunk27 = true := by
  rw [ascendingOn_eq_map, chunk27_values]
  decide

/-- The invariant of the last row of chunk 27. -/
theorem chunk27_last : lastOn RingRow.invariant 2415512721833602612 chunk27 = 2447634930038475760 := by
  rw [lastOn_eq_map, chunk27_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 28 pass `RingRow.check`. -/
theorem chunk28_check : chunk28.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 28. -/
theorem chunk28_values : chunk28.map RingRow.invariant = [2449215177948361480] := by
  decide +kernel

/-- The invariant increases along chunk 28 from 2447634930038475760. -/
theorem chunk28_ascending : ascendingOn RingRow.invariant 2447634930038475760 chunk28 = true := by
  rw [ascendingOn_eq_map, chunk28_values]
  decide

/-- The invariant of the last row of chunk 28. -/
theorem chunk28_last : lastOn RingRow.invariant 2447634930038475760 chunk28 = 2449215177948361480 := by
  rw [lastOn_eq_map, chunk28_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 29 pass `RingRow.check`. -/
theorem chunk29_check : chunk29.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 29. -/
theorem chunk29_values : chunk29.map RingRow.invariant = [2559925966824241936] := by
  decide +kernel

/-- The invariant increases along chunk 29 from 2449215177948361480. -/
theorem chunk29_ascending : ascendingOn RingRow.invariant 2449215177948361480 chunk29 = true := by
  rw [ascendingOn_eq_map, chunk29_values]
  decide

/-- The invariant of the last row of chunk 29. -/
theorem chunk29_last : lastOn RingRow.invariant 2449215177948361480 chunk29 = 2559925966824241936 := by
  rw [lastOn_eq_map, chunk29_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 30 pass `RingRow.check`. -/
theorem chunk30_check : chunk30.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 30. -/
theorem chunk30_values : chunk30.map RingRow.invariant = [2679328518501296539] := by
  decide +kernel

/-- The invariant increases along chunk 30 from 2559925966824241936. -/
theorem chunk30_ascending : ascendingOn RingRow.invariant 2559925966824241936 chunk30 = true := by
  rw [ascendingOn_eq_map, chunk30_values]
  decide

/-- The invariant of the last row of chunk 30. -/
theorem chunk30_last : lastOn RingRow.invariant 2559925966824241936 chunk30 = 2679328518501296539 := by
  rw [lastOn_eq_map, chunk30_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 31 pass `RingRow.check`. -/
theorem chunk31_check : chunk31.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 31. -/
theorem chunk31_values : chunk31.map RingRow.invariant = [2724052030990086736] := by
  decide +kernel

/-- The invariant increases along chunk 31 from 2679328518501296539. -/
theorem chunk31_ascending : ascendingOn RingRow.invariant 2679328518501296539 chunk31 = true := by
  rw [ascendingOn_eq_map, chunk31_values]
  decide

/-- The invariant of the last row of chunk 31. -/
theorem chunk31_last : lastOn RingRow.invariant 2679328518501296539 chunk31 = 2724052030990086736 := by
  rw [lastOn_eq_map, chunk31_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 32 pass `RingRow.check`. -/
theorem chunk32_check : chunk32.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 32. -/
theorem chunk32_values : chunk32.map RingRow.invariant = [3051333439783594584] := by
  decide +kernel

/-- The invariant increases along chunk 32 from 2724052030990086736. -/
theorem chunk32_ascending : ascendingOn RingRow.invariant 2724052030990086736 chunk32 = true := by
  rw [ascendingOn_eq_map, chunk32_values]
  decide

/-- The invariant of the last row of chunk 32. -/
theorem chunk32_last : lastOn RingRow.invariant 2724052030990086736 chunk32 = 3051333439783594584 := by
  rw [lastOn_eq_map, chunk32_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 33 pass `RingRow.check`. -/
theorem chunk33_check : chunk33.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 33. -/
theorem chunk33_values : chunk33.map RingRow.invariant = [3091544276335509704] := by
  decide +kernel

/-- The invariant increases along chunk 33 from 3051333439783594584. -/
theorem chunk33_ascending : ascendingOn RingRow.invariant 3051333439783594584 chunk33 = true := by
  rw [ascendingOn_eq_map, chunk33_values]
  decide

/-- The invariant of the last row of chunk 33. -/
theorem chunk33_last : lastOn RingRow.invariant 3051333439783594584 chunk33 = 3091544276335509704 := by
  rw [lastOn_eq_map, chunk33_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 34 pass `RingRow.check`. -/
theorem chunk34_check : chunk34.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 34. -/
theorem chunk34_values : chunk34.map RingRow.invariant = [3148593480988072916] := by
  decide +kernel

/-- The invariant increases along chunk 34 from 3091544276335509704. -/
theorem chunk34_ascending : ascendingOn RingRow.invariant 3091544276335509704 chunk34 = true := by
  rw [ascendingOn_eq_map, chunk34_values]
  decide

/-- The invariant of the last row of chunk 34. -/
theorem chunk34_last : lastOn RingRow.invariant 3091544276335509704 chunk34 = 3148593480988072916 := by
  rw [lastOn_eq_map, chunk34_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 35 pass `RingRow.check`. -/
theorem chunk35_check : chunk35.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 35. -/
theorem chunk35_values : chunk35.map RingRow.invariant = [3306203295440423900] := by
  decide +kernel

/-- The invariant increases along chunk 35 from 3148593480988072916. -/
theorem chunk35_ascending : ascendingOn RingRow.invariant 3148593480988072916 chunk35 = true := by
  rw [ascendingOn_eq_map, chunk35_values]
  decide

/-- The invariant of the last row of chunk 35. -/
theorem chunk35_last : lastOn RingRow.invariant 3148593480988072916 chunk35 = 3306203295440423900 := by
  rw [lastOn_eq_map, chunk35_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 36 pass `RingRow.check`. -/
theorem chunk36_check : chunk36.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 36. -/
theorem chunk36_values : chunk36.map RingRow.invariant = [3569724119600934376] := by
  decide +kernel

/-- The invariant increases along chunk 36 from 3306203295440423900. -/
theorem chunk36_ascending : ascendingOn RingRow.invariant 3306203295440423900 chunk36 = true := by
  rw [ascendingOn_eq_map, chunk36_values]
  decide

/-- The invariant of the last row of chunk 36. -/
theorem chunk36_last : lastOn RingRow.invariant 3306203295440423900 chunk36 = 3569724119600934376 := by
  rw [lastOn_eq_map, chunk36_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 37 pass `RingRow.check`. -/
theorem chunk37_check : chunk37.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 37. -/
theorem chunk37_values : chunk37.map RingRow.invariant = [3737988436516841872] := by
  decide +kernel

/-- The invariant increases along chunk 37 from 3569724119600934376. -/
theorem chunk37_ascending : ascendingOn RingRow.invariant 3569724119600934376 chunk37 = true := by
  rw [ascendingOn_eq_map, chunk37_values]
  decide

/-- The invariant of the last row of chunk 37. -/
theorem chunk37_last : lastOn RingRow.invariant 3569724119600934376 chunk37 = 3737988436516841872 := by
  rw [lastOn_eq_map, chunk37_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 38 pass `RingRow.check`. -/
theorem chunk38_check : chunk38.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 38. -/
theorem chunk38_values : chunk38.map RingRow.invariant = [4112328429083950491] := by
  decide +kernel

/-- The invariant increases along chunk 38 from 3737988436516841872. -/
theorem chunk38_ascending : ascendingOn RingRow.invariant 3737988436516841872 chunk38 = true := by
  rw [ascendingOn_eq_map, chunk38_values]
  decide

/-- The invariant of the last row of chunk 38. -/
theorem chunk38_last : lastOn RingRow.invariant 3737988436516841872 chunk38 = 4112328429083950491 := by
  rw [lastOn_eq_map, chunk38_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 39 pass `RingRow.check`. -/
theorem chunk39_check : chunk39.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 39. -/
theorem chunk39_values : chunk39.map RingRow.invariant = [4199625808320777810] := by
  decide +kernel

/-- The invariant increases along chunk 39 from 4112328429083950491. -/
theorem chunk39_ascending : ascendingOn RingRow.invariant 4112328429083950491 chunk39 = true := by
  rw [ascendingOn_eq_map, chunk39_values]
  decide

/-- The invariant of the last row of chunk 39. -/
theorem chunk39_last : lastOn RingRow.invariant 4112328429083950491 chunk39 = 4199625808320777810 := by
  rw [lastOn_eq_map, chunk39_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 40 pass `RingRow.check`. -/
theorem chunk40_check : chunk40.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 40. -/
theorem chunk40_values : chunk40.map RingRow.invariant = [4585871354334160304] := by
  decide +kernel

/-- The invariant increases along chunk 40 from 4199625808320777810. -/
theorem chunk40_ascending : ascendingOn RingRow.invariant 4199625808320777810 chunk40 = true := by
  rw [ascendingOn_eq_map, chunk40_values]
  decide

/-- The invariant of the last row of chunk 40. -/
theorem chunk40_last : lastOn RingRow.invariant 4199625808320777810 chunk40 = 4585871354334160304 := by
  rw [lastOn_eq_map, chunk40_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 41 pass `RingRow.check`. -/
theorem chunk41_check : chunk41.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 41. -/
theorem chunk41_values : chunk41.map RingRow.invariant = [4617571190606103736] := by
  decide +kernel

/-- The invariant increases along chunk 41 from 4585871354334160304. -/
theorem chunk41_ascending : ascendingOn RingRow.invariant 4585871354334160304 chunk41 = true := by
  rw [ascendingOn_eq_map, chunk41_values]
  decide

/-- The invariant of the last row of chunk 41. -/
theorem chunk41_last : lastOn RingRow.invariant 4585871354334160304 chunk41 = 4617571190606103736 := by
  rw [lastOn_eq_map, chunk41_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 42 pass `RingRow.check`. -/
theorem chunk42_check : chunk42.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 42. -/
theorem chunk42_values : chunk42.map RingRow.invariant = [4818303150345694840] := by
  decide +kernel

/-- The invariant increases along chunk 42 from 4617571190606103736. -/
theorem chunk42_ascending : ascendingOn RingRow.invariant 4617571190606103736 chunk42 = true := by
  rw [ascendingOn_eq_map, chunk42_values]
  decide

/-- The invariant of the last row of chunk 42. -/
theorem chunk42_last : lastOn RingRow.invariant 4617571190606103736 chunk42 = 4818303150345694840 := by
  rw [lastOn_eq_map, chunk42_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 43 pass `RingRow.check`. -/
theorem chunk43_check : chunk43.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 43. -/
theorem chunk43_values : chunk43.map RingRow.invariant = [4875241682006625787] := by
  decide +kernel

/-- The invariant increases along chunk 43 from 4818303150345694840. -/
theorem chunk43_ascending : ascendingOn RingRow.invariant 4818303150345694840 chunk43 = true := by
  rw [ascendingOn_eq_map, chunk43_values]
  decide

/-- The invariant of the last row of chunk 43. -/
theorem chunk43_last : lastOn RingRow.invariant 4818303150345694840 chunk43 = 4875241682006625787 := by
  rw [lastOn_eq_map, chunk43_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 44 pass `RingRow.check`. -/
theorem chunk44_check : chunk44.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 44. -/
theorem chunk44_values : chunk44.map RingRow.invariant = [4880445616707788144] := by
  decide +kernel

/-- The invariant increases along chunk 44 from 4875241682006625787. -/
theorem chunk44_ascending : ascendingOn RingRow.invariant 4875241682006625787 chunk44 = true := by
  rw [ascendingOn_eq_map, chunk44_values]
  decide

/-- The invariant of the last row of chunk 44. -/
theorem chunk44_last : lastOn RingRow.invariant 4875241682006625787 chunk44 = 4880445616707788144 := by
  rw [lastOn_eq_map, chunk44_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 45 pass `RingRow.check`. -/
theorem chunk45_check : chunk45.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 45. -/
theorem chunk45_values : chunk45.map RingRow.invariant = [4885032663775982000] := by
  decide +kernel

/-- The invariant increases along chunk 45 from 4880445616707788144. -/
theorem chunk45_ascending : ascendingOn RingRow.invariant 4880445616707788144 chunk45 = true := by
  rw [ascendingOn_eq_map, chunk45_values]
  decide

/-- The invariant of the last row of chunk 45. -/
theorem chunk45_last : lastOn RingRow.invariant 4880445616707788144 chunk45 = 4885032663775982000 := by
  rw [lastOn_eq_map, chunk45_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 46 pass `RingRow.check`. -/
theorem chunk46_check : chunk46.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 46. -/
theorem chunk46_values : chunk46.map RingRow.invariant = [4887531986436749904] := by
  decide +kernel

/-- The invariant increases along chunk 46 from 4885032663775982000. -/
theorem chunk46_ascending : ascendingOn RingRow.invariant 4885032663775982000 chunk46 = true := by
  rw [ascendingOn_eq_map, chunk46_values]
  decide

/-- The invariant of the last row of chunk 46. -/
theorem chunk46_last : lastOn RingRow.invariant 4885032663775982000 chunk46 = 4887531986436749904 := by
  rw [lastOn_eq_map, chunk46_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 47 pass `RingRow.check`. -/
theorem chunk47_check : chunk47.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 47. -/
theorem chunk47_values : chunk47.map RingRow.invariant = [4956800261517070448] := by
  decide +kernel

/-- The invariant increases along chunk 47 from 4887531986436749904. -/
theorem chunk47_ascending : ascendingOn RingRow.invariant 4887531986436749904 chunk47 = true := by
  rw [ascendingOn_eq_map, chunk47_values]
  decide

/-- The invariant of the last row of chunk 47. -/
theorem chunk47_last : lastOn RingRow.invariant 4887531986436749904 chunk47 = 4956800261517070448 := by
  rw [lastOn_eq_map, chunk47_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 48 pass `RingRow.check`. -/
theorem chunk48_check : chunk48.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 48. -/
theorem chunk48_values : chunk48.map RingRow.invariant = [5005005952106454160] := by
  decide +kernel

/-- The invariant increases along chunk 48 from 4956800261517070448. -/
theorem chunk48_ascending : ascendingOn RingRow.invariant 4956800261517070448 chunk48 = true := by
  rw [ascendingOn_eq_map, chunk48_values]
  decide

/-- The invariant of the last row of chunk 48. -/
theorem chunk48_last : lastOn RingRow.invariant 4956800261517070448 chunk48 = 5005005952106454160 := by
  rw [lastOn_eq_map, chunk48_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 49 pass `RingRow.check`. -/
theorem chunk49_check : chunk49.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 49. -/
theorem chunk49_values : chunk49.map RingRow.invariant = [5040604942956295995] := by
  decide +kernel

/-- The invariant increases along chunk 49 from 5005005952106454160. -/
theorem chunk49_ascending : ascendingOn RingRow.invariant 5005005952106454160 chunk49 = true := by
  rw [ascendingOn_eq_map, chunk49_values]
  decide

/-- The invariant of the last row of chunk 49. -/
theorem chunk49_last : lastOn RingRow.invariant 5005005952106454160 chunk49 = 5040604942956295995 := by
  rw [lastOn_eq_map, chunk49_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 50 pass `RingRow.check`. -/
theorem chunk50_check : chunk50.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 50. -/
theorem chunk50_values : chunk50.map RingRow.invariant = [5063323572381495248] := by
  decide +kernel

/-- The invariant increases along chunk 50 from 5040604942956295995. -/
theorem chunk50_ascending : ascendingOn RingRow.invariant 5040604942956295995 chunk50 = true := by
  rw [ascendingOn_eq_map, chunk50_values]
  decide

/-- The invariant of the last row of chunk 50. -/
theorem chunk50_last : lastOn RingRow.invariant 5040604942956295995 chunk50 = 5063323572381495248 := by
  rw [lastOn_eq_map, chunk50_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 51 pass `RingRow.check`. -/
theorem chunk51_check : chunk51.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 51. -/
theorem chunk51_values : chunk51.map RingRow.invariant = [5145581632222095672] := by
  decide +kernel

/-- The invariant increases along chunk 51 from 5063323572381495248. -/
theorem chunk51_ascending : ascendingOn RingRow.invariant 5063323572381495248 chunk51 = true := by
  rw [ascendingOn_eq_map, chunk51_values]
  decide

/-- The invariant of the last row of chunk 51. -/
theorem chunk51_last : lastOn RingRow.invariant 5063323572381495248 chunk51 = 5145581632222095672 := by
  rw [lastOn_eq_map, chunk51_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 52 pass `RingRow.check`. -/
theorem chunk52_check : chunk52.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 52. -/
theorem chunk52_values : chunk52.map RingRow.invariant = [5339936588659064848] := by
  decide +kernel

/-- The invariant increases along chunk 52 from 5145581632222095672. -/
theorem chunk52_ascending : ascendingOn RingRow.invariant 5145581632222095672 chunk52 = true := by
  rw [ascendingOn_eq_map, chunk52_values]
  decide

/-- The invariant of the last row of chunk 52. -/
theorem chunk52_last : lastOn RingRow.invariant 5145581632222095672 chunk52 = 5339936588659064848 := by
  rw [lastOn_eq_map, chunk52_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 53 pass `RingRow.check`. -/
theorem chunk53_check : chunk53.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 53. -/
theorem chunk53_values : chunk53.map RingRow.invariant = [5573358815376279209] := by
  decide +kernel

/-- The invariant increases along chunk 53 from 5339936588659064848. -/
theorem chunk53_ascending : ascendingOn RingRow.invariant 5339936588659064848 chunk53 = true := by
  rw [ascendingOn_eq_map, chunk53_values]
  decide

/-- The invariant of the last row of chunk 53. -/
theorem chunk53_last : lastOn RingRow.invariant 5339936588659064848 chunk53 = 5573358815376279209 := by
  rw [lastOn_eq_map, chunk53_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 54 pass `RingRow.check`. -/
theorem chunk54_check : chunk54.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 54. -/
theorem chunk54_values : chunk54.map RingRow.invariant = [5673867345316392432] := by
  decide +kernel

/-- The invariant increases along chunk 54 from 5573358815376279209. -/
theorem chunk54_ascending : ascendingOn RingRow.invariant 5573358815376279209 chunk54 = true := by
  rw [ascendingOn_eq_map, chunk54_values]
  decide

/-- The invariant of the last row of chunk 54. -/
theorem chunk54_last : lastOn RingRow.invariant 5573358815376279209 chunk54 = 5673867345316392432 := by
  rw [lastOn_eq_map, chunk54_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 55 pass `RingRow.check`. -/
theorem chunk55_check : chunk55.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 55. -/
theorem chunk55_values : chunk55.map RingRow.invariant = [5869213913349170014] := by
  decide +kernel

/-- The invariant increases along chunk 55 from 5673867345316392432. -/
theorem chunk55_ascending : ascendingOn RingRow.invariant 5673867345316392432 chunk55 = true := by
  rw [ascendingOn_eq_map, chunk55_values]
  decide

/-- The invariant of the last row of chunk 55. -/
theorem chunk55_last : lastOn RingRow.invariant 5673867345316392432 chunk55 = 5869213913349170014 := by
  rw [lastOn_eq_map, chunk55_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 56 pass `RingRow.check`. -/
theorem chunk56_check : chunk56.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 56. -/
theorem chunk56_values : chunk56.map RingRow.invariant = [6019990609749234236] := by
  decide +kernel

/-- The invariant increases along chunk 56 from 5869213913349170014. -/
theorem chunk56_ascending : ascendingOn RingRow.invariant 5869213913349170014 chunk56 = true := by
  rw [ascendingOn_eq_map, chunk56_values]
  decide

/-- The invariant of the last row of chunk 56. -/
theorem chunk56_last : lastOn RingRow.invariant 5869213913349170014 chunk56 = 6019990609749234236 := by
  rw [lastOn_eq_map, chunk56_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 57 pass `RingRow.check`. -/
theorem chunk57_check : chunk57.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 57. -/
theorem chunk57_values : chunk57.map RingRow.invariant = [6021774534187075826] := by
  decide +kernel

/-- The invariant increases along chunk 57 from 6019990609749234236. -/
theorem chunk57_ascending : ascendingOn RingRow.invariant 6019990609749234236 chunk57 = true := by
  rw [ascendingOn_eq_map, chunk57_values]
  decide

/-- The invariant of the last row of chunk 57. -/
theorem chunk57_last : lastOn RingRow.invariant 6019990609749234236 chunk57 = 6021774534187075826 := by
  rw [lastOn_eq_map, chunk57_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 58 pass `RingRow.check`. -/
theorem chunk58_check : chunk58.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 58. -/
theorem chunk58_values : chunk58.map RingRow.invariant = [6038706753127716116] := by
  decide +kernel

/-- The invariant increases along chunk 58 from 6021774534187075826. -/
theorem chunk58_ascending : ascendingOn RingRow.invariant 6021774534187075826 chunk58 = true := by
  rw [ascendingOn_eq_map, chunk58_values]
  decide

/-- The invariant of the last row of chunk 58. -/
theorem chunk58_last : lastOn RingRow.invariant 6021774534187075826 chunk58 = 6038706753127716116 := by
  rw [lastOn_eq_map, chunk58_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 59 pass `RingRow.check`. -/
theorem chunk59_check : chunk59.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 59. -/
theorem chunk59_values : chunk59.map RingRow.invariant = [6344292239447189584] := by
  decide +kernel

/-- The invariant increases along chunk 59 from 6038706753127716116. -/
theorem chunk59_ascending : ascendingOn RingRow.invariant 6038706753127716116 chunk59 = true := by
  rw [ascendingOn_eq_map, chunk59_values]
  decide

/-- The invariant of the last row of chunk 59. -/
theorem chunk59_last : lastOn RingRow.invariant 6038706753127716116 chunk59 = 6344292239447189584 := by
  rw [lastOn_eq_map, chunk59_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 60 pass `RingRow.check`. -/
theorem chunk60_check : chunk60.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 60. -/
theorem chunk60_values : chunk60.map RingRow.invariant = [6352855385051267144] := by
  decide +kernel

/-- The invariant increases along chunk 60 from 6344292239447189584. -/
theorem chunk60_ascending : ascendingOn RingRow.invariant 6344292239447189584 chunk60 = true := by
  rw [ascendingOn_eq_map, chunk60_values]
  decide

/-- The invariant of the last row of chunk 60. -/
theorem chunk60_last : lastOn RingRow.invariant 6344292239447189584 chunk60 = 6352855385051267144 := by
  rw [lastOn_eq_map, chunk60_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 61 pass `RingRow.check`. -/
theorem chunk61_check : chunk61.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 61. -/
theorem chunk61_values : chunk61.map RingRow.invariant = [6660080925895052336] := by
  decide +kernel

/-- The invariant increases along chunk 61 from 6352855385051267144. -/
theorem chunk61_ascending : ascendingOn RingRow.invariant 6352855385051267144 chunk61 = true := by
  rw [ascendingOn_eq_map, chunk61_values]
  decide

/-- The invariant of the last row of chunk 61. -/
theorem chunk61_last : lastOn RingRow.invariant 6352855385051267144 chunk61 = 6660080925895052336 := by
  rw [lastOn_eq_map, chunk61_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 62 pass `RingRow.check`. -/
theorem chunk62_check : chunk62.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 62. -/
theorem chunk62_values : chunk62.map RingRow.invariant = [6788336103957482224] := by
  decide +kernel

/-- The invariant increases along chunk 62 from 6660080925895052336. -/
theorem chunk62_ascending : ascendingOn RingRow.invariant 6660080925895052336 chunk62 = true := by
  rw [ascendingOn_eq_map, chunk62_values]
  decide

/-- The invariant of the last row of chunk 62. -/
theorem chunk62_last : lastOn RingRow.invariant 6660080925895052336 chunk62 = 6788336103957482224 := by
  rw [lastOn_eq_map, chunk62_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 63 pass `RingRow.check`. -/
theorem chunk63_check : chunk63.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 63. -/
theorem chunk63_values : chunk63.map RingRow.invariant = [6903605194198624336] := by
  decide +kernel

/-- The invariant increases along chunk 63 from 6788336103957482224. -/
theorem chunk63_ascending : ascendingOn RingRow.invariant 6788336103957482224 chunk63 = true := by
  rw [ascendingOn_eq_map, chunk63_values]
  decide

/-- The invariant of the last row of chunk 63. -/
theorem chunk63_last : lastOn RingRow.invariant 6788336103957482224 chunk63 = 6903605194198624336 := by
  rw [lastOn_eq_map, chunk63_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 64 pass `RingRow.check`. -/
theorem chunk64_check : chunk64.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 64. -/
theorem chunk64_values : chunk64.map RingRow.invariant = [6915841643707258104] := by
  decide +kernel

/-- The invariant increases along chunk 64 from 6903605194198624336. -/
theorem chunk64_ascending : ascendingOn RingRow.invariant 6903605194198624336 chunk64 = true := by
  rw [ascendingOn_eq_map, chunk64_values]
  decide

/-- The invariant of the last row of chunk 64. -/
theorem chunk64_last : lastOn RingRow.invariant 6903605194198624336 chunk64 = 6915841643707258104 := by
  rw [lastOn_eq_map, chunk64_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 65 pass `RingRow.check`. -/
theorem chunk65_check : chunk65.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 65. -/
theorem chunk65_values : chunk65.map RingRow.invariant = [6950610885977808315] := by
  decide +kernel

/-- The invariant increases along chunk 65 from 6915841643707258104. -/
theorem chunk65_ascending : ascendingOn RingRow.invariant 6915841643707258104 chunk65 = true := by
  rw [ascendingOn_eq_map, chunk65_values]
  decide

/-- The invariant of the last row of chunk 65. -/
theorem chunk65_last : lastOn RingRow.invariant 6915841643707258104 chunk65 = 6950610885977808315 := by
  rw [lastOn_eq_map, chunk65_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 66 pass `RingRow.check`. -/
theorem chunk66_check : chunk66.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 66. -/
theorem chunk66_values : chunk66.map RingRow.invariant = [7030156627458112106] := by
  decide +kernel

/-- The invariant increases along chunk 66 from 6950610885977808315. -/
theorem chunk66_ascending : ascendingOn RingRow.invariant 6950610885977808315 chunk66 = true := by
  rw [ascendingOn_eq_map, chunk66_values]
  decide

/-- The invariant of the last row of chunk 66. -/
theorem chunk66_last : lastOn RingRow.invariant 6950610885977808315 chunk66 = 7030156627458112106 := by
  rw [lastOn_eq_map, chunk66_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 67 pass `RingRow.check`. -/
theorem chunk67_check : chunk67.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 67. -/
theorem chunk67_values : chunk67.map RingRow.invariant = [7331039877074281560] := by
  decide +kernel

/-- The invariant increases along chunk 67 from 7030156627458112106. -/
theorem chunk67_ascending : ascendingOn RingRow.invariant 7030156627458112106 chunk67 = true := by
  rw [ascendingOn_eq_map, chunk67_values]
  decide

/-- The invariant of the last row of chunk 67. -/
theorem chunk67_last : lastOn RingRow.invariant 7030156627458112106 chunk67 = 7331039877074281560 := by
  rw [lastOn_eq_map, chunk67_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 68 pass `RingRow.check`. -/
theorem chunk68_check : chunk68.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 68. -/
theorem chunk68_values : chunk68.map RingRow.invariant = [7374035649307659024] := by
  decide +kernel

/-- The invariant increases along chunk 68 from 7331039877074281560. -/
theorem chunk68_ascending : ascendingOn RingRow.invariant 7331039877074281560 chunk68 = true := by
  rw [ascendingOn_eq_map, chunk68_values]
  decide

/-- The invariant of the last row of chunk 68. -/
theorem chunk68_last : lastOn RingRow.invariant 7331039877074281560 chunk68 = 7374035649307659024 := by
  rw [lastOn_eq_map, chunk68_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 69 pass `RingRow.check`. -/
theorem chunk69_check : chunk69.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 69. -/
theorem chunk69_values : chunk69.map RingRow.invariant = [7444966475327536246] := by
  decide +kernel

/-- The invariant increases along chunk 69 from 7374035649307659024. -/
theorem chunk69_ascending : ascendingOn RingRow.invariant 7374035649307659024 chunk69 = true := by
  rw [ascendingOn_eq_map, chunk69_values]
  decide

/-- The invariant of the last row of chunk 69. -/
theorem chunk69_last : lastOn RingRow.invariant 7374035649307659024 chunk69 = 7444966475327536246 := by
  rw [lastOn_eq_map, chunk69_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 70 pass `RingRow.check`. -/
theorem chunk70_check : chunk70.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 70. -/
theorem chunk70_values : chunk70.map RingRow.invariant = [7592413747701038416] := by
  decide +kernel

/-- The invariant increases along chunk 70 from 7444966475327536246. -/
theorem chunk70_ascending : ascendingOn RingRow.invariant 7444966475327536246 chunk70 = true := by
  rw [ascendingOn_eq_map, chunk70_values]
  decide

/-- The invariant of the last row of chunk 70. -/
theorem chunk70_last : lastOn RingRow.invariant 7444966475327536246 chunk70 = 7592413747701038416 := by
  rw [lastOn_eq_map, chunk70_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 71 pass `RingRow.check`. -/
theorem chunk71_check : chunk71.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 71. -/
theorem chunk71_values : chunk71.map RingRow.invariant = [7712531753352910704] := by
  decide +kernel

/-- The invariant increases along chunk 71 from 7592413747701038416. -/
theorem chunk71_ascending : ascendingOn RingRow.invariant 7592413747701038416 chunk71 = true := by
  rw [ascendingOn_eq_map, chunk71_values]
  decide

/-- The invariant of the last row of chunk 71. -/
theorem chunk71_last : lastOn RingRow.invariant 7592413747701038416 chunk71 = 7712531753352910704 := by
  rw [lastOn_eq_map, chunk71_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 72 pass `RingRow.check`. -/
theorem chunk72_check : chunk72.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 72. -/
theorem chunk72_values : chunk72.map RingRow.invariant = [7798640896366913744] := by
  decide +kernel

/-- The invariant increases along chunk 72 from 7712531753352910704. -/
theorem chunk72_ascending : ascendingOn RingRow.invariant 7712531753352910704 chunk72 = true := by
  rw [ascendingOn_eq_map, chunk72_values]
  decide

/-- The invariant of the last row of chunk 72. -/
theorem chunk72_last : lastOn RingRow.invariant 7712531753352910704 chunk72 = 7798640896366913744 := by
  rw [lastOn_eq_map, chunk72_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 73 pass `RingRow.check`. -/
theorem chunk73_check : chunk73.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 73. -/
theorem chunk73_values : chunk73.map RingRow.invariant = [7844590384532742184] := by
  decide +kernel

/-- The invariant increases along chunk 73 from 7798640896366913744. -/
theorem chunk73_ascending : ascendingOn RingRow.invariant 7798640896366913744 chunk73 = true := by
  rw [ascendingOn_eq_map, chunk73_values]
  decide

/-- The invariant of the last row of chunk 73. -/
theorem chunk73_last : lastOn RingRow.invariant 7798640896366913744 chunk73 = 7844590384532742184 := by
  rw [lastOn_eq_map, chunk73_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 74 pass `RingRow.check`. -/
theorem chunk74_check : chunk74.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 74. -/
theorem chunk74_values : chunk74.map RingRow.invariant = [7879772561016619064] := by
  decide +kernel

/-- The invariant increases along chunk 74 from 7844590384532742184. -/
theorem chunk74_ascending : ascendingOn RingRow.invariant 7844590384532742184 chunk74 = true := by
  rw [ascendingOn_eq_map, chunk74_values]
  decide

/-- The invariant of the last row of chunk 74. -/
theorem chunk74_last : lastOn RingRow.invariant 7844590384532742184 chunk74 = 7879772561016619064 := by
  rw [lastOn_eq_map, chunk74_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 75 pass `RingRow.check`. -/
theorem chunk75_check : chunk75.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 75. -/
theorem chunk75_values : chunk75.map RingRow.invariant = [7991692043562971015] := by
  decide +kernel

/-- The invariant increases along chunk 75 from 7879772561016619064. -/
theorem chunk75_ascending : ascendingOn RingRow.invariant 7879772561016619064 chunk75 = true := by
  rw [ascendingOn_eq_map, chunk75_values]
  decide

/-- The invariant of the last row of chunk 75. -/
theorem chunk75_last : lastOn RingRow.invariant 7879772561016619064 chunk75 = 7991692043562971015 := by
  rw [lastOn_eq_map, chunk75_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 76 pass `RingRow.check`. -/
theorem chunk76_check : chunk76.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 76. -/
theorem chunk76_values : chunk76.map RingRow.invariant = [8055647509967795760] := by
  decide +kernel

/-- The invariant increases along chunk 76 from 7991692043562971015. -/
theorem chunk76_ascending : ascendingOn RingRow.invariant 7991692043562971015 chunk76 = true := by
  rw [ascendingOn_eq_map, chunk76_values]
  decide

/-- The invariant of the last row of chunk 76. -/
theorem chunk76_last : lastOn RingRow.invariant 7991692043562971015 chunk76 = 8055647509967795760 := by
  rw [lastOn_eq_map, chunk76_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 77 pass `RingRow.check`. -/
theorem chunk77_check : chunk77.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 77. -/
theorem chunk77_values : chunk77.map RingRow.invariant = [8114297132428302668] := by
  decide +kernel

/-- The invariant increases along chunk 77 from 8055647509967795760. -/
theorem chunk77_ascending : ascendingOn RingRow.invariant 8055647509967795760 chunk77 = true := by
  rw [ascendingOn_eq_map, chunk77_values]
  decide

/-- The invariant of the last row of chunk 77. -/
theorem chunk77_last : lastOn RingRow.invariant 8055647509967795760 chunk77 = 8114297132428302668 := by
  rw [lastOn_eq_map, chunk77_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 78 pass `RingRow.check`. -/
theorem chunk78_check : chunk78.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 78. -/
theorem chunk78_values : chunk78.map RingRow.invariant = [8139016218341221458] := by
  decide +kernel

/-- The invariant increases along chunk 78 from 8114297132428302668. -/
theorem chunk78_ascending : ascendingOn RingRow.invariant 8114297132428302668 chunk78 = true := by
  rw [ascendingOn_eq_map, chunk78_values]
  decide

/-- The invariant of the last row of chunk 78. -/
theorem chunk78_last : lastOn RingRow.invariant 8114297132428302668 chunk78 = 8139016218341221458 := by
  rw [lastOn_eq_map, chunk78_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 79 pass `RingRow.check`. -/
theorem chunk79_check : chunk79.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 79. -/
theorem chunk79_values : chunk79.map RingRow.invariant = [8225259878697879396] := by
  decide +kernel

/-- The invariant increases along chunk 79 from 8139016218341221458. -/
theorem chunk79_ascending : ascendingOn RingRow.invariant 8139016218341221458 chunk79 = true := by
  rw [ascendingOn_eq_map, chunk79_values]
  decide

/-- The invariant of the last row of chunk 79. -/
theorem chunk79_last : lastOn RingRow.invariant 8139016218341221458 chunk79 = 8225259878697879396 := by
  rw [lastOn_eq_map, chunk79_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 80 pass `RingRow.check`. -/
theorem chunk80_check : chunk80.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 80. -/
theorem chunk80_values : chunk80.map RingRow.invariant = [8335844983986934673] := by
  decide +kernel

/-- The invariant increases along chunk 80 from 8225259878697879396. -/
theorem chunk80_ascending : ascendingOn RingRow.invariant 8225259878697879396 chunk80 = true := by
  rw [ascendingOn_eq_map, chunk80_values]
  decide

/-- The invariant of the last row of chunk 80. -/
theorem chunk80_last : lastOn RingRow.invariant 8225259878697879396 chunk80 = 8335844983986934673 := by
  rw [lastOn_eq_map, chunk80_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 81 pass `RingRow.check`. -/
theorem chunk81_check : chunk81.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 81. -/
theorem chunk81_values : chunk81.map RingRow.invariant = [8717717587555377175] := by
  decide +kernel

/-- The invariant increases along chunk 81 from 8335844983986934673. -/
theorem chunk81_ascending : ascendingOn RingRow.invariant 8335844983986934673 chunk81 = true := by
  rw [ascendingOn_eq_map, chunk81_values]
  decide

/-- The invariant of the last row of chunk 81. -/
theorem chunk81_last : lastOn RingRow.invariant 8335844983986934673 chunk81 = 8717717587555377175 := by
  rw [lastOn_eq_map, chunk81_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 82 pass `RingRow.check`. -/
theorem chunk82_check : chunk82.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 82. -/
theorem chunk82_values : chunk82.map RingRow.invariant = [8756141772806449684] := by
  decide +kernel

/-- The invariant increases along chunk 82 from 8717717587555377175. -/
theorem chunk82_ascending : ascendingOn RingRow.invariant 8717717587555377175 chunk82 = true := by
  rw [ascendingOn_eq_map, chunk82_values]
  decide

/-- The invariant of the last row of chunk 82. -/
theorem chunk82_last : lastOn RingRow.invariant 8717717587555377175 chunk82 = 8756141772806449684 := by
  rw [lastOn_eq_map, chunk82_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 83 pass `RingRow.check`. -/
theorem chunk83_check : chunk83.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 83. -/
theorem chunk83_values : chunk83.map RingRow.invariant = [8812066486360837776] := by
  decide +kernel

/-- The invariant increases along chunk 83 from 8756141772806449684. -/
theorem chunk83_ascending : ascendingOn RingRow.invariant 8756141772806449684 chunk83 = true := by
  rw [ascendingOn_eq_map, chunk83_values]
  decide

/-- The invariant of the last row of chunk 83. -/
theorem chunk83_last : lastOn RingRow.invariant 8756141772806449684 chunk83 = 8812066486360837776 := by
  rw [lastOn_eq_map, chunk83_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 84 pass `RingRow.check`. -/
theorem chunk84_check : chunk84.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 84. -/
theorem chunk84_values : chunk84.map RingRow.invariant = [8866391876907508274] := by
  decide +kernel

/-- The invariant increases along chunk 84 from 8812066486360837776. -/
theorem chunk84_ascending : ascendingOn RingRow.invariant 8812066486360837776 chunk84 = true := by
  rw [ascendingOn_eq_map, chunk84_values]
  decide

/-- The invariant of the last row of chunk 84. -/
theorem chunk84_last : lastOn RingRow.invariant 8812066486360837776 chunk84 = 8866391876907508274 := by
  rw [lastOn_eq_map, chunk84_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 85 pass `RingRow.check`. -/
theorem chunk85_check : chunk85.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 85. -/
theorem chunk85_values : chunk85.map RingRow.invariant = [8928322987826552208] := by
  decide +kernel

/-- The invariant increases along chunk 85 from 8866391876907508274. -/
theorem chunk85_ascending : ascendingOn RingRow.invariant 8866391876907508274 chunk85 = true := by
  rw [ascendingOn_eq_map, chunk85_values]
  decide

/-- The invariant of the last row of chunk 85. -/
theorem chunk85_last : lastOn RingRow.invariant 8866391876907508274 chunk85 = 8928322987826552208 := by
  rw [lastOn_eq_map, chunk85_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 86 pass `RingRow.check`. -/
theorem chunk86_check : chunk86.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 86. -/
theorem chunk86_values : chunk86.map RingRow.invariant = [8937573377690507190] := by
  decide +kernel

/-- The invariant increases along chunk 86 from 8928322987826552208. -/
theorem chunk86_ascending : ascendingOn RingRow.invariant 8928322987826552208 chunk86 = true := by
  rw [ascendingOn_eq_map, chunk86_values]
  decide

/-- The invariant of the last row of chunk 86. -/
theorem chunk86_last : lastOn RingRow.invariant 8928322987826552208 chunk86 = 8937573377690507190 := by
  rw [lastOn_eq_map, chunk86_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 87 pass `RingRow.check`. -/
theorem chunk87_check : chunk87.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 87. -/
theorem chunk87_values : chunk87.map RingRow.invariant = [8942986369172036368] := by
  decide +kernel

/-- The invariant increases along chunk 87 from 8937573377690507190. -/
theorem chunk87_ascending : ascendingOn RingRow.invariant 8937573377690507190 chunk87 = true := by
  rw [ascendingOn_eq_map, chunk87_values]
  decide

/-- The invariant of the last row of chunk 87. -/
theorem chunk87_last : lastOn RingRow.invariant 8937573377690507190 chunk87 = 8942986369172036368 := by
  rw [lastOn_eq_map, chunk87_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 88 pass `RingRow.check`. -/
theorem chunk88_check : chunk88.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 88. -/
theorem chunk88_values : chunk88.map RingRow.invariant = [9080977694865088816] := by
  decide +kernel

/-- The invariant increases along chunk 88 from 8942986369172036368. -/
theorem chunk88_ascending : ascendingOn RingRow.invariant 8942986369172036368 chunk88 = true := by
  rw [ascendingOn_eq_map, chunk88_values]
  decide

/-- The invariant of the last row of chunk 88. -/
theorem chunk88_last : lastOn RingRow.invariant 8942986369172036368 chunk88 = 9080977694865088816 := by
  rw [lastOn_eq_map, chunk88_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 89 pass `RingRow.check`. -/
theorem chunk89_check : chunk89.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 89. -/
theorem chunk89_values : chunk89.map RingRow.invariant = [9091407521455116432] := by
  decide +kernel

/-- The invariant increases along chunk 89 from 9080977694865088816. -/
theorem chunk89_ascending : ascendingOn RingRow.invariant 9080977694865088816 chunk89 = true := by
  rw [ascendingOn_eq_map, chunk89_values]
  decide

/-- The invariant of the last row of chunk 89. -/
theorem chunk89_last : lastOn RingRow.invariant 9080977694865088816 chunk89 = 9091407521455116432 := by
  rw [lastOn_eq_map, chunk89_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 90 pass `RingRow.check`. -/
theorem chunk90_check : chunk90.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 90. -/
theorem chunk90_values : chunk90.map RingRow.invariant = [9186597081917308848] := by
  decide +kernel

/-- The invariant increases along chunk 90 from 9091407521455116432. -/
theorem chunk90_ascending : ascendingOn RingRow.invariant 9091407521455116432 chunk90 = true := by
  rw [ascendingOn_eq_map, chunk90_values]
  decide

/-- The invariant of the last row of chunk 90. -/
theorem chunk90_last : lastOn RingRow.invariant 9091407521455116432 chunk90 = 9186597081917308848 := by
  rw [lastOn_eq_map, chunk90_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 91 pass `RingRow.check`. -/
theorem chunk91_check : chunk91.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 91. -/
theorem chunk91_values : chunk91.map RingRow.invariant = [9246633087591197820] := by
  decide +kernel

/-- The invariant increases along chunk 91 from 9186597081917308848. -/
theorem chunk91_ascending : ascendingOn RingRow.invariant 9186597081917308848 chunk91 = true := by
  rw [ascendingOn_eq_map, chunk91_values]
  decide

/-- The invariant of the last row of chunk 91. -/
theorem chunk91_last : lastOn RingRow.invariant 9186597081917308848 chunk91 = 9246633087591197820 := by
  rw [lastOn_eq_map, chunk91_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 92 pass `RingRow.check`. -/
theorem chunk92_check : chunk92.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 92. -/
theorem chunk92_values : chunk92.map RingRow.invariant = [9371236754804158064] := by
  decide +kernel

/-- The invariant increases along chunk 92 from 9246633087591197820. -/
theorem chunk92_ascending : ascendingOn RingRow.invariant 9246633087591197820 chunk92 = true := by
  rw [ascendingOn_eq_map, chunk92_values]
  decide

/-- The invariant of the last row of chunk 92. -/
theorem chunk92_last : lastOn RingRow.invariant 9246633087591197820 chunk92 = 9371236754804158064 := by
  rw [lastOn_eq_map, chunk92_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 93 pass `RingRow.check`. -/
theorem chunk93_check : chunk93.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 93. -/
theorem chunk93_values : chunk93.map RingRow.invariant = [9375808392210888080] := by
  decide +kernel

/-- The invariant increases along chunk 93 from 9371236754804158064. -/
theorem chunk93_ascending : ascendingOn RingRow.invariant 9371236754804158064 chunk93 = true := by
  rw [ascendingOn_eq_map, chunk93_values]
  decide

/-- The invariant of the last row of chunk 93. -/
theorem chunk93_last : lastOn RingRow.invariant 9371236754804158064 chunk93 = 9375808392210888080 := by
  rw [lastOn_eq_map, chunk93_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 94 pass `RingRow.check`. -/
theorem chunk94_check : chunk94.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 94. -/
theorem chunk94_values : chunk94.map RingRow.invariant = [9458353619292313874] := by
  decide +kernel

/-- The invariant increases along chunk 94 from 9375808392210888080. -/
theorem chunk94_ascending : ascendingOn RingRow.invariant 9375808392210888080 chunk94 = true := by
  rw [ascendingOn_eq_map, chunk94_values]
  decide

/-- The invariant of the last row of chunk 94. -/
theorem chunk94_last : lastOn RingRow.invariant 9375808392210888080 chunk94 = 9458353619292313874 := by
  rw [lastOn_eq_map, chunk94_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 95 pass `RingRow.check`. -/
theorem chunk95_check : chunk95.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 95. -/
theorem chunk95_values : chunk95.map RingRow.invariant = [9460976103428321648] := by
  decide +kernel

/-- The invariant increases along chunk 95 from 9458353619292313874. -/
theorem chunk95_ascending : ascendingOn RingRow.invariant 9458353619292313874 chunk95 = true := by
  rw [ascendingOn_eq_map, chunk95_values]
  decide

/-- The invariant of the last row of chunk 95. -/
theorem chunk95_last : lastOn RingRow.invariant 9458353619292313874 chunk95 = 9460976103428321648 := by
  rw [lastOn_eq_map, chunk95_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 96 pass `RingRow.check`. -/
theorem chunk96_check : chunk96.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 96. -/
theorem chunk96_values : chunk96.map RingRow.invariant = [9644826984933796891] := by
  decide +kernel

/-- The invariant increases along chunk 96 from 9460976103428321648. -/
theorem chunk96_ascending : ascendingOn RingRow.invariant 9460976103428321648 chunk96 = true := by
  rw [ascendingOn_eq_map, chunk96_values]
  decide

/-- The invariant of the last row of chunk 96. -/
theorem chunk96_last : lastOn RingRow.invariant 9460976103428321648 chunk96 = 9644826984933796891 := by
  rw [lastOn_eq_map, chunk96_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 97 pass `RingRow.check`. -/
theorem chunk97_check : chunk97.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 97. -/
theorem chunk97_values : chunk97.map RingRow.invariant = [9689784997604079225] := by
  decide +kernel

/-- The invariant increases along chunk 97 from 9644826984933796891. -/
theorem chunk97_ascending : ascendingOn RingRow.invariant 9644826984933796891 chunk97 = true := by
  rw [ascendingOn_eq_map, chunk97_values]
  decide

/-- The invariant of the last row of chunk 97. -/
theorem chunk97_last : lastOn RingRow.invariant 9644826984933796891 chunk97 = 9689784997604079225 := by
  rw [lastOn_eq_map, chunk97_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 98 pass `RingRow.check`. -/
theorem chunk98_check : chunk98.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 98. -/
theorem chunk98_values : chunk98.map RingRow.invariant = [9854752806085659960] := by
  decide +kernel

/-- The invariant increases along chunk 98 from 9689784997604079225. -/
theorem chunk98_ascending : ascendingOn RingRow.invariant 9689784997604079225 chunk98 = true := by
  rw [ascendingOn_eq_map, chunk98_values]
  decide

/-- The invariant of the last row of chunk 98. -/
theorem chunk98_last : lastOn RingRow.invariant 9689784997604079225 chunk98 = 9854752806085659960 := by
  rw [lastOn_eq_map, chunk98_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 99 pass `RingRow.check`. -/
theorem chunk99_check : chunk99.all RingRow.check = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant on the rows of chunk 99. -/
theorem chunk99_values : chunk99.map RingRow.invariant = [9941491258058537176] := by
  decide +kernel

/-- The invariant increases along chunk 99 from 9854752806085659960. -/
theorem chunk99_ascending : ascendingOn RingRow.invariant 9854752806085659960 chunk99 = true := by
  rw [ascendingOn_eq_map, chunk99_values]
  decide

/-- The invariant of the last row of chunk 99. -/
theorem chunk99_last : lastOn RingRow.invariant 9854752806085659960 chunk99 = 9941491258058537176 := by
  rw [lastOn_eq_map, chunk99_values]
  rfl

set_option maxHeartbeats 400000000 in
/-- Part 1 has 100 rows. -/
theorem rows_length : rows.length = 100 := by
  decide +kernel

/-- Every row of part 1 passes `RingRow.check`. -/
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

/-- The invariant increases along part 1 from 0. -/
theorem rows_ascending : ascendingOn RingRow.invariant 0 rows = true := by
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

/-- The invariant of the last row of part 1. -/
theorem rows_last : lastOn RingRow.invariant 0 rows = 9941491258058537176 := by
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

end Catalogue.Census.Rings1
