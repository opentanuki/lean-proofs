import Catalogue.Support.CensusSemigroups

/-! Part 6 of 6 of the monoids of order at most six: F000454. The census lists the monoids of orders 1
to 6 up to isomorphism and anti-isomorphism, each by the table of `SmallSemigroup(n, i)` of
Smallsemi, the GAP library of small semigroups by Distler and Mitchell, with its elements numbered
from `0`, and this part holds 65 of its 1565 rows. Each table is stored in the bytes of one number
`W` (`Census.TableRow`), the entry in row `i` and column `j` of a table of order `n` being byte
`n i + j` counted from the least significant byte. The rows are listed in increasing order of
`invariant true`, an invariant under isomorphism and anti-isomorphism, with the Smallsemi identifier
of each row in a comment. The checks, one theorem for each chunk of at most 12 rows, are that every
stored byte is an entry of its table and every table is associative with a two-sided identity, the
table of a monoid, and that the invariant increases. -/

namespace Catalogue.Census.Monoids6

open Catalogue.Census

/-- Chunk 0 of the rows of part 6. -/
def chunk0 : List TableRow := [
  ⟨6, 0x50403020100040401010100030103010100020101020100010101010100000000000000⟩,  -- SmallSemigroup(6, 15692)
  ⟨5, 0x4030201000303010100020102010001010101000000000000⟩,  -- SmallSemigroup(5, 1108)
  ⟨6, 0x40503020100050403020100030300010000020200000000010100000000000000000000⟩,  -- SmallSemigroup(6, 3051)
  ⟨6, 0x50403020100040101010000030100010000020100000000010000000000000000000000⟩,  -- SmallSemigroup(6, 2788)
  ⟨6, 0x50403020100040404040404030001010000020000000000010000000000000000000000⟩,  -- SmallSemigroup(6, 5643)
  ⟨6, 0x50505050505050304020100050403020100050202010000050101000000050000000000⟩,  -- SmallSemigroup(6, 9612)
  ⟨6, 0x50403020100040101010000030001010000020000010000010000000000000000000000⟩,  -- SmallSemigroup(6, 9304)
  ⟨6, 0x50503050300040401040100050503030300050403020100040401010100000000000000⟩,  -- SmallSemigroup(6, 15823)
  ⟨6, 0x50403020100040403000100030303000000020200000000010000000000000000000000⟩,  -- SmallSemigroup(6, 8167)
  ⟨6, 0x50403020100040403010100030100000000020100000000010100000000000000000000⟩,  -- SmallSemigroup(6, 3924)
  ⟨6, 0x50505050505050304020100050403020100050202000000050101000000050000000000⟩,  -- SmallSemigroup(6, 6637)
  ⟨6, 0x30300050404030300040404000004030303050403020100040403010000040403000000⟩  -- SmallSemigroup(6, 14981)
]

/-- Chunk 1 of the rows of part 6. -/
def chunk1 : List TableRow := [
  ⟨4, 0x3020100020000010100000100010100⟩,  -- SmallSemigroup(4, 32)
  ⟨5, 0x4030404040303030303040302010004030100010403000100⟩,  -- SmallSemigroup(5, 973)
  ⟨4, 0x3020100020200000100010000000000⟩,  -- SmallSemigroup(4, 105)
  ⟨6, 0x50403020100040403020100030303000100020200020100010101010001000000000100⟩,  -- SmallSemigroup(6, 14627)
  ⟨6, 0x50403020100040403020100030301020000020202000202010100020000000000020000⟩,  -- SmallSemigroup(6, 5739)
  ⟨4, 0x3020100020201000101010000000000⟩,  -- SmallSemigroup(4, 114)
  ⟨6, 0x50403020100040001000000030100000000020000000000010000000000000000000000⟩,  -- SmallSemigroup(6, 1195)
  ⟨6, 0x40505050505050404040404050401000203050400010302050402030001050403020100⟩,  -- SmallSemigroup(6, 9406)
  ⟨6, 0x40005050505000504040404050403020100050402020100050401010100050400000000⟩,  -- SmallSemigroup(6, 15910)
  ⟨6, 0x50403020100040001010000030000010000020100000000010000000000000000000000⟩,  -- SmallSemigroup(6, 1205)
  ⟨6, 0x50503020505050403020100030302030303020203020202050103020000050003020000⟩,  -- SmallSemigroup(6, 11798)
  ⟨6, 0x50505050505050403020100050302030000050203020000050100000000050000000000⟩  -- SmallSemigroup(6, 11667)
]

/-- Chunk 2 of the rows of part 6. -/
def chunk2 : List TableRow := [
  ⟨6, 0x50403020100040304000202030403020000020002000202010200020000000200020000⟩,  -- SmallSemigroup(6, 6840)
  ⟨6, 0x40502030001050403020100020302030001030203020100000100010001010001000100⟩,  -- SmallSemigroup(6, 9974)
  ⟨6, 0x50505050505050404040100050402030100050403020100050101010000050000000000⟩,  -- SmallSemigroup(6, 11707)
  ⟨6, 0x50505050505050404040100050402030100050403020100050101010001050000000100⟩,  -- SmallSemigroup(6, 11871)
  ⟨6, 0x50403020100040401010100030100000001020100000001010100000001000001010100⟩,  -- SmallSemigroup(6, 4285)
  ⟨6, 0x40503020100050403020100030300000000020200000000010100000000000000000000⟩,  -- SmallSemigroup(6, 3042)
  ⟨5, 0x4030201000303020100020200000101010000010000010100⟩,  -- SmallSemigroup(5, 466)
  ⟨6, 0x50403020100040403020100030301000200020200000000010102000000000000000000⟩,  -- SmallSemigroup(6, 5691)
  ⟨6, 0x50403020100040101000202030001000202020000000202010202020000000202020000⟩,  -- SmallSemigroup(6, 5317)
  ⟨6, 0x50403020100040303040404030303030303020403000000010403000000000403000000⟩,  -- SmallSemigroup(6, 6750)
  ⟨6, 0x50403020100040303040404030303030303020403000001010403000001000403010100⟩,  -- SmallSemigroup(6, 7035)
  ⟨6, 0x50405050505040404040404050401000203050400010302050402030001050403020100⟩  -- SmallSemigroup(6, 9502)
]

/-- Chunk 3 of the rows of part 6. -/
def chunk3 : List TableRow := [
  ⟨6, 0x50505050505050403020100050303000100050200020000050101000000050000000000⟩,  -- SmallSemigroup(6, 13970)
  ⟨6, 0x50403020100040403010100030300030303020103000000010103000000000003000000⟩,  -- SmallSemigroup(6, 4098)
  ⟨5, 0x4030201000301010000020100000001000000000000000000⟩,  -- SmallSemigroup(5, 214)
  ⟨6, 0x50403020100040001010000030100010000020100000000010000000000000000000000⟩,  -- SmallSemigroup(6, 1206)
  ⟨6, 0x50403020100040100000000030001010000020100000000010000000000000000000000⟩,  -- SmallSemigroup(6, 5253)
  ⟨4, 0x3020100020100000100000000000000⟩,  -- SmallSemigroup(4, 40)
  ⟨6, 0x50403020100040101000200030101000200020000000000010202000000000000000000⟩,  -- SmallSemigroup(6, 5270)
  ⟨6, 0x50403020100040403020100030303020000020202000000010100000000000000000000⟩,  -- SmallSemigroup(6, 8483)
  ⟨6, 0x50505050505050403020100050303000100050202000000050100000000050000000000⟩,  -- SmallSemigroup(6, 8679)
  ⟨6, 0x50403020100040402020000030003000100020002000000010100000000000000000000⟩,  -- SmallSemigroup(6, 8481)
  ⟨6, 0x50403020100040304020000030403020000020202000000010000000000000000000000⟩,  -- SmallSemigroup(6, 6467)
  ⟨6, 0x50403020100040303040404030303030303020403010000010403000000000403000000⟩  -- SmallSemigroup(6, 9650)
]

/-- Chunk 4 of the rows of part 6. -/
def chunk4 : List TableRow := [
  ⟨6, 0x50403020100040403020100030303030303020200020000010100000000000000000000⟩,  -- SmallSemigroup(6, 13271)
  ⟨5, 0x4030204040303020303020202020204030200010403020100⟩,  -- SmallSemigroup(5, 993)
  ⟨6, 0x20202000503020202000403020202000303000000030202050403020100030303020000⟩,  -- SmallSemigroup(6, 15945)
  ⟨6, 0x50403020100040304040404030403030303020403000000010403000000000403000000⟩,  -- SmallSemigroup(6, 6751)
  ⟨5, 0x4030201000303030303020002000001000001000000000000⟩,  -- SmallSemigroup(5, 1045)
  ⟨6, 0x50403020100040400000000030002030000020003020000010000000000000000000000⟩,  -- SmallSemigroup(6, 10820)
  ⟨6, 0x50403020100040403020100030302020100020202020100010101010000000000000000⟩,  -- SmallSemigroup(6, 11580)
  ⟨6, 0x50403020100040403020100030300000000020200000000010100000000000000000000⟩,  -- SmallSemigroup(6, 3935)
  ⟨6, 0x50403020100040404040404030402030404020403020404010404040000000404040000⟩,  -- SmallSemigroup(6, 11835)
  ⟨6, 0x50403020100040403000100030303000100020000020100010101010001000000000100⟩,  -- SmallSemigroup(6, 14623)
  ⟨6, 0x50303050505030403040303030303030303050403020100050303010001050303000100⟩,  -- SmallSemigroup(6, 14721)
  ⟨6, 0x50403020100040304030304030403040403020304000001010304000001000403010100⟩  -- SmallSemigroup(6, 7039)
]

/-- Chunk 5 of the rows of part 6. -/
def chunk5 : List TableRow := [
  ⟨6, 0x40305020100030504020100050403020100020202020000010101000000000000000000⟩,  -- SmallSemigroup(6, 14918)
  ⟨6, 0x40205050100020504040100050403020100050402020100010101010000000000000000⟩,  -- SmallSemigroup(6, 14926)
  ⟨6, 0x50405040404040404040404050403020100040402000202040401020000040400020000⟩,  -- SmallSemigroup(6, 8912)
  ⟨6, 0x50403020100040400000000030001000000020000000000010000000000000000000000⟩,  -- SmallSemigroup(6, 5624)
  ⟨6, 0x50505020000050304020100050403020100020202000202000101020000000000020000⟩  -- SmallSemigroup(6, 6815)
]

/-- The rows of part 6, in increasing order of the invariant. -/
def rows : List TableRow := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 0 pass `TableRow.checkMonoid`. -/
theorem chunk0_check : chunk0.all TableRow.checkMonoid = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant increases along chunk 0 from 33766612069496649142. -/
theorem chunk0_ascending : ascendingBy (invariant true) 33766612069496649142 chunk0 = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant of the last row of chunk 0. -/
theorem chunk0_last : lastBy (invariant true) 33766612069496649142 chunk0 = 34587648466567540390 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 1 pass `TableRow.checkMonoid`. -/
theorem chunk1_check : chunk1.all TableRow.checkMonoid = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant increases along chunk 1 from 34587648466567540390. -/
theorem chunk1_ascending : ascendingBy (invariant true) 34587648466567540390 chunk1 = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant of the last row of chunk 1. -/
theorem chunk1_last : lastBy (invariant true) 34587648466567540390 chunk1 = 34991032455489706662 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 2 pass `TableRow.checkMonoid`. -/
theorem chunk2_check : chunk2.all TableRow.checkMonoid = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant increases along chunk 2 from 34991032455489706662. -/
theorem chunk2_ascending : ascendingBy (invariant true) 34991032455489706662 chunk2 = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant of the last row of chunk 2. -/
theorem chunk2_last : lastBy (invariant true) 34991032455489706662 chunk2 = 35779367100091660166 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 3 pass `TableRow.checkMonoid`. -/
theorem chunk3_check : chunk3.all TableRow.checkMonoid = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant increases along chunk 3 from 35779367100091660166. -/
theorem chunk3_ascending : ascendingBy (invariant true) 35779367100091660166 chunk3 = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant of the last row of chunk 3. -/
theorem chunk3_last : lastBy (invariant true) 35779367100091660166 chunk3 = 36160264296009625830 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 4 pass `TableRow.checkMonoid`. -/
theorem chunk4_check : chunk4.all TableRow.checkMonoid = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant increases along chunk 4 from 36160264296009625830. -/
theorem chunk4_ascending : ascendingBy (invariant true) 36160264296009625830 chunk4 = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant of the last row of chunk 4. -/
theorem chunk4_last : lastBy (invariant true) 36160264296009625830 chunk4 = 36716930049280964566 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The rows of chunk 5 pass `TableRow.checkMonoid`. -/
theorem chunk5_check : chunk5.all TableRow.checkMonoid = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant increases along chunk 5 from 36716930049280964566. -/
theorem chunk5_ascending : ascendingBy (invariant true) 36716930049280964566 chunk5 = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant of the last row of chunk 5. -/
theorem chunk5_last : lastBy (invariant true) 36716930049280964566 chunk5 = 36873582648675200518 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- Part 6 has 65 rows. -/
theorem rows_length : rows.length = 65 := by
  decide +kernel

/-- Every row of part 6 passes `TableRow.checkMonoid`. -/
theorem rows_check : rows.all TableRow.checkMonoid = true := by
  simp only [rows, List.all_append, chunk0_check, chunk1_check, chunk2_check, chunk3_check,
      chunk4_check, chunk5_check, Bool.and_self]

/-- The invariant increases along part 6 from 33766612069496649142. -/
theorem rows_ascending : ascendingBy (invariant true) 33766612069496649142 rows = true := by
  simp only [rows, ascendingBy_append, lastBy_append, chunk0_ascending, chunk0_last,
      chunk1_ascending, chunk1_last, chunk2_ascending, chunk2_last, chunk3_ascending, chunk3_last,
      chunk4_ascending, chunk4_last, chunk5_ascending, Bool.and_self]

/-- The invariant of the last row of part 6. -/
theorem rows_last : lastBy (invariant true) 33766612069496649142 rows = 36873582648675200518 := by
  simp only [rows, lastBy_append, chunk0_last, chunk1_last, chunk2_last, chunk3_last, chunk4_last,
      chunk5_last]

end Catalogue.Census.Monoids6
