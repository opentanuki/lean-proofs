import Catalogue.Support.Census

/-! Nonassociative automorphic loops of order less than 16: F000450.

The 20 rows are the loops `AutomorphicLoop(n, m)` of LOOPS with `n < 16`, in the order of the census
table. The tables are those of LOOPS, the GAP package of Nagy and Vojtěchovský, with the elements
numbered from `0`, the identity. Each row stores the tables of the product and of the left and right
divisions, each in the bytes of one number, the entry in row `i` and column `j` of a table of order
`n` being byte `n i + j` counted from the least significant byte (`Census.DivisionRow`). The
invariant `profile` separates the rows except AutomorphicLoop(10,2), AutomorphicLoop(10,3);
AutomorphicLoop(14,2), AutomorphicLoop(14,3), AutomorphicLoop(14,4), AutomorphicLoop(14,5). -/

namespace Catalogue.Census.AutomorphicLoops

open Catalogue.Census

/-- Row 1: AutomorphicLoop(6,1). -/
def row1 : DivisionRow :=
  ⟨6, 0x201030405010002050304020100040503040305010002030504000201050403020100,
    0x102040305020001030504010200050403030504000201040305010002050403020100,
    0x102040305020001030504010200050403030504000102040305020001050403010200⟩

/-- Row 2: AutomorphicLoop(8,1). -/
def row2 : DivisionRow :=
  ⟨8, 0x10302040506070100020305040706030200010607040502030100070605040405060700010203050407060100030206070405020300010706050403020100,
    0x10203050406070100030204050706020300010706040503020100060705040405060700010203050407060100030206070405020300010706050403020100,
    0x10203040506070100030205040706020300010607040503020100070605040504070600010203040506070100030206070405020300010706050403020100⟩

/-- Row 3: AutomorphicLoop(8,2). -/
def row3 : DivisionRow :=
  ⟨8, 0x30102040506070300020105040706010200030607040502010300070605040405060700010203050407060100030206070405020300010706050403020100,
    0x10203060405070100030207050406020300010406070503020100050706040405060700010203050407060100030206070405020300010706050403020100,
    0x10203040506070100030205040706020300010607040503020100070605040607040500010203040506070100030205040706020300010706050403020100⟩

/-- Row 4: AutomorphicLoop(8,3). -/
def row4 : DivisionRow :=
  ⟨8, 0x1000203040506070001030205040706020301000607040503020001070605040405060700010203050407060100030206070405020300010706050403020100,
    0x10203040507060100030205040607020300010607050403020100070604050405060700010203050407060100030206070405020300010706050403020100,
    0x10203040506070100030205040706020300010607040503020100070605040405060700010203050407060100030207060504020300010607040503020100⟩

/-- Row 5: AutomorphicLoop(8,4). -/
def row5 : DivisionRow :=
  ⟨8, 0x1000203050406070001030204050706020301000607040503020001070605040504060700010203040507060100030206070405020300010706050403020100,
    0x10302040507060100020305040607020300010607050403020100070604050405070600010203050406070100030206070405020300010706050403020100,
    0x10203040506070100030205040706030200010706040502030100060705040405060700010203050407060100030207060504020300010607040503020100⟩

/-- Row 6: AutomorphicLoop(8,5). -/
def row6 : DivisionRow :=
  ⟨8, 0x1000302040506070001020305040706020300010706040503020100060705040504060700010203040507060100030206070405020300010706050403020100,
    0x10203050407060100030204050607030200010607040502030100070605040405070600010203050406070100030206070405020300010706050403020100,
    0x10203050406070100030204050706030200010607040502030100070605040405070600010203050406070100030207060405020300010607050403020100⟩

/-- Row 7: AutomorphicLoop(8,6). -/
def row7 : DivisionRow :=
  ⟨8, 0x1000203040506070001030205040706030200010706040502030100060705040504060700010203040507060100030206070405020300010706050403020100,
    0x10203040507060100030205040607030200010706040502030100060705040405070600010203050406070100030206070405020300010706050403020100,
    0x10203050406070100030204050706030200010607040502030100070605040504060700010203040507060100030207060405020300010607050403020100⟩

/-- Row 8: AutomorphicLoop(8,7). -/
def row8 : DivisionRow :=
  ⟨8, 0x1000302050406070001020304050706020301000706040503020001060705040405060701000203050407060001030206070405020300010706050403020100,
    0x10302050407060100020304050607030200010607050402030100070604050405060700010302050407060100020306070405020300010706050403020100,
    0x10203050406070100030204050706020300010706040503020100060705040405070600010203050406070100030207060504030200010607040502030100⟩

/-- Row 9: AutomorphicLoop(10,1). -/
def row9 : DivisionRow :=
  ⟨10, 0x40302010506070809010004030209050607080201000403080905060703020100040708090506040302010006070809050807060509030201000407060509080201000403060509080701000403020509080706000403020109080706050403020100,
    0x10203040807060509040001020307060509080304000102060509080702030400010509080706010203040009080706050509080706000403020106050908070100040302070605090802010004030807060509030201000409080706050403020100,
    0x10203040807060509040001020307060509080304000102060509080702030400010509080706010203040009080706050509080706000102030406050908070400010203070605090803040001020807060509020304000109080706050102030400⟩

/-- Row 10: AutomorphicLoop(10,2). -/
def row10 : DivisionRow :=
  ⟨10, 0x20401030506070809030002040109050607080103000204080905060704010300020708090506020401030006070809050807060509030201000407060509080201000403060509080701000403020509080706000403020109080706050403020100,
    0x10203040705080609040001020306090705080304000102050806090702030400010907050806010203040008060907050509080706000403020106050908070100040302070605090802010004030807060509030201000409080706050403020100,
    0x10203040807060509040001020307060509080304000102060509080702030400010509080706010203040009080706050605090807000102030408070605090400010203050908070603040001020706050908020304000109080706050102030400⟩

/-- Row 11: AutomorphicLoop(10,3). -/
def row11 : DivisionRow :=
  ⟨10, 0x30104020506070809020003010409050607080402000301080905060701040200030708090506030104020006070809050807060509030201000407060509080201000403060509080701000403020509080706000403020109080706050403020100,
    0x10203040608050709040001020305070906080304000102090608050702030400010805070906010203040007090608050509080706000403020106050908070100040302070605090802010004030807060509030201000409080706050403020100,
    0x10203040807060509040001020307060509080304000102060509080702030400010509080706010203040009080706050706050908000102030405090807060400010203080706050903040001020605090807020304000109080706050102030400⟩

/-- Row 12: AutomorphicLoop(12,1). -/
def row12 : DivisionRow :=
  ⟨12, 0x504030201060708090a0b0100050403020b060708090a0201000504030a0b06070809030201000504090a0b06070804030201000508090a0b06070504030201000708090a0b060a090807060b040302010005090807060b0a0302010005040807060b0a0902010005040307060b0a0908010005040302060b0a0908070005040302010b0a09080706050403020100,
    0x1020304050a090807060b050001020304090807060b0a0405000102030807060b0a0903040500010207060b0a0908020304050001060b0a0908070102030405000b0a09080706060b0a09080700050403020107060b0a09080100050403020807060b0a09020100050403090807060b0a0302010005040a090807060b0403020100050b0a09080706050403020100,
    0x1020304050a090807060b050001020304090807060b0a0405000102030807060b0a0903040500010207060b0a0908020304050001060b0a0908070102030405000b0a09080706060b0a09080700010203040507060b0a09080500010203040807060b0a09040500010203090807060b0a0304050001020a090807060b0203040500010b0a09080706010203040500⟩

/-- Row 13: AutomorphicLoop(12,2). -/
def row13 : DivisionRow :=
  ⟨12, 0x30201000504060708090a0b0403020100050b060708090a0504030201000a0b06070809000504030201090a0b06070801000504030208090a0b06070201000504030708090a0b060a090807060b040302010005090807060b0a0302010005040807060b0a0902010005040307060b0a0908010005040302060b0a0908070005040302010b0a09080706050403020100,
    0x10203040507060b0a0908050001020304060b0a0908070405000102030b0a090807060304050001020a090807060b020304050001090807060b0a0102030405000807060b0a09060b0a09080700050403020107060b0a09080100050403020807060b0a09020100050403090807060b0a0302010005040a090807060b0403020100050b0a09080706050403020100,
    0x1020304050a090807060b050001020304090807060b0a0405000102030807060b0a0903040500010207060b0a0908020304050001060b0a0908070102030405000b0a09080706090807060b0a0001020304050a090807060b0500010203040b0a09080706040500010203060b0a09080703040500010207060b0a09080203040500010807060b0a09010203040500⟩

/-- Row 14: AutomorphicLoop(14,1). -/
def row14 : DivisionRow :=
  ⟨14, 0x605040302010708090a0b0c0d010006050403020d0708090a0b0c020100060504030c0d0708090a0b030201000605040b0c0d0708090a040302010006050a0b0c0d07080905040302010006090a0b0c0d07080605040302010008090a0b0c0d070c0b0a0908070d050403020100060b0a0908070d0c040302010006050a0908070d0c0b030201000605040908070d0c0b0a0201000605040308070d0c0b0a0901000605040302070d0c0b0a0908000605040302010d0c0b0a09080706050403020100,
    0x102030405060c0b0a0908070d060001020304050b0a0908070d0c050600010203040a0908070d0c0b040506000102030908070d0c0b0a0304050600010208070d0c0b0a0902030405060001070d0c0b0a0908010203040506000d0c0b0a090807070d0c0b0a09080006050403020108070d0c0b0a09010006050403020908070d0c0b0a020100060504030a0908070d0c0b030201000605040b0a0908070d0c040302010006050c0b0a0908070d050403020100060d0c0b0a09080706050403020100,
    0x102030405060c0b0a0908070d060001020304050b0a0908070d0c050600010203040a0908070d0c0b040506000102030908070d0c0b0a0304050600010208070d0c0b0a0902030405060001070d0c0b0a0908010203040506000d0c0b0a090807070d0c0b0a09080001020304050608070d0c0b0a09060001020304050908070d0c0b0a050600010203040a0908070d0c0b040506000102030b0a0908070d0c030405060001020c0b0a0908070d020304050600010d0c0b0a09080701020304050600⟩

/-- Row 15: AutomorphicLoop(14,2). -/
def row15 : DivisionRow :=
  ⟨14, 0x306020501040708090a0b0c0d040003060205010d0708090a0b0c010400030602050c0d0708090a0b050104000306020b0c0d0708090a020501040003060a0b0c0d07080906020501040003090a0b0c0d07080306020501040008090a0b0c0d070c0b0a0908070d050403020100060b0a0908070d0c040302010006050a0908070d0c0b030201000605040908070d0c0b0a0201000605040308070d0c0b0a0901000605040302070d0c0b0a0908000605040302010d0c0b0a09080706050403020100,
    0x102030405060b09070c0a080d060001020304050a080d0b09070c0506000102030409070c0a080d0b04050600010203080d0b09070c0a03040506000102070c0a080d0b09020304050600010d0b09070c0a08010203040506000c0a080d0b0907070d0c0b0a09080006050403020108070d0c0b0a09010006050403020908070d0c0b0a020100060504030a0908070d0c0b030201000605040b0a0908070d0c040302010006050c0b0a0908070d050403020100060d0c0b0a09080706050403020100,
    0x102030405060c0b0a0908070d060001020304050b0a0908070d0c050600010203040a0908070d0c0b040506000102030908070d0c0b0a0304050600010208070d0c0b0a0902030405060001070d0c0b0a0908010203040506000d0c0b0a09080708070d0c0b0a09000102030405060a0908070d0c0b060001020304050c0b0a0908070d05060001020304070d0c0b0a0908040506000102030908070d0c0b0a030405060001020b0a0908070d0c020304050600010d0c0b0a09080701020304050600⟩

/-- Row 16: AutomorphicLoop(14,3). -/
def row16 : DivisionRow :=
  ⟨14, 0x204060103050708090a0b0c0d050002040601030d0708090a0b0c030500020406010c0d0708090a0b010305000204060b0c0d0708090a060103050002040a0b0c0d07080904060103050002090a0b0c0d07080204060103050008090a0b0c0d070c0b0a0908070d050403020100060b0a0908070d0c040302010006050a0908070d0c0b030201000605040908070d0c0b0a0201000605040308070d0c0b0a0901000605040302070d0c0b0a0908000605040302010d0c0b0a09080706050403020100,
    0x102030405060a070b080c090d06000102030405090d0a070b080c05060001020304080c090d0a070b04050600010203070b080c090d0a030405060001020d0a070b080c09020304050600010c090d0a070b08010203040506000b080c090d0a07070d0c0b0a09080006050403020108070d0c0b0a09010006050403020908070d0c0b0a020100060504030a0908070d0c0b030201000605040b0a0908070d0c040302010006050c0b0a0908070d050403020100060d0c0b0a09080706050403020100,
    0x102030405060c0b0a0908070d060001020304050b0a0908070d0c050600010203040a0908070d0c0b040506000102030908070d0c0b0a0304050600010208070d0c0b0a0902030405060001070d0c0b0a0908010203040506000d0c0b0a0908070908070d0c0b0a000102030405060c0b0a0908070d0600010203040508070d0c0b0a09050600010203040b0a0908070d0c04050600010203070d0c0b0a0908030405060001020a0908070d0c0b020304050600010d0c0b0a09080701020304050600⟩

/-- Row 17: AutomorphicLoop(14,4). -/
def row17 : DivisionRow :=
  ⟨14, 0x503010604020708090a0b0c0d020005030106040d0708090a0b0c040200050301060c0d0708090a0b060402000503010b0c0d0708090a010604020005030a0b0c0d07080903010604020005090a0b0c0d07080503010604020008090a0b0c0d070c0b0a0908070d050403020100060b0a0908070d0c040302010006050a0908070d0c0b030201000605040908070d0c0b0a0201000605040308070d0c0b0a0901000605040302070d0c0b0a0908000605040302010d0c0b0a09080706050403020100,
    0x10203040506090c080b070a0d06000102030405080b070a0d090c05060001020304070a0d090c080b040506000102030d090c080b070a030405060001020c080b070a0d09020304050600010b070a0d090c08010203040506000a0d090c080b07070d0c0b0a09080006050403020108070d0c0b0a09010006050403020908070d0c0b0a020100060504030a0908070d0c0b030201000605040b0a0908070d0c040302010006050c0b0a0908070d050403020100060d0c0b0a09080706050403020100,
    0x102030405060c0b0a0908070d060001020304050b0a0908070d0c050600010203040a0908070d0c0b040506000102030908070d0c0b0a0304050600010208070d0c0b0a0902030405060001070d0c0b0a0908010203040506000d0c0b0a0908070a0908070d0c0b00010203040506070d0c0b0a0908060001020304050b0a0908070d0c0506000102030408070d0c0b0a09040506000102030c0b0a0908070d030405060001020908070d0c0b0a020304050600010d0c0b0a09080701020304050600⟩

/-- Row 18: AutomorphicLoop(14,5). -/
def row18 : DivisionRow :=
  ⟨14, 0x401050206030708090a0b0c0d030004010502060d0708090a0b0c060300040105020c0d0708090a0b020603000401050b0c0d0708090a050206030004010a0b0c0d07080901050206030004090a0b0c0d07080401050206030008090a0b0c0d070c0b0a0908070d050403020100060b0a0908070d0c040302010006050a0908070d0c0b030201000605040908070d0c0b0a0201000605040308070d0c0b0a0901000605040302070d0c0b0a0908000605040302010d0c0b0a09080706050403020100,
    0x10203040506080a0c07090b0d0600010203040507090b0d080a0c050600010203040d080a0c07090b040506000102030c07090b0d080a030405060001020b0d080a0c0709020304050600010a0c07090b0d0801020304050600090b0d080a0c07070d0c0b0a09080006050403020108070d0c0b0a09010006050403020908070d0c0b0a020100060504030a0908070d0c0b030201000605040b0a0908070d0c040302010006050c0b0a0908070d050403020100060d0c0b0a09080706050403020100,
    0x102030405060c0b0a0908070d060001020304050b0a0908070d0c050600010203040a0908070d0c0b040506000102030908070d0c0b0a0304050600010208070d0c0b0a0902030405060001070d0c0b0a0908010203040506000d0c0b0a0908070b0a0908070d0c000102030405060908070d0c0b0a06000102030405070d0c0b0a0908050600010203040c0b0a0908070d040506000102030a0908070d0c0b0304050600010208070d0c0b0a09020304050600010d0c0b0a09080701020304050600⟩

/-- Row 19: AutomorphicLoop(15,1). -/
def row19 : DivisionRow :=
  ⟨15, 0x80507090604000301020d0b0a0c0e050908060700010402030b0a0c0e0d070806050903040200010e0d0b0a0c090605070801020003040a0c0e0d0b060709080502030104000c0e0d0b0a04000301020d0a0c0e0b080605070900010402030a0e0d0b0c060507090803040200010c0d0b0a0e090806050701020003040e0b0a0c0d050709080602030104000b0c0e0d0a07090806050d0b0e0a0c080609050703020100040b0a0d0c0e060508070902010004030a0c0b0e0d050706090801000403020c0e0a0d0b070905080600040302010e0d0c0b0a09080706050403020100,
    0x40103020b0e0c0a0d090705060801000204030d0c0a0b0e070506080904030002010a0d0e0c0b080907050602010300040e0a0b0d0c050608090703020401000c0b0d0e0a0608090705060907050800040103020e0c0a0b0d080705060901000204030c0a0b0d0e050809070604030002010d0e0c0a0b090506080702010300040a0b0d0e0c070608090503020401000b0d0e0c0a0c0e0a0d0b070905080600040302010a0c0b0e0d050706090801000403020b0a0d0c0e060508070902010004030d0b0e0a0c080609050703020100040e0d0c0b0a09080706050403020100,
    0x104020306080509070c0a0b0d0e040003010209070805060e0c0a0b0d010200030407050906080a0b0d0e0c030402000105060708090d0e0c0a0b020301040008090607050b0d0e0c0a0b0d0a0e0c000104020307050608090e0c0d0a0b040003010209070506080c0a0e0b0d010200030405060809070a0b0c0d0e030402000108090705060d0e0b0c0a0203010400060809070509070805060e0c0d0a0b000102030407050906080c0a0e0b0d040001020305060708090a0b0c0d0e030400010206080509070b0d0a0e0c020304000108090607050d0e0b0c0a0102030400⟩

/-- Row 20: AutomorphicLoop(15,2). -/
def row20 : DivisionRow :=
  ⟨15, 0x70605090803040001020b0d0a0c0e050908070600010203040a0c0e0b0d080706050902030400010e0b0d0a0c060509080704000102030d0a0c0e0b090807060501020304000c0e0b0d0a01000403020d0a0c0e0b070508060903020100040e0b0d0a0c060907050800040302010a0c0e0b0d050806090702010004030b0d0a0c0e090705080604030201000c0e0b0d0a08060907050d0c0b0a0e080706050903020100040c0b0a0e0d070605090802010004030b0a0e0d0c060509080701000403020a0e0d0c0b050908070600040302010e0d0c0b0a09080706050403020100,
    0x30104020b0a0e0d0c080905060702000301040d0c0b0a0e050607080904020003010a0e0d0c0b070809050601040200030c0b0a0e0d090506070803010402000e0d0c0b0a0607080905060907050800020401030c0b0a0e0d090705080603000204010a0e0d0c0b070508060901030002040d0c0b0a0e050806090704010300020b0a0e0d0c080609070502040103000e0d0c0b0a0a0e0d0c0b050908070600040302010b0a0e0d0c060509080701000403020c0b0a0e0d070605090802010004030d0c0b0a0e080706050903020100040e0d0c0b0a09080706050403020100,
    0x102030408050709060c0a0d0b0e040001020309060805070b0e0c0a0d030400010205070906080a0d0b0e0c020304000106080507090e0c0a0d0b010203040007090608050d0b0e0c0a0a0d0b0e0c000102030406080507090c0a0d0b0e040001020305070906080e0c0a0d0b030400010209060805070b0e0c0a0d020304000108050709060d0b0e0c0a0102030400070906080505070906080b0e0c0a0d000102030408050709060e0c0a0d0b040001020306080507090c0a0d0b0e030400010209060805070a0d0b0e0c020304000107090608050d0b0e0c0a0102030400⟩

/-- The tables of the nonassociative automorphic loops of order less than 16. -/
def rows : List DivisionRow :=
  [row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15,
   row16, row17, row18, row19, row20]

set_option maxHeartbeats 400000000 in
/-- The census has 20 rows. -/
theorem rows_length : rows.length = 20 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row1`. -/
theorem row1_checkBytes : row1.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row2`. -/
theorem row2_checkBytes : row2.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row3`. -/
theorem row3_checkBytes : row3.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row4`. -/
theorem row4_checkBytes : row4.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row5`. -/
theorem row5_checkBytes : row5.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row6`. -/
theorem row6_checkBytes : row6.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row7`. -/
theorem row7_checkBytes : row7.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row8`. -/
theorem row8_checkBytes : row8.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row9`. -/
theorem row9_checkBytes : row9.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row10`. -/
theorem row10_checkBytes : row10.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row11`. -/
theorem row11_checkBytes : row11.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row12`. -/
theorem row12_checkBytes : row12.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row13`. -/
theorem row13_checkBytes : row13.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row14`. -/
theorem row14_checkBytes : row14.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row15`. -/
theorem row15_checkBytes : row15.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row16`. -/
theorem row16_checkBytes : row16.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row17`. -/
theorem row17_checkBytes : row17.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row18`. -/
theorem row18_checkBytes : row18.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row19`. -/
theorem row19_checkBytes : row19.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkBytes` for `row20`. -/
theorem row20_checkBytes : row20.checkBytes = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- Every byte of the three tables of every row is an entry of its table: below the order, with no further bytes. -/
theorem rows_checkBytes : ∀ r ∈ rows, r.checkBytes = true := by
  have h : rows.all DivisionRow.checkBytes = true := by
    simp only [rows, List.all_cons, List.all_nil, Bool.and_true,
      row1_checkBytes, row2_checkBytes, row3_checkBytes, row4_checkBytes, row5_checkBytes,
      row6_checkBytes, row7_checkBytes, row8_checkBytes, row9_checkBytes, row10_checkBytes,
      row11_checkBytes, row12_checkBytes, row13_checkBytes, row14_checkBytes, row15_checkBytes,
      row16_checkBytes, row17_checkBytes, row18_checkBytes, row19_checkBytes, row20_checkBytes]
  simpa only [List.all_eq_true] using h

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row1`. -/
theorem row1_checkLoop : row1.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row2`. -/
theorem row2_checkLoop : row2.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row3`. -/
theorem row3_checkLoop : row3.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row4`. -/
theorem row4_checkLoop : row4.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row5`. -/
theorem row5_checkLoop : row5.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row6`. -/
theorem row6_checkLoop : row6.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row7`. -/
theorem row7_checkLoop : row7.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row8`. -/
theorem row8_checkLoop : row8.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row9`. -/
theorem row9_checkLoop : row9.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row10`. -/
theorem row10_checkLoop : row10.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row11`. -/
theorem row11_checkLoop : row11.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row12`. -/
theorem row12_checkLoop : row12.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row13`. -/
theorem row13_checkLoop : row13.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row14`. -/
theorem row14_checkLoop : row14.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row15`. -/
theorem row15_checkLoop : row15.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row16`. -/
theorem row16_checkLoop : row16.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row17`. -/
theorem row17_checkLoop : row17.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row18`. -/
theorem row18_checkLoop : row18.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row19`. -/
theorem row19_checkLoop : row19.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkLoop` for `row20`. -/
theorem row20_checkLoop : row20.checkLoop = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- Every row is a loop: the tables of the product and the two divisions satisfy the four division identities, and `0` is a two-sided identity. -/
theorem rows_checkLoop : ∀ r ∈ rows, r.checkLoop = true := by
  have h : rows.all DivisionRow.checkLoop = true := by
    simp only [rows, List.all_cons, List.all_nil, Bool.and_true,
      row1_checkLoop, row2_checkLoop, row3_checkLoop, row4_checkLoop, row5_checkLoop,
      row6_checkLoop, row7_checkLoop, row8_checkLoop, row9_checkLoop, row10_checkLoop,
      row11_checkLoop, row12_checkLoop, row13_checkLoop, row14_checkLoop, row15_checkLoop,
      row16_checkLoop, row17_checkLoop, row18_checkLoop, row19_checkLoop, row20_checkLoop]
  simpa only [List.all_eq_true] using h

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row1`. -/
theorem row1_checkNonassociative : row1.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row2`. -/
theorem row2_checkNonassociative : row2.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row3`. -/
theorem row3_checkNonassociative : row3.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row4`. -/
theorem row4_checkNonassociative : row4.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row5`. -/
theorem row5_checkNonassociative : row5.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row6`. -/
theorem row6_checkNonassociative : row6.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row7`. -/
theorem row7_checkNonassociative : row7.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row8`. -/
theorem row8_checkNonassociative : row8.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row9`. -/
theorem row9_checkNonassociative : row9.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row10`. -/
theorem row10_checkNonassociative : row10.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row11`. -/
theorem row11_checkNonassociative : row11.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row12`. -/
theorem row12_checkNonassociative : row12.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row13`. -/
theorem row13_checkNonassociative : row13.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row14`. -/
theorem row14_checkNonassociative : row14.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row15`. -/
theorem row15_checkNonassociative : row15.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row16`. -/
theorem row16_checkNonassociative : row16.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row17`. -/
theorem row17_checkNonassociative : row17.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row18`. -/
theorem row18_checkNonassociative : row18.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row19`. -/
theorem row19_checkNonassociative : row19.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkNonassociative` for `row20`. -/
theorem row20_checkNonassociative : row20.checkNonassociative = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- Every row has a triple `x, y, z` with `(xy)z ≠ x(yz)`, so no row is a group. -/
theorem rows_checkNonassociative : ∀ r ∈ rows, r.checkNonassociative = true := by
  have h : rows.all DivisionRow.checkNonassociative = true := by
    simp only [rows, List.all_cons, List.all_nil, Bool.and_true,
      row1_checkNonassociative, row2_checkNonassociative, row3_checkNonassociative,
      row4_checkNonassociative, row5_checkNonassociative, row6_checkNonassociative,
      row7_checkNonassociative, row8_checkNonassociative, row9_checkNonassociative,
      row10_checkNonassociative, row11_checkNonassociative, row12_checkNonassociative,
      row13_checkNonassociative, row14_checkNonassociative, row15_checkNonassociative,
      row16_checkNonassociative, row17_checkNonassociative, row18_checkNonassociative,
      row19_checkNonassociative, row20_checkNonassociative]
  simpa only [List.all_eq_true] using h

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row1`. -/
theorem row1_checkAutomorphic : row1.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row2`. -/
theorem row2_checkAutomorphic : row2.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row3`. -/
theorem row3_checkAutomorphic : row3.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row4`. -/
theorem row4_checkAutomorphic : row4.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row5`. -/
theorem row5_checkAutomorphic : row5.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row6`. -/
theorem row6_checkAutomorphic : row6.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row7`. -/
theorem row7_checkAutomorphic : row7.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row8`. -/
theorem row8_checkAutomorphic : row8.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row9`. -/
theorem row9_checkAutomorphic : row9.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row10`. -/
theorem row10_checkAutomorphic : row10.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row11`. -/
theorem row11_checkAutomorphic : row11.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row12`. -/
theorem row12_checkAutomorphic : row12.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row13`. -/
theorem row13_checkAutomorphic : row13.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row14`. -/
theorem row14_checkAutomorphic : row14.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row15`. -/
theorem row15_checkAutomorphic : row15.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row16`. -/
theorem row16_checkAutomorphic : row16.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row17`. -/
theorem row17_checkAutomorphic : row17.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row18`. -/
theorem row18_checkAutomorphic : row18.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row19`. -/
theorem row19_checkAutomorphic : row19.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- `checkAutomorphic` for `row20`. -/
theorem row20_checkAutomorphic : row20.checkAutomorphic = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- In every row the inner mappings `T(x)`, `L(x, y)`, and `R(x, y)` preserve the product, so every row is an automorphic loop. -/
theorem rows_checkAutomorphic : ∀ r ∈ rows, r.checkAutomorphic = true := by
  have h : rows.all DivisionRow.checkAutomorphic = true := by
    simp only [rows, List.all_cons, List.all_nil, Bool.and_true,
      row1_checkAutomorphic, row2_checkAutomorphic, row3_checkAutomorphic, row4_checkAutomorphic,
      row5_checkAutomorphic, row6_checkAutomorphic, row7_checkAutomorphic, row8_checkAutomorphic,
      row9_checkAutomorphic, row10_checkAutomorphic, row11_checkAutomorphic, row12_checkAutomorphic,
      row13_checkAutomorphic, row14_checkAutomorphic, row15_checkAutomorphic,
      row16_checkAutomorphic, row17_checkAutomorphic, row18_checkAutomorphic,
      row19_checkAutomorphic, row20_checkAutomorphic]
  simpa only [List.all_eq_true] using h

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row1`. -/
theorem profile_1 :
    profile row1.order row1.mul true false =
      (6, [[1, 6, 4, 6, 6, 6, 4, 4, 6], [2, 2, 0, 6, 2, 2, 2, 2, 6], [2, 2, 0, 6, 2, 2, 2, 2, 6], [2, 2, 0, 6, 2, 2, 2, 2, 6], [3, 3, 1, 6, 6, 6, 1, 1, 3], [3, 3, 1, 6, 6, 6, 1, 1, 3]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row2`. -/
theorem profile_2 :
    profile row2.order row2.mul true false =
      (8, [[1, 8, 8, 8, 8, 8, 8, 8, 8], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 8, 8, 8]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row3`. -/
theorem profile_3 :
    profile row3.order row3.mul true false =
      (8, [[1, 8, 8, 8, 8, 8, 8, 8, 8], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 4, 4, 8]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row4`. -/
theorem profile_4 :
    profile row4.order row4.mul true false =
      (8, [[1, 8, 4, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 8, 8, 8], [2, 8, 0, 8, 8, 8, 8, 8, 8], [2, 8, 4, 8, 8, 8, 4, 4, 8], [4, 8, 0, 8, 4, 4, 6, 6, 4], [4, 8, 0, 8, 4, 4, 6, 6, 4], [4, 8, 0, 8, 4, 4, 6, 6, 4], [4, 8, 0, 8, 4, 4, 6, 6, 4]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row5`. -/
theorem profile_5 :
    profile row5.order row5.mul true false =
      (8, [[1, 8, 4, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 4, 8, 8, 8, 4, 4, 8], [4, 8, 0, 8, 4, 4, 2, 2, 4], [4, 8, 0, 8, 4, 4, 2, 2, 4], [4, 8, 0, 8, 8, 8, 4, 4, 0], [4, 8, 0, 8, 8, 8, 4, 4, 0]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row6`. -/
theorem profile_6 :
    profile row6.order row6.mul true false =
      (8, [[1, 8, 6, 8, 8, 8, 6, 6, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 8, 2, 8, 8, 8, 6, 6, 8], [4, 4, 0, 8, 8, 8, 2, 2, 4], [4, 4, 0, 8, 8, 8, 2, 2, 4]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row7`. -/
theorem profile_7 :
    profile row7.order row7.mul true false =
      (8, [[1, 8, 6, 8, 8, 8, 6, 6, 8], [2, 4, 0, 8, 4, 4, 8, 8, 8], [2, 4, 0, 8, 4, 4, 8, 8, 8], [2, 4, 0, 8, 8, 8, 6, 6, 4], [2, 4, 0, 8, 8, 8, 6, 6, 4], [2, 8, 2, 8, 8, 8, 6, 6, 8], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row8`. -/
theorem profile_8 :
    profile row8.order row8.mul true false =
      (8, [[1, 8, 2, 8, 8, 8, 2, 2, 8], [2, 8, 6, 8, 8, 8, 2, 2, 8], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 8, 8, 6, 6, 4], [4, 4, 0, 8, 8, 8, 6, 6, 4]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row9`. -/
theorem profile_9 :
    profile row9.order row9.mul true false =
      (10, [[1, 10, 6, 10, 10, 10, 6, 6, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row10`. -/
theorem profile_10 :
    profile row10.order row10.mul true false =
      (10, [[1, 10, 6, 10, 10, 10, 6, 6, 10], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row11`. -/
theorem profile_11 :
    profile row11.order row11.mul true false =
      (10, [[1, 10, 6, 10, 10, 10, 6, 6, 10], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row12`. -/
theorem profile_12 :
    profile row12.order row12.mul true false =
      (12, [[1, 12, 8, 12, 12, 12, 8, 8, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 12, 0, 12, 12, 12, 8, 8, 12], [3, 6, 2, 12, 12, 12, 2, 2, 6], [3, 6, 2, 12, 12, 12, 2, 2, 6], [6, 6, 0, 12, 12, 12, 2, 2, 6], [6, 6, 0, 12, 12, 12, 2, 2, 6]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row13`. -/
theorem profile_13 :
    profile row13.order row13.mul true false =
      (12, [[1, 12, 2, 12, 12, 12, 2, 2, 12], [2, 12, 6, 12, 12, 12, 2, 2, 12], [3, 6, 2, 12, 12, 12, 2, 2, 6], [3, 6, 2, 12, 12, 12, 2, 2, 6], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [6, 6, 0, 12, 12, 12, 2, 2, 6], [6, 6, 0, 12, 12, 12, 2, 2, 6]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row14`. -/
theorem profile_14 :
    profile row14.order row14.mul true false =
      (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row15`. -/
theorem profile_15 :
    profile row15.order row15.mul true false =
      (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row16`. -/
theorem profile_16 :
    profile row16.order row16.mul true false =
      (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row17`. -/
theorem profile_17 :
    profile row17.order row17.mul true false =
      (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row18`. -/
theorem profile_18 :
    profile row18.order row18.mul true false =
      (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row19`. -/
theorem profile_19 :
    profile row19.order row19.mul true false =
      (15, [[1, 15, 1, 15, 15, 15, 1, 1, 15], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of `row20`. -/
theorem profile_20 :
    profile row20.order row20.mul true false =
      (15, [[1, 15, 1, 15, 15, 15, 1, 1, 15], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0]]) := by
  decide +kernel

set_option maxHeartbeats 400000000 in
/-- The values of the invariant `profile` on the rows 1 to 20. -/
def profiles1 : List (ℕ × List (List ℕ)) := [
  (6, [[1, 6, 4, 6, 6, 6, 4, 4, 6], [2, 2, 0, 6, 2, 2, 2, 2, 6], [2, 2, 0, 6, 2, 2, 2, 2, 6], [2, 2, 0, 6, 2, 2, 2, 2, 6], [3, 3, 1, 6, 6, 6, 1, 1, 3], [3, 3, 1, 6, 6, 6, 1, 1, 3]]),
  (8, [[1, 8, 8, 8, 8, 8, 8, 8, 8], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 8, 8, 8]]),
  (8, [[1, 8, 8, 8, 8, 8, 8, 8, 8], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 2, 2, 5, 5, 2], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 4, 4, 8]]),
  (8, [[1, 8, 4, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 8, 8, 8, 8, 8], [2, 8, 0, 8, 8, 8, 8, 8, 8], [2, 8, 4, 8, 8, 8, 4, 4, 8], [4, 8, 0, 8, 4, 4, 6, 6, 4], [4, 8, 0, 8, 4, 4, 6, 6, 4], [4, 8, 0, 8, 4, 4, 6, 6, 4], [4, 8, 0, 8, 4, 4, 6, 6, 4]]),
  (8, [[1, 8, 4, 8, 8, 8, 4, 4, 8], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 0, 8, 4, 4, 6, 6, 4], [2, 8, 4, 8, 8, 8, 4, 4, 8], [4, 8, 0, 8, 4, 4, 2, 2, 4], [4, 8, 0, 8, 4, 4, 2, 2, 4], [4, 8, 0, 8, 8, 8, 4, 4, 0], [4, 8, 0, 8, 8, 8, 4, 4, 0]]),
  (8, [[1, 8, 6, 8, 8, 8, 6, 6, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 4, 0, 8, 4, 4, 4, 4, 8], [2, 8, 2, 8, 8, 8, 6, 6, 8], [4, 4, 0, 8, 8, 8, 2, 2, 4], [4, 4, 0, 8, 8, 8, 2, 2, 4]]),
  (8, [[1, 8, 6, 8, 8, 8, 6, 6, 8], [2, 4, 0, 8, 4, 4, 8, 8, 8], [2, 4, 0, 8, 4, 4, 8, 8, 8], [2, 4, 0, 8, 8, 8, 6, 6, 4], [2, 4, 0, 8, 8, 8, 6, 6, 4], [2, 8, 2, 8, 8, 8, 6, 6, 8], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0]]),
  (8, [[1, 8, 2, 8, 8, 8, 2, 2, 8], [2, 8, 6, 8, 8, 8, 2, 2, 8], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 4, 4, 4, 4, 0], [4, 4, 0, 8, 8, 8, 6, 6, 4], [4, 4, 0, 8, 8, 8, 6, 6, 4]]),
  (10, [[1, 10, 6, 10, 10, 10, 6, 6, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [2, 2, 0, 10, 2, 2, 2, 2, 10], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5]]),
  (10, [[1, 10, 6, 10, 10, 10, 6, 6, 10], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5]]),
  (10, [[1, 10, 6, 10, 10, 10, 6, 6, 10], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [2, 2, 0, 10, 2, 2, 2, 2, 2], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5], [5, 5, 1, 10, 10, 10, 1, 1, 5]]),
  (12, [[1, 12, 8, 12, 12, 12, 8, 8, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 4, 0, 12, 4, 4, 4, 4, 12], [2, 12, 0, 12, 12, 12, 8, 8, 12], [3, 6, 2, 12, 12, 12, 2, 2, 6], [3, 6, 2, 12, 12, 12, 2, 2, 6], [6, 6, 0, 12, 12, 12, 2, 2, 6], [6, 6, 0, 12, 12, 12, 2, 2, 6]]),
  (12, [[1, 12, 2, 12, 12, 12, 2, 2, 12], [2, 12, 6, 12, 12, 12, 2, 2, 12], [3, 6, 2, 12, 12, 12, 2, 2, 6], [3, 6, 2, 12, 12, 12, 2, 2, 6], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [4, 4, 0, 12, 4, 4, 2, 2, 0], [6, 6, 0, 12, 12, 12, 2, 2, 6], [6, 6, 0, 12, 12, 12, 2, 2, 6]]),
  (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [2, 2, 0, 14, 2, 2, 2, 2, 14], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]),
  (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]),
  (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]),
  (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]),
  (14, [[1, 14, 8, 14, 14, 14, 8, 8, 14], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [2, 2, 0, 14, 2, 2, 2, 2, 2], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7], [7, 7, 1, 14, 14, 14, 1, 1, 7]]),
  (15, [[1, 15, 1, 15, 15, 15, 1, 1, 15], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [3, 15, 1, 15, 3, 3, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0], [5, 15, 1, 15, 15, 15, 1, 1, 0]]),
  (15, [[1, 15, 1, 15, 15, 15, 1, 1, 15], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [3, 3, 1, 15, 3, 3, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0], [5, 5, 1, 15, 15, 15, 1, 1, 0]])]

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of the rows 1 to 20 is `profiles1`. -/
theorem rows_profiles1 : List.map (fun r : DivisionRow => profile r.order r.mul true false)
    [row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15,
    row16, row17, row18, row19, row20] = profiles1 := by
  simp only [profiles1, List.map_cons, List.map_nil,
    profile_1, profile_2, profile_3, profile_4, profile_5, profile_6, profile_7, profile_8,
    profile_9, profile_10, profile_11, profile_12, profile_13, profile_14, profile_15, profile_16,
    profile_17, profile_18, profile_19, profile_20]

/-- The values of the isomorphism invariant `profile` on the rows, in order. -/
def profiles : List (ℕ × List (List ℕ)) :=
  profiles1

set_option maxHeartbeats 400000000 in
/-- The rows in runs of twenty. -/
theorem rows_split : rows =
    [row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14,
      row15, row16, row17, row18, row19, row20] := by
  rfl

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` of the rows is the list `profiles`. -/
theorem rows_profiles : rows.map (fun r : DivisionRow => profile r.order r.mul true false) = profiles := by
  rw [rows_split]
  simp only [profiles,
    rows_profiles1]

set_option maxHeartbeats 400000000 in
/-- The invariant `profile` takes 16 distinct values on the 20 rows. It does not separate AutomorphicLoop(10,2), AutomorphicLoop(10,3); AutomorphicLoop(14,2), AutomorphicLoop(14,3), AutomorphicLoop(14,4), AutomorphicLoop(14,5), which are pairwise non-isomorphic by an isomorphism search in the census generator. -/
theorem profiles_card : (rows.map (fun r : DivisionRow => profile r.order r.mul true false)).dedup.length = 16 := by
  rw [rows_profiles]
  decide +kernel

end Catalogue.Census.AutomorphicLoops
