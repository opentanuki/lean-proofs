import Catalogue.CheinLoopAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import Catalogue.SymmetricGroups
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Bilinear.NaiveBounds

namespace CheinLoopAlgebras.R022969
open OpenTanuki Catalogue

section Bridges

variable {F : Type*} [Field F] {m d : ℕ}

/-- The integer structure constants `Tz` read through the identification `Fin d = Fin m`. -/
def castTable (Tz : Tensor m m m ℤ) (h : d = m) : Fin d → Fin d → Fin d → ℤ :=
  fun i j k => Tz (Fin.cast h i) (Fin.cast h j) (Fin.cast h k)

theorem rank_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearRank (LinearMap.mul F (StructAlg F T)) =
      tensorRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.algebraRank_structAlg _

theorem border_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearBorderRank (LinearMap.mul F (StructAlg F T)) =
      borderRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.bilinearBorderRank_structAlg _

theorem quad_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.quadraticComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _

theorem mult_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.multiplicativeComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _

end Bridges
section BasisBridges

variable {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}

theorem rank_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearRank (LinearMap.mul F A) = tensorRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

theorem border_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact bilinearBorderRank_mul_eq b

theorem quad_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.quadraticComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact quadraticComplexity_bilinearPolynomials_mul b

theorem mult_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.multiplicativeComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact multiplicativeComplexity_bilinearPolynomials_mul b

end BasisBridges

section RingBridges

variable {R : Type*} [CommRing R] [StrongRankCondition R] {A : Type*} [NonUnitalNonAssocRing A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A]
  {d : ℕ}

theorem rank_bridge_basis_ring (b : Module.Basis (Fin d) R A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : R)) :
    bilinearRank (LinearMap.mul R A) = tensorRank (Tensor.structureConstants (R := R) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := R) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

end RingBridges

/-- The elements of `S_3` in a fixed order. -/
def ofIdx : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- The position of an element of `S_3` in that order. -/
def toIdx (g : Equiv.Perm (Fin 3)) : Fin 6 :=
  if g = ofIdx 0 then 0 else if g = ofIdx 1 then 1 else if g = ofIdx 2 then 2 else
    if g = ofIdx 3 then 3 else if g = ofIdx 4 then 4 else 5

/-- A numbering of `S_3`. -/
def eS3 : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := toIdx
  invFun := ofIdx
  left_inv := by
    show ∀ g, ofIdx (toIdx g) = g
    decide
  right_inv := by
    show ∀ i, toIdx (ofIdx i) = i
    decide

/-- The numbering of the Chein loop. -/
def eQ : CheinLoops (Equiv.Perm (Fin 3)) ≃ Fin 12 := CheinLoops.equiv eS3

/-- The integer operation table. -/
abbrev cT : Fin 12 → Fin 12 → Fin 12 → ℤ := Structures.tableTensor ℤ eQ

theorem hcast (F : Type*) [CommRing F] (i j k : Fin 12) :
    structureTensor (Structures.MagmaAlgebra.basis F (CheinLoops (Equiv.Perm (Fin 3))) eQ) i j k = (cT i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cT]
  split_ifs <;> simp

theorem lower (F : Type) [Field F] [CharZero F] :
    16 ≤ borderRank (Tensor.structureConstants (R := F) cT) := by
  have h := le_borderRank_of_int_koszul F cT (![![0, -1, 0, -1, 1, 1, 1, 1, 0, -1, 1, -1], ![1, 1, -1, 1, 0, 0, -1, 0, -1, -1, -1, -1], ![1, 0, 1, -1, 0, 1, 1, 0, 0, 0, 0, 1]] : Fin 3 → Fin 12 → ℤ) (![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)] : Fin 31 → Fin 3 × Fin 12)
    (![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 1), 6), ((0, 1), 7), ((0, 1), 8), ((0, 1), 9), ((0, 1), 10), ((0, 1), 11), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((0, 2), 4), ((0, 2), 5), ((0, 2), 6), ((0, 2), 7), ((0, 2), 8), ((0, 2), 9), ((0, 2), 10), ((0, 2), 11), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2), ((1, 2), 4), ((1, 2), 6), ((1, 2), 7), ((1, 2), 8)] : Fin 31 → (Fin 3 × Fin 3) × Fin 12) (fun x y => (!![-53815728, 62888160, 52872000, 36284352, -12843888, -65417136, 48685008, -22737168, -9426864, -68963376, 40653264, 19774224, -15221808, 20267520, -11626272, -13014624, -47356848, -16916592, 34820352, -11839968, -33278784, 9871680, 8160768, 21737184, 21426048, -434112, 12911808, -7896000, 13176576, 21497952, 21231168; -103132752, 118508640, 100788000, 70375968, -24202992, -125208624, 95159472, -45135312, -20094576, -132831984, 78817776, 38981616, -28938672, 40229280, -20434848, -24899616, -91152432, -30650928, 66255168, -23584512, -62729856, 19393920, 15251712, 40201056, 39332832, -1269408, 26007072, -15472800, 25785984, 39828768, 38435712; -50840832, 59178840, 49967400, 34304088, -12096672, -61712784, 46021752, -21549192, -9128616, -65164344, 38528616, 18785256, -14332752, 19208280, -10911768, -12367656, -44760912, -15848448, 32871888, -11137392, -31386096, 9347520, 7684992, 20398896, 20073312, -394128, 12291552, -7467600, 12508944, 20204688, 19873392; -55053552, 63339240, 53808600, 37483368, -12596592, -66973824, 50847672, -23927112, -10461576, -71110584, 42040776, 20550216, -15507072, 21501480, -11316648, -13488216, -48892032, -16454928, 35569968, -12336912, -33573456, 10221120, 8262912, 21527856, 21205632, -723408, 13995072, -8374800, 13883184, 21373968, 20636112; -50158368, 57440760, 48945000, 34351512, -11370528, -61126416, 46653048, -22108008, -9798984, -64962456, 38471784, 18903144, -14244048, 19994520, -10096632, -12319944, -44732688, -14693952, 32362512, -11273808, -30589104, 9434880, 7670208, 19232304, 19289088, -781872, 12824448, -7753200, 12741456, 19258512, 18481008; -53207088, 61051560, 52051800, 36157992, -12235248, -64568256, 49054968, -23096328, -10279944, -68679096, 40769544, 19890504, -15048768, 20977320, -10854312, -12986904, -47217408, -15804432, 34321392, -11986128, -32440464, 9871680, 8113728, 20596464, 20539008, -724752, 13435968, -8139600, 13410096, 20562192, 19848528; -41924448, 48225360, 40964400, 28418832, -9688608, -50861376, 38633328, -18102288, -7947024, -54154416, 32076624, 15565584, -11843328, 16445520, -8822352, -10086384, -37123968, -12533472, 27102432, -9192288, -25688544, 7687680, 6487488, 16213344, 16392768, -679392, 10465728, -6468000, 10485216, 16182432, 15744288; -59668512, 69391440, 58592400, 40508208, -13935552, -72877344, 54542832, -25631472, -10828656, -76657104, 45347856, 22110096, -16988832, 22866480, -12543888, -14821296, -52927392, -18307968, 38599008, -13289472, -36800736, 11094720, 9055872, 23831136, 23460192, -426048, 14737632, -8870400, 14923104, 23747808, 23117472; -94698672, 108818040, 92617800, 64374648, -22102512, -114874464, 87040392, -41071032, -18210936, -121945224, 72383736, 35605176, -26584992, 36898680, -19079928, -22807176, -83657952, -28275408, 60914448, -21533232, -57768816, 17646720, 14149632, 36953616, 36365952, -1136688, 23779392, -14238000, 23691024, 36672048, 35510832; -54472752, 62567640, 53104200, 37030968, -12670992, -65956224, 50258472, -23659512, -10395576, -70254984, 41468376, 20414616, -15204672, 21173880, -11039448, -13127016, -48220032, -16370928, 35183568, -12236112, -33119856, 10221120, 7994112, 21343056, 20785632, -824208, 13776672, -8206800, 13563984, 20987568, 20316912; -61983888, 71241960, 60461400, 42148392, -14460048, -75092256, 57126168, -26919528, -11818344, -79894296, 47194344, 23257704, -17383968, 24034920, -12467112, -14969304, -54760608, -18576432, 39865392, -14002128, -37581264, 11618880, 9121728, 24292464, 23697408, -892752, 15619968, -9315600, 15426096, 23922192, 23174928; -53522448, 62100360, 52630200, 36413832, -12550608, -65407776, 48883128, -23106888, -9927624, -68743416, 40873224, 19994184, -15287328, 20758920, -11287752, -13265784, -47422368, -16305072, 34536432, -11905488, -33038544, 9871680, 8335488, 21060144, 21163968, -368592, 13086528, -8005200, 13416816, 21214032, 20641488; -4235392, 4704840, 4291000, 1929928, -289632, -4638704, 3731112, -857752, -80696, -5892264, 3362296, 508536, -1075312, 1918280, -2080008, -878136, -3682672, -1469888, 2818928, -321552, -3004176, 174720, 1556352, 1436176, 2722272, -435568, 1022112, -1234800, 1198064, 1654128, 1777552; -17371088, 19201560, 16927400, 11130392, -3189648, -20505856, 16245768, -6972728, -3485944, -22881096, 13845944, 5779704, -4621568, 7472920, -4159512, -4091304, -15487808, -5013232, 11064592, -3535728, -10684464, 2882880, 3342528, 6086864, 7132608, -730352, 4699968, -3082800, 4668496, 6332592, 6010928; -14201408, 15960360, 14089400, 8974472, -2640768, -16855696, 12916488, -5292248, -2272504, -18720936, 11185304, 4429464, -3964688, 6053320, -3959592, -3431064, -12613328, -4225312, 9226672, -2668848, -9142224, 2009280, 3214848, 5065424, 6534528, -505232, 3564288, -2730000, 3757936, 5586672, 5362448; -14014208, 15601560, 13730600, 8834072, -2235168, -16668496, 13056888, -5370248, -2350504, -18580536, 11107304, 4351464, -3964688, 6162520, -3850392, -3540264, -12613328, -4006912, 9008272, -2668848, -8923824, 2009280, 3214848, 4847024, 6316128, -505232, 3782688, -2730000, 3976336, 5368272, 5144048; -8330992, 8824440, 8108200, 5159128, -890832, -9826304, 7919112, -3036952, -1571096, -11263464, 6928696, 2327736, -2326912, 4211480, -2508408, -2230536, -7689472, -2066288, 5322128, -1430352, -5372976, 1048320, 2329152, 2376976, 4066272, -418768, 2332512, -1990800, 2525264, 3065328, 2667952; -3356512, 3003240, 3328600, 1599208, 152448, -3497744, 3305832, -725272, -768056, -4926504, 3252856, 399096, -762832, 2136680, -1586088, -814296, -3235792, -807968, 2106608, -261072, -2251536, 174720, 1395072, 582736, 1989792, -496048, 1196832, -1134000, 1312304, 941808, 843472; -42824672, 50086440, 41871800, 29706248, -10559712, -52590064, 39537192, -19263032, -8202136, -55124424, 32446136, 16779576, -12234992, 16187080, -8252328, -10551576, -38127152, -13124608, 27846448, -9773232, -26033616, 8473920, 5648832, 17286416, 15903552, -302288, 10675392, -5922000, 10547824, 16780848, 16398032; -70870288, 82358760, 69304600, 48908392, -17085648, -86745056, 65295768, -31394728, -13549544, -90977496, 53594344, 27328104, -20116768, 26946920, -13710312, -17489304, -62936608, -21454832, 45767792, -16320528, -42990864, 13802880, 9625728, 28470064, 26587008, -467152, 17803968, -10122000, 17598896, 27786192, 26949328; -114010528, 132060360, 111580600, 78167752, -27684288, -138752336, 104286408, -49886968, -21602264, -145855176, 86295064, 43430424, -32150608, 43326920, -22315272, -27492024, -100304848, -34536992, 73373552, -26279568, -69373584, 21665280, 16090368, 45461584, 43316448, -772912, 27981408, -16455600, 27907376, 44690352, 43460368; -57119008, 66565560, 55897000, 39576472, -14254368, -69892496, 52392888, -25478248, -10989704, -73206936, 43275304, 22250664, -16217488, 21596120, -10956792, -13872264, -50502928, -17424512, 37008272, -13135248, -34728624, 11182080, 7683648, 22979824, 21352128, -376432, 14047488, -8089200, 13933136, 22302672, 21798448; -108515552, 126063240, 106155800, 74340968, -26455392, -132083824, 99264072, -47554712, -20285176, -138815784, 81911576, 41347416, -30607472, 40866280, -21279048, -26138616, -95475632, -33156928, 69920368, -24953712, -65997456, 20704320, 15117312, 43675856, 41197632, -846608, 26662272, -15498000, 26427184, 42693168, 41624912; -94400432, 109242840, 92426600, 65171288, -22823472, -115391584, 86837352, -41840792, -18472216, -121167144, 71873816, 36551256, -26896352, 36389080, -18202968, -23086056, -83498912, -28266448, 60838288, -21889392, -57493296, 18083520, 13497792, 37271696, 35680512, -634928, 23429952, -13666800, 23406544, 36887088, 35721392; -1461120, 1473000, 1447800, 878280, -150720, -1745040, 1314120, -530520, -258360, -1990440, 1302360, 428760, -451920, 928200, -434280, -318360, -1191120, -211680, 925680, -267120, -1103760, 0, 712320, 129360, 1014720, -169680, 174720, -445200, 441840, 488880, 485520; -42051840, 48156600, 41209800, 28487160, -9947040, -50809680, 38620440, -18190440, -8422920, -54181080, 32422920, 15824520, -11681040, 16543800, -8499960, -9872520, -36948240, -12620160, 27009360, -9513840, -25635120, 7862400, 6296640, 16193520, 16057440, -532560, 10614240, -6392400, 10518480, 16089360, 15629040; 4243920, -5002800, -4246800, -3148080, 1404720, 5292240, -3765120, 2128320, 1083360, 5259840, -3324960, -2014560, 1392720, -1638000, 623280, 902160, 3475920, 1261680, -2698080, 1199520, 2624160, -873600, -577920, -1565760, -1569120, -107520, -829920, 470400, -937440, -1606080, -1636320; -21864720, 25299600, 21402000, 14692080, -4829520, -26625840, 20058720, -9237120, -3790560, -28227840, 16594560, 7858560, -6247920, 8626800, -4873680, -5421360, -19385520, -6553680, 14155680, -4710720, -13510560, 3931200, 3534720, 8621760, 8809920, -312480, 5416320, -3410400, 5540640, 8695680, 8423520; -3543600, 4365000, 3483000, 2550600, -922800, -4526400, 3312600, -1626600, -618600, -4675800, 2682600, 1372200, -1075200, 1365000, -894600, -987000, -3360000, -1184400, 2478000, -613200, -2158800, 873600, 470400, 1470000, 1444800, -42000, 873600, -512400, 831600, 1386000, 1486800; -23251440, 26889000, 22680600, 16022760, -5342640, -28514880, 21525240, -10253640, -4333320, -29981880, 17595720, 8859720, -6565440, 9009000, -4493160, -5882520, -20811840, -6849360, 15030960, -5297040, -14194320, 4368000, 3205440, 9372720, 8715840, -162960, 6027840, -3368400, 5864880, 9134160, 8791440; -95206560, 109992000, 93208800, 64964640, -22916160, -115605120, 87176160, -41535360, -18223680, -122027520, 72398880, 36144480, -26799360, 36472800, -18829440, -22740480, -83616960, -28808640, 61199040, -21876960, -58020480, 17908800, 13930560, 37625280, 36459360, -836640, 23456160, -13893600, 23493120, 37175040, 36072960] : Matrix (Fin 31) (Fin 31) ℤ) x y) (436800) (by decide +kernel) ((by exact_mod_cast (show (436800 : ℤ) ≠ 0 by norm_num)))
  change 31 ≤ (3 - 1) * borderRank (Tensor.structureConstants (R := F) cT) at h
  omega

theorem main  :
    16 ≤ OpenTanuki.bilinearBorderRank (Catalogue.cheinLoopAlgebraMultiplication (Catalogue.SymmetricGroups 3) ℂ) := by
  unfold Catalogue.cheinLoopAlgebraMultiplication
  rw [border_bridge_basis (Structures.MagmaAlgebra.basis ℂ _ eQ) cT (hcast ℂ)]
  exact lower ℂ


end CheinLoopAlgebras.R022969