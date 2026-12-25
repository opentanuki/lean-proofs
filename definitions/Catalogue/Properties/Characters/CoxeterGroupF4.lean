import Catalogue.Properties.CoxeterGroupF4
import Catalogue.Properties.CoxeterGroupF4Order
import OpenTanuki.RepresentationTheory.CoxeterSources

/-! The complex characters of the Coxeter group `W(F_4)` of record O000724. The group has order
`1152` and `25` conjugacy classes, and its irreducible complex characters are 4 of degree 1, 4 of
degree 2, 5 of degree 4, 2 of degree 6, 4 of degree 8, 4 of degree 9, one of degree 12, and one of
degree 16.

The proof is a certificate checked by computation in the kernel (`CharacterData.of_table`). The `25`
classes are given by representatives `s_{a_1} ⋯ s_{a_l}` and certified sizes: each class is listed
as a tree under conjugation by the simple reflections, in chunks of a stack program run on codes of
the permutations of the faithful representation `perm`, and the images of a few base points show
that the `1152` listed elements are distinct, so they exhaust the group
(`ClassCover.Config.classSum`). The characters are integer combinations of `25` sources: permutation
representations on the cosets of subgroups, the geometric representation of the simple reflections,
and their products. Their values at the class representatives lie in the integers, and the
combinations satisfy the orthogonality relations with the certified class sizes, have natural
numbers as degrees, and have squared degrees adding up to `1152`. -/

namespace Catalogue.CoxeterGroupF4.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- The class representatives `s_{a_1} ⋯ s_{a_l}`, given by the words `a_1 ⋯ a_l` of the
simple reflections, numbered from `0`. -/
def words : Fin 25 → List (Fin 4) :=
  ![[], [3, 2, 1, 2, 0, 1, 2, 3, 2, 1, 2, 0, 1, 2, 3, 2, 1, 2, 0, 1, 2, 0, 1, 0], [2, 1, 2, 1],
    [3, 2, 1, 2, 3, 2, 0, 1, 2, 0, 1, 0], [1, 0], [3, 2, 1, 2, 3, 2, 1, 2, 1, 0], [0],
    [3, 2, 1, 2, 3, 2, 1, 2, 1], [2, 1, 2, 1, 0], [3, 2], [3, 2, 1, 2, 0, 1, 2, 0, 1, 0],
    [3, 2, 1, 0], [2, 3, 2, 1, 2, 0, 1, 0], [2, 3, 2, 1, 2, 0, 1, 2, 3, 2, 0, 1, 2, 0, 1, 0],
    [3, 2, 0], [3, 2, 1], [2], [2, 1, 2, 0, 1, 2, 0, 1, 0], [3, 2, 1, 2, 1], [2, 1, 0], [3, 1, 0],
    [2, 0], [2, 1], [3, 2, 1, 2, 3, 2, 1, 2, 0, 1, 2, 0, 1, 0], [3, 2, 1, 2, 1, 0]]

/-- The sizes of the conjugacy classes of the representatives. -/
def sizes : Fin 25 → ℕ := ![1, 1, 18, 12, 32, 32, 12, 12, 72, 32, 32, 96, 16, 16, 96, 96, 12, 12, 72, 96, 96, 72, 36, 36,
    144]

/-- The codes of the permutations of the simple reflections on the `24` points, with `5`-bit
fields, the points of their inverses, and the base points whose images separate the elements. -/
def cfg : Config where
  b := 5
  r := 4
  gc := [984817013948477635483104394154739744, 984778947364656478387375776477547552, 983558083476388320116992634066732096, 944577942681682907927061389123880961]
  gp := [[0, 1, 2, 4, 3, 6, 5, 9, 8, 7, 10, 11, 12, 13, 14, 17, 18, 15, 16, 20, 19, 21, 22, 23], [0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 15, 16, 13, 14, 17, 18, 19, 21, 20, 22, 23], [0, 2, 1, 5, 6, 3, 4, 7, 10, 9, 8, 13, 14, 11, 12, 15, 19, 17, 20, 16, 18, 22, 21, 23], [1, 0, 2, 3, 4, 7, 9, 5, 11, 6, 12, 8, 10, 14, 13, 16, 15, 18, 17, 19, 20, 21, 23, 22]]
  bp := [0, 1, 2, 3]
  w := 20

/-- The codes of the permutations of the class representatives. -/
noncomputable def roots (c : Fin 25) : ℕ := cfg.wordCode 24 (words c)

/-- The chunks of the conjugation trees of the classes, part 1. -/
def chunks0 : List (Chunk 25) :=
  [⟨2, [], 17, 191939343892612565384842195008, 1515118992884232971945590278907326935411435495819694774240167041788634864864618864355455725400782605351⟩, ⟨3, [], 11, 12738761616586965056, 1111557064466114306006889358080229629565540051166165293973866893517⟩, ⟨4, [], 31, 35247785397260768192953321117405925835801928075066478720, 2938320393068180233832323807048456111895507343012995179574917416990390509396395710144997555818431188077046801286127233574060997838567221168435985793456623521689478292420227786857796145184⟩, ⟨5, [], 31, 16857908675048693504339971520344814693068530275483910208, 2939150295976179221584471579809605753363820033496922681013809329665952279753511372337558270745152697676359778053717655525775286982264677015375153709297736398953463610838323489509817258185⟩, ⟨6, [], 11, 26517485084495060993, 1139643025891592992577212922313844018434064651294986835802517998624⟩, ⟨7, [], 11, 21924152047351111744, 1139858436021432038940161284681573759811242981776915149336268133643⟩, ⟨8, [], 71, 8722706136565693850209376273584809440022894663533979467965523820214181252094869547126309955933498669365374489811878797292339264, 19598075430878442714564794314707515253292876986163964168873880417485336994266108341999378236863383351672798741917836108240905733727325677511823575755006165383425097756604714331545512050154045820328725423142590274367134035711507451674880613019147669098727223855531915158295665531174759894378100076870916614863083857939848186027325797904694132355118487724419474647079023470182634268509269521370026518483520504696290844849062613033⟩, ⟨9, [], 31, 21507007954465392818484977832722983781720144969025724417, 3158746910524977415856049896486231200133649484971884618511781719119702413326121494621712846770230389395656070254274062062290338252083890242416355202843839882217507510902123504891837029445⟩, ⟨10, [], 31, 1589003134886411128798644027046648443691055348861108290, 3202441488446087396213016630999299652875893548656896035157706845002714878841373435341498779537506526056128184302263654874001992477650862533468983587780702231825894169309927880508001240390⟩, ⟨11, [], 95, 674758673541073007683053050564067805989663073533539575153287120978871856708843188221155157567567891718358392507418074318301168355649405153004175845779456593196976784015424, 66485035360315771540651660467487304614830557613656279418871866434708702038887415634072907284078506358022476086125286021548354269450315495338951132838972875254048633620523567593966801273830226311497788482826118530239709480879934975380070709969387933063559756978563210222750618386790182593945773990360164448760836161173853235035762535558466877255357027728848546376169743614292477091313021698794440800303653460605248269155063509032042282216737634901712111802052549478368661294386530000386232647400950087650641404407901601197622375087921939397736277246076295184934372787627073⟩, ⟨12, [], 15, 213725602459902231060414528, 1028906412624138070982088340742030537254038296235093402036704724250013102991117214187267206⟩, ⟨13, [], 15, 213725602459902231060414528, 1495172646001470568138203564279115873074029221109225281054452134366699277756659884764645940⟩, ⟨14, [], 95, 847476238452962889003469919611293926122294126379389108686064787122306709083539494298563077352192879300772488307782329620157321025323615431213524732069909296570178908463105, 66661933240938626786019476289196767784064077215505617916158423335707355949442183710631176131587947812364956739721477661353037916069513958797741906576541265484676249290561524926414715261665523892700238063085943549098352071661407838073757295286284020119423186797586901254315492813548288385009904092038614798007942181247514367474453709216730622533633460542178712474079398584121039180889091512164761403655483919531358952338950564903995038840691437544499516864429869550300211805745306783969030733323531307508235279008063494624801356242635615838658267197470770251082517934255201⟩, ⟨15, [], 95, 674743664598017702436284231388454039437847633459755279877575669692884600247897399205183485784184907209464423598664352938437087069961047588369594654352995380870176861323328, 66305373435156121609594846867146311109808113194554730229237258196982091425421354610751864031098092341417706888193873349918516474688790939517983395735602411917921667016738183174923864184115893280161002789756268725015587062426965078743340807386712539142726658537303278727036826856647376572666949907693673460313723974599596516101231187860340843524834494281897164804105993195061342893349696034987367043579165501838049832595005547084898622591617301577615196069397771080334730847774125482727749352441215245302342563370394328500581774240760865025684676142187612148667628132506725⟩, ⟨16, [], 11, 2576740892388372481, 1056887191648569167507469800991710657352369198271166567982475254819⟩, ⟨17, [], 11, 3714093242568937603, 1240229488840809786198832714540555208059552754707805526593091261936⟩, ⟨18, [], 71, 30251916893852241760228772651542194074079067329274023447222562570438987793240930812600658103201081250769200211076538877729841216, 21351352571802585713998076422430747621688105443091807407783767438507199298063907054576370889303311059025882900492968076198874276326521098043423625491321038803286041855368339195367735875952214091654156093697511788378318414978599377619395018893357015131948141216923307616987180884810599980655256565316709497795095511701036020868694849055182199328255472755895546252073542100241318439371182469299699972111246521134157645358546558114⟩, ⟨19, [], 95, 194522846993210999074472255715664292505337532540345103605470886548996104626755968380248246042756728190918129823711535451527505057438997285616380094035638080680590884483200, 66288616554982284385952820785619249492700748946493847905316149838447985240561865887725447147653736378599294149626049906814205399836153484536355784855641948776802452114773013545380010343564560960380826053654447590149909942891325616397228018363029012273779976691311525326532842111929843868245761012915653728706318462850395282239729359622664638055966470424065620242442909968131377395365302472472411523654841360502744336124734607725190255652281630798417537082024056368977169821578378491147318379499723350777052907787896956333899481968583907010819807800823612557904097879008290⟩, ⟨20, [], 95, 1388833458857862708261363474213868362189102783189685380054181889529075994944977242497837485001498056621145448555906476404471835028262290488993576543159803169984292283486336, 66487713167240638910417354093621065134096323655607289353752592289980727138021879392136449535212822579451692363117186046177114532564504244547692121267165278126385112457833262863893859291128717567915274430460888314646587600595286155166255021774455409250405773042293316742168563782502588659493832455057259537427176243404785196567551267409202371389594985937576128244373603837280694061314335211779057162029989872010785522303683965647219277406084378074468484667057157563857095877260743396098562609160989709100742873787285529058124646344242115522680140616194527754757915253157123⟩, ⟨21, [], 71, 8722706136565693850209376273584809440022894663533979467975895514239565229473779486645631186992589467236017876270302954139688961, 21351325070173604030704733465601232248245067944259170466669684367660062226182503715390406415753858676005578241153777677919302409008546529739885697963918994857265071522508562737741403937888413801080145521084226723358786948825618939498134528801794838418163912136097486621877113730304906711703386634782067613713024138241037251493214113277458899447998791761271105815618690009345758398002003784586978933076327600603277176886631865507⟩, ⟨22, [], 35, 57460921909852128223983488777297844075837755009266337884930112, 3469183653550658117436341034925564735047250672459842819791680704211040071549625627566398559944860723774548814004231763920634428507122672836225492267926567409464872503124902689925357888018089805120248583850826786⟩, ⟨23, [], 35, 154272566964498758422345295042655132683794705469762955821457472, 3871689767659512800093306825237240479835150504810182468064059838788372652404811266915301214512736630285835342802331489925427887412149451203272745867596916190660403635747652414222652636025369112535001098688221614⟩, ⟨24, [], 143, 67115729584407483573948332742921971746024810795330594085021840706888936211377661283966813552227011834572215833658330641540808782102848236169351970495893405950049637737508261274467968700313539128391209411075505115474192888699515487509294197195796975425421376, 647782023322032402902651754983056911960026860060856790940537932581270853637425598482292246304940649630966562112727507659109264070453506711663064026026994705673062241732259163811845268670312942836856733717587157970538947123713838293918181242087506725559016433235655186751723983534556828774558803877133634871990344001789376848542254932910367444090141194101138434292983467674480022489192057775067559553846981204449772981465200874625472287960365024764921242085249203969117049938100963116633559654689689355658245924646590377365921041165568303373023342927596856936948674572862841440619205101668011207574971310962913471875496323008784075232136505180544962457833691249501262210392971173849925439319086019040841356149372696372028466564244644691839770163892721607507387026345736252013996562962242118591623046578088494231589750806636130416359384366326806956996711726195906⟩]

end Catalogue.CoxeterGroupF4.CharacterCertificate

namespace Catalogue.CoxeterGroupF4.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- The class representatives. -/
def rep (c : Fin 25) : CoxeterGroupF4 := cs.wordProd (words c)

theorem gc_eq : ∀ a : Fin 4, cfg.gc.getD a 0 = permCode cfg.b (perm (cs.simple a)) := by
  intro a
  rw [perm_s]
  revert a
  decide +kernel

theorem gp_eq : ∀ a : Fin 4, cfg.gp.getD a [] = permVals (perm (cs.simple a))⁻¹ := by
  intro a
  rw [perm_s]
  revert a
  decide +kernel

theorem roots_eq (c : Fin 25) : roots c = permCode cfg.b (perm (rep c)) := by
  rw [roots, rep, CoxeterSystem.wordProd]
  exact Config.wordCode_eq (C := cfg) (φ := perm) (gens := cs.simple) (by decide) gc_eq (words c)

end Catalogue.CoxeterGroupF4.CharacterCertificate

namespace Catalogue.CoxeterGroupF4.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

theorem chunks0_ok : ∀ ch ∈ chunks0, cfg.chunkOK roots ch = true := by
  decide +kernel

/-- All chunks of the conjugation trees. -/
def chunks : List (Chunk 25) := chunks0

theorem chunks_ok : ∀ ch ∈ chunks, cfg.chunkOK roots ch = true := chunks0_ok

theorem final_ok : cfg.finalOK roots chunks 1152 = true := by
  decide +kernel

theorem sizes_eq : ∀ c : Fin 25,
    1 + ((chunks.filter fun ch => ch.cls = c).map Chunk.len).sum = sizes c := by
  decide +kernel

theorem total_eq : 25 + (chunks.map Chunk.len).sum = 1152 := by
  decide +kernel

end Catalogue.CoxeterGroupF4.CharacterCertificate

namespace Catalogue.CoxeterGroupF4.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- A finite enumeration of `CoxeterGroupF4`, used for the sums over the group. -/
@[instance_reducible] noncomputable def fintypeInst : Fintype CoxeterGroupF4 := Fintype.ofFinite _

attribute [local instance] fintypeInst

/-- Every class function is a sum over the class representatives weighted by the class sizes, and
the group has order `1152`. -/
theorem classSum : Fintype.card CoxeterGroupF4 = 1152 ∧ ∀ f : CoxeterGroupF4 → ℂ, (∀ g x, f (x * g * x⁻¹) = f g) →
    ∑ g, f g = ∑ c, (sizes c : ℂ) * f (rep c) := by
  have hcard : Fintype.card CoxeterGroupF4 ≤ 25 + (chunks.map Chunk.len).sum := by
    rw [total_eq, ← Nat.card_eq_fintype_card]
    exact finite_and_card_le.2
  have hb : 24 ≤ 2 ^ cfg.b := by decide
  have hr : 0 < cfg.r := by decide
  have h0 := Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 1152 chunks_ok final_ok
    hcard (fun _ => (0 : ℂ)) (fun _ _ => rfl)
  refine ⟨h0.1.trans total_eq, fun f hf => ?_⟩
  rw [(Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 1152 chunks_ok final_ok
    hcard f hf).2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sizes_eq, nsmul_eq_mul]

/-- The permutations of the simple reflections on the `1` cosets of a subgroup. -/
def perm0 : Fin 4 → Equiv.Perm (Fin 1) :=
  ![permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel)]

theorem perm0_lift : CoxeterMatrix.F₄.IsLiftable perm0 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 0. -/
def val0 : Fin 25 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The fixed points of the class representatives in the source 0. -/
def fix0 : Fin 25 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The source 0: the permutation representation on `1` points. -/
noncomputable def src0 : CharSource CoxeterGroupF4 := permSource cs perm0 perm0_lift

theorem src0_val (c : Fin 25) : (src0).character (rep c) = (Int.castRingHom ℂ) (val0 c) := by
  rw [src0, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm0 perm0_lift words fix0 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm1 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 2 2 (by decide +kernel),
    permOfCode 1 2 2 2 (by decide +kernel)]

theorem perm1_lift : CoxeterMatrix.F₄.IsLiftable perm1 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 1. -/
def val1 : Fin 25 → ℤ := ![2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0]

/-- The fixed points of the class representatives in the source 1. -/
def fix1 : Fin 25 → ℕ := ![2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0]

/-- The source 1: the permutation representation on `2` points. -/
noncomputable def src1 : CharSource CoxeterGroupF4 := permSource cs perm1 perm1_lift

theorem src1_val (c : Fin 25) : (src1).character (rep c) = (Int.castRingHom ℂ) (val1 c) := by
  rw [src1, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm1 perm1_lift words fix1 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm2 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 2 2 (by decide +kernel),
    permOfCode 1 2 2 2 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm2_lift : CoxeterMatrix.F₄.IsLiftable perm2 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 2. -/
def val2 : Fin 25 → ℤ := ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The fixed points of the class representatives in the source 2. -/
def fix2 : Fin 25 → ℕ := ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 2: the permutation representation on `2` points. -/
noncomputable def src2 : CharSource CoxeterGroupF4 := permSource cs perm2 perm2_lift

theorem src2_val (c : Fin 25) : (src2).character (rep c) = (Int.castRingHom ℂ) (val2 c) := by
  rw [src2, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm2 perm2_lift words fix2 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm3 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm3_lift : CoxeterMatrix.F₄.IsLiftable perm3 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 3. -/
def val3 : Fin 25 → ℤ := ![2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2]

/-- The fixed points of the class representatives in the source 3. -/
def fix3 : Fin 25 → ℕ := ![2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2]

/-- The source 3: the permutation representation on `2` points. -/
noncomputable def src3 : CharSource CoxeterGroupF4 := permSource cs perm3 perm3_lift

theorem src3_val (c : Fin 25) : (src3).character (rep c) = (Int.castRingHom ℂ) (val3 c) := by
  rw [src3, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm3 perm3_lift words fix3 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `3` cosets of a subgroup. -/
def perm4 : Fin 4 → Equiv.Perm (Fin 3) :=
  ![permOfCode 2 3 36 36 (by decide +kernel),
    permOfCode 2 3 36 36 (by decide +kernel),
    permOfCode 2 3 24 24 (by decide +kernel),
    permOfCode 2 3 33 33 (by decide +kernel)]

theorem perm4_lift : CoxeterMatrix.F₄.IsLiftable perm4 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 4. -/
def val4 : Fin 25 → ℤ := ![3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The fixed points of the class representatives in the source 4. -/
def fix4 : Fin 25 → ℕ := ![3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The source 4: the permutation representation on `3` points. -/
noncomputable def src4 : CharSource CoxeterGroupF4 := permSource cs perm4 perm4_lift

theorem src4_val (c : Fin 25) : (src4).character (rep c) = (Int.castRingHom ℂ) (val4 c) := by
  rw [src4, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm4 perm4_lift words fix4 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `3` cosets of a subgroup. -/
def perm5 : Fin 4 → Equiv.Perm (Fin 3) :=
  ![permOfCode 2 3 24 24 (by decide +kernel),
    permOfCode 2 3 33 33 (by decide +kernel),
    permOfCode 2 3 36 36 (by decide +kernel),
    permOfCode 2 3 36 36 (by decide +kernel)]

theorem perm5_lift : CoxeterMatrix.F₄.IsLiftable perm5 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 5. -/
def val5 : Fin 25 → ℤ := ![3, 3, 3, 3, 0, 0, 1, 1, 1, 3, 3, 0, 0, 0, 1, 1, 3, 3, 3, 0, 0, 1, 1, 1, 1]

/-- The fixed points of the class representatives in the source 5. -/
def fix5 : Fin 25 → ℕ := ![3, 3, 3, 3, 0, 0, 1, 1, 1, 3, 3, 0, 0, 0, 1, 1, 3, 3, 3, 0, 0, 1, 1, 1, 1]

/-- The source 5: the permutation representation on `3` points. -/
noncomputable def src5 : CharSource CoxeterGroupF4 := permSource cs perm5 perm5_lift

theorem src5_val (c : Fin 25) : (src5).character (rep c) = (Int.castRingHom ℂ) (val5 c) := by
  rw [src5, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm5 perm5_lift words fix5 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The matrices of the simple reflections in the source `refl`. -/
def mat_refl : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![(-1), 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 1, 0, 0; 0, (-1), 0, 0; 0, 2, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 1, 0; 0, 0, (-1), 0; 0, 0, 1, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, (-1)]]

theorem mat_refl_lift : CoxeterMatrix.F₄.IsLiftable mat_refl := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 6. -/
def val6 : Fin 25 → ℤ := ![4, (-4), 0, 0, 1, (-1), 2, (-2), 0, 1, (-1), 0, 2, (-2), (-1), 1, 2, (-2), 0, 1, (-1), 0, 2, (-2), 0]

/-- The source 6: the matrices `refl`. -/
noncomputable def src6 : CharSource CoxeterGroupF4 := matSource cs (Int.castRingHom ℂ) mat_refl mat_refl_lift

theorem src6_val (c : Fin 25) : (src6).character (rep c) = (Int.castRingHom ℂ) (val6 c) :=
  matSource_character_eq cs (Int.castRingHom ℂ) mat_refl mat_refl_lift words val6 (by decide +kernel) c

/-- The permutations of the simple reflections on the `6` cosets of a subgroup. -/
def perm7 : Fin 4 → Equiv.Perm (Fin 6) :=
  ![permOfCode 3 6 152769 152769 (by decide +kernel),
    permOfCode 3 6 152769 152769 (by decide +kernel),
    permOfCode 3 6 109320 109320 (by decide +kernel),
    permOfCode 3 6 180762 180762 (by decide +kernel)]

theorem perm7_lift : CoxeterMatrix.F₄.IsLiftable perm7 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 7. -/
def val7 : Fin 25 → ℤ := ![6, 6, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0]

/-- The fixed points of the class representatives in the source 7. -/
def fix7 : Fin 25 → ℕ := ![6, 6, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0]

/-- The source 7: the permutation representation on `6` points. -/
noncomputable def src7 : CharSource CoxeterGroupF4 := permSource cs perm7 perm7_lift

theorem src7_val (c : Fin 25) : (src7).character (rep c) = (Int.castRingHom ℂ) (val7 c) := by
  rw [src7, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm7 perm7_lift words fix7 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `6` cosets of a subgroup. -/
def perm8 : Fin 4 → Equiv.Perm (Fin 6) :=
  ![permOfCode 3 6 109313 109313 (by decide +kernel),
    permOfCode 3 6 152090 152090 (by decide +kernel),
    permOfCode 3 6 152769 152769 (by decide +kernel),
    permOfCode 3 6 104994 104994 (by decide +kernel)]

theorem perm8_lift : CoxeterMatrix.F₄.IsLiftable perm8 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 8. -/
def val8 : Fin 25 → ℤ := ![6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2]

/-- The fixed points of the class representatives in the source 8. -/
def fix8 : Fin 25 → ℕ := ![6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2]

/-- The source 8: the permutation representation on `6` points. -/
noncomputable def src8 : CharSource CoxeterGroupF4 := permSource cs perm8 perm8_lift

theorem src8_val (c : Fin 25) : (src8).character (rep c) = (Int.castRingHom ℂ) (val8 c) := by
  rw [src8, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm8 perm8_lift words fix8 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `6` cosets of a subgroup. -/
def perm9 : Fin 4 → Equiv.Perm (Fin 6) :=
  ![permOfCode 3 6 153168 153168 (by decide +kernel),
    permOfCode 3 6 178305 178305 (by decide +kernel),
    permOfCode 3 6 69987 69987 (by decide +kernel),
    permOfCode 3 6 69987 69987 (by decide +kernel)]

theorem perm9_lift : CoxeterMatrix.F₄.IsLiftable perm9 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 9. -/
def val9 : Fin 25 → ℤ := ![6, 6, 6, 6, 0, 0, 2, 2, 2, 6, 6, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The fixed points of the class representatives in the source 9. -/
def fix9 : Fin 25 → ℕ := ![6, 6, 6, 6, 0, 0, 2, 2, 2, 6, 6, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 9: the permutation representation on `6` points. -/
noncomputable def src9 : CharSource CoxeterGroupF4 := permSource cs perm9 perm9_lift

theorem src9_val (c : Fin 25) : (src9).character (rep c) = (Int.castRingHom ℂ) (val9 c) := by
  rw [src9, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm9 perm9_lift words fix9 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `8` cosets of a subgroup. -/
def perm10 : Fin 4 → Equiv.Perm (Fin 8) :=
  ![permOfCode 3 8 11789505 11789505 (by decide +kernel),
    permOfCode 3 8 14527233 14527233 (by decide +kernel),
    permOfCode 3 8 11788826 11788826 (by decide +kernel),
    permOfCode 3 8 11513089 11513089 (by decide +kernel)]

theorem perm10_lift : CoxeterMatrix.F₄.IsLiftable perm10 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 10. -/
def val10 : Fin 25 → ℤ := ![8, 8, 0, 4, 2, 2, 0, 0, 0, 2, 2, 1, 5, 5, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2]

/-- The fixed points of the class representatives in the source 10. -/
def fix10 : Fin 25 → ℕ := ![8, 8, 0, 4, 2, 2, 0, 0, 0, 2, 2, 1, 5, 5, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2]

/-- The source 10: the permutation representation on `8` points. -/
noncomputable def src10 : CharSource CoxeterGroupF4 := permSource cs perm10 perm10_lift

theorem src10_val (c : Fin 25) : (src10).character (rep c) = (Int.castRingHom ℂ) (val10 c) := by
  rw [src10, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm10 perm10_lift words fix10 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm11 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm11_lift : CoxeterMatrix.F₄.IsLiftable perm11 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 11. -/
def val11 : Fin 25 → ℤ := ![8, (-8), 0, 0, 2, (-2), 0, 0, 0, 2, (-2), 0, 4, (-4), 0, 0, 0, 0, 0, 0, 0, 0, 4, (-4), 0]

/-- The source 11: the product of the matrices `refl` and the permutations on `2` points. -/
noncomputable def src11 : CharSource CoxeterGroupF4 :=
  (matSource cs (Int.castRingHom ℂ) mat_refl mat_refl_lift).kron (permSource cs perm11 perm11_lift)

theorem src11_val (c : Fin 25) : (src11).character (rep c) = (Int.castRingHom ℂ) (val11 c) := by
  rw [src11, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast (Int.castRingHom ℂ), ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm12 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 2 2 (by decide +kernel),
    permOfCode 1 2 2 2 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm12_lift : CoxeterMatrix.F₄.IsLiftable perm12 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 12. -/
def val12 : Fin 25 → ℤ := ![8, (-8), 0, 0, 2, (-2), 4, (-4), 0, 2, (-2), 0, 4, (-4), (-2), 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 12: the product of the matrices `refl` and the permutations on `2` points. -/
noncomputable def src12 : CharSource CoxeterGroupF4 :=
  (matSource cs (Int.castRingHom ℂ) mat_refl mat_refl_lift).kron (permSource cs perm12 perm12_lift)

theorem src12_val (c : Fin 25) : (src12).character (rep c) = (Int.castRingHom ℂ) (val12 c) := by
  rw [src12, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast (Int.castRingHom ℂ), ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm13 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 2 2 (by decide +kernel),
    permOfCode 1 2 2 2 (by decide +kernel)]

theorem perm13_lift : CoxeterMatrix.F₄.IsLiftable perm13 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 13. -/
def val13 : Fin 25 → ℤ := ![8, (-8), 0, 0, 2, (-2), 0, 0, 0, 2, (-2), 0, 4, (-4), 0, 0, 4, (-4), 0, 2, (-2), 0, 0, 0, 0]

/-- The source 13: the product of the matrices `refl` and the permutations on `2` points. -/
noncomputable def src13 : CharSource CoxeterGroupF4 :=
  (matSource cs (Int.castRingHom ℂ) mat_refl mat_refl_lift).kron (permSource cs perm13 perm13_lift)

theorem src13_val (c : Fin 25) : (src13).character (rep c) = (Int.castRingHom ℂ) (val13 c) := by
  rw [src13, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast (Int.castRingHom ℂ), ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm14 : Fin 4 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 188671056888096 188671056888096 (by decide +kernel),
    permOfCode 4 12 204124632404481 204124632404481 (by decide +kernel),
    permOfCode 4 12 205099558376496 205099558376496 (by decide +kernel),
    permOfCode 4 12 205150245839376 205150245839376 (by decide +kernel)]

theorem perm14_lift : CoxeterMatrix.F₄.IsLiftable perm14 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 14. -/
def val14 : Fin 25 → ℤ := ![12, 12, 4, 0, 0, 0, 4, 4, 0, 3, 3, 0, 0, 0, 1, 1, 6, 6, 2, 0, 0, 2, 2, 2, 0]

/-- The fixed points of the class representatives in the source 14. -/
def fix14 : Fin 25 → ℕ := ![12, 12, 4, 0, 0, 0, 4, 4, 0, 3, 3, 0, 0, 0, 1, 1, 6, 6, 2, 0, 0, 2, 2, 2, 0]

/-- The source 14: the permutation representation on `12` points. -/
noncomputable def src14 : CharSource CoxeterGroupF4 := permSource cs perm14 perm14_lift

theorem src14_val (c : Fin 25) : (src14).character (rep c) = (Int.castRingHom ℂ) (val14 c) := by
  rw [src14, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm14 perm14_lift words fix14 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm15 : Fin 4 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 167926362690561 167926362690561 (by decide +kernel),
    permOfCode 4 12 188525849153586 188525849153586 (by decide +kernel),
    permOfCode 4 12 188605171835766 188605171835766 (by decide +kernel),
    permOfCode 4 12 20912808568761 20912808568761 (by decide +kernel)]

theorem perm15_lift : CoxeterMatrix.F₄.IsLiftable perm15 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 15. -/
def val15 : Fin 25 → ℤ := ![12, 12, 4, 8, 0, 0, 0, 0, 0, 0, 0, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 2]

/-- The fixed points of the class representatives in the source 15. -/
def fix15 : Fin 25 → ℕ := ![12, 12, 4, 8, 0, 0, 0, 0, 0, 0, 0, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 2]

/-- The source 15: the permutation representation on `12` points. -/
noncomputable def src15 : CharSource CoxeterGroupF4 := permSource cs perm15 perm15_lift

theorem src15_val (c : Fin 25) : (src15).character (rep c) = (Int.castRingHom ℂ) (val15 c) := by
  rw [src15, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm15 perm15_lift words fix15 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `3` cosets of a subgroup. -/
def perm16 : Fin 4 → Equiv.Perm (Fin 3) :=
  ![permOfCode 2 3 36 36 (by decide +kernel),
    permOfCode 2 3 36 36 (by decide +kernel),
    permOfCode 2 3 24 24 (by decide +kernel),
    permOfCode 2 3 33 33 (by decide +kernel)]

theorem perm16_lift : CoxeterMatrix.F₄.IsLiftable perm16 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 16. -/
def val16 : Fin 25 → ℤ := ![12, (-12), 0, 0, 3, (-3), 6, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 2, (-2), 0, 1, (-1), 0, 2, (-2), 0]

/-- The source 16: the product of the matrices `refl` and the permutations on `3` points. -/
noncomputable def src16 : CharSource CoxeterGroupF4 :=
  (matSource cs (Int.castRingHom ℂ) mat_refl mat_refl_lift).kron (permSource cs perm16 perm16_lift)

theorem src16_val (c : Fin 25) : (src16).character (rep c) = (Int.castRingHom ℂ) (val16 c) := by
  rw [src16, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast (Int.castRingHom ℂ), ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `3` cosets of a subgroup. -/
def perm17 : Fin 4 → Equiv.Perm (Fin 3) :=
  ![permOfCode 2 3 24 24 (by decide +kernel),
    permOfCode 2 3 33 33 (by decide +kernel),
    permOfCode 2 3 36 36 (by decide +kernel),
    permOfCode 2 3 36 36 (by decide +kernel)]

theorem perm17_lift : CoxeterMatrix.F₄.IsLiftable perm17 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 17. -/
def val17 : Fin 25 → ℤ := ![12, (-12), 0, 0, 0, 0, 2, (-2), 0, 3, (-3), 0, 0, 0, (-1), 1, 6, (-6), 0, 0, 0, 0, 2, (-2), 0]

/-- The source 17: the product of the matrices `refl` and the permutations on `3` points. -/
noncomputable def src17 : CharSource CoxeterGroupF4 :=
  (matSource cs (Int.castRingHom ℂ) mat_refl mat_refl_lift).kron (permSource cs perm17 perm17_lift)

theorem src17_val (c : Fin 25) : (src17).character (rep c) = (Int.castRingHom ℂ) (val17 c) := by
  rw [src17, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast (Int.castRingHom ℂ), ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `18` cosets of a subgroup. -/
def perm18 : Fin 4 → Equiv.Perm (Fin 18) :=
  ![permOfCode 5 18 597870944240730500965240833 597870944240730500965240833 (by decide +kernel),
    permOfCode 5 18 639990987625146353483546722 639990987625146353483546722 (by decide +kernel),
    permOfCode 5 18 437980867623221740873812000 437980867623221740873812000 (by decide +kernel),
    permOfCode 5 18 677582164879986082351194342 677582164879986082351194342 (by decide +kernel)]

theorem perm18_lift : CoxeterMatrix.F₄.IsLiftable perm18 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 18. -/
def val18 : Fin 25 → ℤ := ![18, 18, 10, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 2, 0, 0, 0, 0, 0, 2]

/-- The fixed points of the class representatives in the source 18. -/
def fix18 : Fin 25 → ℕ := ![18, 18, 10, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 2, 0, 0, 0, 0, 0, 2]

/-- The source 18: the permutation representation on `18` points. -/
noncomputable def src18 : CharSource CoxeterGroupF4 := permSource cs perm18 perm18_lift

theorem src18_val (c : Fin 25) : (src18).character (rep c) = (Int.castRingHom ℂ) (val18 c) := by
  rw [src18, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm18 perm18_lift words fix18 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `18` cosets of a subgroup. -/
def perm19 : Fin 4 → Equiv.Perm (Fin 18) :=
  ![permOfCode 5 18 640104320962042142896784448 640104320962042142896784448 (by decide +kernel),
    permOfCode 5 18 672670982358519313022978049 672670982358519313022978049 (by decide +kernel),
    permOfCode 5 18 437980867623221740769907843 437980867623221740769907843 (by decide +kernel),
    permOfCode 5 18 557788827856640030881915110 557788827856640030881915110 (by decide +kernel)]

theorem perm19_lift : CoxeterMatrix.F₄.IsLiftable perm19 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 19. -/
def val19 : Fin 25 → ℤ := ![18, 18, 10, 6, 0, 0, 6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2]

/-- The fixed points of the class representatives in the source 19. -/
def fix19 : Fin 25 → ℕ := ![18, 18, 10, 6, 0, 0, 6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2]

/-- The source 19: the permutation representation on `18` points. -/
noncomputable def src19 : CharSource CoxeterGroupF4 := permSource cs perm19 perm19_lift

theorem src19_val (c : Fin 25) : (src19).character (rep c) = (Int.castRingHom ℂ) (val19 c) := by
  rw [src19, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm19 perm19_lift words fix19 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `18` cosets of a subgroup. -/
def perm20 : Fin 4 → Equiv.Perm (Fin 18) :=
  ![permOfCode 5 18 597870944240730500965240833 597870944240730500965240833 (by decide +kernel),
    permOfCode 5 18 639990987625146353483546722 639990987625146353483546722 (by decide +kernel),
    permOfCode 5 18 437980867623221740841274369 437980867623221740841274369 (by decide +kernel),
    permOfCode 5 18 640068830391123695372640486 640068830391123695372640486 (by decide +kernel)]

theorem perm20_lift : CoxeterMatrix.F₄.IsLiftable perm20 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 20. -/
def val20 : Fin 25 → ℤ := ![18, 18, 10, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 0]

/-- The fixed points of the class representatives in the source 20. -/
def fix20 : Fin 25 → ℕ := ![18, 18, 10, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 0]

/-- The source 20: the permutation representation on `18` points. -/
noncomputable def src20 : CharSource CoxeterGroupF4 := permSource cs perm20 perm20_lift

theorem src20_val (c : Fin 25) : (src20).character (rep c) = (Int.castRingHom ℂ) (val20 c) := by
  rw [src20, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm20 perm20_lift words fix20 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `24` cosets of a subgroup. -/
def perm21 : Fin 4 → Equiv.Perm (Fin 24) :=
  ![permOfCode 5 24 727548310346908890193318370647117825 727548310346908890193318370647117825 (by decide +kernel),
    permOfCode 5 24 899228972693802420046595671804903522 899228972693802420046595671804903522 (by decide +kernel),
    permOfCode 5 24 556202677263766707969606597698953446 556202677263766707969606597698953446 (by decide +kernel),
    permOfCode 5 24 233843758896946058450991095957994857 233843758896946058450991095957994857 (by decide +kernel)]

theorem perm21_lift : CoxeterMatrix.F₄.IsLiftable perm21 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 21. -/
def val21 : Fin 25 → ℤ := ![24, 24, 0, 12, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2]

/-- The fixed points of the class representatives in the source 21. -/
def fix21 : Fin 25 → ℕ := ![24, 24, 0, 12, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2]

/-- The source 21: the permutation representation on `24` points. -/
noncomputable def src21 : CharSource CoxeterGroupF4 := permSource cs perm21 perm21_lift

theorem src21_val (c : Fin 25) : (src21).character (rep c) = (Int.castRingHom ℂ) (val21 c) := by
  rw [src21, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm21 perm21_lift words fix21 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `24` cosets of a subgroup. -/
def perm22 : Fin 4 → Equiv.Perm (Fin 24) :=
  ![permOfCode 5 24 944538483268096414868093795166129153 944538483268096414868093795166129153 (by decide +kernel),
    permOfCode 5 24 813433314283968672542120814001064961 813433314283968672542120814001064961 (by decide +kernel),
    permOfCode 5 24 944410614162457543556459060537757728 944410614162457543556459060537757728 (by decide +kernel),
    permOfCode 5 24 727760007996757409491387221494759522 727760007996757409491387221494759522 (by decide +kernel)]

theorem perm22_lift : CoxeterMatrix.F₄.IsLiftable perm22 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 22. -/
def val22 : Fin 25 → ℤ := ![24, 0, 4, 0, 6, 0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 0]

/-- The fixed points of the class representatives in the source 22. -/
def fix22 : Fin 25 → ℕ := ![24, 0, 4, 0, 6, 0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 0]

/-- The source 22: the permutation representation on `24` points. -/
noncomputable def src22 : CharSource CoxeterGroupF4 := permSource cs perm22 perm22_lift

theorem src22_val (c : Fin 25) : (src22).character (rep c) = (Int.castRingHom ℂ) (val22 c) := by
  rw [src22, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm22 perm22_lift words fix22 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `24` cosets of a subgroup. -/
def perm23 : Fin 4 → Equiv.Perm (Fin 24) :=
  ![permOfCode 5 24 899229011309467092419074090374172673 899229011309467092419074090374172673 (by decide +kernel),
    permOfCode 5 24 984734661140604001646037311429836898 984734661140604001646037311429836898 (by decide +kernel),
    permOfCode 5 24 944538565089212416014601620491048961 944538565089212416014601620491048961 (by decide +kernel),
    permOfCode 5 24 944538608097760023544292334474693633 944538608097760023544292334474693633 (by decide +kernel)]

theorem perm23_lift : CoxeterMatrix.F₄.IsLiftable perm23 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 23. -/
def val23 : Fin 25 → ℤ := ![24, 0, 4, 0, 0, 0, 6, 2, 0, 6, 0, 0, 0, 0, 0, 2, 0, 12, 2, 0, 0, 2, 0, 4, 0]

/-- The fixed points of the class representatives in the source 23. -/
def fix23 : Fin 25 → ℕ := ![24, 0, 4, 0, 0, 0, 6, 2, 0, 6, 0, 0, 0, 0, 0, 2, 0, 12, 2, 0, 0, 2, 0, 4, 0]

/-- The source 23: the permutation representation on `24` points. -/
noncomputable def src23 : CharSource CoxeterGroupF4 := permSource cs perm23 perm23_lift

theorem src23_val (c : Fin 25) : (src23).character (rep c) = (Int.castRingHom ℂ) (val23 c) := by
  rw [src23, rep, permSource_character_eq cs (Int.castRingHom ℂ) perm23 perm23_lift words fix23 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `6` cosets of a subgroup. -/
def perm24 : Fin 4 → Equiv.Perm (Fin 6) :=
  ![permOfCode 3 6 109313 109313 (by decide +kernel),
    permOfCode 3 6 152090 152090 (by decide +kernel),
    permOfCode 3 6 152769 152769 (by decide +kernel),
    permOfCode 3 6 104994 104994 (by decide +kernel)]

theorem perm24_lift : CoxeterMatrix.F₄.IsLiftable perm24 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 24. -/
def val24 : Fin 25 → ℤ := ![24, (-24), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 4, (-4), 0]

/-- The source 24: the product of the matrices `refl` and the permutations on `6` points. -/
noncomputable def src24 : CharSource CoxeterGroupF4 :=
  (matSource cs (Int.castRingHom ℂ) mat_refl mat_refl_lift).kron (permSource cs perm24 perm24_lift)

theorem src24_val (c : Fin 25) : (src24).character (rep c) = (Int.castRingHom ℂ) (val24 c) := by
  rw [src24, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast (Int.castRingHom ℂ), ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The sources. -/
noncomputable def src : Fin 25 → CharSource CoxeterGroupF4 :=
  ![src0, src1, src2, src3, src4, src5, src6, src7, src8, src9, src10, src11, src12, src13, src14,
    src15, src16, src17, src18, src19, src20, src21, src22, src23, src24]

/-- The values of the sources at the class representatives. -/
def val : Fin 25 → Fin 25 → ℤ :=
  ![val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, val13, val14,
    val15, val16, val17, val18, val19, val20, val21, val22, val23, val24]

theorem src_val (t : Fin 25) (c : Fin 25) : (src t).character (rep c) = (Int.castRingHom ℂ) (val t c) := by
  fin_cases t
  · exact src0_val c
  · exact src1_val c
  · exact src2_val c
  · exact src3_val c
  · exact src4_val c
  · exact src5_val c
  · exact src6_val c
  · exact src7_val c
  · exact src8_val c
  · exact src9_val c
  · exact src10_val c
  · exact src11_val c
  · exact src12_val c
  · exact src13_val c
  · exact src14_val c
  · exact src15_val c
  · exact src16_val c
  · exact src17_val c
  · exact src18_val c
  · exact src19_val c
  · exact src20_val c
  · exact src21_val c
  · exact src22_val c
  · exact src23_val c
  · exact src24_val c

/-- The irreducible characters as integer combinations of the sources. -/
def coeff : Fin 25 → Fin 25 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, (-1), 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, (-1), 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 1, (-1), (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 1, (-1), (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, (-1), (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The irreducible characters at the class representatives. -/
def table : Fin 25 → Fin 25 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, (-1), (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, (-1), (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)],
    ![2, 2, 2, 2, (-1), (-1), 0, 0, 0, 2, 2, (-1), (-1), (-1), 0, 0, (-2), (-2), (-2), 1, 1, 0, 0, 0, 0],
    ![2, 2, 2, 2, (-1), (-1), 0, 0, 0, 2, 2, (-1), (-1), (-1), 0, 0, 2, 2, 2, (-1), (-1), 0, 0, 0, 0],
    ![2, 2, 2, 2, 2, 2, (-2), (-2), (-2), (-1), (-1), (-1), (-1), (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 2, (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 4, 4, 4, (-2), (-2), 0, 0, 0, (-2), (-2), 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, (-4), 0, 0, 1, (-1), 2, (-2), 0, 1, (-1), 0, 2, (-2), (-1), 1, 2, (-2), 0, 1, (-1), 0, 2, (-2), 0],
    ![4, (-4), 0, 0, 1, (-1), 2, (-2), 0, 1, (-1), 0, 2, (-2), (-1), 1, (-2), 2, 0, (-1), 1, 0, (-2), 2, 0],
    ![4, (-4), 0, 0, 1, (-1), (-2), 2, 0, 1, (-1), 0, 2, (-2), 1, (-1), 2, (-2), 0, 1, (-1), 0, (-2), 2, 0],
    ![4, (-4), 0, 0, 1, (-1), (-2), 2, 0, 1, (-1), 0, 2, (-2), 1, (-1), (-2), 2, 0, (-1), 1, 0, 2, (-2), 0],
    ![6, 6, (-2), 2, 0, 0, 0, 0, 0, 0, 0, (-1), 3, 3, 0, 0, 0, 0, 0, 0, 0, (-2), 2, 2, 0],
    ![6, 6, (-2), 2, 0, 0, 0, 0, 0, 0, 0, (-1), 3, 3, 0, 0, 0, 0, 0, 0, 0, 2, (-2), (-2), 0],
    ![8, (-8), 0, 0, (-1), 1, 0, 0, 0, 2, (-2), 0, (-2), 2, 0, 0, 4, (-4), 0, (-1), 1, 0, 0, 0, 0],
    ![8, (-8), 0, 0, (-1), 1, 0, 0, 0, 2, (-2), 0, (-2), 2, 0, 0, (-4), 4, 0, 1, (-1), 0, 0, 0, 0],
    ![8, (-8), 0, 0, 2, (-2), 4, (-4), 0, (-1), 1, 0, (-2), 2, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![8, (-8), 0, 0, 2, (-2), (-4), 4, 0, (-1), 1, 0, (-2), 2, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![9, 9, 1, (-3), 0, 0, (-3), (-3), 1, 0, 0, 0, 0, 0, 0, 0, (-3), (-3), 1, 0, 0, 1, 1, 1, (-1)],
    ![9, 9, 1, (-3), 0, 0, (-3), (-3), 1, 0, 0, 0, 0, 0, 0, 0, 3, 3, (-1), 0, 0, (-1), (-1), (-1), 1],
    ![9, 9, 1, (-3), 0, 0, 3, 3, (-1), 0, 0, 0, 0, 0, 0, 0, (-3), (-3), 1, 0, 0, (-1), (-1), (-1), 1],
    ![9, 9, 1, (-3), 0, 0, 3, 3, (-1), 0, 0, 0, 0, 0, 0, 0, 3, 3, (-1), 0, 0, 1, 1, 1, (-1)],
    ![12, 12, (-4), 4, 0, 0, 0, 0, 0, 0, 0, 1, (-3), (-3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![16, (-16), 0, 0, (-2), 2, 0, 0, 0, (-2), 2, 0, 2, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The degrees of the irreducible characters. -/
def degrees : Fin 25 → ℕ := ![1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 6, 6, 8, 8, 8, 8, 9, 9, 9, 9, 12, 16]

theorem table_eq : ∀ j c, table j c = ∑ t, (coeff j t : ℤ) * val t c := by
  decide +kernel

theorem table_orth : ∀ i j, ∑ c, (sizes c : ℤ) * (table i c * table j c) =
    if i = j then ((1152 : ℕ) : ℤ) else 0 := by
  decide +kernel

theorem table_deg : ∀ j, table j 0 = degrees j := by
  decide +kernel

theorem degrees_sq : ∑ j, degrees j ^ 2 = 1152 := by
  decide +kernel

theorem degrees_eq : Multiset.map degrees Finset.univ.val =
    Multiset.replicate 4 1 + Multiset.replicate 4 2 + Multiset.replicate 5 4 + Multiset.replicate 2 6 + Multiset.replicate 4 8 + Multiset.replicate 4 9 + Multiset.replicate 1 12 + Multiset.replicate 1 16 := by
  decide +kernel

end Catalogue.CoxeterGroupF4.CharacterCertificate

namespace Catalogue.CoxeterGroupF4

open OpenTanuki.RepresentationTheory CharacterCertificate

attribute [local instance] CharacterCertificate.fintypeInst

/-- The Coxeter group `W(F_4)` of order `1152` has `25` conjugacy classes, and its irreducible
complex characters have the degrees `1` (4 times), `2` (4 times), `4` (5 times), `6` (twice),
`8` (4 times), `9` (4 times), `12` (once), and `16` (once). -/
theorem characterData : CharacterData CoxeterGroupF4 25
    (Multiset.replicate 4 1 + Multiset.replicate 4 2 + Multiset.replicate 5 4 +
      Multiset.replicate 2 6 + Multiset.replicate 4 8 + Multiset.replicate 4 9 +
      Multiset.replicate 1 12 + Multiset.replicate 1 16) := by
  have hcard := classSum.1
  have h := CharacterData.of_table (Int.castRingHom ℂ) (fun x => by simp) src rep sizes classSum.2 val src_val coeff table
    table_eq (by rw [hcard]; exact table_orth) 0 rfl degrees table_deg (by rw [hcard]; exact degrees_sq)
  rwa [degrees_eq] at h

end Catalogue.CoxeterGroupF4
