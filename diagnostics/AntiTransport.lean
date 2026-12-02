import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.Antipodal
open Finset
abbrev Point := Fin 25
abbrev Line := Fin 30
abbrev Box := Finset Point × Finset Line
def rows : Array Nat := #[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def flip (i : Point) : Point := (#[0,4,3,2,1,20,24,23,22,21,15,19,18,17,16,10,14,13,12,11,5,9,8,7,6] : Array Point)[i.val]!
def flipL (j : Line) : Line := (#[0,4,3,2,1,5,9,8,7,6,10,14,13,12,11,15,19,18,17,16,20,24,23,22,21,25,29,28,27,26] : Array Line)[j.val]!
def inc (p : Point) (j : Line) : Bool := rows[p.val]!.testBit j.val
def flags : Finset (Point × Line) := univ.filter fun f => inc f.1 f.2 = false ∧ inc (flip f.1) f.2 = true
def marked (B : Box) : Finset (Point × Line) := flags.filter fun f => f.1 ∈ B.1 ∧ f.2 ∈ B.2
def legal (B : Box) := ∀ p ∈ B.1, ∀ j ∈ B.2, inc p j = false
def symmetricP (B : Box) := ∀ p ∈ B.1, flip p ∈ B.1
def symmetricL (B : Box) := ∀ j ∈ B.2, flipL j ∈ B.2
end PEqualNP.Outside.L_meta_10025.Antipodal
namespace PEqualNP.Outside.L_meta_10025.AntipodalRoot
open Finset
def neighborBits : Array Nat := #[38769470511122795322713523980632062,1247276601438247362427796856105893885,1283825503579052253047343716033921019,1284891596689366554111894259731824631,1284919842572945881234724835704209391,956594331327130279680302574781563871,994360179168602922402269358702166975,995502298936123084368028527122940799,995535489318710075768097508882875135,40153936956274871029187926376284671,1151429768651421711646809737498982431,1152609951396465481229127192280036383,1152645563333668970075849425785187359,31110591819365762101467734135004191,1122790977854712425112943472695819295,1240595091062100085690746015984877536,1240631896258541413886641090173272032,36020249368519293612765219544498144,1205585116786098337123313601537114080,1239700128849702071936360593337352160,643174224441392857795355191240286048,643174259219770869873301969624882205,643174260313847740530790375808795517,643174260340785114244595691614658429,37050856137921717039208587133,20099195710780056759149965389872891,20099232816341344994619358032379616,20099232847962284447741170833898523,20099232848955188492063397038195451,38371144907981973438882332411,623703732791395065858409739181785591,623703733916905038474624571426241015,623703733951932010329537734291421664,623703705479342983711544344371460119,29669452741316167520618478071,642566384480948526433484840869164047,642566384516120713077674449842308047,642566384517182033816906125525678031,642566383627446050316192955126118336,39303309102648583820626753487,643155837249419519832423366202748832,643155837250516400162309185828809758,643155803826171826071983244874318782,643155836206040979674091768700235710,34507539561696173296732336062,991527123088720117538842636078398487,990468634837530584770834350757396407,956515881161017718637154100439793568,36181262985719522426889974323184567,991563865788042252134225624084365239,31148631919648246664882039697731069,1277298689545570236915965098830294496,1277265651401801821074825342346002941,1247444171031432725444137672062757917,1277299877369005310738493507956076029,1288652935118386653913843167078876015,1327594012749041438816115170840672271,1327566005593592646330197236276820847,1326662170715629070073537515190221664,1327595142969579025747857423558507375,1242297409303228934099437979471633435,1205870201655070533913320057005432795,38901482699368022126877820626853824,1243513284299253088642550731016930267,1243514334729478642563934942286241755,1162953732145586105824015746684417760,1161815381906581118960673140998898430,41455640220070047779591390637847582,1162990850539723779616875166592694014,1162991742496055820473259108569970430,1234498991666789286899061257844523515,31062500212174485267416060725556704,1235646214416575973609571629600372219,1205819636015692246238566142722176027,1235675371424878392679931846500021755,41211123861756952825499437358931887,1287325645180836946901130908369116175,1287361337440204189018976932442604463,1286429415316514929635350442396311456,1287362407047750060404644642698518447,1122671893090748483183962703005582077,1161612896366420698167279928437766880,1160518870568070272409248618989517565,40077999237323197567797009255888925,1161614120672194035973596595609271037,1322772796987673624257372616115350551,1323955481570887649944472391762019287,1288941737688961657921878448779292608,1323988830204623286004840292762546135,1323989741019875534942665310213763031,994285470693739557132657404507242336,956679346715503383609540402076467070,994322346568820036679149529435388958,38940869576864059716041247434900350,994323481643778611452782396719415166,1122504561589142590316534523154689775,1160114414243910458348744221322543855,38612473561792342588267918156295183,1159215444818471910873578350721298144,1160148119637360082442306988647837423,36263563038972549845123827611236215,1281237198816825851919423890041799543,1282409893343493163904620848062886935,1247357968876189905013567399409973088,1282395831466530042617472633602537335,1205867527157262261670649120045892539,1244732428070191880649047892049786907,40075189086499373330082822043990944,1244524889897653336614989055008996283,1244201282468732740189582061600242619,994355229741634979182703013957188637,994272875816789261494494501929729984,991648794701903576931820753430527965,31103032881250469444730743374447581,976101061134616251470436265020342237,1277103302383440898483195454292876768,1234507706915671033837887515928845822,1152525137689745017726300191366939134,956516972415434603728592355878362142,654065708878401797931229483746844158]
def edge (a b : Nat) : Bool := (neighborBits[a]!).testBit b
def clique (S : Finset Nat) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge x y = true
def bound (L : List Nat) (k : Nat) := ∀ S : Finset Nat, (∀ x ∈ S, x ∈ L) → clique S → S.card ≤ k
def indep (L : List Nat) : Bool := L.all fun x => L.all fun y => (x == y) || !(edge x y)
def subsetC (L C : List Nat) : Bool := L.all fun x => C.contains x

theorem leaf (L : List Nat) (bins : List (List Nat)) (k : Nat) (h : subsetC L bins.flatten = true)
    (ind : bins.all indep = true) (size : bins.length ≤ k) : bound L k := by
  classical
  intro S sub ok
  let A (i : Fin bins.length) := S.filter fun x => x ∈ bins.get i
  have cover : S ⊆ univ.biUnion A := by
    intro x hx
    have hflat : x ∈ bins.flatten := by
      have v := List.all_eq_true.mp h x (sub x hx)
      simpa using v
    obtain ⟨b,hb,hx'⟩ := List.mem_flatten.mp hflat
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx,hx'⟩⟩
  have one (i : Fin bins.length) : (A i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨sx,bx⟩ := mem_filter.mp hx
    obtain ⟨sy,byy⟩ := mem_filter.mp hy
    by_contra neq
    have p := List.all_eq_true.mp ind (bins.get i) (List.get_mem bins i)
    have q := List.all_eq_true.mp (List.all_eq_true.mp p x bx) y byy
    simp [neq, ok x sx y sy neq] at q
  have count := Finset.card_biUnion_le (s := (univ : Finset (Fin bins.length))) (t := A)
  have total := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin bins.length))) => one i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_one] at total
  exact (card_le_card cover).trans (count.trans (total.trans size))

theorem trim (L V : List Nat) (k : Nat) (h : subsetC L V = true) (b : bound V k) : bound L k := by
  intro S hs
  apply b S
  intro x hx
  have q := List.all_eq_true.mp h x (hs x hx)
  simpa using q

theorem branch (L P T : List Nat) (k : Nat) (h : subsetC L (P++T) = true)
    (tail : bound T (k+1)) (kids : ∀ x ∈ P, bound (L.filter (fun y => edge x y && !(y == x))) k) :
    bound L (k+1) := by
  classical
  intro S hs ok
  by_cases ex : ∃ x ∈ S, x ∈ P
  · obtain ⟨x,hx,hp⟩ := ex
    have child := kids x hp (S.erase x)
    have sub : ∀ y ∈ S.erase x, y ∈ L.filter (fun y => edge x y && !(y == x)) := by
      intro y hy
      obtain ⟨ne,sy⟩ := mem_erase.mp hy
      exact List.mem_filter.mpr ⟨hs y sy, by simp [ok x hx y sy (Ne.symm ne),ne]⟩
    have legal : clique (S.erase x) :=
      fun a ha b hb ne => ok a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne
    have ct := child sub legal
    have e := Finset.card_erase_add_one hx
    omega
  · apply tail S _ ok
    intro x hx
    have q := List.all_eq_true.mp h x (hs x hx)
    have z : x ∈ P ++ T := by simpa using q
    exact (List.mem_append.mp z).resolve_left (fun p => ex ⟨x,hx,p⟩)

set_option maxRecDepth 16384
set_option maxHeartbeats 0
def listRoot : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 70, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 88, 89, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 112, 113, 114]
abbrev V := Fin 120
def linked (i j : V) := edge i.val j.val
def good (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → linked i j = true
def atMost (i : V) := ∀ S : Finset V, good S → i ∈ S → S.card ≤ 14

theorem origin (b : bound listRoot 13) : atMost 0 := by
  intro S hg h0
  let T := (S.erase 0).image (fun i : V => i.val)
  have idx : ∀ i : V, linked 0 i = true → i.val ∈ listRoot := by decide +kernel
  have sub : ∀ x ∈ T, x ∈ listRoot := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,hs⟩ := mem_erase.mp hi
    exact idx i (hg 0 h0 i hs ne.symm)
  have goodT : clique T := by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hg i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) (fun e => ne (congrArg Fin.val e))
  have small := b T sub goodT
  have ct : T.card = (S.erase 0).card := card_image_of_injective _ Fin.val_injective
  have erase := card_erase_add_one h0
  omega
theorem move (g : V → V) (inj : Function.Injective g)
    (pres : ∀ i j, linked i j = true → linked (g i) (g j) = true)
    (i j : V) (eq : g i = j) (prev : atMost j) : atMost i := by
  intro S goodS mem
  have ok : good (S.image g) := by
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact pres a b (goodS a ha b hb (fun e => hxy (congrArg g e)))
  have havej : j ∈ S.image g := eq ▸ mem_image_of_mem g mem
  have bd := prev _ ok havej
  rwa [card_image_of_injective _ inj] at bd
def f0 (i : V) : V := (#[25,27,28,26,29,55,57,58,56,59,85,87,88,86,89,115,117,118,116,119,22,23,21,24,20,50,53,52,54,51,80,83,82,84,81,110,112,113,114,111,15,18,19,17,16,47,48,46,49,45,75,77,78,79,76,105,108,107,109,106,10,13,14,12,11,40,43,42,44,41,72,73,71,74,70,100,103,102,104,101,5,8,9,7,6,35,38,37,39,36,65,67,68,69,66,97,98,96,99,95,0,3,4,2,1,30,32,33,34,31,60,63,62,64,61,90,93,92,94,91] : Array V)[i.val]!
theorem inj0 : Function.Injective f0 := by
  intro x y
  exact (by decide +kernel : ∀ i j : V, f0 i = f0 j → i = j) x y
theorem adj0 : ∀ i j, linked i j = true → linked (f0 i) (f0 j) = true := by decide +kernel
def f1 (i : V) : V := (#[24,20,22,21,23,49,45,47,46,48,74,70,72,71,73,99,95,97,96,98,1,3,2,4,0,29,27,26,28,25,54,51,52,53,50,79,76,77,78,75,104,101,103,102,100,6,8,7,9,5,34,31,32,33,30,59,57,56,58,55,84,81,83,82,80,109,106,107,108,105,11,13,12,14,10,39,36,37,38,35,64,61,63,62,60,89,87,86,88,85,114,111,112,113,110,16,18,17,19,15,44,41,43,42,40,69,66,67,68,65,94,91,92,93,90,119,117,116,118,115] : Array V)[i.val]!
theorem inj1 : Function.Injective f1 := by
  intro x y
  exact (by decide +kernel : ∀ i j : V, f1 i = f1 j → i = j) x y
theorem adj1 : ∀ i j, linked i j = true → linked (f1 i) (f1 j) = true := by decide +kernel
theorem transfer (boundRoot : bound listRoot 13) : ∀ (S : Finset V), good S → S.card ≤ 14 := by
  have cap0 := origin boundRoot
  have cap100 := move f0 inj0 adj0 100 0 (by decide) cap0
  have cap24 := move f1 inj1 adj1 24 0 (by decide) cap0
  have cap44 := move f1 inj1 adj1 44 100 (by decide) cap100
  have cap23 := move f0 inj0 adj0 23 24 (by decide) cap24
  have cap68 := move f0 inj0 adj0 68 44 (by decide) cap44
  have cap75 := move f0 inj0 adj0 75 100 (by decide) cap100
  have cap92 := move f0 inj0 adj0 92 68 (by decide) cap68
  have cap117 := move f0 inj0 adj0 117 92 (by decide) cap92
  have cap4 := move f1 inj1 adj1 4 23 (by decide) cap23
  have cap39 := move f1 inj1 adj1 39 75 (by decide) cap75
  have cap108 := move f1 inj1 adj1 108 68 (by decide) cap68
  have cap112 := move f1 inj1 adj1 112 92 (by decide) cap92
  have cap116 := move f1 inj1 adj1 116 117 (by decide) cap117
  have cap16 := move f0 inj0 adj0 16 117 (by decide) cap117
  have cap18 := move f0 inj0 adj0 18 116 (by decide) cap116
  have cap21 := move f0 inj0 adj0 21 23 (by decide) cap23
  have cap22 := move f0 inj0 adj0 22 21 (by decide) cap21
  have cap36 := move f0 inj0 adj0 36 112 (by decide) cap112
  have cap41 := move f0 inj0 adj0 41 18 (by decide) cap18
  have cap50 := move f0 inj0 adj0 50 75 (by decide) cap75
  have cap56 := move f0 inj0 adj0 56 108 (by decide) cap108
  have cap69 := move f0 inj0 adj0 69 41 (by decide) cap41
  have cap88 := move f0 inj0 adj0 88 39 (by decide) cap39
  have cap89 := move f0 inj0 adj0 89 36 (by decide) cap36
  have cap93 := move f0 inj0 adj0 93 69 (by decide) cap69
  have cap102 := move f0 inj0 adj0 102 4 (by decide) cap4
  have cap2 := move f1 inj1 adj1 2 22 (by decide) cap22
  have cap3 := move f1 inj1 adj1 3 21 (by decide) cap21
  have cap34 := move f1 inj1 adj1 34 50 (by decide) cap50
  have cap43 := move f1 inj1 adj1 43 102 (by decide) cap102
  have cap57 := move f1 inj1 adj1 57 56 (by decide) cap56
  have cap76 := move f1 inj1 adj1 76 36 (by decide) cap36
  have cap85 := move f1 inj1 adj1 85 89 (by decide) cap89
  have cap95 := move f1 inj1 adj1 95 16 (by decide) cap16
  have cap96 := move f1 inj1 adj1 96 18 (by decide) cap18
  have cap101 := move f1 inj1 adj1 101 41 (by decide) cap41
  have cap105 := move f1 inj1 adj1 105 69 (by decide) cap69
  have cap113 := move f1 inj1 adj1 113 93 (by decide) cap93
  have cap6 := move f0 inj0 adj0 6 57 (by decide) cap57
  have cap8 := move f0 inj0 adj0 8 56 (by decide) cap56
  have cap10 := move f0 inj0 adj0 10 85 (by decide) cap85
  have cap12 := move f0 inj0 adj0 12 88 (by decide) cap88
  have cap14 := move f0 inj0 adj0 14 89 (by decide) cap89
  have cap20 := move f0 inj0 adj0 20 22 (by decide) cap22
  have cap25 := move f0 inj0 adj0 25 50 (by decide) cap50
  have cap37 := move f0 inj0 adj0 37 113 (by decide) cap113
  have cap54 := move f0 inj0 adj0 54 76 (by decide) cap76
  have cap55 := move f0 inj0 adj0 55 105 (by decide) cap105
  have cap60 := move f0 inj0 adj0 60 10 (by decide) cap10
  have cap62 := move f0 inj0 adj0 62 14 (by decide) cap14
  have cap63 := move f0 inj0 adj0 63 12 (by decide) cap12
  have cap66 := move f0 inj0 adj0 66 43 (by decide) cap43
  have cap77 := move f0 inj0 adj0 77 102 (by decide) cap102
  have cap79 := move f0 inj0 adj0 79 101 (by decide) cap101
  have cap81 := move f0 inj0 adj0 81 8 (by decide) cap8
  have cap84 := move f0 inj0 adj0 84 6 (by decide) cap6
  have cap87 := move f0 inj0 adj0 87 37 (by decide) cap37
  have cap94 := move f0 inj0 adj0 94 66 (by decide) cap66
  have cap97 := move f0 inj0 adj0 97 96 (by decide) cap96
  have cap99 := move f0 inj0 adj0 99 95 (by decide) cap95
  have cap103 := move f0 inj0 adj0 103 2 (by decide) cap2
  have cap110 := move f0 inj0 adj0 110 60 (by decide) cap60
  have cap111 := move f0 inj0 adj0 111 63 (by decide) cap63
  have cap118 := move f0 inj0 adj0 118 94 (by decide) cap94
  have cap1 := move f1 inj1 adj1 1 20 (by decide) cap20
  have cap15 := move f1 inj1 adj1 15 99 (by decide) cap99
  have cap17 := move f1 inj1 adj1 17 97 (by decide) cap97
  have cap29 := move f1 inj1 adj1 29 25 (by decide) cap25
  have cap30 := move f1 inj1 adj1 30 54 (by decide) cap54
  have cap35 := move f1 inj1 adj1 35 79 (by decide) cap79
  have cap42 := move f1 inj1 adj1 42 103 (by decide) cap103
  have cap45 := move f1 inj1 adj1 45 6 (by decide) cap6
  have cap46 := move f1 inj1 adj1 46 8 (by decide) cap8
  have cap59 := move f1 inj1 adj1 59 55 (by decide) cap55
  have cap61 := move f1 inj1 adj1 61 81 (by decide) cap81
  have cap72 := move f1 inj1 adj1 72 12 (by decide) cap12
  have cap73 := move f1 inj1 adj1 73 14 (by decide) cap14
  have cap74 := move f1 inj1 adj1 74 10 (by decide) cap10
  have cap82 := move f1 inj1 adj1 82 63 (by decide) cap63
  have cap83 := move f1 inj1 adj1 83 62 (by decide) cap62
  have cap86 := move f1 inj1 adj1 86 87 (by decide) cap87
  have cap91 := move f1 inj1 adj1 91 111 (by decide) cap111
  have cap106 := move f1 inj1 adj1 106 66 (by decide) cap66
  have cap5 := move f0 inj0 adj0 5 55 (by decide) cap55
  have cap9 := move f0 inj0 adj0 9 59 (by decide) cap59
  have cap11 := move f0 inj0 adj0 11 87 (by decide) cap87
  have cap13 := move f0 inj0 adj0 13 86 (by decide) cap86
  have cap28 := move f0 inj0 adj0 28 54 (by decide) cap54
  have cap31 := move f0 inj0 adj0 31 83 (by decide) cap83
  have cap32 := move f0 inj0 adj0 32 82 (by decide) cap82
  have cap33 := move f0 inj0 adj0 33 84 (by decide) cap84
  have cap40 := move f0 inj0 adj0 40 15 (by decide) cap15
  have cap47 := move f0 inj0 adj0 47 46 (by decide) cap46
  have cap49 := move f0 inj0 adj0 49 45 (by decide) cap45
  have cap51 := move f0 inj0 adj0 51 77 (by decide) cap77
  have cap53 := move f0 inj0 adj0 53 79 (by decide) cap79
  have cap64 := move f0 inj0 adj0 64 11 (by decide) cap11
  have cap65 := move f0 inj0 adj0 65 40 (by decide) cap40
  have cap67 := move f0 inj0 adj0 67 42 (by decide) cap42
  have cap70 := move f0 inj0 adj0 70 72 (by decide) cap72
  have cap71 := move f0 inj0 adj0 71 73 (by decide) cap73
  have cap80 := move f0 inj0 adj0 80 5 (by decide) cap5
  have cap90 := move f0 inj0 adj0 90 65 (by decide) cap65
  have cap98 := move f0 inj0 adj0 98 99 (by decide) cap99
  have cap104 := move f0 inj0 adj0 104 1 (by decide) cap1
  have cap107 := move f0 inj0 adj0 107 33 (by decide) cap33
  have cap109 := move f0 inj0 adj0 109 31 (by decide) cap31
  have cap114 := move f0 inj0 adj0 114 61 (by decide) cap61
  have cap115 := move f0 inj0 adj0 115 90 (by decide) cap90
  have cap119 := move f0 inj0 adj0 119 91 (by decide) cap91
  have cap7 := move f1 inj1 adj1 7 47 (by decide) cap47
  have cap19 := move f1 inj1 adj1 19 98 (by decide) cap98
  have cap48 := move f1 inj1 adj1 48 9 (by decide) cap9
  have cap52 := move f1 inj1 adj1 52 32 (by decide) cap32
  have cap26 := move f0 inj0 adj0 26 53 (by decide) cap53
  have cap27 := move f0 inj0 adj0 27 52 (by decide) cap52
  have cap38 := move f0 inj0 adj0 38 114 (by decide) cap114
  have cap58 := move f0 inj0 adj0 58 109 (by decide) cap109
  have cap78 := move f0 inj0 adj0 78 104 (by decide) cap104
  have every (i : V) : atMost i := by
    fin_cases i
    · exact cap0
    · exact cap1
    · exact cap2
    · exact cap3
    · exact cap4
    · exact cap5
    · exact cap6
    · exact cap7
    · exact cap8
    · exact cap9
    · exact cap10
    · exact cap11
    · exact cap12
    · exact cap13
    · exact cap14
    · exact cap15
    · exact cap16
    · exact cap17
    · exact cap18
    · exact cap19
    · exact cap20
    · exact cap21
    · exact cap22
    · exact cap23
    · exact cap24
    · exact cap25
    · exact cap26
    · exact cap27
    · exact cap28
    · exact cap29
    · exact cap30
    · exact cap31
    · exact cap32
    · exact cap33
    · exact cap34
    · exact cap35
    · exact cap36
    · exact cap37
    · exact cap38
    · exact cap39
    · exact cap40
    · exact cap41
    · exact cap42
    · exact cap43
    · exact cap44
    · exact cap45
    · exact cap46
    · exact cap47
    · exact cap48
    · exact cap49
    · exact cap50
    · exact cap51
    · exact cap52
    · exact cap53
    · exact cap54
    · exact cap55
    · exact cap56
    · exact cap57
    · exact cap58
    · exact cap59
    · exact cap60
    · exact cap61
    · exact cap62
    · exact cap63
    · exact cap64
    · exact cap65
    · exact cap66
    · exact cap67
    · exact cap68
    · exact cap69
    · exact cap70
    · exact cap71
    · exact cap72
    · exact cap73
    · exact cap74
    · exact cap75
    · exact cap76
    · exact cap77
    · exact cap78
    · exact cap79
    · exact cap80
    · exact cap81
    · exact cap82
    · exact cap83
    · exact cap84
    · exact cap85
    · exact cap86
    · exact cap87
    · exact cap88
    · exact cap89
    · exact cap90
    · exact cap91
    · exact cap92
    · exact cap93
    · exact cap94
    · exact cap95
    · exact cap96
    · exact cap97
    · exact cap98
    · exact cap99
    · exact cap100
    · exact cap101
    · exact cap102
    · exact cap103
    · exact cap104
    · exact cap105
    · exact cap106
    · exact cap107
    · exact cap108
    · exact cap109
    · exact cap110
    · exact cap111
    · exact cap112
    · exact cap113
    · exact cap114
    · exact cap115
    · exact cap116
    · exact cap117
    · exact cap118
    · exact cap119
  intro S hs
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi⟩ := hn
    exact every i S hs hi
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
def point (i : V) : Fin 25 := (#[1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,8,8,8,8,8,9,9,9,9,9,10,10,10,10,10,11,11,11,11,11,12,12,12,12,12,13,13,13,13,13,14,14,14,14,14,15,15,15,15,15,16,16,16,16,16,17,17,17,17,17,18,18,18,18,18,19,19,19,19,19,20,20,20,20,20,21,21,21,21,21,22,22,22,22,22,23,23,23,23,23,24,24,24,24,24] : Array (Fin 25))[i.val]!
def line (i : V) : Fin 30 := (#[4,9,14,19,24,3,8,13,18,23,2,7,12,17,22,1,6,11,16,21,6,12,18,24,29,4,11,17,23,29,3,9,16,22,29,2,8,14,21,29,1,7,13,19,29,7,14,16,23,28,4,6,13,22,28,3,12,19,21,28,2,9,11,18,28,1,8,17,24,28,8,11,19,22,27,4,7,18,21,27,3,6,14,17,27,2,13,16,24,27,1,9,12,23,27,9,13,17,21,26,4,8,12,16,26,3,7,11,24,26,2,6,19,23,26,1,14,18,22,26] : Array (Fin 30))[i.val]!
def code (i : V) : Fin 25 × Fin 30 := (point i, line i)
open PEqualNP.Outside.L_meta_10025.Antipodal
theorem completeIndex : ∀ (p : Fin 25) (j : Fin 30), inc p j = false → inc (flip p) j = true →
    ∃ i : V, code i = (p,j) := by decide +kernel
theorem linkIndex : ∀ i j : V, i ≠ j → inc (point i) (line j) = false →
    inc (point j) (line i) = false → linked i j = true := by decide +kernel
theorem physical (boundRoot : bound listRoot 13) (B : Box) (leg : legal B) : (marked B).card ≤ 14 := by
  let T : Finset V := univ.filter fun i => point i ∈ B.1 ∧ line i ∈ B.2
  have gt : good T := by
    intro i hi j hj ne
    obtain ⟨hp,hl⟩ := (mem_filter.mp hi).2
    obtain ⟨hq,hk⟩ := (mem_filter.mp hj).2
    exact linkIndex i j ne (leg _ hp _ hk) (leg _ hq _ hl)
  have sub : marked B ⊆ T.image code := by
    intro x hx
    obtain ⟨f,hp,hl⟩ := mem_filter.mp hx
    obtain ⟨h0,h1⟩ := (mem_filter.mp f).2
    obtain ⟨i,hi⟩ := completeIndex x.1 x.2 h0 h1
    have ep : point i = x.1 := congrArg Prod.fst hi
    have el : line i = x.2 := congrArg Prod.snd hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ep.symm ▸ hp,el.symm ▸ hl⟩,hi⟩
  exact (card_le_card sub).trans (Finset.card_image_le.trans (transfer boundRoot T gt))
end PEqualNP.Outside.L_meta_10025.AntipodalRoot
