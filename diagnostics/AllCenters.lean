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
set_option maxRecDepth 8192 in
theorem board_size : flags.card = 120 := by decide +kernel
theorem covariance : ∀ (p : Point) (j : Line), inc (flip p) j = inc p (flipL j) := by decide +kernel
theorem asymmetric {B : Box} (ok : legal B) (active : (marked B).Nonempty) :
    ¬ symmetricP B ∧ ¬ symmetricL B := by
  obtain ⟨f,h⟩ := active
  obtain ⟨mf,hp,hl⟩ := mem_filter.mp h
  have yes := (mem_filter.mp mf).2.2
  constructor
  · intro sym
    have no := ok (flip f.1) (sym f.1 hp) f.2 hl
    simp [no] at yes
  · intro sym
    have no := ok f.1 hp (flipL f.2) (sym f.2 hl)
    rw [covariance,no] at yes
    contradiction
def live {k : Nat} (B : Fin k → Box) : Finset (Fin k) := univ.filter fun i => (marked (B i)).Nonempty
theorem pressure {k : Nat} (B : Fin k → Box)
    (cover : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2) :
    120 ≤ ∑ i ∈ live B, (marked (B i)).card := by
  have sub : flags ⊆ (live B).biUnion (fun i => marked (B i)) := by
    intro f mf
    obtain ⟨i,p,j⟩ := cover f.1 f.2 (mem_filter.mp mf).2.1
    have hit : f ∈ marked (B i) := mem_filter.mpr ⟨mf,p,j⟩
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨f,hit⟩⟩,hit⟩
  rw [← board_size]
  exact (card_le_card sub).trans (card_biUnion_le)
theorem nine_of_fourteen {k : Nat} (B : Fin k → Box)
    (cover : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2)
    (cap : ∀ i, (marked (B i)).card ≤ 14) : 9 ≤ (live B).card := by
  have a := pressure B cover
  have b := sum_le_sum (s := live B) (fun i _ => cap i)
  simp only [sum_const, nsmul_eq_mul] at b
  change (∑ i ∈ live B, (marked (B i)).card) ≤ (live B).card * 14 at b
  omega
theorem eight_in_one (B : Fin 15 → Box)
    (cover : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2) :
    ∃ i, 8 ≤ (marked (B i)).card := by
  by_contra! h
  have a := pressure B cover
  have b := sum_le_sum (s := live B) (fun i _ => Nat.le_of_lt_succ (h i))
  have c := card_le_univ (live B)
  simp only [sum_const, nsmul_eq_mul] at b
  simp only [Fintype.card_fin] at c
  change (∑ i ∈ live B, (marked (B i)).card) ≤ (live B).card * 7 at b
  omega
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
def v0 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,31,35,48,49,50,52,54,73,74,75,100]
theorem ok0 : bound v0 13 := leaf _ [[4,35],[3,49],[2,25,73],[29,100],[54,75],[1,22,52],[23,31],[7,13,24],[5,10],[6,11,48],[9,50,74],[8,21,27],[14,28]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v1 : List Nat := [1,2,4,5,6,7,8,21,22,23,24,25,27,29,31,49,50,52,54,73,74,75,100]
theorem ok1 : bound v1 12 := leaf _ [[4,75],[5,21,27],[6,49,73],[8,25],[2,29],[1,50],[31,54],[52,74],[7,22],[23],[24,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v2 : List Nat := [1,2,3,6,7,8,9,10,13,14,21,22,24,31,35,48,49,50,52,54,75,100]
theorem ok2 : bound v2 12 := leaf _ [[2],[3,49],[54,75],[7,24,100],[1,22,52],[8,14],[6,35],[9,10,31],[13,21],[48,50]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v3 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,30,31,35,37,48,49,50,52,54,73,74,75,100]
theorem ok3 : bound v3 13 := by
  apply branch v3 [30,37] v0 12 (by decide +kernel) ok0
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v1 _ (by decide +kernel) ok1
  · exact trim _ v2 _ (by decide +kernel) ok2

def v4 : List Nat := [1,2,3,5,6,8,9,21,22,24,25,27,28,29,30,31,48,49,50,54,73,75,100]
theorem ok4 : bound v4 12 := leaf _ [[5,21,27],[1,24],[3,100],[9,30],[6,49,73],[54,75],[31,48,50],[2,25],[8,28],[22,29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v5 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,30,31,35,37,48,49,50,52,54,55,73,74,75,100]
theorem ok5 : bound v5 13 := by
  apply branch v5 [55] v3 12 (by decide +kernel) ok3
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v4 _ (by decide +kernel) ok4

def v6 : List Nat := [1,2,4,11,13,14,21,22,23,24,30,31,37,50,52,54,55,73,74,75,100]
theorem ok6 : bound v6 12 := leaf _ [[2,73],[4,75],[11,52,100],[14,22],[13,30],[1,24],[21,31,50],[54,74],[23,37,55]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v7 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,48,49,50,52,54,55,73,74,75,100]
theorem ok7 : bound v7 13 := by
  apply branch v7 [33] v5 12 (by decide +kernel) ok5
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v6 _ (by decide +kernel) ok6

def v8 : List Nat := [1,2,3,5,6,7,9,25,27,28,30,31,33,35,37,48,49,50,52,54,73,74,75]
theorem ok8 : bound v8 12 := leaf _ [[1,50],[7,33,35],[5,27,37,73],[2,25],[6,48],[49,75],[3,30],[9,31,52],[28,54,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v9 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,48,49,50,52,54,55,73,74,75,96,100]
theorem ok9 : bound v9 13 := by
  apply branch v9 [96] v7 12 (by decide +kernel) ok7
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v8 _ (by decide +kernel) ok8

def v10 : List Nat := [1,2,3,11,13,14,21,22,24,25,27,28,29,30,31,33,37,48,49,55,73,75,100]
theorem ok10 : bound v10 12 := leaf _ [[1,21],[13,75],[24,27],[14,55],[49,73],[2,25],[3,100],[22,29],[28,31],[33,48],[11,30,37]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v11 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,48,49,50,52,54,55,56,73,74,75,96,100]
theorem ok11 : bound v11 13 := by
  apply branch v11 [56] v9 12 (by decide +kernel) ok9
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v10 _ (by decide +kernel) ok10

def v12 : List Nat := [1,2,4,10,11,13,21,22,23,24,25,27,28,29,30,31,48,49,50,52,54,55,56,75,96]
theorem ok12 : bound v12 12 := leaf _ [[49,75],[2,25],[22,29,96],[4,55],[21,27],[11,28,30],[10,52,56],[13,23],[1,24],[31,48,50],[54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v13 : List Nat := [1,2,3,5,6,8,9,11,13,14,21,22,24,25,27,28,29,37,50,54,55,56,73,75]
theorem ok13 : bound v13 12 := leaf _ [[3],[1,24],[28,50],[2,25,73],[29,37],[11,55],[13,22],[54,75],[5,56],[6,14,27],[8,21],[9]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v14 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,45,48,49,50,52,54,55,56,57,73,74,75,96,100]
theorem ok14 : bound v14 13 := by
  apply branch v14 [45,57] v11 12 (by decide +kernel) ok11
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v12 _ (by decide +kernel) ok12
  · exact trim _ v13 _ (by decide +kernel) ok13

def v15 : List Nat := [1,2,4,5,7,8,9,10,11,13,21,22,23,24,30,31,35,37,45,48,49,50,52,54,55,56,75,96,100]
theorem ok15 : bound v15 12 := leaf _ [[2],[49,75],[4,37,55],[9,10,30],[5,35,45],[8,11,96],[7,24,100],[1,22,52],[13,21],[23,31],[48,50],[54,56]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v16 : List Nat := [1,3,4,5,6,7,8,21,22,23,24,25,27,29,30,31,33,35,50,52,55,56,57,73,74,96,100]
theorem ok16 : bound v16 12 := leaf _ [[3,30],[22,25],[1,23,52],[21,31,50],[55,74],[4,35,56],[5,27,33],[6,73],[8,29,96],[7,24,100],[57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v17 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,45,46,48,49,50,52,54,55,56,57,70,73,74,75,96,100]
theorem ok17 : bound v17 13 := by
  apply branch v17 [46,70] v14 12 (by decide +kernel) ok14
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v15 _ (by decide +kernel) ok15
  · exact trim _ v16 _ (by decide +kernel) ok16

def v18 : List Nat := [1,2,3,4,10,11,13,14,21,23,24,27,29,31,33,35,37,45,46,49,56,57,74,75,100]
theorem ok18 : bound v18 12 := leaf _ [[1,21],[2,27],[13,24],[4,75],[10,56],[11,35],[23,37],[3,31],[29,100],[14,45],[33,46,57],[49,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v19 : List Nat := [1,3,4,10,11,13,21,23,24,27,29,31,35,45,49,56,57,74,75,100]
theorem ok19 : bound v19 11 := leaf _ [[29,100],[11,35],[1,21],[3,31],[10,56],[4,57],[45,74],[49,75],[13,23],[24,27]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v20 : List Nat := [1,3,4,10,13,14,21,23,24,31,33,35,56,57,74,75,100]
theorem ok20 : bound v20 11 := leaf _ [[14],[56,74],[1,21],[3,31],[10,33,57],[24,100],[4,35],[13,23,75]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v21 : List Nat := [1,2,3,4,10,11,13,14,21,23,24,25,27,29,31,33,35,37,45,46,49,56,57,73,74,75,100]
theorem ok21 : bound v21 12 := by
  apply branch v21 [25,73] v18 11 (by decide +kernel) ok18
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v19 _ (by decide +kernel) ok19
  · exact trim _ v20 _ (by decide +kernel) ok20

def v22 : List Nat := [1,2,3,10,11,13,14,25,27,28,30,31,33,35,37,45,46,48,49,50,52,54,55,57,70,73,74,96,100]
theorem ok22 : bound v22 12 := leaf _ [[1,50],[2,25,73],[27,37],[28,31,54],[13,30,48],[3,33,46],[11,35,55],[10,70],[14,49],[57,96,100],[45,74],[52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v23 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,45,46,48,49,50,52,54,55,56,57,70,73,74,75,96,97,100]
theorem ok23 : bound v23 13 := by
  apply branch v23 [12,97] v17 12 (by decide +kernel) ok17
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v21 _ (by decide +kernel) ok21
  · exact trim _ v22 _ (by decide +kernel) ok22

def v24 : List Nat := [1,3,4,10,11,12,14,21,22,23,24,25,28,29,35,45,48,49,50,52,54,70,73,75,96,100]
theorem ok24 : bound v24 12 := leaf _ [[4,35],[25,73],[3,48],[45,100],[24,96],[14,22,29],[49,70,75],[10,28,52],[11],[1,23],[12,50],[21,54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v25 : List Nat := [1,2,3,5,7,8,9,10,11,12,14,21,22,24,25,28,29,30,31,33,35,37,73,74,75,96,100]
theorem ok25 : bound v25 12 := leaf _ [[75],[1,21],[3,30],[24,31],[7,11,100],[5,33,35],[9,74],[2,25,73],[28,37],[8,10,96],[12,22],[14,29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v26 : List Nat := [2,3,4,11,12,13,14,25,27,28,29,30,33,37,45,46,48,50,52,55,56,57,70,73,74,96,97,100]
theorem ok26 : bound v26 12 := leaf _ [[12,97],[28,50,74],[52,56],[4,37,55],[13,96],[2,70],[11,100],[14,25,46],[27,33],[29,73],[3,45],[30,48,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v27 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,45,46,48,49,50,52,54,55,56,57,60,70,73,74,75,79,83,96,97,100]
theorem ok27 : bound v27 13 := by
  apply branch v27 [60,79,83] v23 12 (by decide +kernel) ok23
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v24 _ (by decide +kernel) ok24
  · exact trim _ v25 _ (by decide +kernel) ok25
  · exact trim _ v26 _ (by decide +kernel) ok26

def v28 : List Nat := [1,2,4,6,7,8,9,25,27,28,29,31,33,35,37,45,46,48,50,52,60,70,73,74,75,79,83,96,97]
theorem ok28 : bound v28 12 := leaf _ [[1,50],[4,96],[70,75],[2,25,73],[29,37],[8,28,33],[46,60,74],[7,27],[9,97],[6,35,45],[31,83],[48,52,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v29 : List Nat := [1,3,4,5,7,8,9,21,22,23,25,27,28,30,31,33,45,48,49,50,52,54,55,57,73,74,75,83,96,100]
theorem ok29 : bound v29 12 := leaf _ [[4,75],[22,25],[9,30],[7,23,55],[8,21,96],[5,27,33],[1,50],[49,83],[3,31,48],[28,54,73],[45,57,74],[52,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v30 : List Nat := [1,3,21,22,25,27,28,30,31,33,45,48,49,55,57,73,75,83,100]
theorem ok30 : bound v30 11 := leaf _ [[55],[1,21,83],[27,75],[22,25],[3,45,100],[28,30],[31,48,57],[33,49],[73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v31 : List Nat := [1,3,5,7,8,9,21,22,25,28,30,31,33,73,74,75,96,100]
theorem ok31 : bound v31 11 := leaf _ [[75],[1,21],[5,33],[9,74],[3,30],[22,28,31],[7,73],[8,25],[96,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v32 : List Nat := [1,3,25,27,28,30,31,33,45,48,49,50,52,54,55,57,73,74,83,96,100]
theorem ok32 : bound v32 11 := leaf _ [[25,33],[27,73],[55,96],[1,50],[49,83],[28,30],[31,48,54],[3,45,100],[52,57,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v33 : List Nat := [1,3,4,5,7,8,9,21,22,23,25,27,28,30,31,33,45,48,49,50,52,54,55,56,57,73,74,75,79,83,96,97,100]
theorem ok33 : bound v33 12 := by
  apply branch v33 [56,79,97] v29 11 (by decide +kernel) ok29
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v30 _ (by decide +kernel) ok30
  · exact trim _ v31 _ (by decide +kernel) ok31
  · exact trim _ v32 _ (by decide +kernel) ok32

def v34 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,45,46,48,49,50,52,54,55,56,57,60,70,73,74,75,79,83,86,96,97,100,105]
theorem ok34 : bound v34 13 := by
  apply branch v34 [86,105] v27 12 (by decide +kernel) ok27
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v28 _ (by decide +kernel) ok28
  · exact trim _ v33 _ (by decide +kernel) ok33

def v35 : List Nat := [1,2,3,5,6,7,9,11,13,25,27,28,30,33,35,37,45,46,49,55,57,60,70,73,74,75,79,96,97,100,105]
theorem ok35 : bound v35 12 := leaf _ [[1],[2,25,73],[13,55,96],[6,27,75],[5,60,97],[45,57,79],[3,100],[7,11,35],[9,30],[33,49],[28,37,74],[46,70,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v36 : List Nat := [1,2,3,11,13,25,27,35,37,45,46,49,60,73,74,75,79,97,100]
theorem ok36 : bound v36 11 := leaf _ [[1],[11,35],[3,45,100],[13,75],[60,79,97],[49,73],[2,25],[27,37],[46,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v37 : List Nat := [1,2,5,6,7,11,13,25,27,30,33,37,45,46,49,55,70,73,74,75,96,97,100,105]
theorem ok37 : bound v37 11 := leaf _ [[1],[13,30],[11,55,96],[7,45,100],[5,97],[2,74],[25,33,46],[6,105],[27,75],[37,70],[49,73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v38 : List Nat := [1,2,5,7,11,25,30,33,37,73,74,75,96,100,105]
theorem ok38 : bound v38 10 := leaf _ [[1],[75],[11,30,37],[2,74],[105],[96,100],[5,33],[7,73],[25]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v39 : List Nat := [1,2,5,6,7,11,13,25,27,30,33,37,45,46,49,55,70,73,74,75,79,96,97,100,105]
theorem ok39 : bound v39 11 := by
  apply branch v39 [79] v37 10 (by decide +kernel) ok37
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v38 _ (by decide +kernel) ok38

def v40 : List Nat := [1,2,5,7,9,25,27,28,35,37,45,46,49,55,60,75,96,97,100,105]
theorem ok40 : bound v40 11 := leaf _ [[1],[49,75],[55,96],[7,45,100],[2,25],[28,37],[5,35],[9,60,97],[27,46],[105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v41 : List Nat := [1,2,3,5,6,7,9,10,11,13,25,27,28,30,31,33,35,37,45,46,48,49,55,57,60,70,73,74,75,79,96,97,100,105]
theorem ok41 : bound v41 12 := by
  apply branch v41 [10,31,48] v35 11 (by decide +kernel) ok35
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v36 _ (by decide +kernel) ok36
  · exact trim _ v39 _ (by decide +kernel) ok39
  · exact trim _ v40 _ (by decide +kernel) ok40

def v42 : List Nat := [1,2,3,10,11,13,31,33,35,37,57,60,73,74,75,79,97,100]
theorem ok42 : bound v42 11 := leaf _ [[1],[13,75],[60,79,97],[2,73],[11,37,74],[3,100],[10,31,57],[33,35]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v43 : List Nat := [1,2,6,7,9,25,27,28,31,33,35,37,45,46,48,60,70,73,74,75,79,96,97]
theorem ok43 : bound v43 11 := leaf _ [[1],[96],[70,75],[2,25,73],[28,31],[27,37,60],[7,97],[9,45,74],[6,33,35],[46,79],[48]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v44 : List Nat := [1,2,3,5,6,7,9,10,11,13,14,25,27,28,30,31,33,35,37,45,46,48,49,55,57,60,70,73,74,75,79,86,96,97,100,105]
theorem ok44 : bound v44 12 := by
  apply branch v44 [14,86] v41 11 (by decide +kernel) ok41
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v42 _ (by decide +kernel) ok42
  · exact trim _ v43 _ (by decide +kernel) ok43

def v45 : List Nat := [2,3,4,6,7,8,9,10,11,12,13,45,46,48,49,50,52,54,56,57,60,70,74,75,79,83,86,96,97,100]
theorem ok45 : bound v45 12 := leaf _ [[2,70],[3,46],[4,75,97],[49,57,74],[9,12,50],[8,45],[48,54,79],[6,10,83],[7,13,60],[52,56],[11,86,100],[96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v46 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,37,45,46,48,49,50,52,54,55,56,57,60,70,73,74,75,79,83,86,95,96,97,100,105,114]
theorem ok46 : bound v46 13 := by
  apply branch v46 [95,114] v34 12 (by decide +kernel) ok34
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v44 _ (by decide +kernel) ok44
  · exact trim _ v45 _ (by decide +kernel) ok45

def v47 : List Nat := [1,2,3,6,7,8,9,21,22,24,25,27,28,29,31,33,35,37,50,52,54,56,57,60,70,73,74,83,86,95,96,97,100]
theorem ok47 : bound v47 12 := leaf _ [[3,31],[2,28,70],[22,25],[29,37,73],[1,21,50],[24,86,100],[57,96],[52,56,95],[9,54,74],[6,60,97],[7,27,33],[8,35,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v48 : List Nat := [1,2,3,5,7,8,9,21,22,24,30,31,33,35,37,45,46,48,50,52,55,56,57,60,73,74,75,79,86,100,114]
theorem ok48 : bound v48 12 := leaf _ [[75],[2,73],[1,21,50],[8,33,35,45],[5,56,86],[7,22],[24,52,100],[3,46],[9,30,60],[31,114],[37,55,74],[48,57,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v49 : List Nat := [1,3,5,7,8,9,21,22,30,31,33,45,48,50,52,55,56,57,73,74,75,79,100]
theorem ok49 : bound v49 11 := leaf _ [[75],[1,22,52],[7,55],[3,45,100],[9,30],[5,73],[8,21],[33,48,57],[31,50],[56,74],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v50 : List Nat := [1,2,3,5,7,8,9,21,22,24,30,31,33,35,37,45,46,48,50,52,55,56,57,60,73,74,75,79,86,100,105,114]
theorem ok50 : bound v50 12 := by
  apply branch v50 [105] v48 11 (by decide +kernel) ok48
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v49 _ (by decide +kernel) ok49

def v51 : List Nat := [1,2,4,6,7,8,9,10,11,13,22,23,24,25,27,28,29,31,33,45,46,50,52,60,73,74,83,86,100,114]
theorem ok51 : bound v51 12 := leaf _ [[4],[1,50],[2,25,73],[29,100],[6,33,45],[27,46,60],[9,11,52,74],[8,13,28],[23,86],[22,31,114],[7,10,83],[24]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v52 : List Nat := [1,2,4,10,11,13,23,24,31,33,50,60,73,74,83,100]
theorem ok52 : bound v52 11 := leaf _ [[4],[10,33],[2,73],[11,74],[24,100],[13,23],[1,50],[31,60,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v53 : List Nat := [1,2,4,7,8,9,22,23,24,25,27,28,29,45,46,60,83,86,100,114]
theorem ok53 : bound v53 11 := leaf _ [[4],[9,45],[22,86],[29,100],[1,23,83],[7,24,27],[25,114],[2,28],[8,60],[46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v54 : List Nat := [1,4,6,7,8,22,23,24,25,27,29,31,33,50,52,60,73,74,83,86,100,114]
theorem ok54 : bound v54 11 := leaf _ [[4],[1,50],[52,74],[22,86],[29,100],[8,25,33],[6,27,73],[7,60,83],[23,31,114],[24]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v55 : List Nat := [1,2,4,6,7,8,9,10,11,13,14,22,23,24,25,27,28,29,31,33,45,46,48,50,52,60,70,73,74,83,86,100,114]
theorem ok55 : bound v55 12 := by
  apply branch v55 [14,48,70] v51 11 (by decide +kernel) ok51
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v52 _ (by decide +kernel) ok52
  · exact trim _ v53 _ (by decide +kernel) ok53
  · exact trim _ v54 _ (by decide +kernel) ok54

def v56 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,36,37,45,46,48,49,50,52,54,55,56,57,60,70,73,74,75,77,79,83,86,88,95,96,97,100,105,114]
theorem ok56 : bound v56 13 := by
  apply branch v56 [36,77,88] v46 12 (by decide +kernel) ok46
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v47 _ (by decide +kernel) ok47
  · exact trim _ v50 _ (by decide +kernel) ok50
  · exact trim _ v55 _ (by decide +kernel) ok55

def v57 : List Nat := [1,3,4,5,6,7,8,10,12,13,14,21,22,24,25,27,29,35,50,52,56,57,60,70,73,74,77,83,95,96,97,105,114]
theorem ok57 : bound v57 12 := leaf _ [[3],[50,56,74],[1,21,52],[4,35,57],[14,25,77],[10,70,105],[13,24,96],[6,12,97],[5,60,83],[7,22,27],[8,29,73],[95,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v58 : List Nat := [3,4,5,6,8,10,12,14,21,22,24,25,29,50,60,70,73,74,105]
theorem ok58 : bound v58 11 := leaf _ [[3],[4],[24,105],[50,74],[5,21],[6,60],[8,10],[12,22],[14,70],[25,73],[29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v59 : List Nat := [1,3,6,7,8,21,22,24,25,27,29,35,50,52,56,57,60,70,73,74,83,95,96,97]
theorem ok59 : bound v59 11 := leaf _ [[3],[70],[22,25],[1,21,50],[52,56,74],[57,96],[8,29,73],[24,83,95],[6,35],[7,27,60],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v60 : List Nat := [1,3,5,6,8,21,22,24,25,27,29,50,56,57,70,73,77,83,95,97,105]
theorem ok60 : bound v60 11 := leaf _ [[3],[57],[70,77],[22,25],[6,105],[1,24,83],[21,50,95],[5,27,73],[8,29,97],[56]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v61 : List Nat := [1,3,5,7,8,10,12,14,21,22,24,25,29,35,73,74,77,95,96,105,114]
theorem ok61 : bound v61 11 := leaf _ [[3],[74],[1,21,114],[7,24],[5,35],[8,25,73],[10,105],[12,22,95],[14,29,77,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v62 : List Nat := [1,3,4,5,6,7,8,10,12,13,14,21,22,23,24,25,27,29,35,36,50,52,55,56,57,60,70,73,74,77,79,83,95,96,97,105,114]
theorem ok62 : bound v62 12 := by
  apply branch v62 [23,36,55,79] v57 11 (by decide +kernel) ok57
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact trim _ v58 _ (by decide +kernel) ok58
  · exact trim _ v59 _ (by decide +kernel) ok59
  · exact trim _ v60 _ (by decide +kernel) ok60
  · exact trim _ v61 _ (by decide +kernel) ok61

def v63 : List Nat := [1,3,5,7,8,10,12,14,21,22,24,25,29,35,50,52,55,56,57,60,73,74,77,79,95,96,105,114]
theorem ok63 : bound v63 11 := leaf _ [[3],[1,21,50],[52,55,74],[56,60,79],[7,35,57],[24,96],[5,10],[8,25,73],[12,105],[14,29,77],[22,95,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v64 : List Nat := [1,3,4,5,6,7,8,10,12,13,14,21,22,23,24,25,27,29,35,36,50,52,55,56,57,60,70,73,74,75,77,79,83,95,96,97,105,114]
theorem ok64 : bound v64 12 := by
  apply branch v64 [75] v62 11 (by decide +kernel) ok62
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v63 _ (by decide +kernel) ok63

def v65 : List Nat := [1,2,3,10,11,12,14,21,22,24,25,28,29,30,31,33,45,46,48,50,52,55,56,60,75,86,95,96,105,114]
theorem ok65 : bound v65 12 := leaf _ [[75],[14,45],[2,25],[1,21,50],[3,31,48],[28,33,46],[30,60],[22,29,96],[11,52,55],[10,56,86],[12,95],[24,105,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v66 : List Nat := [1,2,3,11,12,14,21,22,24,25,28,29,50,55,56,75,95,105,114]
theorem ok66 : bound v66 11 := leaf _ [[3],[75],[50,56,95],[1,21,114],[24,105],[2,25],[14,22,29],[11,28],[12,55]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v67 : List Nat := [1,2,3,10,11,12,14,21,22,24,25,28,29,30,31,33,75,86,95,96,105,114]
theorem ok67 : bound v67 11 := leaf _ [[75],[1,21,114],[2,25],[3,31],[29,33],[24,95],[10,22,96],[11,28,30],[12,86,105],[14]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v68 : List Nat := [1,2,3,10,11,12,14,21,22,24,25,28,29,30,31,33,45,46,48,50,52,55,56,57,60,75,79,86,95,96,105,114]
theorem ok68 : bound v68 12 := by
  apply branch v68 [57,79] v65 11 (by decide +kernel) ok65
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v66 _ (by decide +kernel) ok66
  · exact trim _ v67 _ (by decide +kernel) ok67

def v69 : List Nat := [1,2,3,21,22,24,30,31,33,45,46,48,50,52,55,56,57,60,75,79,86,105,114]
theorem ok69 : bound v69 11 := leaf _ [[75],[2,60,105],[3,33,45],[46,57,79],[30,48],[52,55],[50,56],[21,86],[1,22,114],[24,31]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v70 : List Nat := [1,2,3,10,11,12,14,21,22,24,25,28,29,30,31,33,45,46,48,50,52,55,56,57,60,75,77,79,86,95,96,105,114]
theorem ok70 : bound v70 12 := by
  apply branch v70 [77] v68 11 (by decide +kernel) ok68
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v69 _ (by decide +kernel) ok69

def v71 : List Nat := [1,2,4,5,6,8,10,12,13,14,46,48,49,50,54,55,60,70,73,74,75,77,79,83,88,95,97,100,105,114]
theorem ok71 : bound v71 12 := leaf _ [[100],[1,50],[2,73],[95,114],[4,55,79],[49,74],[6,46,60,105],[5,14],[8,13],[10,48,70],[54,75,83],[12,77,88,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v72 : List Nat := [1,2,4,5,6,8,46,48,49,55,75,77,79,88,95,100,105,114]
theorem ok72 : bound v72 11 := leaf _ [[100],[1,114],[2,105],[5,88],[8,95],[6,46,79],[48],[4,55],[49,75],[77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v73 : List Nat := [1,2,12,13,14,46,48,49,55,70,73,75,77,83,100,105,114]
theorem ok73 : bound v73 11 := leaf _ [[100],[1,83],[2,73],[14,46,70,105],[55,114],[12,48],[13,75],[49,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v74 : List Nat := [1,2,4,5,6,8,9,10,12,13,14,46,48,49,50,54,55,56,60,70,73,74,75,77,79,83,88,95,97,100,105,114]
theorem ok74 : bound v74 12 := by
  apply branch v74 [9,56] v71 11 (by decide +kernel) ok71
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v72 _ (by decide +kernel) ok72
  · exact trim _ v73 _ (by decide +kernel) ok73

def v75 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,36,37,45,46,48,49,50,52,54,55,56,57,60,70,72,73,74,75,76,77,79,83,86,88,95,96,97,100,104,105,114]
theorem ok75 : bound v75 13 := by
  apply branch v75 [72,76,104] v56 12 (by decide +kernel) ok56
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v64 _ (by decide +kernel) ok64
  · exact trim _ v70 _ (by decide +kernel) ok70
  · exact trim _ v74 _ (by decide +kernel) ok74

def v76 : List Nat := [1,3,4,6,7,8,9,21,22,23,24,31,33,35,36,45,48,49,50,52,54,56,57,60,70,72,73,75,76,86,88,100,104,114]
theorem ok76 : bound v76 12 := leaf _ [[4,35,56],[1,21,50],[8,33,60],[6,45,73],[22,31,114],[9,52],[7,24,100],[3,48],[49,70,75],[36,76,88],[54,72,86],[23,57,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v77 : List Nat := [1,3,7,8,9,21,22,24,31,33,35,45,48,50,52,56,57,60,72,73,75,76,86,100,104,114]
theorem ok77 : bound v77 11 := leaf _ [[75],[1,21,50],[7,22,104],[24,86,100],[3,31,48],[52,57],[73,114],[8,35,56],[9,33,60],[45,72],[76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v78 : List Nat := [1,3,4,6,7,8,9,21,22,23,24,31,33,35,36,45,48,49,50,52,54,56,57,60,70,72,73,75,76,77,86,88,100,104,114]
theorem ok78 : bound v78 12 := by
  apply branch v78 [77] v76 11 (by decide +kernel) ok76
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v77 _ (by decide +kernel) ok77

def v79 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,36,37,45,46,48,49,50,52,54,55,56,57,60,63,70,72,73,74,75,76,77,79,83,86,88,95,96,97,100,104,105,114]
theorem ok79 : bound v79 13 := by
  apply branch v79 [63] v75 12 (by decide +kernel) ok75
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v78 _ (by decide +kernel) ok78

def v80 : List Nat := [1,2,6,7,8,9,10,11,13,14,22,23,24,25,27,28,29,31,33,35,36,37,70,73,74,75,76,77,83,86,95,96,100,104,114]
theorem ok80 : bound v80 12 := leaf _ [[1,22,83],[2,28,74],[13,70,75],[8,29,95],[7,76,100],[24,86,104],[9,10,31],[11,77,96],[14,36,114],[23,35],[6,27,33],[25,37,73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v81 : List Nat := [1,2,6,7,8,9,10,11,13,14,22,23,24,25,27,28,29,31,33,70,73,74,83,86,100,104,114]
theorem ok81 : bound v81 11 := leaf _ [[2,28,74],[1,22,83],[9,10,70],[23,31,104],[6,13],[14,86],[8,11,73],[25,33,114],[29,100],[7,24,27]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v82 : List Nat := [1,2,7,8,9,10,11,14,22,24,25,28,29,31,33,35,37,73,74,75,76,77,86,95,96,100,104,114]
theorem ok82 : bound v82 11 := leaf _ [[75],[1,22,114],[24,95],[2,25,73],[9,10,31],[37,74,76],[14,86],[11,28,77],[7,100],[8,33,35],[29,96,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v83 : List Nat := [1,2,10,11,13,14,25,27,28,31,33,35,36,37,70,73,74,83,86,95,96,100,104,114]
theorem ok83 : bound v83 11 := leaf _ [[1,83],[95,114],[11,86,100],[31,35,104],[10,36],[13,96],[25,33],[14,27],[2,28,70],[37,73],[74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v84 : List Nat := [1,2,4,6,7,8,9,10,11,13,14,22,23,24,25,27,28,29,31,33,35,36,37,70,73,74,75,76,77,79,83,86,95,96,97,100,104,114]
theorem ok84 : bound v84 12 := by
  apply branch v84 [4,79,97] v80 11 (by decide +kernel) ok80
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v81 _ (by decide +kernel) ok81
  · exact trim _ v82 _ (by decide +kernel) ok82
  · exact trim _ v83 _ (by decide +kernel) ok83

def v85 : List Nat := [1,2,4,6,7,8,9,10,11,13,14,22,23,24,25,27,28,29,31,33,70,73,74,83,86,100,104,114]
theorem ok85 : bound v85 11 := leaf _ [[4],[2,28,74],[1,22,83],[9,10,70],[23,31,104],[6,13],[14,86],[8,11,73],[25,33,114],[29,100],[7,24,27]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v86 : List Nat := [1,2,4,6,7,8,9,10,11,13,14,22,23,24,25,27,28,29,31,33,35,36,37,70,73,74,75,76,77,79,83,86,88,95,96,97,100,104,114]
theorem ok86 : bound v86 12 := by
  apply branch v86 [88] v84 11 (by decide +kernel) ok84
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v85 _ (by decide +kernel) ok85

def v87 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,36,37,45,46,48,49,50,52,54,55,56,57,60,63,70,72,73,74,75,76,77,79,83,86,88,89,95,96,97,100,104,105,114]
theorem ok87 : bound v87 13 := by
  apply branch v87 [89] v79 12 (by decide +kernel) ok79
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v86 _ (by decide +kernel) ok86

def v88 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,30,33,36,37,45,46,48,50,52,57,75,76,83,86,88,96,97,100,114]
theorem ok88 : bound v88 12 := leaf _ [[2],[9,21,50],[3,33,46],[4,37,76],[6,75,83],[5,14,36,45],[23,114],[7,24,97],[12,30,88],[11,48,52],[57,86,100],[96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v89 : List Nat := [2,4,5,6,9,12,14,46,48,50,75,83,88,97,100,114]
theorem ok89 : bound v89 11 := leaf _ [[2],[100],[4,75,97],[6,14,46],[5,114],[9,83],[12,88],[48,50]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v90 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,30,33,36,37,45,46,48,50,52,57,75,76,83,86,88,96,97,100,104,114]
theorem ok90 : bound v90 12 := by
  apply branch v90 [104] v88 11 (by decide +kernel) ok88
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v89 _ (by decide +kernel) ok89

def v91 : List Nat := [2,3,4,11,12,14,33,37,45,46,50,57,83,88,97,100,104,114]
theorem ok91 : bound v91 11 := leaf _ [[2],[83],[12,50],[4,97],[11,100],[14,45],[33,114],[37,88],[3,46],[57,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v92 : List Nat := [2,3,5,6,9,21,24,30,33,45,46,48,50,57,75,76,83,97,100,104]
theorem ok92 : bound v92 11 := leaf _ [[2],[48,50],[6,75,83],[24,97],[5,21],[3,33,46],[9,30],[76,100],[45,57,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v93 : List Nat := [2,3,5,7,9,11,12,14,21,24,30,33,37,75,76,86,96,100,104,114]
theorem ok93 : bound v93 11 := leaf _ [[2],[75],[3,33,104],[24,114],[11,30,37],[9,12],[5,76],[7,14],[21,86],[96,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v94 : List Nat := [2,3,4,5,6,7,9,11,12,13,14,21,23,24,30,33,36,37,45,46,48,50,52,55,57,75,76,79,83,86,88,96,97,100,104,114]
theorem ok94 : bound v94 12 := by
  apply branch v94 [13,55,79] v90 11 (by decide +kernel) ok90
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v91 _ (by decide +kernel) ok91
  · exact trim _ v92 _ (by decide +kernel) ok92
  · exact trim _ v93 _ (by decide +kernel) ok93

def v95 : List Nat := [2,3,11,12,13,14,21,24,30,33,36,37,45,46,48,55,57,75,76,83,100,104,114]
theorem ok95 : bound v95 11 := leaf _ [[2],[75,83],[13,21],[24,100],[36,76,104],[12,55],[11,30,37],[14,114],[3,33,45],[46,57],[48]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v96 : List Nat := [2,4,6,7,9,11,13,14,23,24,33,37,75,76,79,83,86,88,96,97,100,114]
theorem ok96 : bound v96 11 := leaf _ [[2],[6,33],[14,114],[9,11],[4,37,76],[13,23,86],[75,83],[79,88,97],[7,24,100],[96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v97 : List Nat := [2,6,7,9,24,33,37,83,86,96,97,100]
theorem ok97 : bound v97 10 := leaf _ [[2],[37],[24,86,100],[96],[6,33],[7,83],[9,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v98 : List Nat := [2,4,6,9,13,14,75,79,83,88,97,100,114]
theorem ok98 : bound v98 10 := leaf _ [[2],[100],[14,114],[4,75,97],[79,88],[6,13],[9,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v99 : List Nat := [2,4,6,7,9,11,13,14,23,24,33,36,37,75,76,79,83,86,88,96,97,100,104,114]
theorem ok99 : bound v99 11 := by
  apply branch v99 [36,104] v96 10 (by decide +kernel) ok96
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v97 _ (by decide +kernel) ok97
  · exact trim _ v98 _ (by decide +kernel) ok98

def v100 : List Nat := [2,3,4,5,6,7,9,11,12,13,14,21,23,24,30,33,36,37,45,46,48,50,52,55,56,57,75,76,79,83,86,88,89,96,97,100,104,114]
theorem ok100 : bound v100 12 := by
  apply branch v100 [56,89] v94 11 (by decide +kernel) ok94
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v95 _ (by decide +kernel) ok95
  · exact trim _ v99 _ (by decide +kernel) ok99

def v101 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,29,35,36,37,45,46,50,52,60,63,73,74,75,76,86,97,100]
theorem ok101 : bound v101 12 := leaf _ [[1,50],[10,36],[4,75,97],[24,27],[11,35],[23,52],[86,100],[14,22,25],[37,45,73],[74,76],[2,60],[29,46,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v102 : List Nat := [1,2,22,24,35,37,45,46,50,52,60,63,73,74,75,76,86,100]
theorem ok102 : bound v102 11 := leaf _ [[75],[35,45],[1,50],[22,52],[24,86,100],[37,73,76],[2,60,74],[46,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v103 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,29,45,46,50,52,60,63,73,74,86,100]
theorem ok103 : bound v103 11 := leaf _ [[4],[1,50],[23,27],[24,52,100],[10,63],[14,45],[11,22,86],[2,25,73],[29,46],[60,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v104 : List Nat := [1,2,10,11,14,25,27,35,36,37,45,46,60,73,74,75,76,86,97,100]
theorem ok104 : bound v104 11 := leaf _ [[1],[10,36],[27,75],[60,97],[2,74],[11,35],[14,86],[25,46,73],[37,45],[76,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v105 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,29,35,36,37,45,46,50,52,60,63,73,74,75,76,77,86,88,95,97,100]
theorem ok105 : bound v105 12 := by
  apply branch v105 [77,88,95] v101 11 (by decide +kernel) ok101
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v102 _ (by decide +kernel) ok102
  · exact trim _ v103 _ (by decide +kernel) ok103
  · exact trim _ v104 _ (by decide +kernel) ok104

def v106 : List Nat := [1,2,4,22,23,24,25,27,29,35,37,45,46,60,63,75,76,77,86,88,95,97,100]
theorem ok106 : bound v106 11 := leaf _ [[1,22],[35,45],[23,86],[24,100],[27,75],[2,60],[25,46,63],[29,37],[4,76,97],[77,88,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v107 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,29,35,36,37,73,74,75,76,77,86,88,95,97,100]
theorem ok107 : bound v107 11 := leaf _ [[1,22],[10,86],[24,27],[11,100],[2,74],[14,25,77],[29,37,73],[4,95],[23,35,76],[36,75,88],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v108 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,29,35,36,37,45,46,48,50,52,60,63,73,74,75,76,77,86,88,89,95,97,100]
theorem ok108 : bound v108 12 := by
  apply branch v108 [48,89] v105 11 (by decide +kernel) ok105
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v106 _ (by decide +kernel) ok106
  · exact trim _ v107 _ (by decide +kernel) ok107

def v109 : List Nat := [1,2,25,27,35,36,37,45,46,48,50,52,60,73,74,75,76,86,89,95,97]
theorem ok109 : bound v109 11 := leaf _ [[86],[1,50],[52,95],[35,45],[27,75],[60,97],[46,89],[36,48],[2,74],[25,37,73],[76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v110 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,29,35,36,37,45,46,48,50,52,60,63,73,74,75,76,77,86,88,89,95,96,97,100]
theorem ok110 : bound v110 12 := by
  apply branch v110 [96] v108 11 (by decide +kernel) ok108
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v109 _ (by decide +kernel) ok109

def v111 : List Nat := [1,4,23,24,25,27,29,35,36,45,48,60,75,76,86,88,89,95,96,97,100]
theorem ok111 : bound v111 11 := leaf _ [[25],[1,23],[36,48],[24,86,100],[35,45],[60,89],[27,75],[29,95],[4,96],[76,88,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v112 : List Nat := [2,4,10,11,45,46,48,50,52,60,63,74,75,76,77,86,88,89,96,97,100]
theorem ok112 : bound v112 11 := leaf _ [[2,60,74],[45,89],[46,63],[48,50],[10,52],[11,86,100],[4,75,97],[76,88],[77,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v113 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,28,29,35,36,37,45,46,48,50,52,60,63,73,74,75,76,77,86,88,89,95,96,97,100,114]
theorem ok113 : bound v113 12 := by
  apply branch v113 [28,114] v110 11 (by decide +kernel) ok110
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v111 _ (by decide +kernel) ok111
  · exact trim _ v112 _ (by decide +kernel) ok112

def v114 : List Nat := [1,2,4,10,14,46,48,50,60,63,73,74,75,77,88,89,95,97,100,114]
theorem ok114 : bound v114 11 := leaf _ [[100],[1,50],[10,48],[2,73],[14,114],[46,60,74],[63,89],[4,75,97],[77,88,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v115 : List Nat := [1,2,4,10,11,14,22,23,24,25,27,28,29,35,36,37,45,46,48,50,52,60,63,73,74,75,76,77,86,88,89,95,96,97,100,104,114]
theorem ok115 : bound v115 12 := by
  apply branch v115 [104] v113 11 (by decide +kernel) ok113
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v114 _ (by decide +kernel) ok114

def v116 : List Nat := [1,2,4,10,11,14,25,27,29,35,37,45,46,50,73,74,88,89,95,97,100,104,114]
theorem ok116 : bound v116 11 := leaf _ [[10],[1,50],[45,89],[11,100],[2,74],[4,97],[35,88],[29,95,114],[14,25,46],[27,37,73],[104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v117 : List Nat := [1,4,22,23,24,25,27,29,35,36,50,52,60,63,73,74,86,88,89,95,96,97,100,104,114]
theorem ok117 : bound v117 11 := leaf _ [[1,50],[52,74],[60,89],[25,73,114],[4,35],[36,88],[29,96,100],[27,63],[22,95],[23,97],[24,86,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v118 : List Nat := [1,2,10,11,14,22,24,25,28,29,35,37,73,74,75,76,77,86,89,95,96,100,104,114]
theorem ok118 : bound v118 11 := leaf _ [[75],[89],[1,22,114],[11,35,104],[24,95],[10,86],[76,100],[2,28,74],[25,37,73],[14,29,77,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v119 : List Nat := [1,2,4,10,11,13,14,22,23,24,25,27,28,29,35,36,37,45,46,48,50,52,60,63,70,73,74,75,76,77,79,86,88,89,95,96,97,100,104,114]
theorem ok119 : bound v119 12 := by
  apply branch v119 [13,70,79] v115 11 (by decide +kernel) ok115
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v116 _ (by decide +kernel) ok116
  · exact trim _ v117 _ (by decide +kernel) ok117
  · exact trim _ v118 _ (by decide +kernel) ok118

def v120 : List Nat := [1,3,4,11,12,13,14,21,22,23,25,27,28,30,31,33,45,48,49,50,52,55,57,63,75,86,88,105,114]
theorem ok120 : bound v120 12 := leaf _ [[4,55],[14,45],[25,63],[13,23,75],[21,27,114],[1,50],[11,86,105],[12,22,28,52],[3,31,48],[30,57,88],[33,49]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v121 : List Nat := [1,3,11,12,14,21,22,25,28,30,31,33,45,48,50,52,55,57,63,75,86,105,114]
theorem ok121 : bound v121 11 := leaf _ [[75],[14,45],[25,63],[105,114],[1,22,52],[21,86],[11,55],[3,30,48],[12,28,50],[31,57],[33]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v122 : List Nat := [1,3,11,13,14,25,27,28,30,31,33,45,48,49,50,52,55,57,86,105,114]
theorem ok122 : bound v122 11 := leaf _ [[1,50],[14,25,114],[27,33],[3,45],[49,57,86],[11,105],[13,52,55],[28,30],[31,48]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v123 : List Nat := [1,3,4,11,12,13,14,21,22,23,25,27,28,30,31,33,45,48,49,50,52,55,57,63,75,76,86,88,97,105,114]
theorem ok123 : bound v123 12 := by
  apply branch v123 [76,97] v120 11 (by decide +kernel) ok120
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v121 _ (by decide +kernel) ok121
  · exact trim _ v122 _ (by decide +kernel) ok122

def v124 : List Nat := [1,3,21,22,30,31,33,45,48,50,52,55,57,63,75,76,86,105,114]
theorem ok124 : bound v124 11 := leaf _ [[75],[76],[3,33,45],[30,63],[86,105],[52,55],[31,48,57],[1,22,114],[21,50]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v125 : List Nat := [1,3,25,27,28,30,31,33,45,48,49,50,52,75,76,86,97,105,114]
theorem ok125 : bound v125 11 := leaf _ [[25,33,114],[3,45],[86,105],[1,50],[27,75],[49,76],[97],[28,30],[31,48,52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v126 : List Nat := [1,3,4,11,12,13,14,21,22,23,25,27,28,30,31,33,45,48,49,50,52,55,57,63,75,76,77,86,88,96,97,105,114]
theorem ok126 : bound v126 12 := by
  apply branch v126 [77,96] v123 11 (by decide +kernel) ok123
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v124 _ (by decide +kernel) ok124
  · exact trim _ v125 _ (by decide +kernel) ok125

def v127 : List Nat := [3,4,11,13,14,22,23,25,27,30,33,45,49,50,52,55,57,63,96,97,105,114]
theorem ok127 : bound v127 11 := leaf _ [[50],[3,30],[14,45],[33,49,57],[4,97],[25,63],[22,27,114],[11,105],[13,23,52,55],[96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v128 : List Nat := [3,4,11,12,13,14,25,27,28,30,33,45,48,50,52,55,57,86,88,96,97,105,114]
theorem ok128 : bound v128 11 := leaf _ [[14,25,114],[27,33],[3,45],[12,28,50],[4,97],[88,105],[57,96],[11,30,48],[13,52,55],[86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v129 : List Nat := [1,3,11,13,14,25,27,28,30,31,33,45,48,49,55,57,75,76,86,96,97,105]
theorem ok129 : bound v129 11 := leaf _ [[1],[14,25],[75,97],[27,33],[3,45],[13,76],[49,57,86],[11,105],[55,96],[28,30],[31,48]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v130 : List Nat := [1,3,4,11,12,13,14,21,22,23,25,27,28,30,31,33,45,48,49,50,52,54,55,57,63,75,76,77,83,86,88,95,96,97,105,114]
theorem ok130 : bound v130 12 := by
  apply branch v130 [54,83,95] v126 11 (by decide +kernel) ok126
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v127 _ (by decide +kernel) ok127
  · exact trim _ v128 _ (by decide +kernel) ok128
  · exact trim _ v129 _ (by decide +kernel) ok129

def v131 : List Nat := [1,3,11,12,13,14,21,22,25,27,28,30,31,33,45,48,49,55,57,63,75,76,77,83,105,114]
theorem ok131 : bound v131 11 := leaf _ [[1,21,83],[13,75],[27,76],[14,45],[49,77],[3,30,48],[31,57],[25,33,114],[11,22,28],[12,55,63],[105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v132 : List Nat := [1,4,11,13,14,22,23,25,27,28,31,33,75,76,77,83,86,88,95,96,97,114]
theorem ok132 : bound v132 11 := leaf _ [[1,22,83],[23,31,114],[25,33],[11,86],[13,28,77],[14,27],[4,95],[88,96],[75,97],[76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v133 : List Nat := [1,3,4,11,12,13,14,21,22,23,25,27,28,30,31,33,45,48,49,50,52,54,55,56,57,63,75,76,77,83,86,88,89,95,96,97,105,114]
theorem ok133 : bound v133 12 := by
  apply branch v133 [56,89] v130 11 (by decide +kernel) ok130
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v131 _ (by decide +kernel) ok131
  · exact trim _ v132 _ (by decide +kernel) ok132

def v134 : List Nat := [1,3,11,12,14,21,22,25,28,30,31,33,75,76,77,86,89,95,96,105,114]
theorem ok134 : bound v134 11 := leaf _ [[75],[76],[1,21,114],[3,31],[25,33],[12,30,89],[22,95],[11,28,77],[14,96],[86,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v135 : List Nat := [1,3,4,11,12,13,14,21,22,23,25,27,28,30,31,33,45,48,49,50,52,54,55,56,57,63,75,76,77,79,83,86,88,89,95,96,97,105,114]
theorem ok135 : bound v135 12 := by
  apply branch v135 [79] v133 11 (by decide +kernel) ok133
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v134 _ (by decide +kernel) ok134

def v136 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,36,37,45,46,48,49,50,52,54,55,56,57,60,63,70,72,73,74,75,76,77,79,82,83,85,86,88,89,95,96,97,100,104,105,106,114]
theorem ok136 : bound v136 13 := by
  apply branch v136 [82,85,106] v87 12 (by decide +kernel) ok87
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v100 _ (by decide +kernel) ok100
  · exact trim _ v119 _ (by decide +kernel) ok119
  · exact trim _ v135 _ (by decide +kernel) ok135

def v137 : List Nat := [2,3,4,10,11,12,13,21,22,23,25,27,28,35,36,37,45,46,48,49,50,52,54,60,63,70,74,76,79,85,89,100,114]
theorem ok137 : bound v137 12 := leaf _ [[4,35,76],[3,45,100],[49,85],[2,25,63],[10,36,48],[11,22,28,52],[12,50,89],[13,21],[54,74],[37,70],[23,27,114],[46,60,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v138 : List Nat := [2,3,10,11,12,21,22,25,28,35,37,45,46,48,50,52,60,63,74,76,79,85,89,100,114]
theorem ok138 : bound v138 11 := leaf _ [[3,85],[21,114],[11,35],[76,100],[45,79],[2,25,63],[28,37,74],[46,60,89],[12,48,50],[10,22,52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v139 : List Nat := [2,4,10,11,13,22,23,25,27,28,45,46,48,50,52,60,63,70,74,85,89,100,114]
theorem ok139 : bound v139 11 := leaf _ [[4],[85],[45,100],[13,23,52],[28,50,74],[22,25,114],[10,63],[11,48,70],[2,27,60],[46,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v140 : List Nat := [2,3,10,11,13,25,27,28,35,36,37,45,46,48,49,50,52,54,70,74,85,89,100,114]
theorem ok140 : bound v140 11 := leaf _ [[11,35],[54,85],[52,100],[10,28,70],[13,36,48],[50,74],[2,25],[3,49,89],[37,45],[27,46],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v141 : List Nat := [2,3,4,10,11,12,13,21,22,23,25,27,28,35,36,37,45,46,48,49,50,52,54,60,63,70,74,75,76,79,85,88,89,97,100,114]
theorem ok141 : bound v141 12 := by
  apply branch v141 [75,88,97] v137 11 (by decide +kernel) ok137
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v138 _ (by decide +kernel) ok138
  · exact trim _ v139 _ (by decide +kernel) ok139
  · exact trim _ v140 _ (by decide +kernel) ok140

def v142 : List Nat := [3,4,10,12,13,21,22,23,25,27,35,36,50,52,60,63,70,74,75,79,97,114]
theorem ok142 : bound v142 11 := leaf _ [[3],[25,63],[4,35],[50,74],[10,36],[12,70],[13,60,79],[21,52],[22,97],[23,27,75],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v143 : List Nat := [2,3,4,10,11,12,13,21,22,23,25,27,28,35,36,37,45,46,48,49,50,52,54,60,63,70,72,74,75,76,79,85,88,89,97,100,114]
theorem ok143 : bound v143 12 := by
  apply branch v143 [72] v141 11 (by decide +kernel) ok141
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v142 _ (by decide +kernel) ok142

def v144 : List Nat := [2,4,25,27,28,35,36,37,45,46,48,50,52,60,63,70,74,75,76,79,85,88,89,97,114]
theorem ok144 : bound v144 11 := leaf _ [[85],[2,25,63],[35,45],[36,114],[4,37,76],[75,88,97],[27,46,60,79],[28,70],[48,50,74],[52,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v145 : List Nat := [2,4,10,12,13,46,48,49,50,54,60,63,70,74,75,79,85,88,89,97,100,114]
theorem ok145 : bound v145 11 := leaf _ [[100],[114],[4,75,97],[10,63],[2,70],[13,48,79],[46,60,74],[12,50,89],[49,85],[54,88]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v146 : List Nat := [2,3,4,10,11,12,13,21,22,23,25,27,28,35,36,37,45,46,48,49,50,52,54,60,63,70,72,74,75,76,79,85,86,88,89,97,100,104,114]
theorem ok146 : bound v146 12 := by
  apply branch v146 [86,104] v143 11 (by decide +kernel) ok143
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v144 _ (by decide +kernel) ok144
  · exact trim _ v145 _ (by decide +kernel) ok145

def v147 : List Nat := [2,3,21,22,35,37,45,46,48,50,52,60,63,72,74,75,76,79,85,86,89,100,104,114]
theorem ok147 : bound v147 11 := leaf _ [[75],[3,85],[2,72],[22,114],[35,45,104],[21,86],[52,100],[37,74,76],[48,50,79],[46,60,89],[63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v148 : List Nat := [2,3,25,27,28,35,36,37,45,46,48,49,50,52,54,60,72,74,75,76,79,85,86,89,97,114]
theorem ok148 : bound v148 11 := leaf _ [[35,45],[2,25],[3,49,85],[54,72,86],[27,75],[76,97],[36,114],[28,37,74],[46,60,79],[48,50,89],[52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v149 : List Nat := [3,25,27,35,36,50,52,60,72,74,85,86,89,97,114]
theorem ok149 : bound v149 10 := leaf _ [[25,114],[35],[36],[27,60],[97],[50,74],[52,89],[3,85],[72,86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v150 : List Nat := [2,3,25,27,28,35,36,37,45,46,48,49,50,52,54,60,70,72,74,75,76,79,85,86,89,97,114]
theorem ok150 : bound v150 11 := by
  apply branch v150 [70] v148 10 (by decide +kernel) ok148
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v149 _ (by decide +kernel) ok149

def v151 : List Nat := [2,3,4,10,11,12,13,21,22,23,25,27,28,35,36,37,45,46,48,49,50,52,54,60,63,70,72,74,75,76,77,79,85,86,88,89,96,97,100,104,114]
theorem ok151 : bound v151 12 := by
  apply branch v151 [77,96] v146 11 (by decide +kernel) ok146
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v147 _ (by decide +kernel) ok147
  · exact trim _ v150 _ (by decide +kernel) ok150

def v152 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,35,36,37,45,46,48,49,50,52,54,55,56,57,60,63,70,72,73,74,75,76,77,79,82,83,85,86,88,89,95,96,97,100,104,105,106,110,114]
theorem ok152 : bound v152 13 := by
  apply branch v152 [110] v136 12 (by decide +kernel) ok136
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v151 _ (by decide +kernel) ok151

def v153 : List Nat := [1,2,4,5,6,7,11,12,13,14,21,23,24,25,27,30,36,37,45,46,50,52,55,70,74,75,77,79,89]
theorem ok153 : bound v153 12 := leaf _ [[2,25],[1,23,52],[7,13,24],[6,21,27],[70,75],[50,74],[46,89],[36,45,79],[4,77],[5,12],[14,30],[11,37,55]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v154 : List Nat := [1,2,4,5,6,7,23,24,30,36,37,46,50,52,55,70,74,75,77,79,89]
theorem ok154 : bound v154 11 := leaf _ [[2,70],[5,36],[30,37],[7,24],[1,50],[46,74],[52,55,89],[4,75],[6,77],[23,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v155 : List Nat := [1,4,5,6,7,11,12,13,21,23,24,25,27,30,36,45,50,52,55,70,74,75,79,89]
theorem ok155 : bound v155 11 := leaf _ [[25],[4,36,75],[11,30],[12,70],[45,74],[5,13,21],[6,27,79],[1,50],[7,24],[23,52,55],[89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v156 : List Nat := [1,2,4,11,12,13,14,21,23,24,30,36,37,50,52,55,70,74,75,77,79,89]
theorem ok156 : bound v156 11 := leaf _ [[2,70],[1,24,52],[13,21],[4,36,75],[14,30],[11,77],[12,50,89],[37,55,74],[23,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v157 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,21,23,24,25,27,29,30,33,36,37,45,46,50,52,55,70,74,75,77,79,89]
theorem ok157 : bound v157 12 := by
  apply branch v157 [8,29,33] v153 11 (by decide +kernel) ok153
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v154 _ (by decide +kernel) ok154
  · exact trim _ v155 _ (by decide +kernel) ok155
  · exact trim _ v156 _ (by decide +kernel) ok156

def v158 : List Nat := [2,4,5,6,8,21,23,24,30,33,36,37,45,46,50,55,70,74,75,77,79,89]
theorem ok158 : bound v158 11 := leaf _ [[24],[2,70],[8,21],[30,36],[50,74],[4,75],[6,77],[23,37,55],[45,79],[5,33],[46,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v159 : List Nat := [2,4,11,12,13,14,25,27,29,30,33,36,37,45,46,50,52,55,70,74,89]
theorem ok159 : bound v159 11 := leaf _ [[4,36,55],[13,30],[50,74],[11,52],[12,70],[45,89],[2,25],[27,37],[14,29,46],[33]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v160 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,21,22,23,24,25,27,29,30,33,36,37,45,46,50,52,55,70,74,75,77,79,83,89]
theorem ok160 : bound v160 12 := by
  apply branch v160 [22,83] v157 11 (by decide +kernel) ok157
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v158 _ (by decide +kernel) ok158
  · exact trim _ v159 _ (by decide +kernel) ok159

def v161 : List Nat := [1,2,4,5,6,7,8,11,12,13,25,27,29,30,33,36,37,45,46,55,70,74,75,79,89]
theorem ok161 : bound v161 11 := leaf _ [[1],[2,25],[29,37],[4,36,75],[11,30],[45,74],[8,12],[13,70,79],[7,55],[5,89],[6,27,33,46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v162 : List Nat := [1,2,4,11,12,13,33,37,74,75,79,89]
theorem ok162 : bound v162 10 := leaf _ [[1],[33],[2,74],[11,37],[12,89],[4,75],[13,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v163 : List Nat := [1,2,5,7,8,30,33,37,45,46,55,74,75,79,89]
theorem ok163 : bound v163 10 := leaf _ [[1],[75],[2,74],[8,33,45],[7,55],[46,79],[5,37],[30,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v164 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,25,27,29,30,33,36,37,45,46,55,70,74,75,77,79,89]
theorem ok164 : bound v164 11 := by
  apply branch v164 [14,77] v161 10 (by decide +kernel) ok161
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v162 _ (by decide +kernel) ok162
  · exact trim _ v163 _ (by decide +kernel) ok163

def v165 : List Nat := [2,4,5,6,7,8,11,13,14,22,23,24,25,27,29,30,33,36,37,45,46,50,52,55]
theorem ok165 : bound v165 11 := leaf _ [[50],[2,25],[4,36,55],[7,24,27],[23,37],[11,30],[13,22,52],[5,14,45],[6,33,46],[8,29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v166 : List Nat := [2,4,5,6,7,11,12,13,14,21,23,24,30,33,36,37,45,46,50,52,55,75,79,83,89]
theorem ok166 : bound v166 11 := leaf _ [[2],[13,24,52],[50,79],[4,37,55],[7,23,83],[6,75],[5,21,89],[11,30,36],[12],[14,45],[33,46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v167 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,21,22,23,24,25,27,29,30,31,33,36,37,45,46,50,52,54,55,70,74,75,77,79,82,83,89]
theorem ok167 : bound v167 12 := by
  apply branch v167 [31,54,82] v160 11 (by decide +kernel) ok160
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v164 _ (by decide +kernel) ok164
  · exact trim _ v165 _ (by decide +kernel) ok165
  · exact trim _ v166 _ (by decide +kernel) ok166

def v168 : List Nat := [1,2,11,12,13,14,21,22,24,25,27,29,30,31,33,36,37,45,46,55,70,75,77,82,83]
theorem ok168 : bound v168 11 := leaf _ [[2,25],[33,45],[1,21,83],[13,24],[22,31,82],[27,75],[29,37],[14,36,46],[11,30],[12,55],[70,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v169 : List Nat := [1,2,4,6,7,8,25,27,29,31,33,36,37,45,46,50,52,70,74,75,77,79,82,83,89]
theorem ok169 : bound v169 11 := leaf _ [[1,50],[31,52],[45,89],[7,83],[2,74],[4,37],[36,75],[46,70,79],[6,27,33],[8,25,82],[29,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v170 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,21,22,23,24,25,27,29,30,31,33,36,37,45,46,50,52,54,55,56,70,74,75,77,79,82,83,86,89]
theorem ok170 : bound v170 12 := by
  apply branch v170 [56,86] v167 11 (by decide +kernel) ok167
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v168 _ (by decide +kernel) ok168
  · exact trim _ v169 _ (by decide +kernel) ok169

def v171 : List Nat := [1,4,6,7,8,21,22,23,24,31,33,36,45,50,52,54,56,70,75,77,86]
theorem ok171 : bound v171 11 := leaf _ [[4,56],[8,21],[1,50],[6,33,45],[7,22],[24,86],[23,31,52],[36,75],[54,70,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v172 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,21,22,23,24,25,27,29,30,31,33,36,37,45,46,50,52,54,55,56,63,70,74,75,77,79,82,83,86,89]
theorem ok172 : bound v172 12 := by
  apply branch v172 [63] v170 11 (by decide +kernel) ok170
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v171 _ (by decide +kernel) ok171

def v173 : List Nat := [1,4,12,13,14,21,22,23,24,30,31,33,36,50,52,55,56,63,70,74,75,77,79,83,86,89]
theorem ok173 : bound v173 11 := leaf _ [[33],[50,56,74],[4,36,75],[12,70,77],[30,63,89],[14,22,52],[1,21,83],[23,31],[13,24,86],[55,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v174 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,21,22,23,24,25,27,29,30,31,33,36,37,45,46,50,52,54,55,56,63,70,73,74,75,77,79,82,83,86,89]
theorem ok174 : bound v174 12 := by
  apply branch v174 [73] v172 11 (by decide +kernel) ok172
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v173 _ (by decide +kernel) ok173

def v175 : List Nat := [1,2,4,5,7,8,11,12,13,21,22,24,25,27,29,30,31,37,45,46,50,52,54,56,63]
theorem ok175 : bound v175 11 := leaf _ [[4,37],[5,45],[2,25,63],[27,46],[8,29],[11,30],[7,56],[12,50],[1,21,54],[13,22,52],[24,31]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v176 : List Nat := [2,4,5,8,11,12,21,22,24,25,29,30,45,46,50,54,63]
theorem ok176 : bound v176 10 := leaf _ [[4],[24],[5,45],[12,50],[21,54],[11,30,63],[2,25],[8,29],[22],[46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v177 : List Nat := [1,2,5,8,21,22,24,25,27,29,30,31,45,46,50,54,56]
theorem ok177 : bound v177 10 := leaf _ [[30],[5,45],[2,25],[27,46],[1,24],[22,29],[8,21],[31,50],[54,56]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v178 : List Nat := [1,2,4,5,7,8,11,12,13,21,22,23,24,25,27,29,30,31,37,45,46,50,52,54,55,56,63]
theorem ok178 : bound v178 11 := by
  apply branch v178 [23,55] v175 10 (by decide +kernel) ok175
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v176 _ (by decide +kernel) ok176
  · exact trim _ v177 _ (by decide +kernel) ok177

def v179 : List Nat := [1,2,11,12,14,21,22,24,25,29,30,31,33,45,46,50,52,55,56,63,75,77,79,82,86,89]
theorem ok179 : bound v179 11 := leaf _ [[75],[2,25,63],[33,45],[24,86],[11,30],[46,79],[50,56,89],[1,21,52],[22,31,82],[12,55],[14,29,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v180 : List Nat := [1,2,4,6,7,8,11,14,22,23,25,27,29,31,33,45,46,50,52,63,70,73,74,82,83,89]
theorem ok180 : bound v180 11 := leaf _ [[4],[1,50],[45,89],[7,23,27],[22,31,52],[6,83],[8,25,33],[11,70],[14,29,46,63],[2,73],[74,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v181 : List Nat := [1,2,4,11,14,25,27,29,31,33,45,46,50,73,74,82,83,89]
theorem ok181 : bound v181 10 := leaf _ [[4],[11,73],[1,83],[31,50],[45,89],[2,74],[25,82],[14,27,46],[29,33]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v182 : List Nat := [2,4,6,8,11,14,22,23,25,29,33,45,46,50,63,70,73,74,82,89]
theorem ok182 : bound v182 10 := leaf _ [[4],[23],[50,74],[45,89],[2,70],[6,11,73],[14,22,25],[8,29,33],[46,63],[82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v183 : List Nat := [1,2,4,6,7,8,25,27,29,31,33,45,46,50,52,63,70,73,74,82,83,89]
theorem ok183 : bound v183 10 := leaf _ [[4],[1,50],[31,52],[45,89],[2,70],[46,63,74],[6,83],[7,27,33],[8,25,73,82],[29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v184 : List Nat := [1,2,4,6,7,8,11,13,14,22,23,24,25,27,29,31,33,45,46,50,52,63,70,73,74,82,83,86,89]
theorem ok184 : bound v184 11 := by
  apply branch v184 [13,24,86] v180 10 (by decide +kernel) ok180
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v181 _ (by decide +kernel) ok181
  · exact trim _ v182 _ (by decide +kernel) ok182
  · exact trim _ v183 _ (by decide +kernel) ok183

def v185 : List Nat := [1,2,4,5,6,7,8,11,12,13,14,21,22,23,24,25,27,29,30,31,33,36,37,45,46,49,50,52,54,55,56,63,70,73,74,75,76,77,79,82,83,86,88,89]
theorem ok185 : bound v185 12 := by
  apply branch v185 [49,76,88] v174 11 (by decide +kernel) ok174
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v178 _ (by decide +kernel) ok178
  · exact trim _ v179 _ (by decide +kernel) ok179
  · exact trim _ v184 _ (by decide +kernel) ok184

def v186 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,45,48,50,52,54,56,57,75,76,77,79,86,88,89,95,96,97,100,105,114]
theorem ok186 : bound v186 12 := leaf _ [[1,50],[95,114],[13,75],[3,88],[11,86,105],[14,77,96],[4,57,79],[12,48,52,89],[9,54,56],[5,45],[8,76,97],[7,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v187 : List Nat := [1,4,5,8,9,12,13,14,48,50,54,56,75,77,79,88,89,95,97,100,105,114]
theorem ok187 : bound v187 11 := leaf _ [[100],[1,50],[95,114],[4,75,97],[8,12],[9,13],[14,77],[88,105],[5,56,89],[48,54,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v188 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,45,48,50,52,54,56,57,75,76,77,79,86,88,89,95,96,97,100,104,105,114]
theorem ok188 : bound v188 12 := by
  apply branch v188 [104] v186 11 (by decide +kernel) ok186
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v187 _ (by decide +kernel) ok187

def v189 : List Nat := [1,4,5,7,8,9,11,12,13,45,48,50,52,54,56,95,96,97,100,104,105,114]
theorem ok189 : bound v189 11 := leaf _ [[1,50],[5,114],[11,105],[4,56,95],[9,12,54],[13,48,52],[7,97],[8,45],[96,100],[104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v190 : List Nat := [1,3,4,12,13,14,50,52,56,57,75,77,79,86,88,89,95,96,97,100,104,105]
theorem ok190 : bound v190 11 := leaf _ [[1,50],[13,75],[3,88],[52,57,100],[86,104],[14,105],[12,89],[4,56,79,97],[77,95],[96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v191 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,45,48,49,50,52,54,56,57,73,75,76,77,79,86,88,89,95,96,97,100,104,105,114]
theorem ok191 : bound v191 12 := by
  apply branch v191 [49,73] v188 11 (by decide +kernel) ok188
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v189 _ (by decide +kernel) ok189
  · exact trim _ v190 _ (by decide +kernel) ok190

def v192 : List Nat := [1,3,4,5,7,8,12,13,14,73,75,77,79,86,88,89,95,96,97,100,104,105,114]
theorem ok192 : bound v192 11 := leaf _ [[1,114],[5,73],[3,89],[7,100],[86,104],[14,105],[13,75],[4,79,97],[8,12,95],[77,88,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v193 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,45,48,49,50,52,54,56,57,73,74,75,76,77,79,86,88,89,95,96,97,100,104,105,114]
theorem ok193 : bound v193 12 := by
  apply branch v193 [74] v191 11 (by decide +kernel) ok191
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v192 _ (by decide +kernel) ok192

def v194 : List Nat := [3,4,11,12,13,14,45,48,50,52,56,57,73,74,86,88,89,96,97,100,104,105,114]
theorem ok194 : bound v194 11 := leaf _ [[73,114],[4,57,96],[12,88,97],[13,48,52],[14,45],[50,56,74],[3,89],[11,86,100],[104],[105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v195 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,45,48,49,50,52,54,56,57,73,74,75,76,77,79,83,86,88,89,95,96,97,100,104,105,114]
theorem ok195 : bound v195 12 := by
  apply branch v195 [83] v193 11 (by decide +kernel) ok193
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v194 _ (by decide +kernel) ok194

def v196 : List Nat := [1,3,5,8,9,45,48,49,50,54,56,57,73,75,76,77,83,95,97,100,104,105]
theorem ok196 : bound v196 11 := leaf _ [[105],[1,50],[3,48],[76,100],[45,57,104],[5,73],[49,75,83],[8,56,95],[9,54],[77,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v197 : List Nat := [1,3,4,7,8,9,45,48,49,50,52,54,56,57,73,75,76,77,86,88,100,104,114]
theorem ok197 : bound v197 11 := leaf _ [[1,114],[48,50],[8,56],[4,57],[9,52],[49,75,88],[54,77],[7,45,73],[76,100],[3,86,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v198 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,45,48,49,50,52,54,55,56,57,63,73,74,75,76,77,79,83,86,88,89,95,96,97,100,104,105,114]
theorem ok198 : bound v198 12 := by
  apply branch v198 [55,63] v195 11 (by decide +kernel) ok195
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v196 _ (by decide +kernel) ok196
  · exact trim _ v197 _ (by decide +kernel) ok197

def v199 : List Nat := [1,3,4,5,7,8,12,13,14,50,52,55,56,57,63,73,74,75,79,83,95,96,97,105,114]
theorem ok199 : bound v199 11 := leaf _ [[3],[1,50],[7,73],[13,75],[12,63,105],[52,55,74],[4,57,79],[5,83],[8,56,97],[95,114],[14,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v200 : List Nat := [1,3,5,7,8,50,52,55,56,57,63,73,74,75,79,105,114]
theorem ok200 : bound v200 10 := leaf _ [[3],[75],[8,56],[63,105],[5,73,114],[1,50],[7,55],[52,57,74],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v201 : List Nat := [1,3,4,5,7,8,12,13,14,50,52,55,56,57,63,73,74,75,77,79,83,95,96,97,105,114]
theorem ok201 : bound v201 11 := by
  apply branch v201 [77] v199 10 (by decide +kernel) ok199
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v200 _ (by decide +kernel) ok200

def v202 : List Nat := [1,3,4,11,12,13,14,45,48,49,50,52,54,55,56,57,63,75,76,79,83,86,88,89,95,97,105,114]
theorem ok202 : bound v202 11 := leaf _ [[1,50],[95,114],[14,45],[3,48,89],[11,52,55],[4,57,79],[54,56,86],[12,63,97],[13,105],[49,75,83],[76,88]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v203 : List Nat := [1,3,45,48,50,52,55,56,57,63,75,76,79,86,89,105,114]
theorem ok203 : bound v203 10 := leaf _ [[75],[76],[1,50],[55,114],[63,79],[86,105],[52,56,89],[3,45],[48,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v204 : List Nat := [1,3,45,48,49,50,52,54,75,76,79,83,86,89,95,97,105,114]
theorem ok204 : bound v204 10 := leaf _ [[45,79],[75,97],[49,76,83],[3,86],[89,105],[1,114],[48,50],[52,95],[54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v205 : List Nat := [1,3,4,11,12,13,14,45,48,49,50,52,54,55,56,57,63,75,76,77,79,83,86,88,89,95,96,97,105,114]
theorem ok205 : bound v205 11 := by
  apply branch v205 [77,96] v202 10 (by decide +kernel) ok202
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v203 _ (by decide +kernel) ok203
  · exact trim _ v204 _ (by decide +kernel) ok204

def v206 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,45,48,49,50,52,54,55,56,57,63,72,73,74,75,76,77,79,83,86,88,89,95,96,97,100,104,105,106,114]
theorem ok206 : bound v206 12 := by
  apply branch v206 [72,106] v198 11 (by decide +kernel) ok198
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v201 _ (by decide +kernel) ok201
  · exact trim _ v205 _ (by decide +kernel) ok205

def v207 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,45,46,48,49,50,52,54,55,56,57,60,63,70,72,73,74,75,76,77,79,82,83,85,86,88,89,95,96,97,100,104,105,106,109,110,114]
theorem ok207 : bound v207 13 := by
  apply branch v207 [34,109] v152 12 (by decide +kernel) ok152
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v185 _ (by decide +kernel) ok185
  · exact trim _ v206 _ (by decide +kernel) ok206

def v208 : List Nat := [1,2,3,5,6,8,9,12,13,21,22,24,25,27,28,29,31,33,34,37,48,49,50,55,57,63,95,104,105,114]
theorem ok208 : bound v208 12 := leaf _ [[3,33,49],[31,48,57],[1,22,114],[12,55,63],[5,13,21],[6,27],[9,34],[28,50],[2,25],[8,29,95],[24,104],[37,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v209 : List Nat := [1,2,5,8,9,12,13,21,22,24,31,34,37,48,49,50,55,95,104,114]
theorem ok209 : bound v209 11 := leaf _ [[2],[49],[8,12,95],[13,55],[5,21,114],[37,104],[1,22],[24,31],[9,34],[48,50]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v210 : List Nat := [1,2,3,5,6,8,9,12,13,21,22,24,25,27,28,29,31,33,34,37,46,48,49,50,55,57,63,95,104,105,114]
theorem ok210 : bound v210 12 := by
  apply branch v210 [46] v208 11 (by decide +kernel) ok208
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v209 _ (by decide +kernel) ok209

def v211 : List Nat := [1,2,3,12,13,21,22,24,25,27,28,29,31,33,34,37,46,48,49,55,57,63,104,105,114]
theorem ok211 : bound v211 11 := leaf _ [[3,33,49],[1,21,114],[12,55,63],[13,48],[24,105],[28,34,104],[22,31],[46,57],[2,25],[27,37],[29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v212 : List Nat := [1,2,3,13,25,27,28,31,33,37,46,48,49,50,55,57,95,104,105,114]
theorem ok212 : bound v212 11 := leaf _ [[1,50],[95,114],[13,55],[3,33,49],[31,48,57],[2,105],[25,46],[27,37,104],[28]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v213 : List Nat := [1,2,3,5,6,8,9,12,13,21,22,24,25,27,28,29,31,33,34,37,46,48,49,50,55,56,57,63,95,97,104,105,114]
theorem ok213 : bound v213 12 := by
  apply branch v213 [56,97] v210 11 (by decide +kernel) ok210
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v211 _ (by decide +kernel) ok211
  · exact trim _ v212 _ (by decide +kernel) ok212

def v214 : List Nat := [2,3,5,6,8,13,22,24,25,27,29,33,34,37,46,49,50,55,57,63,97,104,105,114]
theorem ok214 : bound v214 11 := leaf _ [[50],[3,33,49],[46,57],[6,27],[2,25,63],[8,13],[37,55,114],[5,97],[22,29,104],[24,105],[34]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v215 : List Nat := [1,2,3,5,6,8,9,12,13,21,22,24,25,27,28,29,31,33,34,37,46,48,49,50,54,55,56,57,63,95,97,104,105,114]
theorem ok215 : bound v215 12 := by
  apply branch v215 [54] v213 11 (by decide +kernel) ok213
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v214 _ (by decide +kernel) ok214

def v216 : List Nat := [1,2,3,12,13,21,24,31,33,34,37,50,54,56,57,95,97,104]
theorem ok216 : bound v216 11 := leaf _ [[2],[37,104],[13,21],[3,33],[31,57],[34,95],[1,24],[12,50],[54,56],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v217 : List Nat := [1,2,3,6,8,9,21,22,24,25,27,28,29,31,33,34,37,50,54,56,57,63,95,97]
theorem ok217 : bound v217 11 := leaf _ [[3,31],[33,57],[6,21,27],[1,24],[2,25,63],[28,37],[22,29,95],[8,56,97],[9,34],[50],[54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v218 : List Nat := [1,2,12,13,21,22,24,25,27,28,29,31,34,46,48,49,50,54,55,63,95,105,114]
theorem ok218 : bound v218 11 := leaf _ [[49],[55,114],[22,25],[1,24],[21,27],[2,28,63],[13,48],[31,50],[34,95],[12,54],[29,46,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v219 : List Nat := [1,2,12,13,21,22,24,25,27,28,29,31,34,46,48,49,55,63,105,114]
theorem ok219 : bound v219 10 := leaf _ [[49],[1,21,114],[28,34],[22,31],[12,48],[13,55,63],[24,27],[2,25],[29,46,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v220 : List Nat := [1,2,13,25,27,28,31,46,48,49,50,54,55,95,105,114]
theorem ok220 : bound v220 10 := leaf _ [[49],[13,55],[1,50],[31,48,54],[95,114],[2,25],[27,46],[28],[105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v221 : List Nat := [1,2,12,13,21,22,24,25,27,28,29,31,34,46,48,49,50,54,55,56,63,95,97,105,114]
theorem ok221 : bound v221 11 := by
  apply branch v221 [56,97] v218 10 (by decide +kernel) ok218
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v219 _ (by decide +kernel) ok219
  · exact trim _ v220 _ (by decide +kernel) ok220

def v222 : List Nat := [1,2,3,5,6,8,9,12,13,14,21,22,24,25,27,28,29,31,33,34,36,37,45,46,48,49,50,54,55,56,57,63,95,97,104,105,114]
theorem ok222 : bound v222 12 := by
  apply branch v222 [14,36,45] v215 11 (by decide +kernel) ok215
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v216 _ (by decide +kernel) ok216
  · exact trim _ v217 _ (by decide +kernel) ok217
  · exact trim _ v221 _ (by decide +kernel) ok221

def v223 : List Nat := [1,2,3,12,13,14,21,24,25,27,29,31,33,34,45,46,49,50,54,56,57,95,97,114]
theorem ok223 : bound v223 11 := leaf _ [[13,21],[2,25],[1,50],[12,97],[54,56,95],[24,27,114],[3,31],[34,57],[14,45],[33,49],[29,46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v224 : List Nat := [1,2,5,6,8,21,22,24,25,27,29,31,33,34,45,46,49,50,54,55,56,95,97,105]
theorem ok224 : bound v224 11 := leaf _ [[55],[6,33,49],[5,45],[34,95],[2,25],[27,46],[24,105],[8,29,97],[1,22],[50,56],[21,31,54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v225 : List Nat := [1,2,3,5,6,8,9,11,12,13,14,21,22,24,25,27,28,29,30,31,33,34,36,37,45,46,48,49,50,54,55,56,57,63,95,97,104,105,114]
theorem ok225 : bound v225 12 := by
  apply branch v225 [11,30] v222 11 (by decide +kernel) ok222
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v223 _ (by decide +kernel) ok223
  · exact trim _ v224 _ (by decide +kernel) ok224

def v226 : List Nat := [1,3,11,12,13,14,21,22,25,27,28,30,31,33,45,48,49,50,55,56,57,63,95,97,105,114]
theorem ok226 : bound v226 11 := leaf _ [[56,97],[1,22,114],[25,33],[21,27],[3,45],[14,49],[30,48,57],[28,31,50],[12,63,95],[11,55],[13,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v227 : List Nat := [3,11,13,14,22,25,27,30,33,45,49,50,55,57,63,97,105,114]
theorem ok227 : bound v227 10 := leaf _ [[50],[22,97],[3,30],[11,55,63],[13,105],[14,25,114],[27,33],[45,57],[49]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v228 : List Nat := [1,3,11,12,13,14,21,22,25,27,28,30,31,33,45,48,49,50,54,55,56,57,63,95,97,105,114]
theorem ok228 : bound v228 11 := by
  apply branch v228 [54] v226 10 (by decide +kernel) ok226
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v227 _ (by decide +kernel) ok227

def v229 : List Nat := [1,2,3,5,6,8,9,11,12,13,14,21,22,24,25,27,28,29,30,31,33,34,36,37,45,46,48,49,50,54,55,56,57,63,95,97,104,105,106,114]
theorem ok229 : bound v229 12 := by
  apply branch v229 [106] v225 11 (by decide +kernel) ok225
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v228 _ (by decide +kernel) ok228

def v230 : List Nat := [1,2,5,6,8,9,12,13,14,21,22,25,27,30,31,33,36,37,46,48,49,50,54,55,56,63,95,97,105,114]
theorem ok230 : bound v230 11 := leaf _ [[2,25,63],[6,33,49],[14,27,46],[1,22,114],[5,37],[12,36,55],[13,105],[9,30],[31,48,50],[21,54,95],[8,56,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v231 : List Nat := [1,5,6,9,21,25,27,36,48,49,55,56,95,97,105]
theorem ok231 : bound v231 10 := leaf _ [[25],[1,21],[36,55],[6,48],[49],[105],[56,95],[5,27],[9,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v232 : List Nat := [1,2,5,6,8,9,12,13,14,46,48,49,50,54,55,56,63,95,97,105,114]
theorem ok232 : bound v232 10 := leaf _ [[2,63,105],[6,14,46],[49],[1,50],[13,48],[12,55],[5,114],[8,56,95],[9,54],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v233 : List Nat := [1,2,5,6,8,9,12,13,14,21,22,25,27,28,30,31,33,36,37,46,48,49,50,54,55,56,63,95,97,104,105,114]
theorem ok233 : bound v233 11 := by
  apply branch v233 [28,104] v230 10 (by decide +kernel) ok230
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v231 _ (by decide +kernel) ok231
  · exact trim _ v232 _ (by decide +kernel) ok232

def v234 : List Nat := [1,2,3,5,6,8,9,11,12,13,14,21,22,24,25,27,28,29,30,31,33,34,36,37,45,46,48,49,50,54,55,56,57,63,95,97,100,104,105,106,114]
theorem ok234 : bound v234 12 := by
  apply branch v234 [100] v229 11 (by decide +kernel) ok229
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v233 _ (by decide +kernel) ok233

def v235 : List Nat := [1,3,5,8,9,11,12,13,14,45,48,49,50,54,55,56,57,63,95,97,100,104,105,106,114]
theorem ok235 : bound v235 11 := leaf _ [[1,50],[3,49],[48,57],[11,100],[45,104],[5,106],[9,12,54],[8,56,95],[63,97],[13,55],[14,105,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v236 : List Nat := [1,2,3,5,6,8,9,11,12,13,14,21,22,24,25,27,28,29,30,31,33,34,36,37,45,46,48,49,50,54,55,56,57,63,95,97,100,104,105,106,109,114]
theorem ok236 : bound v236 12 := by
  apply branch v236 [109] v234 11 (by decide +kernel) ok234
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v235 _ (by decide +kernel) ok235

def v237 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,21,22,23,25,30,31,45,48,49,50,63,74,83,89,105,106,109]
theorem ok237 : bound v237 12 := leaf _ [[4],[1,22,83],[7,13,23],[25,109],[14,49],[11,63,105],[8,12],[5,106],[21,50,89],[9,30],[3,31,48],[45,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v238 : List Nat := [3,4,5,7,8,11,13,14,22,23,25,30,45,49,50,63,105,106,109]
theorem ok238 : bound v238 11 := leaf _ [[4],[50],[3,49],[23,109],[5,106],[7,14,45],[8,11],[13,22],[25,63],[30],[105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v239 : List Nat := [1,3,4,5,7,8,12,13,14,21,22,23,25,50,63,74,83,105,109]
theorem ok239 : bound v239 11 := leaf _ [[3],[4],[50,74],[1,21,83],[23,109],[5,12,63],[13,105],[7,14,22],[8,25]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v240 : List Nat := [1,4,7,8,9,11,13,14,22,23,25,31,45,48,50,63,74,83,89,106,109]
theorem ok240 : bound v240 11 := leaf _ [[4],[1,50],[45,89],[7,106],[13,23],[22,25,109],[8,11],[9,14],[31,48],[63,74],[83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v241 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,21,22,23,25,30,31,45,48,49,50,54,63,72,74,83,88,89,105,106,109]
theorem ok241 : bound v241 12 := by
  apply branch v241 [54,72,88] v237 11 (by decide +kernel) ok237
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v238 _ (by decide +kernel) ok238
  · exact trim _ v239 _ (by decide +kernel) ok239
  · exact trim _ v240 _ (by decide +kernel) ok240

def v242 : List Nat := [1,4,7,8,9,25,31,45,48,50,63,74,83,88,89,106,109]
theorem ok242 : bound v242 11 := leaf _ [[4],[88],[1,50],[25,109],[7,45],[8,83],[9,31],[74,106],[48,89],[63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v243 : List Nat := [1,4,5,8,9,12,13,14,21,22,23,25,30,31,48,49,50,54,63,74,83,88,89,105,109]
theorem ok243 : bound v243 11 := leaf _ [[4],[13,23],[1,22,83],[8,12],[25,109],[14,49],[88,105],[5,21,89],[30,63],[9,31,50],[48,54,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v244 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,21,22,23,25,30,31,45,48,49,50,54,63,72,74,83,86,88,89,100,105,106,109]
theorem ok244 : bound v244 12 := by
  apply branch v244 [86,100] v241 11 (by decide +kernel) ok241
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v242 _ (by decide +kernel) ok242
  · exact trim _ v243 _ (by decide +kernel) ok243

def v245 : List Nat := [1,3,4,11,12,13,25,30,31,45,48,49,50,54,72,74,83,86,88,89,100,105,106]
theorem ok245 : bound v245 11 := leaf _ [[4],[25],[1,50],[49,83],[74,106],[13,30,48],[3,31],[45,72,89],[11,86,100],[12,54,88],[105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v246 : List Nat := [1,3,4,12,13,14,21,22,23,30,31,50,63,72,74,83,86,88,89,100,105,109]
theorem ok246 : bound v246 11 := leaf _ [[4],[50,74],[3,86,100],[1,21,83],[13,23],[31,72],[22,109],[14,30,63],[12,88,105],[89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v247 : List Nat := [3,4,7,8,9,11,12,13,45,48,49,50,54,63,72,74,83,86,88,89,100,106,109]
theorem ok247 : bound v247 11 := leaf _ [[4],[109],[9,12,50],[3,49,88],[7,83],[8,11],[13,48],[63,74],[72,100,106],[45,89],[54,86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v248 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,21,22,23,25,27,30,31,45,48,49,50,54,63,72,73,74,83,86,88,89,100,105,106,109,114]
theorem ok248 : bound v248 12 := by
  apply branch v248 [27,73,114] v244 11 (by decide +kernel) ok244
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v245 _ (by decide +kernel) ok245
  · exact trim _ v246 _ (by decide +kernel) ok246
  · exact trim _ v247 _ (by decide +kernel) ok247

def v249 : List Nat := [1,3,4,5,7,9,21,23,25,27,45,48,49,83,86,88,89,100,105,106]
theorem ok249 : bound v249 11 := leaf _ [[4],[25],[3,48,89],[86,105],[49,83],[1,21],[5,88],[7,23,27],[9,45],[100,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v250 : List Nat := [3,4,5,7,8,25,27,30,45,49,50,54,63,72,73,83,86,88,105,106,109,114]
theorem ok250 : bound v250 11 := leaf _ [[4],[50],[25,109],[63,105],[30,114],[3,45],[7,83],[8,27,73],[5,106],[49,72,86],[54,88]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v251 : List Nat := [1,4,5,8,9,12,13,14,48,49,50,54,63,73,74,83,88,100,109,114]
theorem ok251 : bound v251 11 := leaf _ [[4],[100],[109],[1,50],[5,14,114],[49,88],[8,12],[9,13],[63,74],[54,83],[48,73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v252 : List Nat := [1,4,8,9,13,14,73,74,83,88,100,109,114]
theorem ok252 : bound v252 10 := leaf _ [[4],[88],[100],[109],[9,74],[8,13],[14,114],[73],[1,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v253 : List Nat := [1,4,5,8,9,48,49,50,54,73,74,83,100,109]
theorem ok253 : bound v253 10 := leaf _ [[4],[100],[109],[5,73],[8,83],[49,74],[1,50],[9,54],[48]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v254 : List Nat := [1,4,5,8,9,12,13,14,48,49,50,54,63,73,74,83,88,89,100,105,109,114]
theorem ok254 : bound v254 11 := by
  apply branch v254 [89,105] v251 10 (by decide +kernel) ok251
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v252 _ (by decide +kernel) ok252
  · exact trim _ v253 _ (by decide +kernel) ok253

def v255 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,21,22,23,25,27,28,30,31,45,48,49,50,52,54,63,72,73,74,83,86,88,89,100,104,105,106,109,114]
theorem ok255 : bound v255 12 := by
  apply branch v255 [28,52,104] v248 11 (by decide +kernel) ok248
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v249 _ (by decide +kernel) ok249
  · exact trim _ v250 _ (by decide +kernel) ok250
  · exact trim _ v254 _ (by decide +kernel) ok254

def v256 : List Nat := [1,4,11,12,13,14,21,22,23,30,31,50,52,54,63,73,74,83,86,88,89,100,105,106]
theorem ok256 : bound v256 11 := leaf _ [[4],[11,73],[74,106],[52,100],[14,22,86],[13,23],[1,21,50],[31,54,83],[12,30,88],[63,89,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v257 : List Nat := [1,3,4,5,7,8,9,11,12,13,14,21,22,23,25,27,28,30,31,33,45,48,49,50,52,54,63,72,73,74,83,86,88,89,100,104,105,106,109,114]
theorem ok257 : bound v257 12 := by
  apply branch v257 [33] v255 11 (by decide +kernel) ok255
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v256 _ (by decide +kernel) ok256

def v258 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,45,46,48,49,50,52,54,55,56,57,59,60,63,70,72,73,74,75,76,77,79,82,83,85,86,88,89,95,96,97,100,104,105,106,108,109,110,114]
theorem ok258 : bound v258 13 := by
  apply branch v258 [59,108] v207 12 (by decide +kernel) ok207
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v236 _ (by decide +kernel) ok236
  · exact trim _ v257 _ (by decide +kernel) ok257

def v259 : List Nat := [3,4,6,7,8,9,10,11,12,14,22,23,25,28,29,31,33,35,36,45,48,49,50,52,54,56,59,60,63,95,96,104,106,114]
theorem ok259 : bound v259 12 := leaf _ [[3,33,49],[4,36],[8,14,25],[6,35,45],[7,59,60],[9,10,106],[29,63,95],[23,31,114],[50,56],[12,28,54],[11,48,52],[22,96,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v260 : List Nat := [3,6,8,9,11,12,14,22,25,28,29,36,50,54,56,59,63,95,106,114]
theorem ok260 : bound v260 11 := leaf _ [[3],[59],[6,11],[12,36],[9,106],[28,50],[54,56,95],[8,14,25],[29,63],[22,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v261 : List Nat := [3,4,6,7,8,9,10,11,12,14,22,23,25,28,29,31,33,35,36,45,48,49,50,52,54,56,57,59,60,63,95,96,104,106,114]
theorem ok261 : bound v261 12 := by
  apply branch v261 [57] v259 11 (by decide +kernel) ok259
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v260 _ (by decide +kernel) ok260

def v262 : List Nat := [3,4,6,8,9,10,11,12,14,22,23,25,28,29,33,35,36,45,48,49,50,54,56,57,59,60,63]
theorem ok262 : bound v262 11 := leaf _ [[3,33,45],[8,14,25],[22,29],[6,49],[57,60],[4,36],[23,35,56],[10,59],[11,28,63],[9,12,50],[48,54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v263 : List Nat := [4,6,8,9,10,12,14,22,23,25,28,31,33,35,36,48,49,50,54,56,59,60,63,95,104,114]
theorem ok263 : bound v263 11 := leaf _ [[6,33,49],[4,36],[10,59],[8,56,60],[23,95,114],[9,31,35],[12,28,50],[48,54],[14,25,63],[22,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v264 : List Nat := [3,4,6,7,8,9,10,11,12,14,22,23,24,25,28,29,31,33,35,36,45,48,49,50,52,54,56,57,59,60,63,95,96,100,104,106,114]
theorem ok264 : bound v264 12 := by
  apply branch v264 [24,100] v261 11 (by decide +kernel) ok261
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v262 _ (by decide +kernel) ok262
  · exact trim _ v263 _ (by decide +kernel) ok263

def v265 : List Nat := [4,6,7,8,11,12,14,22,23,24,25,29,31,33,36,45,49,50,52,54,56,59,63]
theorem ok265 : bound v265 11 := leaf _ [[4,36],[7,24],[23,52,59],[22,31],[12,50],[54,56],[6,11],[14,49],[8,33,45],[25,63],[29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v266 : List Nat := [3,4,6,7,8,9,10,11,12,14,22,23,24,25,28,29,31,33,34,35,36,45,48,49,50,52,54,56,57,59,60,63,95,96,100,104,106,114]
theorem ok266 : bound v266 12 := by
  apply branch v266 [34] v264 11 (by decide +kernel) ok264
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v265 _ (by decide +kernel) ok265

def v267 : List Nat := [3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,34,35,36,45,48,49,56,57,59,60,63,95,96,104]
theorem ok267 : bound v267 11 := leaf _ [[14,25,63],[8,29,95],[36,49],[4,35,56],[7,59,60],[9,12],[6,11,48],[3,33,45,104],[10,28,31],[34,57,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v268 : List Nat := [4,6,8,9,10,12,14,25,28,31,33,35,36,48,49,56,59,60,63,95,104]
theorem ok268 : bound v268 10 := leaf _ [[6,33,49],[25,104],[10,59],[4,36],[12,48],[63,95],[9,14],[8,28],[31,35],[56,60]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v269 : List Nat := [3,4,11,12,14,25,28,31,33,45,48,49,56,57,59,63,95,96]
theorem ok269 : bound v269 10 := leaf _ [[4,59,96],[56,95],[11,48],[12,28,63],[14,25],[3,31],[33,45,57],[49]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v270 : List Nat := [3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,34,35,36,45,48,49,56,57,59,60,63,95,96,100,104,106]
theorem ok270 : bound v270 11 := by
  apply branch v270 [100,106] v267 10 (by decide +kernel) ok267
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v268 _ (by decide +kernel) ok268
  · exact trim _ v269 _ (by decide +kernel) ok269

def v271 : List Nat := [3,4,10,11,12,14,22,23,24,25,28,29,33,34,35,36,45,48,49,56,57,59,60,63,100,106]
theorem ok271 : bound v271 11 := leaf _ [[24,100,106],[25,33],[14,22,29],[3,49],[36,45],[12,48],[11,35],[10,28,63],[34,57,60],[4,56],[23,59]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v272 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,21,22,23,24,25,28,29,31,33,34,35,36,45,48,49,50,52,54,56,57,59,60,63,95,96,100,104,106,114]
theorem ok272 : bound v272 12 := by
  apply branch v272 [1,21] v266 11 (by decide +kernel) ok266
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v270 _ (by decide +kernel) ok270
  · exact trim _ v271 _ (by decide +kernel) ok271

def v273 : List Nat := [1,3,4,7,8,9,11,12,14,21,22,23,25,28,31,33,45,48,49,50,52,54,63,100,106]
theorem ok273 : bound v273 11 := leaf _ [[4],[14,49],[7,23],[8,106],[22,25],[11,28,63],[52,100],[1,21,50],[9,12,54],[3,31,48],[33,45]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v274 : List Nat := [1,4,8,9,12,14,48,49,50,54,63,100]
theorem ok274 : bound v274 10 := leaf _ [[4],[100],[14,49],[8,12],[63],[1,50],[9,54],[48]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v275 : List Nat := [1,3,4,7,8,9,11,12,14,21,22,23,25,28,31,33,45,48,49,50,52,54,63,100,104,106]
theorem ok275 : bound v275 11 := by
  apply branch v275 [104] v273 10 (by decide +kernel) ok273
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v274 _ (by decide +kernel) ok274

def v276 : List Nat := [3,4,7,8,9,11,12,45,48,49,50,52,54,63,100,104,106]
theorem ok276 : bound v276 10 := leaf _ [[4],[3,49],[11,63],[8,12],[9,50],[48,54],[52,100],[7,45,104],[106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v277 : List Nat := [1,3,4,7,8,9,11,12,14,21,22,23,25,28,31,33,45,48,49,50,52,54,63,100,104,106,114]
theorem ok277 : bound v277 11 := by
  apply branch v277 [114] v275 10 (by decide +kernel) ok275
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v276 _ (by decide +kernel) ok276

def v278 : List Nat := [3,4,10,11,12,21,22,23,25,28,35,36,45,48,49,50,52,54,60,63,96,100,104,114]
theorem ok278 : bound v278 11 := leaf _ [[60],[3,49],[4,35],[45,100],[25,63],[21,50],[12,28,54],[22,114],[10,96],[23,36,104],[11,48,52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v279 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,21,22,23,24,25,28,29,31,33,34,35,36,45,48,49,50,52,54,56,57,59,60,63,95,96,100,104,106,108,110,114]
theorem ok279 : bound v279 12 := by
  apply branch v279 [108,110] v272 11 (by decide +kernel) ok272
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v277 _ (by decide +kernel) ok277
  · exact trim _ v278 _ (by decide +kernel) ok278

def v280 : List Nat := [1,3,4,7,8,9,11,12,14,45,48,49,50,52,54,56,57,59,63,95,96,100,106,108,114]
theorem ok280 : bound v280 11 := leaf _ [[3,49],[1,114],[8,106],[4,57,96],[7,59],[56,95,108],[45,100],[9,12,50],[48,54],[11,52],[14,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v281 : List Nat := [1,4,8,9,12,14,48,49,50,54,56,59,63,95,100,108,114]
theorem ok281 : bound v281 10 := leaf _ [[100],[14,49],[4,59],[12,63,95],[8,56],[108],[1,114],[9,50],[48,54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v282 : List Nat := [1,3,4,7,8,9,11,12,14,45,48,49,50,52,54,56,57,59,63,95,96,100,104,106,108,114]
theorem ok282 : bound v282 11 := by
  apply branch v282 [104] v280 10 (by decide +kernel) ok280
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v281 _ (by decide +kernel) ok281

def v283 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,21,22,23,24,25,28,29,31,33,34,35,36,45,48,49,50,52,54,56,57,59,60,63,95,96,100,104,106,108,109,110,114]
theorem ok283 : bound v283 12 := by
  apply branch v283 [109] v279 11 (by decide +kernel) ok279
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v282 _ (by decide +kernel) ok282

def v284 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,45,46,48,49,50,52,54,55,56,57,59,60,63,64,70,72,73,74,75,76,77,79,82,83,85,86,88,89,95,96,97,100,104,105,106,108,109,110,114]
theorem ok284 : bound v284 13 := by
  apply branch v284 [64] v258 12 (by decide +kernel) ok258
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v283 _ (by decide +kernel) ok283

def v285 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,31,33,34,35,46,50,52,56,57,60,63,75,86]
theorem ok285 : bound v285 12 := leaf _ [[6,13,75],[1,22,52],[24,31],[3,34],[2,25,63],[9,21,50],[7,12],[8,35,56],[14,86],[10,28,33],[27,46,60],[57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v286 : List Nat := [1,2,3,6,8,9,12,13,14,21,22,24,25,27,28,31,33,34,46,50,56,57,63]
theorem ok286 : bound v286 11 := leaf _ [[1,22],[13,24],[2,25,63],[3,31],[9,34],[33,46,57],[6,56],[8,12,28],[14,27],[21,50]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v287 : List Nat := [1,3,6,7,8,21,22,24,25,27,31,33,34,35,50,52,56,57,60,63,86]
theorem ok287 : bound v287 11 := leaf _ [[25,63],[3,31],[34,35,57],[50,56],[21,86],[1,22,52],[7,24,27],[6,33,60],[8]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v288 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,31,33,34,35,46,50,52,56,57,59,60,63,70,75,86]
theorem ok288 : bound v288 12 := by
  apply branch v288 [59,70] v285 11 (by decide +kernel) ok285
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v286 _ (by decide +kernel) ok286
  · exact trim _ v287 _ (by decide +kernel) ok287

def v289 : List Nat := [1,3,6,7,9,10,12,13,21,24,25,27,28,31,34,35,50,52,56,57,59,60,70,75,86]
theorem ok289 : bound v289 11 := leaf _ [[25],[3,31],[1,24,52],[9,21,50],[7,27,60],[6,12],[35,56],[10,28,34],[57,86],[13,70,75],[59]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v290 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,31,33,34,35,46,50,52,56,57,59,75,86]
theorem ok290 : bound v290 11 := leaf _ [[2],[59,75],[1,22,52],[24,31],[3,34],[6,14,46],[9,12,50],[7,13,21],[10,56,86],[8,33,35],[57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v291 : List Nat := [1,3,10,12,13,14,21,22,24,31,33,34,35,50,52,56,57,60,63,70,75,86]
theorem ok291 : bound v291 11 := leaf _ [[13,70,75],[10,63],[14,22,52],[12,50],[1,21],[24,31],[3,33],[56,86],[34,35,57],[60]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v292 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,29,31,33,34,35,37,46,50,52,56,57,59,60,63,70,73,75,86]
theorem ok292 : bound v292 12 := by
  apply branch v292 [29,37,73] v288 11 (by decide +kernel) ok288
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v289 _ (by decide +kernel) ok289
  · exact trim _ v290 _ (by decide +kernel) ok290
  · exact trim _ v291 _ (by decide +kernel) ok291

def v293 : List Nat := [1,3,6,7,8,9,10,12,14,21,22,24,25,28,29,31,33,34,35,50,52,56,57,59,60,63]
theorem ok293 : bound v293 11 := leaf _ [[3,31],[7,24],[1,22,52],[10,59],[6,21],[8,25,33],[14,29,63],[9,12,50],[28,34],[35,56],[57,60]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v294 : List Nat := [1,3,6,7,8,10,12,13,14,21,22,24,25,27,29,31,33,34,35,70,73,75,86]
theorem ok294 : bound v294 11 := leaf _ [[1,21],[3,34],[24,31],[6,33,35],[27,75],[14,22,25],[8,29,73],[7,10],[12,70],[13,86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v295 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,29,31,33,34,35,37,46,50,52,56,57,59,60,63,64,70,73,74,75,86]
theorem ok295 : bound v295 12 := by
  apply branch v295 [64,74] v292 11 (by decide +kernel) ok292
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v293 _ (by decide +kernel) ok293
  · exact trim _ v294 _ (by decide +kernel) ok294

def v296 : List Nat := [1,2,10,13,14,22,24,25,27,28,29,35,37,46,50,52,60,63,70,73,74,75,86]
theorem ok296 : bound v296 11 := leaf _ [[35],[1,50],[27,75],[13,24,52],[10,22,86],[2,60,74],[28,37,70],[25,46,73],[14,29,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v297 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,29,31,33,34,35,37,46,50,52,56,57,59,60,63,64,70,73,74,75,85,86]
theorem ok297 : bound v297 12 := by
  apply branch v297 [85] v295 11 (by decide +kernel) ok295
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v296 _ (by decide +kernel) ok296

def v298 : List Nat := [2,3,6,7,9,12,13,14,21,24,33,34,37,46,50,52,56,57,75,86]
theorem ok298 : bound v298 11 := leaf _ [[2],[37],[6,13,75],[7,24],[3,34],[9,33],[14,46],[52,57],[12,50],[21,86],[56]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v299 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,29,31,33,34,35,37,46,50,52,56,57,59,60,63,64,70,73,74,75,82,85,86]
theorem ok299 : bound v299 12 := by
  apply branch v299 [82] v297 11 (by decide +kernel) ok297
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v298 _ (by decide +kernel) ok298

def v300 : List Nat := [1,2,3,7,8,9,21,22,24,31,33,35,37,46,50,52,56,57,60,63,73,74,75,85,86]
theorem ok300 : bound v300 11 := leaf _ [[75],[2,73],[37,60,74],[46,63],[3,86],[7,22],[1,24,52],[9,50,56],[8,21,85],[31,35,57],[33]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v301 : List Nat := [1,2,7,8,21,22,24,31,33,37,46,50,52,56,63,73,74,75,86]
theorem ok301 : bound v301 10 := leaf _ [[75],[2,73],[37,63,74],[33,46],[8,21],[7,22],[24,86],[1,50],[31,52],[56]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v302 : List Nat := [1,2,3,7,8,9,21,22,24,31,33,34,35,37,46,50,52,56,57,60,63,73,74,75,85,86]
theorem ok302 : bound v302 11 := by
  apply branch v302 [34] v300 10 (by decide +kernel) ok300
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v301 _ (by decide +kernel) ok301

def v303 : List Nat := [2,3,12,13,14,25,27,28,29,33,34,37,46,50,52,56,57,70,73,74,82,86]
theorem ok303 : bound v303 11 := leaf _ [[3,34],[13,86],[50,56,74],[12,28,52],[33,46,57],[14,25],[2,70],[27,37,73],[29,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v304 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,29,31,33,34,35,37,46,50,52,56,57,59,60,63,64,70,73,74,75,77,82,83,85,86]
theorem ok304 : bound v304 12 := by
  apply branch v304 [77,83] v299 11 (by decide +kernel) ok299
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v302 _ (by decide +kernel) ok302
  · exact trim _ v303 _ (by decide +kernel) ok303

def v305 : List Nat := [1,2,3,6,7,9,21,22,24,25,27,28,29,31,33,34,35,50,52,56,59,60,63,70,74,82,83,85,86]
theorem ok305 : bound v305 11 := leaf _ [[3,86],[25,33],[2,29,63],[9,70],[28,34],[1,21,50],[7,24,27],[22,31,52],[56,60,74],[6,35,83],[59,82,85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v306 : List Nat := [1,2,3,6,7,9,22,24,31,34,50,52,59,63,70,74,86]
theorem ok306 : bound v306 10 := leaf _ [[6],[3,34],[2,63,74],[9,70],[1,50],[7,22],[24,31,52],[59,86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v307 : List Nat := [1,2,3,6,7,8,9,21,22,24,25,27,28,29,31,33,34,35,50,52,56,59,60,63,70,74,82,83,85,86]
theorem ok307 : bound v307 11 := by
  apply branch v307 [8] v305 10 (by decide +kernel) ok305
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v306 _ (by decide +kernel) ok306

def v308 : List Nat := [1,2,3,6,7,8,9,21,22,24,31,33,34,35,50,52,56,59,82,83,85,86]
theorem ok308 : bound v308 10 := leaf _ [[2],[3,34,85],[6,21,83],[8,33,35],[7,22],[52,59],[1,82],[24,31],[56,86],[9,50]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v309 : List Nat := [1,3,6,7,8,9,21,22,24,25,28,29,31,33,34,35,50,52,56,59,60,63]
theorem ok309 : bound v309 10 := leaf _ [[3,31],[7,24],[35,59],[28,34],[25,63],[22,29],[1,21,50],[9,52,56],[6,33,60],[8]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v310 : List Nat := [1,3,21,22,24,31,33,34,35,50,52,56,60,63,70,74,83,85,86]
theorem ok310 : bound v310 10 := leaf _ [[70],[63,74],[33,35],[34,60],[3,86],[50,56],[21,31,83,85],[1,22,52],[24]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v311 : List Nat := [1,2,3,6,7,8,9,21,22,24,25,27,28,29,31,33,34,35,37,50,52,56,59,60,63,64,70,73,74,82,83,85,86]
theorem ok311 : bound v311 11 := by
  apply branch v311 [37,64,73] v307 10 (by decide +kernel) ok307
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v308 _ (by decide +kernel) ok308
  · exact trim _ v309 _ (by decide +kernel) ok309
  · exact trim _ v310 _ (by decide +kernel) ok310

def v312 : List Nat := [1,2,3,6,8,9,21,22,24,25,27,28,29,50,56,59,63,70,73,82,83]
theorem ok312 : bound v312 10 := leaf _ [[3],[24,27],[6,56],[28,50],[1,21,83],[9,70],[59,73,82],[8,25],[22,29],[2,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v313 : List Nat := [1,2,3,6,8,9,21,22,24,50,56,59,82,83]
theorem ok313 : bound v313 9 := leaf _ [[2],[3],[1,24,83],[22,82],[59],[6,21],[8,56],[9,50]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v314 : List Nat := [1,3,6,8,9,21,22,24,25,28,29,50,56,59,63]
theorem ok314 : bound v314 9 := leaf _ [[3],[59],[1,24],[6,21],[9,50,56],[8,25],[22,28],[29,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v315 : List Nat := [1,2,3,6,8,9,21,22,24,25,27,28,29,37,50,56,59,63,64,70,73,82,83]
theorem ok315 : bound v315 10 := by
  apply branch v315 [37,64] v312 9 (by decide +kernel) ok312
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v313 _ (by decide +kernel) ok313
  · exact trim _ v314 _ (by decide +kernel) ok314

def v316 : List Nat := [1,2,3,6,7,8,9,21,22,24,25,27,28,29,31,33,34,35,37,50,52,56,57,59,60,63,64,70,73,74,82,83,85,86]
theorem ok316 : bound v316 11 := by
  apply branch v316 [57] v311 10 (by decide +kernel) ok311
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v315 _ (by decide +kernel) ok315

def v317 : List Nat := [1,2,7,8,9,10,12,13,21,22,24,25,27,28,29,31,34,35,37,46,50,52,56,59,60,63,64]
theorem ok317 : bound v317 11 := leaf _ [[1,22,52],[24,31],[7,10,59],[28,34],[8,35,56],[12,63],[9,21,50],[13,60],[2,25],[29,37],[27,46,64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v318 : List Nat := [1,2,3,7,8,9,10,12,14,21,22,24,25,28,29,31,35,37,73,74,75,77,82,86]
theorem ok318 : bound v318 11 := leaf _ [[75],[3,31],[1,24],[7,21],[9,35],[2,28,74],[25,37,73],[8,12],[10,22,86],[14,29,77],[82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v319 : List Nat := [1,2,12,14,21,22,24,31,37,73,74,75,77,82,86]
theorem ok319 : bound v319 10 := leaf _ [[75],[2,73],[37,74],[12,77],[14,22,86],[1,21],[24,31],[82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v320 : List Nat := [1,2,10,14,22,24,25,28,29,35,37,73,74,75,77,86]
theorem ok320 : bound v320 10 := leaf _ [[35],[75],[1,22],[24,86],[10,28,77],[14,25],[2,74],[29,37,73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v321 : List Nat := [1,2,3,7,8,9,10,12,14,21,22,24,25,28,29,31,33,35,37,73,74,75,77,82,85,86]
theorem ok321 : bound v321 11 := by
  apply branch v321 [33,85] v318 10 (by decide +kernel) ok318
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v319 _ (by decide +kernel) ok319
  · exact trim _ v320 _ (by decide +kernel) ok320

def v322 : List Nat := [1,2,7,8,12,14,21,22,24,25,29,31,33,37,73,74,75,77,82,86]
theorem ok322 : bound v322 10 := leaf _ [[75],[2,74],[25,37,73],[7,33],[1,24],[8,21],[22,31,82],[12,77],[14,29],[86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v323 : List Nat := [1,2,3,7,8,9,10,12,14,21,22,24,25,28,29,31,33,34,35,37,73,74,75,77,82,85,86]
theorem ok323 : bound v323 11 := by
  apply branch v323 [34] v321 10 (by decide +kernel) ok321
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v322 _ (by decide +kernel) ok322

def v324 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,29,31,33,34,35,36,37,46,49,50,52,56,57,59,60,63,64,70,73,74,75,77,79,82,83,85,86]
theorem ok324 : bound v324 12 := by
  apply branch v324 [36,49,79] v304 11 (by decide +kernel) ok304
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v316 _ (by decide +kernel) ok316
  · exact trim _ v317 _ (by decide +kernel) ok317
  · exact trim _ v323 _ (by decide +kernel) ok323

def v325 : List Nat := [1,2,7,8,9,21,22,24,25,27,28,29,35,37,46,49,56,59,60,63,64,75,77,82,83,85,86]
theorem ok325 : bound v325 11 := leaf _ [[1,21,83],[24,86],[49,75],[9,27,60],[7,35,56],[59,77,82],[8,85],[22,25],[2,64],[28,37,63],[29,46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v326 : List Nat := [2,3,6,7,8,10,13,14,22,24,25,27,29,33,34,35,36,37,46,49,50,52,59,64]
theorem ok326 : bound v326 11 := leaf _ [[50],[3,34],[2,25],[29,37],[13,64],[24,52],[7,10,59],[14,22,27],[8,33,35],[6,46],[36,49]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v327 : List Nat := [2,3,6,8,13,14,22,24,25,27,29,36,37,50,59,64]
theorem ok327 : bound v327 10 := leaf _ [[3],[50],[59],[13,24],[14,36],[6,27],[8,25],[22,29],[2,64],[37]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v328 : List Nat := [3,10,14,22,24,25,29,35,36,49,50,52,64]
theorem ok328 : bound v328 10 := leaf _ [[35],[50],[64],[3,49],[24,52],[10,22],[14,25],[29],[36]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v329 : List Nat := [2,3,6,7,8,10,13,14,22,24,25,27,29,33,34,35,36,37,46,49,50,52,57,59,60,64]
theorem ok329 : bound v329 11 := by
  apply branch v329 [57,60] v326 10 (by decide +kernel) ok326
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v327 _ (by decide +kernel) ok327
  · exact trim _ v328 _ (by decide +kernel) ok328

def v330 : List Nat := [3,6,7,8,22,24,33,34,35,36,49,50,52,57,59,60,64]
theorem ok330 : bound v330 10 := leaf _ [[50],[64],[36,49],[3,33],[6,35],[8,60],[34,57],[7,22],[24,52],[59]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v331 : List Nat := [2,3,6,7,8,10,13,14,22,24,25,27,29,33,34,35,36,37,46,49,50,52,57,59,60,63,64]
theorem ok331 : bound v331 11 := by
  apply branch v331 [63] v329 10 (by decide +kernel) ok329
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v330 _ (by decide +kernel) ok330

def v332 : List Nat := [1,3,6,7,8,10,12,13,21,22,24,25,27,35,36,50,52,56,60,63,73,74,75,79]
theorem ok332 : bound v332 11 := leaf _ [[3],[22,25],[1,24,52],[6,35,56],[7,27,73],[13,36,75],[8,10],[21,50],[12,63],[60,74],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v333 : List Nat := [1,3,10,12,13,21,24,35,50,56,60,73,74,75,79]
theorem ok333 : bound v333 10 := leaf _ [[3],[73],[10,56],[35],[12,50],[60,74],[13,75],[79],[1,21],[24]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v334 : List Nat := [1,3,6,7,10,12,13,21,24,25,27,35,36,50,52,56,60,74,75,79]
theorem ok334 : bound v334 10 := leaf _ [[3],[25],[6,35,56],[7,10],[12,36],[13,75],[24,27],[60,74],[50,79],[1,21,52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v335 : List Nat := [1,3,7,8,21,22,24,35,50,52,56,60,63,73,74,75,79]
theorem ok335 : bound v335 10 := leaf _ [[3],[75],[63,74],[7,73],[1,22,52],[24],[8,21],[35,56],[50,79],[60]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v336 : List Nat := [1,3,6,7,8,10,12,13,14,21,22,24,25,27,29,35,36,50,52,56,60,63,73,74,75,77,79]
theorem ok336 : bound v336 11 := by
  apply branch v336 [14,29,77] v332 10 (by decide +kernel) ok332
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v333 _ (by decide +kernel) ok333
  · exact trim _ v334 _ (by decide +kernel) ok334
  · exact trim _ v335 _ (by decide +kernel) ok335

def v337 : List Nat := [1,3,6,8,12,13,14,21,22,24,25,27,29,36,50,56,63,73,75,77]
theorem ok337 : bound v337 10 := leaf _ [[3],[1,24],[12,50],[6,56],[8,13,21],[27,75],[14,36,77],[22,25],[29,63],[73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v338 : List Nat := [1,3,6,7,8,10,12,13,14,21,22,24,25,27,29,35,36,50,52,56,57,60,63,73,74,75,77,79]
theorem ok338 : bound v338 11 := by
  apply branch v338 [57] v336 10 (by decide +kernel) ok336
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v337 _ (by decide +kernel) ok337

def v339 : List Nat := [1,3,6,7,8,21,22,24,25,27,29,35,36,50,52,56,57,60,63,73,74]
theorem ok339 : bound v339 10 := leaf _ [[3],[36],[1,24,52],[21,50],[22,25],[29,63],[56,60,74],[7,35,57],[6,27,73],[8]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v340 : List Nat := [1,3,6,7,8,10,12,13,14,21,22,24,25,27,29,35,36,50,52,56,57,60,63,70,73,74,75,77,79]
theorem ok340 : bound v340 11 := by
  apply branch v340 [70] v338 10 (by decide +kernel) ok338
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v339 _ (by decide +kernel) ok339

def v341 : List Nat := [3,12,13,14,25,27,29,36,50,52,56,57,70,73,74]
theorem ok341 : bound v341 10 := leaf _ [[3],[14,25],[27,73],[29],[12,36],[13,70],[50,56,74],[52,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v342 : List Nat := [1,3,6,7,8,10,12,13,14,21,22,24,25,27,29,35,36,50,52,56,57,60,63,70,73,74,75,77,79,83]
theorem ok342 : bound v342 11 := by
  apply branch v342 [83] v340 10 (by decide +kernel) ok340
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v341 _ (by decide +kernel) ok341

def v343 : List Nat := [1,2,6,7,9,10,13,14,22,24,25,27,28,31,33,34,35,36,70,74,75,77,79,83,86]
theorem ok343 : bound v343 11 := leaf _ [[1,22,83],[9,74],[34,35],[24,31],[10,86],[2,25],[7,13],[28,33],[36,75],[70,79],[6,14,27,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v344 : List Nat := [1,2,6,7,9,10,13,14,22,24,31,33,34,35,36,75,77,79,83,86]
theorem ok344 : bound v344 10 := leaf _ [[2],[1,22,83],[9,10,34],[24,31],[13,86],[6,75],[36,79],[14,77],[7,33,35]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v345 : List Nat := [1,10,13,14,22,24,31,33,34,35,36,70,74,75,77,79,83,86]
theorem ok345 : bound v345 10 := leaf _ [[74],[10,33],[34,35],[1,22,83],[24,31],[13,86],[36,75],[70,79],[14,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v346 : List Nat := [1,2,6,7,9,10,13,14,22,24,25,27,28,31,33,34,35,36,37,70,73,74,75,77,79,83,86]
theorem ok346 : bound v346 11 := by
  apply branch v346 [37,73] v343 10 (by decide +kernel) ok343
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v344 _ (by decide +kernel) ok344
  · exact trim _ v345 _ (by decide +kernel) ok345

def v347 : List Nat := [1,2,6,7,9,22,24,31,34,36,37,70,74,75,77,79,86]
theorem ok347 : bound v347 10 := leaf _ [[9,34],[1,22],[7,24],[31],[86],[2,70],[37,74],[6,75],[36,77],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v348 : List Nat := [1,6,7,9,10,13,24,25,27,28,31,34,35,36,70,74,75,79,83,86]
theorem ok348 : bound v348 10 := leaf _ [[25],[1,24,83],[9,74],[10,86],[28,31],[34,35],[7,13],[36,75],[70,79],[6,27]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v349 : List Nat := [1,2,6,7,8,9,10,13,14,22,24,25,27,28,29,31,33,34,35,36,37,70,73,74,75,77,79,83,86]
theorem ok349 : bound v349 11 := by
  apply branch v349 [8,29] v346 10 (by decide +kernel) ok346
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v347 _ (by decide +kernel) ok347
  · exact trim _ v348 _ (by decide +kernel) ok348

def v350 : List Nat := [2,6,7,9,13,14,24,33,34,36,37,75,79,83,86]
theorem ok350 : bound v350 10 := leaf _ [[2],[37],[9,34],[6,33],[7,14],[13,24,86],[36,75],[79,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v351 : List Nat := [1,2,10,13,14,22,24,25,27,28,29,35,36,37,70,73,74,75,77,79,86]
theorem ok351 : bound v351 10 := leaf _ [[35],[1,22],[24,27],[2,28,74],[25,37,73],[14,29,77],[10,86],[13,36,75],[70,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v352 : List Nat := [1,2,6,7,8,9,10,13,14,22,24,25,27,28,29,31,33,34,35,36,37,70,73,74,75,77,79,82,83,85,86]
theorem ok352 : bound v352 11 := by
  apply branch v352 [82,85] v349 10 (by decide +kernel) ok349
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v350 _ (by decide +kernel) ok350
  · exact trim _ v351 _ (by decide +kernel) ok351

def v353 : List Nat := [1,2,3,6,7,8,9,10,12,13,14,21,22,24,25,27,28,29,31,33,34,35,36,37,46,48,49,50,52,54,56,57,59,60,63,64,70,72,73,74,75,77,79,82,83,85,86,89]
theorem ok353 : bound v353 12 := by
  apply branch v353 [48,54,72,89] v324 11 (by decide +kernel) ok324
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact trim _ v325 _ (by decide +kernel) ok325
  · exact trim _ v331 _ (by decide +kernel) ok331
  · exact trim _ v342 _ (by decide +kernel) ok342
  · exact trim _ v352 _ (by decide +kernel) ok352

def v354 : List Nat := [1,2,4,5,6,8,9,21,22,23,25,27,30,31,33,35,36,37,50,56,60,63,64,70,82,83,85,95,97,100,104]
theorem ok354 : bound v354 12 := leaf _ [[100],[4,36],[9,70],[2,25,63],[1,21,50],[30,35,104],[23,27,37],[22,97],[31,60,82],[5,64,83,85],[6,33],[8,56,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v355 : List Nat := [1,2,5,6,8,9,21,22,25,27,30,31,33,50,56,70,82,83,95,97,100,104]
theorem ok355 : bound v355 11 := leaf _ [[100],[9,30],[2,70],[1,21,50],[22,31,82],[8,25,33],[27,104],[56,95],[5,83],[6,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v356 : List Nat := [1,4,5,6,8,21,22,23,25,27,30,31,33,35,36,70,83,85,95,97,100,104]
theorem ok356 : bound v356 11 := leaf _ [[70],[100],[1,21,83],[4,35],[30,85],[6,97],[5,36],[22,31,104],[23,27],[8,95],[25,33]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v357 : List Nat := [1,2,4,5,6,8,9,21,22,23,25,27,30,31,33,35,36,37,50,55,56,60,63,64,70,74,82,83,85,95,97,100,104]
theorem ok357 : bound v357 12 := by
  apply branch v357 [55,74] v354 11 (by decide +kernel) ok354
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v355 _ (by decide +kernel) ok355
  · exact trim _ v356 _ (by decide +kernel) ok356

def v358 : List Nat := [1,4,21,22,23,30,31,33,35,36,50,55,56,60,63,70,74,83,85,95,97,100,104]
theorem ok358 : bound v358 11 := leaf _ [[70],[100],[33,60],[50,56,74],[1,21,83],[30,85],[55,63],[4,36],[22,95],[23,97],[31,35,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v359 : List Nat := [1,2,4,5,6,8,9,21,22,23,25,27,30,31,33,35,36,37,50,55,56,60,63,64,70,73,74,82,83,85,95,97,100,104]
theorem ok359 : bound v359 12 := by
  apply branch v359 [73] v357 11 (by decide +kernel) ok357
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v358 _ (by decide +kernel) ok358

def v360 : List Nat := [1,2,4,6,8,9,22,23,25,27,31,33,50,60,63,70,73,74,82,83,85,100,104]
theorem ok360 : bound v360 11 := leaf _ [[4],[100],[2,70],[1,50],[23,27,104],[22,25,82],[63,74],[6,73],[8,33,60],[9,31,83,85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v361 : List Nat := [1,2,4,5,6,8,9,21,22,23,25,27,30,31,33,35,36,37,50,55,56,60,63,64,70,73,74,82,83,85,88,95,97,100,104]
theorem ok361 : bound v361 12 := by
  apply branch v361 [88] v359 11 (by decide +kernel) ok359
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v360 _ (by decide +kernel) ok360

def v362 : List Nat := [2,4,5,6,8,22,23,25,27,30,33,35,36,37,50,55,60,63,64,97,100,104]
theorem ok362 : bound v362 11 := leaf _ [[50],[100],[22,97],[4,35,55],[6,27,33,60],[8,25],[2,63],[5,36],[23,37,104],[30,64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v363 : List Nat := [1,2,4,6,8,9,22,23,25,27,31,33,35,36,70,74,82,83,85,88,95,97,100,104]
theorem ok363 : bound v363 11 := leaf _ [[100],[2,70],[9,74],[1,23,83],[4,36],[35,88],[8,82,95],[6,97],[31,85],[22,25,104],[27,33]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v364 : List Nat := [1,2,6,8,9,22,31,33,35,36,82,83,85,95,97,100]
theorem ok364 : bound v364 10 := leaf _ [[2],[36],[100],[1,22,82],[8,83,95],[6,97],[9,31,35],[33,85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v365 : List Nat := [1,4,22,23,31,33,35,36,70,74,83,85,88,95,97,100,104]
theorem ok365 : bound v365 10 := leaf _ [[70],[74],[100],[1,22,83],[31,85],[33,35,104],[4,36],[23,95],[88,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v366 : List Nat := [1,2,4,6,8,9,22,23,25,27,31,33,35,36,37,70,73,74,82,83,85,88,95,97,100,104]
theorem ok366 : bound v366 11 := by
  apply branch v366 [37,73] v363 10 (by decide +kernel) ok363
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v364 _ (by decide +kernel) ok364
  · exact trim _ v365 _ (by decide +kernel) ok365

def v367 : List Nat := [1,2,4,5,6,8,9,21,22,23,25,27,30,31,33,35,36,37,50,54,55,56,60,63,64,70,73,74,82,83,85,88,89,95,97,100,104]
theorem ok367 : bound v367 12 := by
  apply branch v367 [54,89] v361 11 (by decide +kernel) ok361
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v362 _ (by decide +kernel) ok362
  · exact trim _ v366 _ (by decide +kernel) ok366

def v368 : List Nat := [1,2,5,6,8,9,21,22,25,27,30,31,33,36,37,50,54,55,56,63,64,95,97,100,104]
theorem ok368 : bound v368 11 := leaf _ [[100],[1,22],[2,25,63],[36,55],[9,30],[21,31,50],[54,56,95],[6,97],[8,27,33],[37,104],[5,64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v369 : List Nat := [2,4,21,22,23,25,27,35,36,37,50,54,60,63,64,70,74,85,88,89,97,100,104]
theorem ok369 : bound v369 11 := leaf _ [[100],[50,74],[64,85],[2,70],[21,54,88],[60,89],[4,35],[23,36,104],[22,97],[25,37,63],[27]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v370 : List Nat := [1,2,4,5,6,8,9,21,22,23,25,27,30,31,33,35,36,37,50,54,55,56,59,60,63,64,70,73,74,82,83,85,88,89,95,97,100,104,110]
theorem ok370 : bound v370 12 := by
  apply branch v370 [59,110] v367 11 (by decide +kernel) ok367
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v368 _ (by decide +kernel) ok368
  · exact trim _ v369 _ (by decide +kernel) ok369

def v371 : List Nat := [1,4,5,6,9,21,23,25,27,35,36,55,56,59,60,64,83,85,88,89,95,97,100,110]
theorem ok371 : bound v371 11 := leaf _ [[25],[100],[1,21,83],[4,36,55],[23,56,95],[59,60,89],[5,110],[6,27],[9,35],[64,85],[88,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v372 : List Nat := [2,4,6,8,9,50,54,56,59,60,63,64,70,74,82,83,85,88,89,97,100,104,110]
theorem ok372 : bound v372 11 := leaf _ [[100],[104],[4,59],[50,56,89],[54,88],[9,70],[2,60,74],[63,82],[64,97],[6,83,85],[8,110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v373 : List Nat := [1,2,4,5,6,8,9,21,22,23,25,27,28,30,31,33,35,36,37,50,54,55,56,59,60,63,64,70,73,74,82,83,85,88,89,95,97,100,104,110,114]
theorem ok373 : bound v373 12 := by
  apply branch v373 [28,114] v370 11 (by decide +kernel) ok370
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v371 _ (by decide +kernel) ok371
  · exact trim _ v372 _ (by decide +kernel) ok372

def v374 : List Nat := [2,3,4,6,8,9,10,11,13,21,22,23,25,27,28,35,36,37,50,52,56,57,59,60,63,64,70,72,74,75,82,114]
theorem ok374 : bound v374 12 := leaf _ [[3],[9,21,50],[4,37],[2,25,63],[11,28,72],[10,36],[22,27,114],[6,35,56],[8,13,60],[23,52,57],[59,74,82],[64,70,75]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v375 : List Nat := [2,3,4,11,13,25,27,28,36,37,50,52,56,57,70,72,74,82,114]
theorem ok375 : bound v375 11 := leaf _ [[3],[28,50,74],[4,56],[52,57],[13,36],[11,37,70],[2,72],[25,82],[27,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v376 : List Nat := [2,3,4,6,8,9,10,11,13,21,22,23,25,27,28,35,36,37,50,52,56,57,59,60,63,64,70,72,74,75,82,83,114]
theorem ok376 : bound v376 12 := by
  apply branch v376 [83] v374 11 (by decide +kernel) ok374
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v375 _ (by decide +kernel) ok375

def v377 : List Nat := [2,3,6,9,25,27,28,35,36,37,50,52,60,64,70,72,74,75,82,83,114]
theorem ok377 : bound v377 11 := leaf _ [[3],[36,75],[9,50,74],[28,52],[6,27,60],[35,83],[25,37,114],[2,64,70],[72,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v378 : List Nat := [2,3,4,6,8,9,10,11,13,21,22,23,25,27,28,35,36,37,50,52,56,57,59,60,63,64,70,72,74,75,82,83,96,114]
theorem ok378 : bound v378 12 := by
  apply branch v378 [96] v376 11 (by decide +kernel) ok376
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v377 _ (by decide +kernel) ok377

def v379 : List Nat := [3,4,8,9,11,13,50,52,56,57,59,63,64,72,74,75,83,96,114]
theorem ok379 : bound v379 11 := leaf _ [[3],[114],[9,50,56,74],[52,57],[4,59,75],[11,72],[13,64],[8,83],[63,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v380 : List Nat := [2,3,4,6,8,9,10,11,13,21,22,23,25,27,28,35,36,37,50,52,56,57,59,60,63,64,70,72,74,75,82,83,96,109,114]
theorem ok380 : bound v380 12 := by
  apply branch v380 [109] v378 11 (by decide +kernel) ok378
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v379 _ (by decide +kernel) ok379

def v381 : List Nat := [2,3,4,6,8,9,25,28,36,37,50,52,63,64,70,72,74,75,82,96,109,114]
theorem ok381 : bound v381 11 := leaf _ [[3],[6,75],[4,36],[8,96],[9,50,74],[28,52],[25,37,114],[2,63],[64,72,82],[70,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v382 : List Nat := [3,4,11,13,21,22,23,25,27,28,50,52,56,57,59,63,64,75,83,96,109,114]
theorem ok382 : bound v382 11 := leaf _ [[3],[21,50],[25,63],[11,22,96],[4,56],[23,52,57],[59,75,83],[13,28],[27,64],[109],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v383 : List Nat := [2,3,4,10,11,13,21,22,23,25,27,28,35,36,37,50,52,60,63,64,70,72,74,75,96,114]
theorem ok383 : bound v383 11 := leaf _ [[3],[21,50],[4,35],[2,25,63],[13,60],[37,64,72],[11,28,52,74],[10,70],[22,96],[23,27,75],[36,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v384 : List Nat := [2,3,4,6,7,8,9,10,11,13,21,22,23,25,27,28,35,36,37,50,52,56,57,59,60,63,64,70,72,74,75,82,83,96,106,109,110,114]
theorem ok384 : bound v384 12 := by
  apply branch v384 [7,106,110] v380 11 (by decide +kernel) ok380
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v381 _ (by decide +kernel) ok381
  · exact trim _ v382 _ (by decide +kernel) ok382
  · exact trim _ v383 _ (by decide +kernel) ok383

def v385 : List Nat := [2,3,4,10,11,13,21,23,25,27,35,37,56,57,59,60,64,72,74,75,82,83,106,114]
theorem ok385 : bound v385 11 := leaf _ [[3],[11,35],[13,21],[2,25],[23,27,37,114],[4,56],[10,57],[59,75,83],[60,74,82,106],[64,72]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v386 : List Nat := [3,4,11,13,56,57,59,64,72,74,75,83,106,114]
theorem ok386 : bound v386 10 := leaf _ [[3],[114],[11,72],[74,106],[4,56],[57],[13,64,75],[59,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v387 : List Nat := [2,3,4,10,11,13,21,23,25,27,35,37,60,64,72,74,75,114]
theorem ok387 : bound v387 10 := leaf _ [[3],[10],[4,35],[11,37,72],[2,25],[60,74],[13,21],[27,64,75],[23,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v388 : List Nat := [2,3,4,10,11,13,21,23,25,27,35,37,56,57,59,60,64,72,74,75,82,83,106,109,110,114]
theorem ok388 : bound v388 11 := by
  apply branch v388 [109,110] v385 10 (by decide +kernel) ok385
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v386 _ (by decide +kernel) ok386
  · exact trim _ v387 _ (by decide +kernel) ok387

def v389 : List Nat := [2,3,4,6,8,10,11,13,22,23,25,27,35,36,37,50,52,57,60,63,64,106,109,114]
theorem ok389 : bound v389 11 := leaf _ [[3],[50],[4,36],[13,64],[11,22,52],[10,57],[2,25,63],[8,27,60],[6,35,106],[23,37,109],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v390 : List Nat := [2,3,4,6,8,25,36,37,50,52,63,64,109,114]
theorem ok390 : bound v390 10 := leaf _ [[3],[50],[52],[6,109],[8,25],[2,63],[37,64],[4,36],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v391 : List Nat := [2,3,6,8,11,13,22,25,27,36,37,50,57,63,64,106,109,114]
theorem ok391 : bound v391 10 := leaf _ [[3],[50],[57],[13,64],[6,11],[8,25],[22,27,109],[2,63],[36,106],[37,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v392 : List Nat := [2,3,4,10,11,13,22,23,25,27,35,36,37,50,52,60,63,64,114]
theorem ok392 : bound v392 10 := leaf _ [[3],[50],[4,35],[10,36],[11,22,52],[13,23],[2,27,60],[37,64],[25,63],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v393 : List Nat := [2,3,4,6,7,8,10,11,13,22,23,25,27,35,36,37,50,52,57,59,60,63,64,106,109,110,114]
theorem ok393 : bound v393 11 := by
  apply branch v393 [7,59,110] v389 10 (by decide +kernel) ok389
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v390 _ (by decide +kernel) ok390
  · exact trim _ v391 _ (by decide +kernel) ok391
  · exact trim _ v392 _ (by decide +kernel) ok392

def v394 : List Nat := [2,3,6,7,25,27,35,36,37,50,52,60,64,106,109,110,114]
theorem ok394 : bound v394 10 := leaf _ [[3],[50],[52],[36,106],[2,27,64],[7,35],[6,109,110],[37,60],[25,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v395 : List Nat := [2,3,4,6,7,8,10,11,13,22,23,25,27,35,36,37,50,52,57,59,60,63,64,96,106,109,110,114]
theorem ok395 : bound v395 11 := by
  apply branch v395 [96] v393 10 (by decide +kernel) ok393
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v394 _ (by decide +kernel) ok394

def v396 : List Nat := [2,3,7,8,9,21,22,35,37,50,52,56,57,60,63,72,74,75,106,109,110,114]
theorem ok396 : bound v396 11 := leaf _ [[3],[75],[2,63,74],[9,21,50],[37,72,106],[22,114],[52,56],[8,35],[60,109],[7,57,110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v397 : List Nat := [2,3,4,6,7,8,9,10,11,12,13,21,22,23,25,27,28,35,36,37,50,52,54,56,57,59,60,63,64,70,72,74,75,77,82,83,96,106,109,110,114]
theorem ok397 : bound v397 12 := by
  apply branch v397 [12,54,77] v384 11 (by decide +kernel) ok384
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v388 _ (by decide +kernel) ok388
  · exact trim _ v395 _ (by decide +kernel) ok395
  · exact trim _ v396 _ (by decide +kernel) ok396

def v398 : List Nat := [2,3,10,11,13,25,28,35,36,37,50,52,54,57,59,70,72,74,82,83,96,106,109,110,114]
theorem ok398 : bound v398 11 := leaf _ [[3],[28,50,74],[13,36],[35,114],[2,25,109],[11,37,70],[10,52,57],[59,96],[54,83],[72,82,106],[110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v399 : List Nat := [3,10,11,13,25,28,35,36,50,52,54,57,59,70,72,74,83,96,106,110]
theorem ok399 : bound v399 10 := leaf _ [[3],[25],[28,50,74],[54,70],[13,36],[11,72],[10,52,57],[59,96],[35,83],[106,110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v400 : List Nat := [2,3,10,11,13,25,27,28,35,36,37,50,52,54,57,59,70,72,74,82,83,96,106,109,110,114]
theorem ok400 : bound v400 11 := by
  apply branch v400 [27] v398 10 (by decide +kernel) ok398
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v399 _ (by decide +kernel) ok399

def v401 : List Nat := [2,3,4,6,7,8,9,10,11,12,13,21,22,23,25,27,28,35,36,37,50,52,54,56,57,59,60,63,64,70,72,74,75,77,82,83,96,97,106,109,110,114]
theorem ok401 : bound v401 12 := by
  apply branch v401 [97] v397 11 (by decide +kernel) ok397
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v400 _ (by decide +kernel) ok400

def v402 : List Nat := [2,3,10,11,12,21,22,25,28,50,52,56,57,60,63,75,77,82,96,106,109,110,114]
theorem ok402 : bound v402 11 := leaf _ [[3],[75],[21,50],[22,25,114],[2,28,63],[11,52],[12,77,96],[10,56],[57,60],[82,106,110],[109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v403 : List Nat := [3,4,7,8,9,11,12,13,21,22,23,25,27,28,50,52,63,64,72,74,83,106,109]
theorem ok403 : bound v403 11 := leaf _ [[3],[4],[8,25],[7,106],[64,72],[23,83],[21,27,109],[9,12,50],[13,28,63],[11,22,52],[74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v404 : List Nat := [3,4,7,8,11,13,22,23,25,27,50,52,63,64,106,109]
theorem ok404 : bound v404 10 := leaf _ [[3],[4],[50],[13,64],[7,106],[8,11],[22,52],[23,27,109],[25,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v405 : List Nat := [3,4,7,8,9,11,12,13,21,22,23,25,27,28,50,52,54,63,64,72,74,83,106,109]
theorem ok405 : bound v405 11 := by
  apply branch v405 [54] v403 10 (by decide +kernel) ok403
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v404 _ (by decide +kernel) ok404

def v406 : List Nat := [3,4,7,8,9,11,12,13,50,52,54,63,64,72,74,83,109]
theorem ok406 : bound v406 10 := leaf _ [[3],[4],[109],[9,12,50],[7,11],[8,13],[52,74],[63,83],[54,72],[64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v407 : List Nat := [3,4,11,12,13,50,52,54,63,64,83,109]
theorem ok407 : bound v407 9 := leaf _ [[3],[4],[109],[12,50],[54,83],[13,64],[11,52],[63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v408 : List Nat := [3,4,7,8,9,11,12,13,50,52,54,63,64,72,74,83,106,109]
theorem ok408 : bound v408 10 := by
  apply branch v408 [106] v406 9 (by decide +kernel) ok406
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v407 _ (by decide +kernel) ok407

def v409 : List Nat := [3,4,7,8,9,11,12,13,21,22,23,25,27,28,50,52,54,63,64,72,74,83,106,109,114]
theorem ok409 : bound v409 11 := by
  apply branch v409 [114] v405 10 (by decide +kernel) ok405
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v408 _ (by decide +kernel) ok408

def v410 : List Nat := [2,3,4,6,7,8,9,10,11,12,13,21,22,23,25,27,28,35,36,37,50,52,54,56,57,59,60,63,64,70,72,74,75,76,77,82,83,96,97,106,108,109,110,114]
theorem ok410 : bound v410 12 := by
  apply branch v410 [76,108] v401 11 (by decide +kernel) ok401
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v402 _ (by decide +kernel) ok402
  · exact trim _ v409 _ (by decide +kernel) ok409

def v411 : List Nat := [2,3,7,8,9,10,11,12,21,22,25,28,35,37,72,75,76,77,82,96,106,109,110,114]
theorem ok411 : bound v411 11 := leaf _ [[3],[75],[2,25,109],[7,21],[9,106,110],[8,35,76],[22,28,114],[12,77,96],[10,82],[11,37,72]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v412 : List Nat := [3,7,8,10,12,21,22,25,35,72,75,77,96,109,110,114]
theorem ok412 : bound v412 10 := leaf _ [[3],[72],[75],[7,110],[8,35],[12,22,96],[10,77],[21,109],[25,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v413 : List Nat := [2,3,7,8,9,10,11,12,21,22,25,28,35,37,72,74,75,76,77,82,96,106,109,110,114]
theorem ok413 : bound v413 11 := by
  apply branch v413 [74] v411 10 (by decide +kernel) ok411
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v412 _ (by decide +kernel) ok412

def v414 : List Nat := [2,3,4,6,7,8,9,10,11,12,13,21,22,23,25,27,28,35,36,37,50,52,54,56,57,59,60,63,64,70,72,74,75,76,77,79,82,83,96,97,106,108,109,110,114]
theorem ok414 : bound v414 12 := by
  apply branch v414 [79] v410 11 (by decide +kernel) ok410
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v413 _ (by decide +kernel) ok413

def v415 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,39,45,46,48,49,50,52,54,55,56,57,59,60,63,64,70,72,73,74,75,76,77,79,82,83,85,86,88,89,95,96,97,100,101,104,105,106,108,109,110,112,114]
theorem ok415 : bound v415 13 := by
  apply branch v415 [39,101,112] v284 12 (by decide +kernel) ok284
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v353 _ (by decide +kernel) ok353
  · exact trim _ v373 _ (by decide +kernel) ok373
  · exact trim _ v414 _ (by decide +kernel) ok414

def v416 : List Nat := [1,3,4,6,7,8,9,10,11,12,25,29,31,33,35,39,45,48,56,60,64,70,73,75,76,85,88,95]
theorem ok416 : bound v416 12 := leaf _ [[1],[8,25,33],[29,73],[3,45],[11,39],[4,56,95],[6,60],[64,70,75],[12,48],[35,76,88],[7,10],[9,31,85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v417 : List Nat := [1,3,4,10,11,12,31,33,35,39,56,60,64,73,75,76,85,88,95]
theorem ok417 : bound v417 11 := leaf _ [[1],[10,31],[33,60],[3,85],[12,88,95],[4,35,56],[64,75],[11,39],[73,76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v418 : List Nat := [1,3,4,6,7,9,25,29,35,39,45,48,56,60,64,75,76,85,88,95]
theorem ok418 : bound v418 11 := leaf _ [[1],[25],[29,95],[3,48],[39,45],[4,75],[64,85],[35,56,88],[6,60],[7,76],[9]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v419 : List Nat := [1,3,4,6,7,8,9,31,33,35,39,45,48,56,60,64,70,73,75,76,85,88]
theorem ok419 : bound v419 11 := leaf _ [[1],[39,45],[4,75],[48,70],[3,88],[64,85],[9,31,35],[6,33,60],[7,56],[8,73,76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v420 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,35,39,45,48,56,60,63,64,70,73,75,76,85,88,95]
theorem ok420 : bound v420 12 := by
  apply branch v420 [14,28,63] v416 11 (by decide +kernel) ok416
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v417 _ (by decide +kernel) ok417
  · exact trim _ v418 _ (by decide +kernel) ok418
  · exact trim _ v419 _ (by decide +kernel) ok419

def v421 : List Nat := [1,3,6,8,9,11,12,14,25,28,29,39,56,63,64,70,73,75,76,95]
theorem ok421 : bound v421 11 := leaf _ [[1],[3],[11,39],[6,75],[9,56],[64,70,76],[8,12,28],[25,73],[14,29,63],[95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v422 : List Nat := [1,4,6,8,9,10,12,14,25,28,31,33,35,48,56,60,63,64,70,73,75,85,88,95]
theorem ok422 : bound v422 11 := leaf _ [[1],[4,75],[64,70],[12,88,95],[10,28,63],[8,14,25],[9,73],[31,48],[6,33,35],[56,60],[85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v423 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,35,39,45,48,56,57,60,63,64,70,73,75,76,85,88,95,100]
theorem ok423 : bound v423 12 := by
  apply branch v423 [57,100] v420 11 (by decide +kernel) ok420
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v421 _ (by decide +kernel) ok421
  · exact trim _ v422 _ (by decide +kernel) ok422

def v424 : List Nat := [1,3,4,11,12,14,25,28,31,33,45,48,56,57,63,64,75,76,88,95]
theorem ok424 : bound v424 11 := leaf _ [[1],[11,48],[25,33],[3,31],[14,45],[12,28,63],[4,57],[56,88,95],[64,75],[76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v425 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,35,39,45,48,56,57,60,63,64,70,73,75,76,85,88,95,100,106]
theorem ok425 : bound v425 12 := by
  apply branch v425 [106] v423 11 (by decide +kernel) ok423
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v424 _ (by decide +kernel) ok424

def v426 : List Nat := [1,3,6,7,8,9,25,28,29,31,33,35,39,56,57,60,63,64,70,73,85,95,100]
theorem ok426 : bound v426 11 := leaf _ [[1],[39,95],[25,63],[64,70],[3,100],[8,29,33],[28,31],[6,73],[9,35,56],[7,57,60],[85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v427 : List Nat := [1,4,7,8,9,10,11,12,25,28,29,31,35,39,45,48,56,60,63,64,95,100,106]
theorem ok427 : bound v427 11 := leaf _ [[1],[64],[8,25],[4,35,56],[29,63,95],[7,12],[11,28],[10,31,48],[9,60,106],[39,45,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v428 : List Nat := [1,3,7,8,9,31,33,35,39,45,48,56,57,60,63,73,75,76,85,100,106]
theorem ok428 : bound v428 11 := leaf _ [[1],[63],[75],[39,45,100],[3,31,48],[7,33,35,57],[8,73,76],[9,56,60],[85,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v429 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,35,36,39,45,48,49,56,57,60,63,64,70,73,75,76,77,85,88,95,100,106]
theorem ok429 : bound v429 12 := by
  apply branch v429 [36,49,77] v425 11 (by decide +kernel) ok425
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v426 _ (by decide +kernel) ok426
  · exact trim _ v427 _ (by decide +kernel) ok427
  · exact trim _ v428 _ (by decide +kernel) ok428

def v430 : List Nat := [1,3,4,8,9,11,12,14,25,28,31,33,45,48,49,63,64,73,88,106]
theorem ok430 : bound v430 11 := leaf _ [[1],[4],[64,73],[8,106],[25,33],[3,45],[14,49],[12,88],[9,11],[31,48],[28,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v431 : List Nat := [1,3,4,8,9,25,28,31,48,49,63,64,88]
theorem ok431 : bound v431 10 := leaf _ [[1],[4],[9,31],[3,48],[49,88],[64],[8,25],[28,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v432 : List Nat := [1,4,8,9,12,14,25,28,31,33,48,49,63,64,73,88]
theorem ok432 : bound v432 10 := leaf _ [[1],[4],[64,73],[12,88],[14,49],[9,31],[33,48],[8,25],[28,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v433 : List Nat := [1,3,4,7,8,9,11,12,14,25,28,31,33,45,48,49,63,64,73,88,100,106]
theorem ok433 : bound v433 11 := by
  apply branch v433 [7,100] v430 10 (by decide +kernel) ok430
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v431 _ (by decide +kernel) ok431
  · exact trim _ v432 _ (by decide +kernel) ok432

def v434 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,35,36,39,45,48,49,56,57,60,63,64,70,73,75,76,77,85,88,95,100,106,108]
theorem ok434 : bound v434 12 := by
  apply branch v434 [108] v429 11 (by decide +kernel) ok429
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v433 _ (by decide +kernel) ok433

def v435 : List Nat := [1,4,6,7,8,11,12,14,25,29,31,33,36,39,45,49,56,63,64,70,75,76,77,88]
theorem ok435 : bound v435 11 := leaf _ [[1],[31],[8,25,33],[14,29,63],[4,56],[7,11],[39,45],[6,12,77],[36,49,75,88],[64,70,76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v436 : List Nat := [1,4,12,14,31,33,36,39,56,63,70,75,77,88]
theorem ok436 : bound v436 10 := leaf _ [[1],[31],[33],[4,39],[56,88],[12,63],[36,75],[14,70,77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v437 : List Nat := [1,4,6,7,8,11,12,14,25,29,31,33,36,39,45,49,56,63,64,70,73,75,76,77,88]
theorem ok437 : bound v437 11 := by
  apply branch v437 [73] v435 10 (by decide +kernel) ok435
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v436 _ (by decide +kernel) ok436

def v438 : List Nat := [1,4,6,8,9,25,28,31,33,35,36,56,60,63,64,70,73,85,88,95,100]
theorem ok438 : bound v438 11 := leaf _ [[1],[100],[4,36],[25,63],[9,70],[64,73],[28,31],[35,56,88],[8,95],[6,33,60],[85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v439 : List Nat := [1,3,4,7,8,9,11,12,14,45,48,49,56,57,63,64,73,75,76,77,88,95,100,106,108]
theorem ok439 : bound v439 11 := leaf _ [[1],[11,63],[3,48],[64,73,76],[4,75],[14,49,77],[57,108],[12,88,95],[8,45],[9,56],[7,100,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v440 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,34,35,36,39,45,48,49,56,57,60,63,64,70,73,75,76,77,85,88,95,100,101,106,108,109]
theorem ok440 : bound v440 12 := by
  apply branch v440 [34,101,109] v434 11 (by decide +kernel) ok434
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v437 _ (by decide +kernel) ok437
  · exact trim _ v438 _ (by decide +kernel) ok438
  · exact trim _ v439 _ (by decide +kernel) ok439

def v441 : List Nat := [1,3,6,7,9,25,28,31,33,35,36,45,48,49,60,64,70,73,75,76,85,95,106,109]
theorem ok441 : bound v441 11 := leaf _ [[1],[95],[25,73],[28,31,109],[64,85],[3,33,45],[6,48],[7,60,106],[9,35,76],[36,49,75],[70]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v442 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,34,35,36,39,45,48,49,56,57,60,63,64,70,73,75,76,77,85,88,95,96,100,101,106,108,109]
theorem ok442 : bound v442 12 := by
  apply branch v442 [96] v440 11 (by decide +kernel) ok440
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v441 _ (by decide +kernel) ok441

def v443 : List Nat := [1,3,6,8,9,11,12,14,25,28,29,31,33,34,36,45,48,56,63,64,95,100,109]
theorem ok443 : bound v443 11 := leaf _ [[1],[64],[6,56],[14,25,63],[34,95],[29,100],[3,31,48],[36,109],[9,11],[8,12,28],[33,45]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v444 : List Nat := [1,8,9,11,12,25,28,29,31,34,45,48,56,63,64,95,100,109]
theorem ok444 : bound v444 10 := leaf _ [[1],[64],[8,25],[9,45],[56,95],[12,48],[28,31,109],[34,100],[11,63],[29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v445 : List Nat := [1,3,6,8,9,11,12,14,25,28,29,36,56,63,64,95,109]
theorem ok445 : bound v445 10 := leaf _ [[1],[3],[64],[9,11],[12,36],[6,14],[8,56,95],[25,63],[28,109],[29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v446 : List Nat := [1,6,8,9,25,28,31,33,36,56,63,64,95,100]
theorem ok446 : bound v446 10 := leaf _ [[1],[36],[64],[100],[6,33],[9,31],[8,25],[28,63],[56,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v447 : List Nat := [1,3,6,8,9,11,12,14,25,28,29,31,33,34,36,45,48,49,56,57,63,64,95,100,101,109]
theorem ok447 : bound v447 11 := by
  apply branch v447 [49,57,101] v443 10 (by decide +kernel) ok443
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v444 _ (by decide +kernel) ok444
  · exact trim _ v445 _ (by decide +kernel) ok445
  · exact trim _ v446 _ (by decide +kernel) ok446

def v448 : List Nat := [1,3,6,8,9,12,14,25,28,29,31,33,34,36,48,49,56,57,63,64]
theorem ok448 : bound v448 10 := leaf _ [[1],[64],[6,56],[8,25,33],[14,29,63],[9,12],[28,31],[36,48],[3,34],[49,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v449 : List Nat := [1,3,11,12,14,25,28,31,33,45,48,49,56,57,63,64,95,109]
theorem ok449 : bound v449 10 := leaf _ [[1],[64],[56,95],[11,48],[12,28,63],[14,25],[31,109],[3,33,45],[49,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v450 : List Nat := [1,3,6,8,9,11,12,14,25,28,29,31,33,34,36,39,45,48,49,56,57,63,64,95,100,101,106,109]
theorem ok450 : bound v450 11 := by
  apply branch v450 [39,106] v447 10 (by decide +kernel) ok447
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v448 _ (by decide +kernel) ok448
  · exact trim _ v449 _ (by decide +kernel) ok449

def v451 : List Nat := [1,3,4,6,7,8,10,12,14,25,29,35,36,39,56,57,60,63,70,73,75,77,95,96,108,109]
theorem ok451 : bound v451 11 := leaf _ [[1],[3],[39,109],[14,25,63],[6,73],[4,36,75],[12,70,77],[8,29,95],[7,35,56],[57,60,108],[10,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v452 : List Nat := [1,4,6,7,8,9,25,28,29,31,33,35,36,39,45,48,60,63,70,73,75,76,77,88,95,106,109]
theorem ok452 : bound v452 11 := leaf _ [[1],[25,63],[6,75],[31,48],[4,35,76],[36,77,88],[39,95],[7,33,45],[9,60,106],[28,70,109],[8,29,73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v453 : List Nat := [1,4,6,7,8,25,29,31,33,36,39,45,63,70,73,75,76,77,88]
theorem ok453 : bound v453 10 := leaf _ [[1],[31],[25,63],[7,33,45],[8,29,73],[6,75],[70,76],[4,39],[36,77,88]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v454 : List Nat := [1,4,25,28,29,35,36,39,45,48,60,63,70,73,75,76,77,88,95]
theorem ok454 : bound v454 10 := leaf _ [[1],[60],[25,63],[28,73],[29,77,95],[36,48],[35,45],[70,75],[4,39,76],[88]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v455 : List Nat := [1,4,7,8,9,25,28,31,33,45,48,63,73,88,106,109]
theorem ok455 : bound v455 10 := leaf _ [[1],[4],[88],[25,63],[31,48],[28,33,109],[7,45,73],[8,106],[9]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v456 : List Nat := [1,4,6,7,8,9,25,28,29,31,33,34,35,36,39,45,48,60,63,70,73,75,76,77,85,88,95,106,108,109]
theorem ok456 : bound v456 11 := by
  apply branch v456 [34,85,108] v452 10 (by decide +kernel) ok452
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v453 _ (by decide +kernel) ok453
  · exact trim _ v454 _ (by decide +kernel) ok454
  · exact trim _ v455 _ (by decide +kernel) ok455

def v457 : List Nat := [1,6,7,9,25,28,31,33,35,36,45,48,60,73,75,76,85,95,106,109]
theorem ok457 : bound v457 10 := leaf _ [[1],[95],[6,75],[25,73],[28,31,109],[33,48],[36,45],[7,60,106],[9,85],[35,76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v458 : List Nat := [1,6,7,25,31,33,35,36,60,73,85,95]
theorem ok458 : bound v458 9 := leaf _ [[1],[36],[95],[25,33],[6,73],[7,35],[31,60],[85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v459 : List Nat := [1,6,7,9,25,28,31,33,35,36,45,48,60,70,73,75,76,85,95,106,109]
theorem ok459 : bound v459 10 := by
  apply branch v459 [70] v457 9 (by decide +kernel) ok457
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v458 _ (by decide +kernel) ok458

def v460 : List Nat := [1,4,6,7,8,9,25,28,29,31,33,34,35,36,39,45,48,60,63,70,73,75,76,77,85,88,95,96,106,108,109]
theorem ok460 : bound v460 11 := by
  apply branch v460 [96] v456 10 (by decide +kernel) ok456
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v459 _ (by decide +kernel) ok459

def v461 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,34,35,36,39,45,48,49,56,57,59,60,63,64,70,72,73,75,76,77,85,86,88,95,96,100,101,106,108,109]
theorem ok461 : bound v461 12 := by
  apply branch v461 [59,72,86] v442 11 (by decide +kernel) ok442
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v450 _ (by decide +kernel) ok450
  · exact trim _ v451 _ (by decide +kernel) ok451
  · exact trim _ v460 _ (by decide +kernel) ok460

def v462 : List Nat := [1,4,6,8,9,10,12,14,48,49,56,60,63,64,70,73,75,77,85,88,95,100,101,109]
theorem ok462 : bound v462 11 := leaf _ [[1],[100],[4,75],[10,63],[8,56,60],[12,77,88,95],[64,70],[9,14],[48,101],[6,49,73],[85,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v463 : List Nat := [1,6,8,9,12,14,48,49,56,63,64,95,100,101,109]
theorem ok463 : bound v463 10 := leaf _ [[1],[64],[100],[6,109],[14,49,101],[12,48],[9,56],[8,95],[63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v464 : List Nat := [1,4,8,9,12,14,48,49,63,64,73,88,100,109]
theorem ok464 : bound v464 10 := leaf _ [[1],[4],[100],[109],[12,63],[8,14],[9,73],[48],[49,88],[64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v465 : List Nat := [1,4,6,8,9,10,12,14,48,49,56,59,60,63,64,70,73,75,77,85,88,95,100,101,108,109]
theorem ok465 : bound v465 11 := by
  apply branch v465 [59,108] v462 10 (by decide +kernel) ok462
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v463 _ (by decide +kernel) ok463
  · exact trim _ v464 _ (by decide +kernel) ok464

def v466 : List Nat := [1,3,4,6,7,8,9,10,11,12,14,25,28,29,31,33,34,35,36,39,45,48,49,56,57,59,60,63,64,70,72,73,75,76,77,85,86,88,95,96,100,101,104,106,108,109]
theorem ok466 : bound v466 12 := by
  apply branch v466 [104] v461 11 (by decide +kernel) ok461
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v465 _ (by decide +kernel) ok465

def v467 : List Nat := [2,3,4,6,8,9,21,22,23,25,27,35,36,37,45,46,48,49,56,57,60,63,75,76,79,82,85,86,89,100,112,114]
theorem ok467 : bound v467 12 := leaf _ [[2,25,63],[22,86],[76,100],[3,45,89],[46,112],[6,48,79],[21,27,114],[4,37],[23,36,75],[49,57,85],[9,35,56],[8,60,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v468 : List Nat := [2,3,6,8,9,21,22,25,27,36,37,45,46,48,49,56,57,63,100,112,114]
theorem ok468 : bound v468 11 := leaf _ [[2,25,63],[22,27,114],[37,45],[8,21],[9,56],[6,46],[36,48],[3,49],[57,100],[112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v469 : List Nat := [2,3,8,9,21,22,35,37,45,46,48,56,57,60,63,75,76,79,85,86,89,100,112,114]
theorem ok469 : bound v469 11 := leaf _ [[75],[2,60],[22,86],[21,114],[37,45],[46,63,79],[3,85],[8,35,56],[9,76],[57,100],[48,89,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v470 : List Nat := [2,3,4,6,8,9,21,22,23,25,27,35,36,37,45,46,48,49,56,57,59,60,63,75,76,77,79,82,85,86,89,100,112,114]
theorem ok470 : bound v470 12 := by
  apply branch v470 [59,77] v467 11 (by decide +kernel) ok467
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v468 _ (by decide +kernel) ok468
  · exact trim _ v469 _ (by decide +kernel) ok469

def v471 : List Nat := [2,3,6,9,25,27,35,36,37,45,46,48,49,60,75,76,79,82,85,86,89,112,114]
theorem ok471 : bound v471 11 := leaf _ [[2,25],[3,49,86],[36,75],[35,114],[82,85],[9,45],[27,37,60],[6,76],[46,79],[48,89,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v472 : List Nat := [2,3,4,6,8,9,21,22,23,25,27,35,36,37,45,46,48,49,56,57,59,60,63,75,76,77,79,82,85,86,89,96,100,112,114]
theorem ok472 : bound v472 12 := by
  apply branch v472 [96] v470 11 (by decide +kernel) ok470
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v471 _ (by decide +kernel) ok471

def v473 : List Nat := [3,4,6,8,9,21,22,23,25,35,36,45,48,49,56,57,59,60,63,96,100,112,114]
theorem ok473 : bound v473 11 := leaf _ [[25,63],[22,96],[3,48],[45,57,100],[49,112],[4,36],[59,60],[6,21],[8,35,56],[9],[23,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v474 : List Nat := [2,4,6,8,9,22,23,25,27,45,46,48,60,63,82,85,86,89,100,114]
theorem ok474 : bound v474 11 := leaf _ [[4],[6,48],[45,100],[22,86],[23,27,114],[9,60],[2,25,63],[46,89],[8,82,85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v475 : List Nat := [2,3,25,27,35,36,37,45,46,48,49,57,59,82,85,86,89,96,100,112,114]
theorem ok475 : bound v475 11 := leaf _ [[2,25],[37,45],[27,46],[35,114],[36,48],[49,82,85],[3,89],[59,86],[100,112],[57,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v476 : List Nat := [2,3,4,6,8,9,21,22,23,25,27,35,36,37,45,46,48,49,56,57,59,60,63,64,75,76,77,79,82,85,86,88,89,96,97,100,112,114]
theorem ok476 : bound v476 12 := by
  apply branch v476 [64,88,97] v472 11 (by decide +kernel) ok472
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v473 _ (by decide +kernel) ok473
  · exact trim _ v474 _ (by decide +kernel) ok474
  · exact trim _ v475 _ (by decide +kernel) ok475

def v477 : List Nat := [2,4,6,8,9,21,22,23,25,27,35,36,37,56,59,60,63,64,82,85,88,89,97,100,114]
theorem ok477 : bound v477 11 := leaf _ [[100],[4,36],[2,25,63],[22,97],[21,89],[23,35,114],[6,27,60],[9,56,85],[8,82],[59,88],[37,64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v478 : List Nat := [3,4,21,22,23,25,27,45,48,49,56,57,59,63,64,75,76,77,79,86,88,89,96,97,112,114]
theorem ok478 : bound v478 11 := leaf _ [[25,63],[21,27,114],[22,86],[3,45,89],[48,112],[49,75,88],[4,57,79],[23,56,96],[59,76],[64,77,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v479 : List Nat := [2,3,4,6,8,9,21,22,23,25,27,35,36,37,45,46,48,49,56,57,59,60,63,64,75,76,77,79,82,85,86,88,89,96,97,100,101,106,112,114]
theorem ok479 : bound v479 12 := by
  apply branch v479 [101,106] v476 11 (by decide +kernel) ok476
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v477 _ (by decide +kernel) ok477
  · exact trim _ v478 _ (by decide +kernel) ok478

def v480 : List Nat := [3,4,6,9,21,25,27,36,45,48,56,57,60,64,75,76,79,85,86,88,89,96,97,100,106,112]
theorem ok480 : bound v480 11 := leaf _ [[25],[21,88,96],[3,85],[56,86],[48,89,112],[76,100],[4,57,79],[36,45],[27,64,75],[6,60,97],[9,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v481 : List Nat := [4,9,21,25,27,45,48,56,60,64,96,97,100,106]
theorem ok481 : bound v481 10 := leaf _ [[25],[48],[9,45],[27,64],[21,96],[100,106],[4,56,97],[60]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v482 : List Nat := [4,6,9,21,25,27,36,56,60,64,85,88,89,97,100]
theorem ok482 : bound v482 10 := leaf _ [[25],[100],[4,36],[21,88,97],[27,64],[56,60,89],[6,85],[9]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v483 : List Nat := [3,4,6,9,21,25,27,36,45,48,49,56,57,60,64,75,76,79,85,86,88,89,96,97,100,101,106,112]
theorem ok483 : bound v483 11 := by
  apply branch v483 [49,101] v480 10 (by decide +kernel) ok480
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v481 _ (by decide +kernel) ok481
  · exact trim _ v482 _ (by decide +kernel) ok482

def v484 : List Nat := [3,4,6,9,21,25,45,48,49,60,64,85,88,89,100,101,106,112]
theorem ok484 : bound v484 10 := leaf _ [[4],[25],[64,85],[9,21],[60,89],[3,49,88],[6,45],[48,101,112],[100,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v485 : List Nat := [3,21,25,27,36,48,49,60,64,75,79,85,86,89,96,97,100,101,112]
theorem ok485 : bound v485 10 := leaf _ [[25],[21,96],[3,86,100],[64,85],[27,75],[60,79,97],[36,48],[49,89,112],[101]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v486 : List Nat := [3,6,9,21,25,27,36,45,48,49,56,57,64,97,100,101,106,112]
theorem ok486 : bound v486 10 := leaf _ [[25],[27,64],[6,21,97],[9,56],[36,106],[3,48,101],[49,57],[45,100,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v487 : List Nat := [3,4,6,9,21,23,25,27,35,36,45,48,49,56,57,59,60,64,75,76,79,85,86,88,89,96,97,100,101,106,112]
theorem ok487 : bound v487 11 := by
  apply branch v487 [23,35,59] v483 10 (by decide +kernel) ok483
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v484 _ (by decide +kernel) ok484
  · exact trim _ v485 _ (by decide +kernel) ok485
  · exact trim _ v486 _ (by decide +kernel) ok486

def v488 : List Nat := [3,4,8,9,45,48,49,56,57,59,63,75,76,77,79,86,88,89,96,100,106,112,114]
theorem ok488 : bound v488 11 := leaf _ [[114],[63,79],[8,106],[9,45],[3,48,89],[56,86],[100,112],[4,57,96],[49,75,88],[59,76],[77]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v489 : List Nat := [3,4,8,9,45,48,49,56,57,59,63,96,100,106,112,114]
theorem ok489 : bound v489 10 := leaf _ [[114],[63,96],[4,59],[8,56],[9,45],[100,106],[3,48],[49,57],[112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v490 : List Nat := [3,45,48,49,57,59,86,89,96,100,106,112,114]
theorem ok490 : bound v490 10 := leaf _ [[114],[100,106],[57,96],[59,86],[3,45,89],[48,112],[49]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v491 : List Nat := [3,4,8,9,45,48,49,56,57,59,63,64,75,76,77,79,86,88,89,96,97,100,106,112,114]
theorem ok491 : bound v491 11 := by
  apply branch v491 [64,97] v488 10 (by decide +kernel) ok488
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v489 _ (by decide +kernel) ok489
  · exact trim _ v490 _ (by decide +kernel) ok490

def v492 : List Nat := [2,3,4,6,8,9,21,22,23,25,27,28,35,36,37,45,46,48,49,56,57,59,60,63,64,75,76,77,79,82,85,86,88,89,96,97,100,101,106,109,112,114]
theorem ok492 : bound v492 12 := by
  apply branch v492 [28,109] v479 11 (by decide +kernel) ok479
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v487 _ (by decide +kernel) ok487
  · exact trim _ v491 _ (by decide +kernel) ok491

def v493 : List Nat := [2,3,4,6,8,9,25,36,37,46,48,49,63,64,75,77,79,86,88,89,96,112,114]
theorem ok493 : bound v493 11 := leaf _ [[9],[8,25],[2,63],[36,114],[4,37],[77,88,96],[64,75],[3,49,86],[6,46,79],[48,89,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v494 : List Nat := [3,4,6,9,25,36,48,49,64,75,79,86,88,89,96,112]
theorem ok494 : bound v494 10 := leaf _ [[9],[25],[4,96],[6,48,79],[36,49,75,88],[3,86],[64,89],[112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v495 : List Nat := [2,3,4,6,9,36,37,46,48,75,79,86,88,89,96,112,114]
theorem ok495 : bound v495 10 := leaf _ [[2],[9],[3,86],[4,96],[37,88],[36,114],[6,75],[46,79],[48,89,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v496 : List Nat := [3,4,8,9,48,49,63,64,75,77,79,86,88,89,96,112,114]
theorem ok496 : bound v496 10 := leaf _ [[9],[114],[8,96],[63,79],[4,75],[3,48,89],[64,86],[49,77,88],[112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v497 : List Nat := [2,3,4,6,8,9,25,28,36,37,46,48,49,63,64,75,77,79,82,86,88,89,96,109,112,114]
theorem ok497 : bound v497 11 := by
  apply branch v497 [28,82,109] v493 10 (by decide +kernel) ok493
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v494 _ (by decide +kernel) ok494
  · exact trim _ v495 _ (by decide +kernel) ok495
  · exact trim _ v496 _ (by decide +kernel) ok496

def v498 : List Nat := [2,3,4,25,27,28,36,37,45,46,48,56,57,82,86,88,89,96,97,100,101,106,109,112,114]
theorem ok498 : bound v498 11 := leaf _ [[4,56,97],[57,88,96],[3,86,100],[36,48],[45,89,112],[46,101,106],[2,25,109],[27,82],[28,37,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v499 : List Nat := [2,3,4,6,7,8,9,21,22,23,25,27,28,35,36,37,45,46,48,49,56,57,59,60,63,64,75,76,77,79,82,83,85,86,88,89,96,97,100,101,106,109,112,114]
theorem ok499 : bound v499 12 := by
  apply branch v499 [7,83] v492 11 (by decide +kernel) ok492
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v497 _ (by decide +kernel) ok497
  · exact trim _ v498 _ (by decide +kernel) ok498

def v500 : List Nat := [2,3,4,21,22,23,25,27,28,35,36,45,46,48,49,60,63,75,77,85,86,88,89,96,100,112,114]
theorem ok500 : bound v500 11 := leaf _ [[36,48],[4,35],[3,45,89],[2,27,60],[23,75],[21,85],[96,100],[25,46,63],[22,28,114],[49,77,88],[86,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v501 : List Nat := [2,3,21,22,35,36,46,48,49,75,77,85,86,89,96,100,112]
theorem ok501 : bound v501 10 := leaf _ [[2],[35],[22,86],[36,49,75],[77,96],[21,85],[3,100],[46,89,112],[48]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v502 : List Nat := [3,4,21,22,23,25,28,35,36,45,48,49,60,63,96,100,112,114]
theorem ok502 : bound v502 10 := leaf _ [[60],[21,96],[4,35],[23,36,114],[22,25],[28,63],[3,48],[49,112],[45,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v503 : List Nat := [2,3,21,22,25,28,45,46,48,60,63,75,77,85,86,89,96,112,114]
theorem ok503 : bound v503 10 := leaf _ [[75],[3,45,89],[48,112],[21,85],[22,86],[2,60],[63,96],[25,46],[28,77],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v504 : List Nat := [2,3,4,21,22,23,25,27,28,35,36,37,45,46,48,49,60,63,64,75,76,77,85,86,88,89,96,100,112,114]
theorem ok504 : bound v504 11 := by
  apply branch v504 [37,64,76] v500 10 (by decide +kernel) ok500
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v501 _ (by decide +kernel) ok501
  · exact trim _ v502 _ (by decide +kernel) ok502
  · exact trim _ v503 _ (by decide +kernel) ok503

def v505 : List Nat := [2,4,21,22,23,25,27,28,35,36,37,60,63,64,85,88,89,100,114]
theorem ok505 : bound v505 10 := leaf _ [[100],[21,85],[4,35],[36,88],[23,27,37,114],[22,25],[2,28,63],[60,89],[64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v506 : List Nat := [2,3,4,21,22,23,25,27,28,35,36,37,45,46,48,49,60,63,64,75,76,77,85,86,88,89,96,100,101,112,114]
theorem ok506 : bound v506 11 := by
  apply branch v506 [101] v504 10 (by decide +kernel) ok504
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v505 _ (by decide +kernel) ok505

def v507 : List Nat := [2,3,21,22,25,28,35,37,75,76,77,85,86,89,96,100,112,114]
theorem ok507 : bound v507 10 := leaf _ [[75],[2,25],[35,76],[28,37,114],[77,96],[22,86],[21,85],[3,89],[100,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v508 : List Nat := [2,3,25,27,28,35,36,37,45,46,48,49,85,86,89,96,100,101,112,114]
theorem ok508 : bound v508 10 := leaf _ [[35,45],[96,100],[2,25],[27,46],[28,37,114],[36,48],[3,49,85],[89,112],[86,101]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v509 : List Nat := [2,3,4,21,22,23,25,27,28,35,36,37,45,46,48,49,60,63,64,75,76,77,79,85,86,88,89,96,97,100,101,112,114]
theorem ok509 : bound v509 11 := by
  apply branch v509 [79,97] v506 10 (by decide +kernel) ok506
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v507 _ (by decide +kernel) ok507
  · exact trim _ v508 _ (by decide +kernel) ok508

def v510 : List Nat := [2,3,4,6,7,8,9,21,22,23,25,27,28,35,36,37,45,46,48,49,56,57,59,60,63,64,75,76,77,79,82,83,85,86,88,89,96,97,100,101,106,109,110,112,114]
theorem ok510 : bound v510 12 := by
  apply branch v510 [110] v499 11 (by decide +kernel) ok499
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v509 _ (by decide +kernel) ok509

def v511 : List Nat := [2,4,6,8,9,46,48,49,56,59,60,63,64,75,77,79,82,83,85,88,89,97,100,101,109,110,114]
theorem ok511 : bound v511 11 := leaf _ [[100],[114],[2,63],[48,89],[4,56,79,97],[9,60,83],[8,82,85],[59,110],[6,46,109],[64,75,88],[49,77,101]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v512 : List Nat := [2,3,4,6,7,8,9,21,22,23,25,27,28,35,36,37,45,46,48,49,56,57,59,60,63,64,75,76,77,79,82,83,85,86,88,89,96,97,100,101,104,106,109,110,112,114]
theorem ok512 : bound v512 12 := by
  apply branch v512 [104] v510 11 (by decide +kernel) ok510
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v511 _ (by decide +kernel) ok511

def v513 : List Nat := [3,4,7,8,9,21,22,23,25,27,28,45,48,49,63,64,83,88,89,100,106,109,114]
theorem ok513 : bound v513 11 := leaf _ [[4],[3,48,89],[49,83],[27,64],[21,88],[9,45],[25,63],[8,28],[7,100,106],[22,109],[23,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v514 : List Nat := [4,7,8,9,25,27,28,45,48,63,83,88,89,106,109,114]
theorem ok514 : bound v514 10 := leaf _ [[4],[88],[48,89],[7,45],[8,106],[9,27],[63,83],[25,109],[28,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v515 : List Nat := [4,8,9,48,49,63,64,83,88,89,100,109,114]
theorem ok515 : bound v515 10 := leaf _ [[4],[100],[109],[114],[8,83],[9],[48,89],[63],[49,88],[64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v516 : List Nat := [3,4,7,8,9,21,22,23,25,27,28,63,64,83,106,109,114]
theorem ok516 : bound v516 10 := leaf _ [[3],[4],[27,64],[9,106],[25,63],[8,28],[21,109],[22,114],[7,23,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v517 : List Nat := [3,4,7,8,9,21,22,23,25,27,28,45,48,49,63,64,83,86,88,89,100,104,106,109,112,114]
theorem ok517 : bound v517 11 := by
  apply branch v517 [86,104,112] v513 10 (by decide +kernel) ok513
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v514 _ (by decide +kernel) ok514
  · exact trim _ v515 _ (by decide +kernel) ok515
  · exact trim _ v516 _ (by decide +kernel) ok516

def v518 : List Nat := [2,3,4,6,7,8,9,21,22,23,25,27,28,35,36,37,45,46,48,49,56,57,59,60,63,64,75,76,77,79,82,83,85,86,88,89,96,97,100,101,104,106,108,109,110,112,114]
theorem ok518 : bound v518 12 := by
  apply branch v518 [108] v512 11 (by decide +kernel) ok512
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v517 _ (by decide +kernel) ok517

def v519 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,39,45,46,48,49,50,52,54,55,56,57,59,60,61,63,64,70,72,73,74,75,76,77,79,82,83,85,86,88,89,95,96,97,100,101,104,105,106,108,109,110,112,113,114]
theorem ok519 : bound v519 13 := by
  apply branch v519 [61,113] v415 12 (by decide +kernel) ok415
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v466 _ (by decide +kernel) ok466
  · exact trim _ v518 _ (by decide +kernel) ok518

def v520 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,25,27,28,29,30,33,36,72,73,74,75,83,89,96,97,104,105,106,108]
theorem ok520 : bound v520 12 := leaf _ [[3,33,104],[14,25],[4,96],[2,28,74],[29,105],[36,75,108],[7,23,27],[5,21,83],[12,30,89],[6,97],[9,11,72],[73,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v521 : List Nat := [2,3,4,6,7,9,21,23,25,27,28,36,75,83,89,96,97,104,106,108]
theorem ok521 : bound v521 11 := leaf _ [[3,89],[2,25],[28,104],[4,96],[36,106],[6,75,97,108],[9,21,27],[7,23,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v522 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,25,27,28,29,30,33,36,72,73,74,75,83,89,96,97,104,105,106,108,113]
theorem ok522 : bound v522 12 := by
  apply branch v522 [113] v520 11 (by decide +kernel) ok520
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v521 _ (by decide +kernel) ok521

def v523 : List Nat := [2,3,4,5,6,9,11,12,14,21,23,25,28,29,30,33,36,72,73,74,75,89]
theorem ok523 : bound v523 11 := leaf _ [[4,36,75],[23],[3,33],[14,25],[2,29,73],[6,11],[9,74],[5,21,89],[12,28,30],[72]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v524 : List Nat := [2,4,6,7,9,25,27,28,29,33,36,73,74,75,83,89,96,97,106,108,113]
theorem ok524 : bound v524 11 := leaf _ [[89],[25,33],[2,28,73],[29,113],[9,74,106],[4,96],[36,75,108],[6,27],[7,83],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v525 : List Nat := [2,4,5,6,9,12,14,21,23,25,27,28,30,33,36,73,74,75,83,89,97,104,105,108,113]
theorem ok525 : bound v525 11 := leaf _ [[4,36,75],[2,108],[9,74],[23,83],[14,25],[5,12,97],[21,89],[6,105],[27,73],[30,113],[28,33,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v526 : List Nat := [2,3,4,6,7,9,11,12,21,23,25,27,28,36,72,74,75,83,96,97,106,108,113]
theorem ok526 : bound v526 11 := leaf _ [[3],[2,25],[4,96],[12,28],[11,72,113],[9,74,106],[23,36,75],[6,97,108],[7,21,27],[83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v527 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,25,27,28,29,30,33,36,72,73,74,75,83,86,89,96,97,100,104,105,106,108,112,113]
theorem ok527 : bound v527 12 := by
  apply branch v527 [24,86,100,112] v522 11 (by decide +kernel) ok522
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact trim _ v523 _ (by decide +kernel) ok523
  · exact trim _ v524 _ (by decide +kernel) ok524
  · exact trim _ v525 _ (by decide +kernel) ok525
  · exact trim _ v526 _ (by decide +kernel) ok526

def v528 : List Nat := [2,4,5,6,7,11,12,14,21,23,24,25,27,29,30,33,36,73,74,75,83,86,89]
theorem ok528 : bound v528 11 := leaf _ [[4,36,75],[2,74],[14,25],[29,33],[23,86],[7,24,27],[11,30],[5,73],[6,12],[21,83],[89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v529 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,25,27,28,29,30,33,34,36,72,73,74,75,83,86,89,96,97,100,104,105,106,108,112,113]
theorem ok529 : bound v529 12 := by
  apply branch v529 [34] v527 11 (by decide +kernel) ok527
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v528 _ (by decide +kernel) ok528

def v530 : List Nat := [2,3,4,6,7,9,11,12,72,74,75,83,86,89,96,97,100,104,106,108,112,113]
theorem ok530 : bound v530 11 := leaf _ [[4,96],[2,108],[6,75,83],[7,12,97],[3,89],[86,100,112],[11,72,104],[74,113],[9,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v531 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,25,27,28,29,30,33,34,36,72,73,74,75,83,86,89,96,97,100,104,105,106,108,112,113,114]
theorem ok531 : bound v531 12 := by
  apply branch v531 [114] v529 11 (by decide +kernel) ok529
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v530 _ (by decide +kernel) ok530

def v532 : List Nat := [2,3,6,7,9,12,14,21,24,33,34,36,75,83,86,89,96,97,100,112,113]
theorem ok532 : bound v532 11 := leaf _ [[2],[12,36],[6,75,83],[3,89],[7,33],[14,113],[9,21,97],[34,96,100],[24,86,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v533 : List Nat := [2,3,11,12,14,21,24,25,28,29,30,33,34,75,86,89,96,105,106,112,113,114]
theorem ok533 : bound v533 11 := leaf _ [[75],[21,86],[3,33],[2,25],[24,106],[12,30,89],[11,28],[34,96],[14,29,105,112],[113],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v534 : List Nat := [2,4,6,7,9,11,14,23,24,25,27,28,29,33,34,73,74,83,86,89,100,104,106,108,113]
theorem ok534 : bound v534 11 := leaf _ [[4],[89],[7,23,83],[14,25],[11,86,100],[6,108],[24,113],[9,34,106],[2,28,74],[27,73],[29,33,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v535 : List Nat := [2,4,6,7,9,11,74,83,86,89,100,104,106,108,113]
theorem ok535 : bound v535 10 := leaf _ [[4],[89],[2,108],[11,74,113],[6,83],[9,106],[7,100],[86,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v536 : List Nat := [2,4,6,7,9,11,14,23,24,25,27,28,29,33,34,73,74,83,86,89,100,104,106,108,113,114]
theorem ok536 : bound v536 11 := by
  apply branch v536 [114] v534 10 (by decide +kernel) ok534
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v535 _ (by decide +kernel) ok535

def v537 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,25,27,28,29,30,33,34,36,37,72,73,74,75,76,83,86,88,89,96,97,100,104,105,106,108,112,113,114]
theorem ok537 : bound v537 12 := by
  apply branch v537 [37,76,88] v531 11 (by decide +kernel) ok531
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v532 _ (by decide +kernel) ok532
  · exact trim _ v533 _ (by decide +kernel) ok533
  · exact trim _ v536 _ (by decide +kernel) ok536

def v538 : List Nat := [3,4,5,6,7,21,23,24,25,27,29,30,33,34,36,72,73,74,83,86,88,89,96,97,100,104,112,114]
theorem ok538 : bound v538 11 := leaf _ [[74],[4,36],[25,73,114],[6,27,33],[29,97],[7,23,83],[5,21,86],[24,96,100],[3,34,104],[30,72,88],[89,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v539 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,24,30,33,34,36,37,76,83,88,89,96,100,113]
theorem ok539 : bound v539 11 := leaf _ [[2],[4,96],[24,113],[9,34],[3,33],[7,11,100],[6,14],[5,21,83],[12,30,89],[36,76,88],[37]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v540 : List Nat := [2,3,4,5,6,9,11,12,14,21,24,30,33,34,88,89,100,113]
theorem ok540 : bound v540 10 := leaf _ [[2],[4],[24,100],[3,34],[6,33],[5,11,113],[9,14,30],[12,88],[21,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v541 : List Nat := [2,3,5,7,9,11,12,14,21,24,30,33,34,37,76,89,96,100,113]
theorem ok541 : bound v541 10 := leaf _ [[2],[24,113],[3,33],[9,34],[5,14],[7,21],[37,76],[12,30,89],[11,96,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v542 : List Nat := [2,3,11,14,30,33,36,37,83,89,96,100,113]
theorem ok542 : bound v542 10 := leaf _ [[2],[83],[3,33],[30,89],[11,37],[14,36],[113],[96,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v543 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,30,33,34,36,37,75,76,83,88,89,96,97,100,113]
theorem ok543 : bound v543 11 := by
  apply branch v543 [23,75,97] v539 10 (by decide +kernel) ok539
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v540 _ (by decide +kernel) ok540
  · exact trim _ v541 _ (by decide +kernel) ok541
  · exact trim _ v542 _ (by decide +kernel) ok542

def v544 : List Nat := [2,4,5,6,9,12,14,75,83,88,89,97,100,113]
theorem ok544 : bound v544 10 := leaf _ [[2],[100],[4,75,97],[5,12,88],[89],[14,113],[6,83],[9]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v545 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,30,33,34,36,37,75,76,83,88,89,96,97,100,104,113]
theorem ok545 : bound v545 11 := by
  apply branch v545 [104] v543 10 (by decide +kernel) ok543
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v544 _ (by decide +kernel) ok544

def v546 : List Nat := [2,3,4,6,7,9,11,12,75,76,83,88,89,96,97,100,104,113]
theorem ok546 : bound v546 10 := leaf _ [[2],[3,89],[11,113],[96,100],[7,76,104],[4,75,97],[12,88],[6,83],[9]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v547 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,30,33,34,36,37,75,76,83,88,89,96,97,100,104,113,114]
theorem ok547 : bound v547 11 := by
  apply branch v547 [114] v545 10 (by decide +kernel) ok545
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v546 _ (by decide +kernel) ok546

def v548 : List Nat := [2,4,6,7,9,33,34,36,37,75,76,83,88,89,96,97,113,114]
theorem ok548 : bound v548 10 := leaf _ [[2],[89],[33,113],[7,76,83],[6,75,97],[9,34],[4,96],[36,88],[37,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v549 : List Nat := [2,3,4,6,7,9,11,12,21,23,36,37,75,76,83,96,97,113,114]
theorem ok549 : bound v549 10 := leaf _ [[2],[3],[11,113],[4,37,76],[12,96],[9,21,83],[6,75,97],[7,23],[36,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v550 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,30,33,34,36,37,75,76,83,86,88,89,96,97,100,104,112,113,114]
theorem ok550 : bound v550 11 := by
  apply branch v550 [86,112] v547 10 (by decide +kernel) ok547
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v548 _ (by decide +kernel) ok548
  · exact trim _ v549 _ (by decide +kernel) ok549

def v551 : List Nat := [3,4,5,7,9,11,12,14,72,73,74,75,76,83,86,88,89,96,97,100,104,105,106,108,112,113,114]
theorem ok551 : bound v551 11 := leaf _ [[4,96],[75,97,108],[5,76,83],[73,114],[9,74,106],[3,88],[72,89],[7,12],[11,86,100],[104,112],[14,105,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v552 : List Nat := [2,3,4,5,6,7,9,11,12,14,21,23,24,25,27,28,29,30,33,34,36,37,70,72,73,74,75,76,82,83,86,88,89,96,97,100,104,105,106,108,109,112,113,114]
theorem ok552 : bound v552 12 := by
  apply branch v552 [70,82,109] v537 11 (by decide +kernel) ok537
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v538 _ (by decide +kernel) ok538
  · exact trim _ v550 _ (by decide +kernel) ok550
  · exact trim _ v551 _ (by decide +kernel) ok551

def v553 : List Nat := [2,3,4,11,12,14,25,27,29,33,34,37,72,73,74,83,88,89,97,100,104,106,108,109,112,114]
theorem ok553 : bound v553 11 := leaf _ [[83],[4,37],[12,89],[11,74],[3,88],[29,97,108],[14,112],[34,72,100,106],[25,33,104],[2,27,109],[73,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v554 : List Nat := [2,3,4,11,12,14,33,34,37,83,88,89,97,100,104,112,114]
theorem ok554 : bound v554 10 := leaf _ [[2],[83],[4,37],[11,100],[14,112],[3,89],[12,88,97],[33,104],[34,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v555 : List Nat := [2,3,4,11,12,14,25,27,29,33,34,37,72,73,74,82,83,88,89,97,100,104,106,108,109,112,114]
theorem ok555 : bound v555 11 := by
  apply branch v555 [82] v553 10 (by decide +kernel) ok553
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v554 _ (by decide +kernel) ok554

def v556 : List Nat := [2,3,5,7,9,11,12,14,21,24,25,28,29,30,33,37,72,73,75,76,96,100,104,105,106]
theorem ok556 : bound v556 11 := leaf _ [[75],[3,100],[5,21],[24,105],[7,12],[11,96,104],[9,72,76],[14,28,30],[25,33],[2,29,73,106],[37]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v557 : List Nat := [3,5,7,12,14,21,24,25,29,30,33,72,73,75,96,100,104,105]
theorem ok557 : bound v557 10 := leaf _ [[75],[3,100],[30,72,104],[5,21],[7,12],[24,96],[25,33],[29,73],[14,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v558 : List Nat := [2,3,5,7,9,11,12,14,21,24,25,28,29,30,33,37,72,73,74,75,76,96,100,104,105,106]
theorem ok558 : bound v558 11 := by
  apply branch v558 [74] v556 10 (by decide +kernel) ok556
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v557 _ (by decide +kernel) ok557

def v559 : List Nat := [2,7,9,25,28,29,33,37,73,74,75,76,96,106]
theorem ok559 : bound v559 10 := leaf _ [[75],[29,96],[7,33],[2,25,73],[28,37,74],[9,76],[106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v560 : List Nat := [2,3,7,9,11,12,21,25,28,37,72,74,75,76,96,106]
theorem ok560 : bound v560 10 := leaf _ [[3],[75],[2,25],[7,21],[11,96],[9,12],[28,37,72],[74,76],[106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v561 : List Nat := [2,3,5,7,9,11,12,14,21,24,25,28,29,30,33,37,72,73,74,75,76,86,96,100,104,105,106,112]
theorem ok561 : bound v561 11 := by
  apply branch v561 [86,112] v558 10 (by decide +kernel) ok558
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v559 _ (by decide +kernel) ok559
  · exact trim _ v560 _ (by decide +kernel) ok560

def v562 : List Nat := [2,7,9,11,14,24,25,28,29,33,37,73,74,75,76,86,96,100,104,106]
theorem ok562 : bound v562 10 := leaf _ [[75],[14,86],[24,96,100],[2,25,73],[29,33,104],[7,11],[28,37,74],[9,76],[106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v563 : List Nat := [2,3,5,7,9,11,12,14,21,24,25,28,29,30,33,37,72,73,74,75,76,86,89,96,100,104,105,106,112]
theorem ok563 : bound v563 11 := by
  apply branch v563 [89] v561 10 (by decide +kernel) ok561
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v562 _ (by decide +kernel) ok562

def v564 : List Nat := [2,5,7,11,12,14,21,24,25,29,30,33,37,73,74,75,76,86,89]
theorem ok564 : bound v564 10 := leaf _ [[75],[7,24],[5,21,86],[12,30,89],[14,25],[29,33],[2,73],[11,37,74],[76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v565 : List Nat := [2,3,7,9,11,12,72,74,75,76,86,89,96,100,104,106,112]
theorem ok565 : bound v565 10 := leaf _ [[75],[2,72,106],[9,11,74],[7,76,100],[12,96],[3,89],[86,104,112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v566 : List Nat := [2,3,5,7,9,11,12,14,21,24,25,28,29,30,33,34,37,72,73,74,75,76,86,89,96,100,104,105,106,112,114]
theorem ok566 : bound v566 11 := by
  apply branch v566 [34,114] v563 10 (by decide +kernel) ok563
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v564 _ (by decide +kernel) ok564
  · exact trim _ v565 _ (by decide +kernel) ok565

def v567 : List Nat := [2,3,5,7,9,11,12,14,21,24,30,33,37,75,76,86,89,96,100,104]
theorem ok567 : bound v567 10 := leaf _ [[2],[75],[7,24,100],[5,33],[9,76],[14,96],[12,30,86],[3,89],[21,104],[11,37]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v568 : List Nat := [2,3,7,9,11,12,75,76,86,89,96,100,104]
theorem ok568 : bound v568 9 := leaf _ [[2],[75],[3,89],[9,11],[7,12],[76,100],[86,104],[96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v569 : List Nat := [2,3,5,7,9,11,12,14,21,24,30,33,37,75,76,86,89,96,100,104,114]
theorem ok569 : bound v569 10 := by
  apply branch v569 [114] v567 9 (by decide +kernel) ok567
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v568 _ (by decide +kernel) ok568

def v570 : List Nat := [2,5,7,11,12,14,21,24,30,33,37,75,76,86,89]
theorem ok570 : bound v570 9 := leaf _ [[2],[75],[7,24],[5,33],[37,76],[11,30,86],[14],[12,89],[21]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v571 : List Nat := [2,3,7,9,11,12,21,37,75,76,96,114]
theorem ok571 : bound v571 9 := leaf _ [[2],[3],[75],[21,114],[11,37],[12,96],[7,76],[9]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v572 : List Nat := [2,3,5,7,9,11,12,14,21,24,30,33,34,37,75,76,86,89,96,100,104,112,114]
theorem ok572 : bound v572 10 := by
  apply branch v572 [34,112] v569 9 (by decide +kernel) ok569
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v570 _ (by decide +kernel) ok570
  · exact trim _ v571 _ (by decide +kernel) ok571

def v573 : List Nat := [3,5,7,9,11,12,14,72,73,74,75,76,86,89,96,100,104,105,106,112,114]
theorem ok573 : bound v573 10 := leaf _ [[75],[3,89],[9,11,74],[12,96],[14,105,114],[5,73,76],[7,100,106],[72,86,104],[112]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v574 : List Nat := [2,3,5,7,9,11,12,14,21,24,25,28,29,30,33,34,37,72,73,74,75,76,82,86,89,96,100,104,105,106,109,112,114]
theorem ok574 : bound v574 11 := by
  apply branch v574 [82,109] v566 10 (by decide +kernel) ok566
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v572 _ (by decide +kernel) ok572
  · exact trim _ v573 _ (by decide +kernel) ok573

def v575 : List Nat := [2,3,7,9,21,25,28,37,75,76,82,86,89,96,100,104,106,109,112,114]
theorem ok575 : bound v575 10 := leaf _ [[75],[9,21],[3,89],[96,100],[86,104,112],[7,76],[2,106],[25,82,109],[28,37,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v576 : List Nat := [2,3,5,7,9,11,12,14,21,24,25,28,29,30,33,34,37,72,73,74,75,76,82,86,89,96,100,104,105,106,109,112,113,114]
theorem ok576 : bound v576 11 := by
  apply branch v576 [113] v574 10 (by decide +kernel) ok574
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v575 _ (by decide +kernel) ok575

def v577 : List Nat := [2,4,5,6,9,21,23,25,27,28,30,33,36,37,70,73,74,82,83,88,89,97,100,104,113]
theorem ok577 : bound v577 11 := leaf _ [[100],[4,36],[30,89],[5,37,88],[23,83],[6,21,97],[25,33,104],[70,113],[9,74],[2,27,73],[28,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v578 : List Nat := [2,4,6,9,70,74,82,83,88,89,97,100,104,113]
theorem ok578 : bound v578 10 := leaf _ [[89],[100],[104],[4,97],[88],[6,83],[2,70],[9,74],[82],[113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v579 : List Nat := [2,4,5,6,9,21,23,25,27,28,30,33,36,37,70,73,74,82,83,88,89,97,100,104,113,114]
theorem ok579 : bound v579 11 := by
  apply branch v579 [114] v577 10 (by decide +kernel) ok577
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v578 _ (by decide +kernel) ok578

def v580 : List Nat := [2,3,4,5,6,7,9,11,12,13,14,21,23,24,25,27,28,29,30,33,34,36,37,70,72,73,74,75,76,79,82,83,86,88,89,96,97,100,101,104,105,106,108,109,112,113,114]
theorem ok580 : bound v580 12 := by
  apply branch v580 [13,79,101] v552 11 (by decide +kernel) ok552
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v555 _ (by decide +kernel) ok555
  · exact trim _ v576 _ (by decide +kernel) ok576
  · exact trim _ v579 _ (by decide +kernel) ok579

def v581 : List Nat := [2,3,6,7,9,12,13,14,21,24,25,27,28,29,33,34,36,37,70,72,73,74,75,79,82,83,86,89]
theorem ok581 : bound v581 11 := leaf _ [[3,33],[9,34,72],[12,89],[14,36],[13,21,86],[7,24,27],[70,75],[6,79,83],[2,25,73],[29,37],[28,74,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v582 : List Nat := [2,3,4,5,6,7,9,11,12,13,14,21,23,24,25,27,28,29,30,33,34,36,37,39,70,72,73,74,75,76,79,82,83,86,88,89,96,97,100,101,104,105,106,108,109,112,113,114]
theorem ok582 : bound v582 12 := by
  apply branch v582 [39] v580 11 (by decide +kernel) ok580
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v581 _ (by decide +kernel) ok581

def v583 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,39,45,46,48,49,50,52,54,55,56,57,59,60,61,63,64,70,72,73,74,75,76,77,79,82,83,84,85,86,88,89,95,96,97,100,101,104,105,106,108,109,110,112,113,114]
theorem ok583 : bound v583 13 := by
  apply branch v583 [84] v519 12 (by decide +kernel) ok519
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v582 _ (by decide +kernel) ok582

def v584 : List Nat := [2,3,4,5,6,9,21,23,25,27,28,29,30,33,45,46,48,50,52,55,56,70,73,74,75,76,82,83,97,105]
theorem ok584 : bound v584 12 := leaf _ [[9,30],[3,33,45],[2,25,73],[29,97],[4,55],[6,46,105],[48,70],[23,27,75],[28,74,82],[21,50],[52,56],[5,76,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v585 : List Nat := [2,3,4,5,6,9,25,28,29,30,46,48,50,52,70,74,75,82,105]
theorem ok585 : bound v585 11 := leaf _ [[5],[4,75],[3,46],[6,48],[2,25],[29,82,105],[9,30],[28,70],[50,74],[52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v586 : List Nat := [2,3,4,5,6,7,9,21,23,25,27,28,29,30,33,45,46,48,50,52,55,56,70,73,74,75,76,82,83,97,105]
theorem ok586 : bound v586 12 := by
  apply branch v586 [7] v584 11 (by decide +kernel) ok584
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v585 _ (by decide +kernel) ok585

def v587 : List Nat := [2,3,5,7,9,21,25,28,29,30,33,73,74,75,76,82,105]
theorem ok587 : bound v587 11 := leaf _ [[75],[3,30],[5,21],[7,33],[9,73,76],[2,25],[28,74,82],[29,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v588 : List Nat := [2,3,4,5,6,7,9,21,23,25,27,28,29,30,33,45,46,48,50,52,55,56,70,73,74,75,76,79,82,83,97,105]
theorem ok588 : bound v588 12 := by
  apply branch v588 [79] v586 11 (by decide +kernel) ok586
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v587 _ (by decide +kernel) ok587

def v589 : List Nat := [2,3,5,6,9,21,25,27,28,29,50,55,56,70,73,75,76,82,83,97,105]
theorem ok589 : bound v589 11 := leaf _ [[3],[55],[2,25,73],[28,50],[29,97],[5,56],[27,82],[6,105],[9,21,83],[70,75],[76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v590 : List Nat := [2,3,4,5,6,7,9,21,23,25,27,28,29,30,33,70,73,74,75,76,79,82,83,97,105]
theorem ok590 : bound v590 11 := leaf _ [[3,30],[4,75,97],[25,33],[2,29,73],[28,70,82],[6,105],[9,74,76],[5,21,27],[7,23,83],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v591 : List Nat := [2,3,4,5,6,7,9,21,23,25,27,28,29,30,33,45,46,48,50,52,55,56,57,70,73,74,75,76,79,82,83,84,97,105]
theorem ok591 : bound v591 12 := by
  apply branch v591 [57,84] v588 11 (by decide +kernel) ok588
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v589 _ (by decide +kernel) ok589
  · exact trim _ v590 _ (by decide +kernel) ok590

def v592 : List Nat := [2,4,5,6,9,21,23,25,27,28,30,33,46,48,50,55,56,70,73,74,79,82,83,84,97,105]
theorem ok592 : bound v592 11 := leaf _ [[9,30],[4,55,79],[23,27],[5,21,83],[6,56,97],[46,84],[25,33],[28,50,74],[48,70],[2,73],[82,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v593 : List Nat := [2,5,9,21,25,28,30,33,46,48,50,55,56,73,74,79,82,84,105]
theorem ok593 : bound v593 10 := leaf _ [[5,21],[9,30],[55,74],[50,56,79],[46,84],[33,48],[2,105],[25,73,82],[28]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v594 : List Nat := [2,4,5,6,9,21,23,25,27,28,30,33,46,48,50,55,56,70,73,74,75,79,82,83,84,97,105]
theorem ok594 : bound v594 11 := by
  apply branch v594 [75] v592 10 (by decide +kernel) ok592
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v593 _ (by decide +kernel) ok593

def v595 : List Nat := [2,3,4,5,6,7,9,21,23,25,27,28,29,30,33,45,46,48,50,52,55,56,57,70,73,74,75,76,79,82,83,84,97,100,105]
theorem ok595 : bound v595 12 := by
  apply branch v595 [100] v591 11 (by decide +kernel) ok591
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v594 _ (by decide +kernel) ok594

def v596 : List Nat := [2,4,5,6,7,21,23,25,27,29,30,33,45,46,50,55,56,70,73,74,75,76,82,84]
theorem ok596 : bound v596 11 := leaf _ [[30],[4,55],[21,50],[45,84],[70,75],[7,23,56],[5,27,33],[6,46,73],[74,76],[2,25],[29,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v597 : List Nat := [2,4,5,6,7,25,27,29,30,33,45,46,50,70,73,75,76,82]
theorem ok597 : bound v597 10 := leaf _ [[30],[50],[4,75],[2,70],[25,33,46],[29,73,82],[5,45],[6,27,76],[7]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v598 : List Nat := [2,5,7,21,25,29,30,33,73,74,75,76,82,84]
theorem ok598 : bound v598 10 := leaf _ [[30],[75],[84],[5,21],[7,33],[73,76],[2,25],[29,82],[74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v599 : List Nat := [2,4,5,6,7,21,23,25,27,29,30,33,45,46,50,52,55,56,70,73,74,75,76,79,82,84]
theorem ok599 : bound v599 11 := by
  apply branch v599 [52,79] v596 10 (by decide +kernel) ok596
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v597 _ (by decide +kernel) ok597
  · exact trim _ v598 _ (by decide +kernel) ok598

def v600 : List Nat := [2,4,25,27,29,30,33,45,46,50,52,55,56,70,73,74,82,84]
theorem ok600 : bound v600 10 := leaf _ [[30],[4,55],[50,56,74],[52,84],[33,45],[2,70],[25,46,73],[27,82],[29]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v601 : List Nat := [2,4,5,6,7,21,23,25,27,29,30,33,45,46,50,52,55,56,70,73,74,75,76,79,82,83,84]
theorem ok601 : bound v601 11 := by
  apply branch v601 [83] v599 10 (by decide +kernel) ok599
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v600 _ (by decide +kernel) ok600

def v602 : List Nat := [3,4,5,6,7,21,23,25,27,29,50,52,55,56,57,70,73,74,75,79,83,84,97,105]
theorem ok602 : bound v602 11 := leaf _ [[3],[25,73],[29,97],[6,105],[70,75],[4,55,79],[5,56],[7,21,27],[23,83],[50,74],[52,57,84]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v603 : List Nat := [2,4,5,6,9,21,23,25,27,28,30,33,50,55,56,70,73,74,82,83,84,97,100]
theorem ok603 : bound v603 11 := leaf _ [[100],[9,30],[4,55],[50,56,84],[23,27],[2,28,70],[74,82],[25,33],[5,73],[6,21,83],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v604 : List Nat := [2,3,4,5,6,7,9,21,23,25,27,28,29,30,33,34,45,46,48,50,52,55,56,57,70,72,73,74,75,76,79,82,83,84,97,100,101,105]
theorem ok604 : bound v604 12 := by
  apply branch v604 [34,72,101] v595 11 (by decide +kernel) ok595
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v601 _ (by decide +kernel) ok601
  · exact trim _ v602 _ (by decide +kernel) ok602
  · exact trim _ v603 _ (by decide +kernel) ok603

def v605 : List Nat := [3,4,5,7,9,21,23,25,27,28,30,33,45,48,50,72,73,74,83,84,100,105]
theorem ok605 : bound v605 11 := leaf _ [[4],[105],[25,33],[7,23,27],[5,21,83],[45,84],[3,100],[9,73],[28,30,72],[48,50,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v606 : List Nat := [3,4,5,7,25,27,30,33,45,50,72,73,83,105]
theorem ok606 : bound v606 10 := leaf _ [[4],[50],[105],[25,33],[3,30],[45,72],[5,83],[7,27,73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v607 : List Nat := [3,4,5,7,9,21,23,25,27,28,30,33,45,48,50,52,72,73,74,83,84,100,105]
theorem ok607 : bound v607 11 := by
  apply branch v607 [52] v605 10 (by decide +kernel) ok605
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v606 _ (by decide +kernel) ok606

def v608 : List Nat := [2,3,4,5,6,7,9,21,23,25,27,28,29,30,33,34,45,46,48,50,52,55,56,57,70,72,73,74,75,76,79,82,83,84,97,100,101,105,108]
theorem ok608 : bound v608 12 := by
  apply branch v608 [108] v604 11 (by decide +kernel) ok604
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v607 _ (by decide +kernel) ok607

def v609 : List Nat := [2,3,4,5,6,9,21,23,25,29,30,45,46,48,50,55,56,57,70,73,74,75,76,79,82,84]
theorem ok609 : bound v609 11 := leaf _ [[3,45],[9,30],[5,21],[2,25,73],[29,46],[70,82],[4,75],[6,76],[23,55,79],[50,56,74],[48,57,84]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v610 : List Nat := [3,4,5,6,9,21,23,25,29,45,48,55,56,57,75,76,79,84]
theorem ok610 : bound v610 10 := leaf _ [[25],[29],[3,45],[5,21],[9,56],[4,75],[6,76],[23,55,79],[48,57,84]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v611 : List Nat := [2,4,21,23,30,50,55,56,70,73,74,75,76,79,82,84]
theorem ok611 : bound v611 10 := leaf _ [[30],[21,50],[55,84],[2,70],[73,76],[74,82],[4,75],[23,56,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v612 : List Nat := [3,4,5,6,21,23,25,29,50,55,56,57,70,73,74,75,79,84]
theorem ok612 : bound v612 10 := leaf _ [[3],[25,73],[29],[5,21],[70,75],[6,56,79],[4,55],[23,57],[50,74],[84]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v613 : List Nat := [2,3,4,5,6,9,21,23,25,28,29,30,33,45,46,48,50,55,56,57,70,72,73,74,75,76,79,82,84]
theorem ok613 : bound v613 11 := by
  apply branch v613 [28,33,72] v609 10 (by decide +kernel) ok609
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v610 _ (by decide +kernel) ok610
  · exact trim _ v611 _ (by decide +kernel) ok611
  · exact trim _ v612 _ (by decide +kernel) ok612

def v614 : List Nat := [2,4,5,6,21,23,25,29,30,33,45,46,50,55,56,70,73,74,75,76,79,82,84]
theorem ok614 : bound v614 10 := leaf _ [[30],[5,21],[50,56,74],[45,84],[4,55,79],[23,75],[70,76],[2,25,73],[29,82],[6,33,46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v615 : List Nat := [2,3,4,5,6,9,21,23,25,28,29,30,33,34,45,46,48,50,55,56,57,70,72,73,74,75,76,79,82,84]
theorem ok615 : bound v615 11 := by
  apply branch v615 [34] v613 10 (by decide +kernel) ok613
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v614 _ (by decide +kernel) ok614

def v616 : List Nat := [2,4,5,6,9,46,48,50,55,56,70,73,74,75,79,82,83,84,97,100,101,105,108]
theorem ok616 : bound v616 11 := leaf _ [[100],[5,73],[2,74],[70,82,105],[9,83],[48,50,79],[4,55],[46,84],[75,101,108],[6,56,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v617 : List Nat := [3,4,21,23,25,27,28,30,33,45,48,50,52,55,56,57,75,76,79,83,84,97,105,108]
theorem ok617 : bound v617 11 := leaf _ [[105],[25,33],[3,45],[28,30],[21,27],[48,50,79],[23,75,83],[4,76,97],[55,108],[52,56,84],[57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v618 : List Nat := [2,3,4,5,6,7,9,21,23,24,25,27,28,29,30,33,34,45,46,48,50,52,55,56,57,70,72,73,74,75,76,79,82,83,84,97,100,101,104,105,106,108]
theorem ok618 : bound v618 12 := by
  apply branch v618 [24,104,106] v608 11 (by decide +kernel) ok608
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v615 _ (by decide +kernel) ok615
  · exact trim _ v616 _ (by decide +kernel) ok616
  · exact trim _ v617 _ (by decide +kernel) ok617

def v619 : List Nat := [2,3,5,6,9,25,27,28,30,33,45,46,48,50,52,70,72,73,74,75,76,79,82,83,84,105]
theorem ok619 : bound v619 11 := leaf _ [[70,75],[2,105],[25,33,46],[3,45],[48,50,84],[9,30,72],[52,79],[28,73,82],[74,76],[5,27],[6,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v620 : List Nat := [2,3,5,6,9,25,28,30,46,48,50,52,70,72,74,75,79,82,84,105]
theorem ok620 : bound v620 10 := leaf _ [[5],[6,75],[3,46],[2,25],[70,82,105],[48,50,79],[52,84],[9,74],[28,30,72]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v621 : List Nat := [3,25,27,28,30,33,45,48,50,52,75,76,79,83,84,105]
theorem ok621 : bound v621 10 := leaf _ [[105],[25,33],[27,75],[76,83],[3,45],[28,30],[48,50,79],[52,84]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v622 : List Nat := [2,3,5,6,7,9,25,27,28,30,33,45,46,48,50,52,70,72,73,74,75,76,79,82,83,84,105,106]
theorem ok622 : bound v622 11 := by
  apply branch v622 [7,106] v619 10 (by decide +kernel) ok619
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v620 _ (by decide +kernel) ok620
  · exact trim _ v621 _ (by decide +kernel) ok621

def v623 : List Nat := [2,3,25,27,28,30,33,45,46,48,50,52,70,72,73,74,82,83,84,105,106]
theorem ok623 : bound v623 10 := leaf _ [[83],[3,30,48],[50,84],[28,52,74],[45,70],[2,105],[25,33,46],[27,73,82],[72,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v624 : List Nat := [2,3,5,6,7,9,25,27,28,30,33,45,46,48,50,52,70,72,73,74,75,76,79,82,83,84,97,105,106]
theorem ok624 : bound v624 11 := by
  apply branch v624 [97] v622 10 (by decide +kernel) ok622
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v623 _ (by decide +kernel) ok623

def v625 : List Nat := [2,3,4,5,6,7,9,21,23,24,25,27,28,29,30,33,34,45,46,48,50,52,55,56,57,70,72,73,74,75,76,79,82,83,84,96,97,100,101,104,105,106,108]
theorem ok625 : bound v625 12 := by
  apply branch v625 [96] v618 11 (by decide +kernel) ok618
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v624 _ (by decide +kernel) ok624

def v626 : List Nat := [3,4,5,7,9,45,48,50,52,55,56,57,72,73,74,75,76,79,83,84,96,97,100,105,106,108]
theorem ok626 : bound v626 11 := leaf _ [[105],[3,48],[75,83],[50,56,79],[45,57,84],[4,55,96],[76,97,108],[5,73,106],[7,100],[9,72],[52,74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v627 : List Nat := [4,5,9,48,50,55,56,73,74,75,79,83,84,97,100,105,108]
theorem ok627 : bound v627 10 := leaf _ [[100],[105],[5,73],[9,83],[4,75,97],[55,79,108],[48,50,74],[56,84]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v628 : List Nat := [3,4,5,7,9,45,48,50,52,55,56,57,72,73,74,75,76,79,83,84,96,97,100,104,105,106,108]
theorem ok628 : bound v628 11 := by
  apply branch v628 [104] v626 10 (by decide +kernel) ok626
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v627 _ (by decide +kernel) ok627

def v629 : List Nat := [2,3,4,5,6,7,9,21,23,24,25,27,28,29,30,33,34,45,46,48,50,52,55,56,57,70,72,73,74,75,76,79,82,83,84,96,97,100,101,104,105,106,108,109]
theorem ok629 : bound v629 12 := by
  apply branch v629 [109] v625 11 (by decide +kernel) ok625
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v628 _ (by decide +kernel) ok628

def v630 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,39,45,46,48,49,50,52,54,55,56,57,59,60,61,63,64,70,72,73,74,75,76,77,79,80,82,83,84,85,86,88,89,95,96,97,100,101,104,105,106,108,109,110,112,113,114]
theorem ok630 : bound v630 13 := by
  apply branch v630 [80] v583 12 (by decide +kernel) ok583
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v629 _ (by decide +kernel) ok629

def v631 : List Nat := [2,3,4,10,11,22,24,30,33,34,35,36,39,50,52,54,57,60,73,75,76,77,83,97,100,104,106]
theorem ok631 : bound v631 12 := leaf _ [[50],[2,60,106],[11,73],[54,75,83],[22,97],[24,52,100],[4,36,77],[30,39,104],[35,76],[3,33],[10,34,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v632 : List Nat := [2,3,4,10,11,24,33,34,35,39,50,54,57,60,73,75,76,83,97,100,104,106]
theorem ok632 : bound v632 11 := leaf _ [[50],[2,60,106],[11,73],[54,75,83],[10,33,57],[3,34,100],[24,97],[4,35,76],[39,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v633 : List Nat := [2,3,22,24,30,33,34,50,54,57,73,75,76,77,83,97,100,104,106]
theorem ok633 : bound v633 11 := leaf _ [[50],[2,73,106],[22,83],[54,75],[77,97],[24,100],[76,104],[3,30],[33,57],[34]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v634 : List Nat := [2,4,33,34,35,36,39,50,52,60,73,75,76,77,83,97,106]
theorem ok634 : bound v634 11 := leaf _ [[50],[52],[33,35],[2,60,106],[34,97],[73,76],[4,39],[36,75],[77,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v635 : List Nat := [2,3,4,10,11,14,22,24,30,33,34,35,36,39,50,52,54,55,57,60,73,75,76,77,83,86,97,100,104,106]
theorem ok635 : bound v635 12 := by
  apply branch v635 [14,55,86] v631 11 (by decide +kernel) ok631
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v632 _ (by decide +kernel) ok632
  · exact trim _ v633 _ (by decide +kernel) ok633
  · exact trim _ v634 _ (by decide +kernel) ok634

def v636 : List Nat := [3,4,10,14,22,24,35,36,39,50,52,55,57,60,73,75,77,83,97]
theorem ok636 : bound v636 11 := leaf _ [[3],[50],[73],[24,52],[4,39,55],[35,57],[60,83],[36,75],[10,22],[14,77],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v637 : List Nat := [2,3,4,10,11,14,22,24,30,33,34,35,36,39,50,52,54,55,57,60,72,73,75,76,77,83,86,97,100,104,106]
theorem ok637 : bound v637 12 := by
  apply branch v637 [72] v635 11 (by decide +kernel) ok635
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v636 _ (by decide +kernel) ok636

def v638 : List Nat := [2,3,4,11,14,24,30,33,34,36,39,50,52,55,57,75,76,83,86,97,100,104]
theorem ok638 : bound v638 11 := leaf _ [[2],[50],[3,33,104],[34,97],[75,83],[24,52,100],[4,57],[36,76],[14,30,86],[11,39,55]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v639 : List Nat := [3,4,11,14,50,52,54,55,57,72,73,75,76,77,83,86,97,100,104,106]
theorem ok639 : bound v639 11 := leaf _ [[50],[3,86,100],[14,77],[4,55],[52,57,104],[11,72],[73,106],[75,97],[54,76,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v640 : List Nat := [2,3,4,10,11,14,22,24,30,33,34,35,36,39,50,52,54,55,57,60,72,73,75,76,77,82,83,86,97,100,104,106,109]
theorem ok640 : bound v640 12 := by
  apply branch v640 [82,109] v637 11 (by decide +kernel) ok637
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v638 _ (by decide +kernel) ok638
  · exact trim _ v639 _ (by decide +kernel) ok639

def v641 : List Nat := [2,3,4,24,30,33,34,50,52,55,57,72,73,75,76,82,83,97,100,104,106,109]
theorem ok641 : bound v641 11 := leaf _ [[50],[4,55],[75,83],[24,97],[52,57,100],[73,76],[2,109],[72,82,106],[3,30,104],[33],[34]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v642 : List Nat := [2,4,10,11,14,22,24,33,34,50,52,60,73,82,83,86,100,104,106,109]
theorem ok642 : bound v642 11 := leaf _ [[4],[50],[14,22,52],[10,83],[33,104],[11,73],[24,86,100],[2,60,106],[34,109],[82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v643 : List Nat := [2,3,4,10,11,14,22,24,30,33,34,35,36,39,50,52,54,55,57,60,72,73,75,76,77,80,82,83,86,88,97,100,104,106,109]
theorem ok643 : bound v643 12 := by
  apply branch v643 [80,88] v640 11 (by decide +kernel) ok640
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v641 _ (by decide +kernel) ok641
  · exact trim _ v642 _ (by decide +kernel) ok642

def v644 : List Nat := [2,3,10,14,22,24,33,34,35,36,39,50,52,54,57,75,77,82,83,86,97,100]
theorem ok644 : bound v644 11 := leaf _ [[2],[50],[39,97],[36,75],[3,33],[14,77],[54,82],[35,83],[10,22,52],[24,86,100],[34,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v645 : List Nat := [3,4,22,24,33,34,35,36,39,50,52,54,57,60,72,73,75,76,77,86,88,100,104,106,109]
theorem ok645 : bound v645 11 := leaf _ [[50],[73,106],[22,109],[33,57,60],[24,52,100],[3,88],[34,35,104],[4,39,76],[36,75],[54,77],[72,86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v646 : List Nat := [3,4,22,30,33,50,52,54,55,57,72,73,75,76,77,80,83,97,100,104,106,109]
theorem ok646 : bound v646 11 := leaf _ [[50],[4,55],[73,106],[75,97],[54,77,80],[22,83],[30,109],[3,100],[52,57,104],[33,72],[76]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v647 : List Nat := [2,3,4,10,11,14,22,24,30,33,34,35,36,37,39,50,52,54,55,57,60,63,72,73,75,76,77,80,82,83,86,88,97,100,104,105,106,109]
theorem ok647 : bound v647 12 := by
  apply branch v647 [37,63,105] v643 11 (by decide +kernel) ok643
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v644 _ (by decide +kernel) ok644
  · exact trim _ v645 _ (by decide +kernel) ok645
  · exact trim _ v646 _ (by decide +kernel) ok646

def v648 : List Nat := [2,3,4,10,11,14,34,35,37,39,50,54,72,73,82,83,88,97,100,104,109]
theorem ok648 : bound v648 11 := leaf _ [[14],[50],[2,72],[10,83],[54,88],[3,34,100],[4,39,97],[73,82],[35,109],[11,37,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v649 : List Nat := [2,4,11,14,34,37,39,50,54,73,82,83,88,97,100]
theorem ok649 : bound v649 10 := leaf _ [[14],[50],[2,73],[54,82],[83],[34,97],[4,37],[39,88],[11,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v650 : List Nat := [2,3,11,14,37,39,50,54,72,73,82,83,97,109]
theorem ok650 : bound v650 10 := leaf _ [[3],[14],[50],[54,83],[39,97],[2,72],[11,37,73],[82,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v651 : List Nat := [2,3,4,10,11,14,33,34,35,37,39,50,54,57,72,73,82,83,88,97,100,104,109]
theorem ok651 : bound v651 11 := by
  apply branch v651 [33,57] v648 10 (by decide +kernel) ok648
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v649 _ (by decide +kernel) ok649
  · exact trim _ v650 _ (by decide +kernel) ok650

def v652 : List Nat := [3,4,11,14,33,50,54,57,83,88,97,109]
theorem ok652 : bound v652 10 := leaf _ [[11],[14],[50],[54,83],[33,109],[3,88],[4,57],[97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v653 : List Nat := [2,3,4,10,11,14,33,34,35,37,39,50,54,57,72,73,82,83,88,97,100,104,106,109]
theorem ok653 : bound v653 11 := by
  apply branch v653 [106] v651 10 (by decide +kernel) ok651
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v652 _ (by decide +kernel) ok652

def v654 : List Nat := [2,3,4,10,11,14,22,24,30,33,34,50,54,60,63,72,73,80,82,88,100,105,106]
theorem ok654 : bound v654 11 := leaf _ [[4],[50],[24,105],[14,22,80],[3,33],[30,72,88],[54,73,82],[11,63],[2,60,106],[10,34],[100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v655 : List Nat := [2,3,30,33,35,36,37,50,52,54,60,72,73,75,76,80,82,83,86,97,105,106,109]
theorem ok655 : bound v655 11 := leaf _ [[50],[52],[3,33],[60,97],[36,75],[35,76,83],[37,80],[30,109],[86,105],[2,72,106],[54,73,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v656 : List Nat := [2,3,4,10,11,13,14,22,23,24,30,33,34,35,36,37,39,50,52,54,55,57,60,63,72,73,75,76,77,80,82,83,86,88,96,97,100,104,105,106,109]
theorem ok656 : bound v656 12 := by
  apply branch v656 [13,23,96] v647 11 (by decide +kernel) ok647
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v653 _ (by decide +kernel) ok653
  · exact trim _ v654 _ (by decide +kernel) ok654
  · exact trim _ v655 _ (by decide +kernel) ok655

def v657 : List Nat := [3,4,10,11,14,22,23,24,33,34,35,36,39,50,52,54,57,60,63,96,100,104,106,109]
theorem ok657 : bound v657 11 := leaf _ [[50],[54],[3,33,104],[34,57,60],[4,35],[10,63,96],[14,36],[22,109],[23,39],[11,52,100],[24,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v658 : List Nat := [3,4,22,23,24,30,33,34,35,36,39,50,52,55,57,60,63,73,80,83,86,104]
theorem ok658 : bound v658 11 := leaf _ [[50],[73],[24,83],[30,63],[3,33,104],[22,52],[34,35,57],[55,60],[4,36],[23,39],[80,86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v659 : List Nat := [4,22,23,30,33,35,36,50,55,60,63,73,80,83,104]
theorem ok659 : bound v659 10 := leaf _ [[50],[73],[4,35,55],[33,60],[22,80],[30,63],[23,83],[36,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v660 : List Nat := [3,4,22,23,24,30,33,34,35,36,39,50,52,55,57,60,63,73,80,83,86,100,104]
theorem ok660 : bound v660 11 := by
  apply branch v660 [100] v658 10 (by decide +kernel) ok658
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v659 _ (by decide +kernel) ok659

def v661 : List Nat := [3,4,22,23,24,35,36,39,50,52,55,57,60,63,73,80,83]
theorem ok661 : bound v661 10 := leaf _ [[3],[50],[73],[24,52],[22,80],[55,63],[4,36],[23,39],[35,57],[60,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v662 : List Nat := [4,22,23,24,33,34,50,52,60,63,73,83,86,100,104]
theorem ok662 : bound v662 10 := leaf _ [[4],[50],[73],[63,83],[33,60],[34,100],[22,52,104],[23,86],[24]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v663 : List Nat := [3,4,22,23,24,30,33,34,35,36,39,50,52,55,57,60,63,72,73,80,83,86,88,100,104]
theorem ok663 : bound v663 11 := by
  apply branch v663 [72,88] v660 10 (by decide +kernel) ok660
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v661 _ (by decide +kernel) ok661
  · exact trim _ v662 _ (by decide +kernel) ok662

def v664 : List Nat := [3,30,33,35,36,50,52,60,72,73,80,83,86]
theorem ok664 : bound v664 10 := leaf _ [[50],[52],[73],[30,36],[3,33],[72,86],[35,80],[60,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v665 : List Nat := [3,4,22,23,24,30,33,34,35,36,39,50,52,55,57,60,63,72,73,80,83,86,88,96,100,104]
theorem ok665 : bound v665 11 := by
  apply branch v665 [96] v663 10 (by decide +kernel) ok663
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v664 _ (by decide +kernel) ok664

def v666 : List Nat := [3,30,33,35,36,50,52,55,57,72,73,80,83,86,96,100,104]
theorem ok666 : bound v666 10 := leaf _ [[50],[73],[35,83],[36,80],[52,55],[57,96,100],[3,33,104],[30,72,86]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v667 : List Nat := [3,4,22,23,24,30,33,34,35,36,39,50,52,55,57,60,63,72,73,80,83,86,88,96,97,100,104]
theorem ok667 : bound v667 11 := by
  apply branch v667 [97] v665 10 (by decide +kernel) ok665
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v666 _ (by decide +kernel) ok666

def v668 : List Nat := [2,3,4,10,11,13,14,22,23,24,30,33,34,35,36,37,39,50,52,54,55,57,60,63,64,70,72,73,75,76,77,80,82,83,86,88,96,97,100,104,105,106,109]
theorem ok668 : bound v668 12 := by
  apply branch v668 [64,70] v656 11 (by decide +kernel) ok656
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v657 _ (by decide +kernel) ok657
  · exact trim _ v667 _ (by decide +kernel) ok667

def v669 : List Nat := [2,4,22,23,30,33,35,36,37,50,54,55,60,63,64,70,73,80,82,83,88,97,100,104]
theorem ok669 : bound v669 11 := leaf _ [[50],[100],[33,60],[2,63],[37,64,70],[54,73,82],[22,83],[35,80,88],[30,36,104],[4,55],[23,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v670 : List Nat := [2,3,4,10,11,13,14,22,23,24,30,33,34,35,36,37,39,50,52,54,55,57,60,63,64,70,72,73,75,76,77,80,82,83,86,88,96,97,100,101,104,105,106,109]
theorem ok670 : bound v670 12 := by
  apply branch v670 [101] v668 11 (by decide +kernel) ok668
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v669 _ (by decide +kernel) ok669

def v671 : List Nat := [2,3,11,13,14,22,24,30,33,34,36,39,50,54,55,57,63,97,100,104,105,106,109]
theorem ok671 : bound v671 11 := leaf _ [[50],[54],[2,106],[33,109],[3,30,104],[34,57,100],[24,97],[11,22],[39,55],[13,36,105],[14,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v672 : List Nat := [2,3,13,14,22,24,33,34,36,39,50,54,57,97,100]
theorem ok672 : bound v672 10 := leaf _ [[2],[50],[54],[14,22],[13,36],[24,97],[39,100],[3,33],[34,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v673 : List Nat := [3,11,14,22,24,33,34,36,39,50,54,57,63,100,104,106,109]
theorem ok673 : bound v673 10 := leaf _ [[50],[54],[11,63],[14,22],[36,109],[24,100,106],[39,104],[3,33],[34,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v674 : List Nat := [2,3,11,13,14,22,24,30,33,34,36,37,39,50,54,55,57,63,64,97,100,104,105,106,109]
theorem ok674 : bound v674 11 := by
  apply branch v674 [37,64] v671 10 (by decide +kernel) ok671
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v672 _ (by decide +kernel) ok672
  · exact trim _ v673 _ (by decide +kernel) ok673

def v675 : List Nat := [2,22,30,33,36,37,50,54,55,63,64,97,100,104]
theorem ok675 : bound v675 10 := leaf _ [[50],[54],[100],[33,104],[22,97],[2,63],[30,36],[37,55,64]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v676 : List Nat := [2,3,11,13,14,22,24,30,33,34,36,37,39,50,54,55,57,63,64,97,100,101,104,105,106,109]
theorem ok676 : bound v676 11 := by
  apply branch v676 [101] v674 10 (by decide +kernel) ok674
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v675 _ (by decide +kernel) ok675

def v677 : List Nat := [2,4,10,11,13,14,22,23,24,35,36,37,39,50,52,60,63,70,73,75,76,77,86,88,96,97,100,101]
theorem ok677 : bound v677 11 := leaf _ [[50],[2,60],[11,37,73],[4,35,76],[63,97],[23,39,96],[36,75,88],[24,52,100],[10,22,86],[13,70,77],[14,101]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v678 : List Nat := [2,4,10,13,14,50,60,63,70,73,75,77,88,97,100,101]
theorem ok678 : bound v678 10 := leaf _ [[50],[100],[2,73],[13,60],[4,75,97],[77,88],[10,63],[14,70],[101]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v679 : List Nat := [2,4,10,11,13,14,22,23,24,35,36,37,39,50,52,60,63,70,73,75,76,77,86,88,96,97,100,101,104]
theorem ok679 : bound v679 11 := by
  apply branch v679 [104] v677 10 (by decide +kernel) ok677
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v678 _ (by decide +kernel) ok678

def v680 : List Nat := [3,4,11,13,14,22,23,30,33,50,52,54,63,64,72,73,80,83,86,88,100,104,105,106,109]
theorem ok680 : bound v680 11 := leaf _ [[4],[50],[33,109],[11,73],[72,100,106],[3,30,88],[54,83],[13,23,52],[22,86,104],[64,80],[14,63,105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v681 : List Nat := [2,3,4,10,11,13,14,22,23,24,30,33,34,35,36,37,39,50,52,54,55,57,59,60,63,64,70,72,73,75,76,77,80,82,83,85,86,88,96,97,100,101,104,105,106,108,109]
theorem ok681 : bound v681 12 := by
  apply branch v681 [59,85,108] v670 11 (by decide +kernel) ok670
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v676 _ (by decide +kernel) ok676
  · exact trim _ v679 _ (by decide +kernel) ok679
  · exact trim _ v680 _ (by decide +kernel) ok680

def v682 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,35,37,46,48,49,55,56,60,61,63,73,74,83,100,113]
theorem ok682 : bound v682 12 := leaf _ [[100],[4,37,55],[14,49],[1,113],[12,22],[21,27,61],[23,35,56],[2,25,63],[46,73],[48,74],[10,30],[31,60,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v683 : List Nat := [1,2,4,12,14,21,22,23,30,31,37,55,56,61,63,73,74,83,100]
theorem ok683 : bound v683 11 := leaf _ [[100],[2,73],[4,56],[1,21,83],[22,31],[12,30,63],[14,55],[23,37,61],[74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v684 : List Nat := [1,2,4,10,12,14,46,48,49,55,56,60,61,63,73,74,83,100,113]
theorem ok684 : bound v684 11 := leaf _ [[100],[1,83],[4,55],[12,48],[10,56],[14,49],[2,60,74],[46,63],[61,113],[73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v685 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,60,61,63,73,74,83,100,104,113]
theorem ok685 : bound v685 12 := by
  apply branch v685 [33,104] v682 11 (by decide +kernel) ok682
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v683 _ (by decide +kernel) ok683
  · exact trim _ v684 _ (by decide +kernel) ok684

def v686 : List Nat := [1,4,12,14,21,22,23,25,27,30,31,33,48,49,61,63,73,74,83,100,104,113]
theorem ok686 : bound v686 11 := leaf _ [[4],[100],[1,113],[12,22],[25,73],[33,48],[14,49],[61,74],[30,63],[21,27,104],[23,31,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v687 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,60,61,63,73,74,83,100,104,108,113]
theorem ok687 : bound v687 12 := by
  apply branch v687 [108] v685 11 (by decide +kernel) ok685
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v686 _ (by decide +kernel) ok686

def v688 : List Nat := [1,2,12,14,21,22,25,27,30,31,33,37,46,48,49,55,56,61,63,100,104,113]
theorem ok688 : bound v688 11 := leaf _ [[56],[100],[14,49],[1,21],[2,25,63],[27,33,46],[31,48],[12,22],[30,37,104],[55,61,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v689 : List Nat := [1,2,10,12,14,21,22,25,30,31,33,35,37,46,48,55,56,60,73,100,104,113]
theorem ok689 : bound v689 11 := leaf _ [[100],[1,21],[2,60],[10,56],[14,25,46],[12,22],[35,55],[31,48],[33,104],[30,37],[73,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v690 : List Nat := [1,10,12,14,25,31,33,35,48,56,60,73,100,104]
theorem ok690 : bound v690 10 := leaf _ [[1],[100],[12,48],[14,25],[73],[10,31],[35,56],[33,60],[104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v691 : List Nat := [1,10,12,14,21,22,25,30,31,33,35,73,100,104]
theorem ok691 : bound v691 10 := leaf _ [[100],[25,73],[1,21],[12,22],[14,30],[10,31],[33,35,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v692 : List Nat := [1,2,10,12,14,21,22,25,30,31,33,35,37,46,48,55,56,60,61,73,74,100,104,113]
theorem ok692 : bound v692 11 := by
  apply branch v692 [61,74] v689 10 (by decide +kernel) ok689
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v690 _ (by decide +kernel) ok690
  · exact trim _ v691 _ (by decide +kernel) ok691

def v693 : List Nat := [1,21,22,31,33,35,48,56,60,61,73,100,104,113]
theorem ok693 : bound v693 10 := leaf _ [[100],[35,56],[31,60],[33,48],[73,113],[1,21],[22,61],[104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v694 : List Nat := [1,2,10,12,14,21,22,25,30,31,33,35,37,46,48,55,56,60,61,63,73,74,100,104,113]
theorem ok694 : bound v694 11 := by
  apply branch v694 [63] v692 10 (by decide +kernel) ok692
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v693 _ (by decide +kernel) ok693

def v695 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,59,60,61,63,73,74,75,83,100,104,108,113]
theorem ok695 : bound v695 12 := by
  apply branch v695 [59,75] v687 11 (by decide +kernel) ok687
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v688 _ (by decide +kernel) ok688
  · exact trim _ v694 _ (by decide +kernel) ok694

def v696 : List Nat := [2,4,12,14,21,23,25,27,30,33,37,73,74,75,83,100,104,108,113]
theorem ok696 : bound v696 11 := leaf _ [[100],[4,37],[12,30,113],[2,74],[75,108],[14,25],[27,73],[33,104],[21,83],[23]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v697 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,59,60,61,63,73,74,75,83,84,100,104,108,113]
theorem ok697 : bound v697 12 := by
  apply branch v697 [84] v695 11 (by decide +kernel) ok695
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v696 _ (by decide +kernel) ok696

def v698 : List Nat := [1,4,21,22,23,25,27,30,31,33,48,49,55,56,59,73,74,75,83,84,100,104,108]
theorem ok698 : bound v698 11 := leaf _ [[100],[30,48],[4,55],[49,74],[25,33,104],[27,73],[1,21,83],[22,31,84],[23,56],[59,75,108]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v699 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,59,60,61,63,73,74,75,83,84,100,104,105,108,113]
theorem ok699 : bound v699 12 := by
  apply branch v699 [105] v697 11 (by decide +kernel) ok697
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v698 _ (by decide +kernel) ok698

def v700 : List Nat := [1,4,10,12,14,21,22,23,25,31,33,35,48,49,56,59,60,61,63,100,104,108,113]
theorem ok700 : bound v700 11 := leaf _ [[100],[14,49],[4,35,56],[10,63],[59,60,108],[12,22],[25,33,104],[31,48],[1,21],[23,61],[113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v701 : List Nat := [1,2,21,22,30,31,33,35,37,46,48,55,56,60,61,63,73,74,75,100,104,113]
theorem ok701 : bound v701 11 := leaf _ [[75],[100],[1,21],[22,61],[35,56],[2,73],[31,48],[33,104],[46,60,74],[30,113],[37,55,63]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v702 : List Nat := [1,21,22,30,31,33,48,55,56,73,74,75,100,104]
theorem ok702 : bound v702 10 := leaf _ [[75],[100],[55,74],[56],[48,73],[30,104],[33],[1,21],[22,31]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v703 : List Nat := [1,2,21,22,30,31,33,35,37,46,48,55,56,60,61,63,73,74,75,100,104,105,113]
theorem ok703 : bound v703 11 := by
  apply branch v703 [105] v701 10 (by decide +kernel) ok701
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v702 _ (by decide +kernel) ok702

def v704 : List Nat := [2,4,21,23,25,27,30,33,46,48,55,56,73,74,75,83,84,100,104,105,108]
theorem ok704 : bound v704 11 := leaf _ [[100],[30,48],[2,105],[4,55],[46,74],[56,84],[75,108],[25,73],[27,33,104],[21,83],[23]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v705 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,59,60,61,63,64,73,74,75,77,80,83,84,100,104,105,108,113]
theorem ok705 : bound v705 12 := by
  apply branch v705 [64,77,80] v699 11 (by decide +kernel) ok699
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v700 _ (by decide +kernel) ok700
  · exact trim _ v703 _ (by decide +kernel) ok703
  · exact trim _ v704 _ (by decide +kernel) ok704

def v706 : List Nat := [1,4,21,22,23,25,27,30,31,33,35,55,56,60,61,63,73,74,80,83,84,100,104]
theorem ok706 : bound v706 11 := leaf _ [[100],[25,73],[4,35,55],[27,33,60],[30,61],[56,74],[63,80],[1,22,84],[21,31,83],[23,104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v707 : List Nat := [1,2,4,10,12,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,59,60,61,63,64,70,73,74,75,77,80,83,84,100,104,105,108,113]
theorem ok707 : bound v707 12 := by
  apply branch v707 [70] v705 11 (by decide +kernel) ok705
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v706 _ (by decide +kernel) ok706

def v708 : List Nat := [1,2,4,10,12,14,25,27,31,33,35,37,46,49,56,59,73,74,83,84,100]
theorem ok708 : bound v708 11 := leaf _ [[12],[100],[1,83],[10,31,84],[56,74],[2,25,73],[4,37],[35,59],[14,49],[27,33,46]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v709 : List Nat := [1,4,12,14,25,27,31,33,49,73,74,83,84,100]
theorem ok709 : bound v709 10 := leaf _ [[4],[12],[100],[49,74],[1,83],[31,84],[14,25],[27,33],[73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v710 : List Nat := [1,2,4,10,12,14,25,27,31,33,35,37,46,49,56,59,73,74,83,84,100,108]
theorem ok710 : bound v710 11 := by
  apply branch v710 [108] v708 10 (by decide +kernel) ok708
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v709 _ (by decide +kernel) ok709

def v711 : List Nat := [1,2,4,10,12,14,46,49,56,59,73,74,83,84,100,108]
theorem ok711 : bound v711 10 := leaf _ [[12],[100],[1,83],[4,56],[14,46],[2,73],[49,74],[10,59,84],[108]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v712 : List Nat := [1,2,4,10,12,14,25,27,31,33,35,37,46,49,56,59,73,74,83,84,100,104,108]
theorem ok712 : bound v712 11 := by
  apply branch v712 [104] v710 10 (by decide +kernel) ok710
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v711 _ (by decide +kernel) ok711

def v713 : List Nat := [1,2,10,12,14,21,22,25,30,33,37,73,74,75,77,80,84,100,104,105,113]
theorem ok713 : bound v713 11 := leaf _ [[75],[100],[1,21],[2,74],[73,113],[10,33],[22,84],[25,37,104],[12,30],[14,105],[77,80]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v714 : List Nat := [1,2,12,14,25,30,33,37,73,74,75,77,100,105]
theorem ok714 : bound v714 10 := leaf _ [[1],[75],[100],[25,33],[2,73],[37,74],[12,30],[14,77],[105]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v715 : List Nat := [1,2,10,12,14,21,22,25,37,73,74,75,77,100,113]
theorem ok715 : bound v715 10 := leaf _ [[75],[100],[1,21],[2,74],[25,37,73],[10,22],[12,77],[14,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v716 : List Nat := [1,2,10,12,14,21,22,25,30,31,33,35,37,73,74,75,77,80,84,100,104,105,113]
theorem ok716 : bound v716 11 := by
  apply branch v716 [31,35] v713 10 (by decide +kernel) ok713
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v714 _ (by decide +kernel) ok714
  · exact trim _ v715 _ (by decide +kernel) ok715

def v717 : List Nat := [1,2,4,21,22,23,25,27,30,31,33,35,37,55,56,59,60,70,73,74,80,83,100]
theorem ok717 : bound v717 11 := leaf _ [[100],[30,35],[25,33],[2,70],[59,73],[4,56],[37,55,60,74],[21,27],[1,23,83],[22,31,80]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v718 : List Nat := [1,4,21,22,23,31,33,35,56,59,60,70,73,100]
theorem ok718 : bound v718 10 := leaf _ [[100],[59,70],[73],[4,35,56],[33,60],[1,21],[22,31],[23]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v719 : List Nat := [1,2,4,21,22,23,25,27,30,31,33,35,37,55,56,59,60,63,70,73,74,80,83,100]
theorem ok719 : bound v719 11 := by
  apply branch v719 [63] v717 10 (by decide +kernel) ok717
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v718 _ (by decide +kernel) ok718

def v720 : List Nat := [1,4,25,31,33,35,56,59,60,63,70,73,100]
theorem ok720 : bound v720 10 := leaf _ [[1],[100],[25,63],[59,70],[73],[4,35,56],[31,60],[33]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v721 : List Nat := [2,4,21,22,23,25,27,35,37,56,59,60,63,83,100]
theorem ok721 : bound v721 10 := leaf _ [[100],[21,27],[22,25],[2,60],[37,63],[4,35,56],[23,59,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v722 : List Nat := [1,2,4,21,22,23,25,27,30,31,33,35,37,55,56,59,60,61,63,70,73,74,80,83,100,113]
theorem ok722 : bound v722 11 := by
  apply branch v722 [61,113] v719 10 (by decide +kernel) ok719
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v720 _ (by decide +kernel) ok720
  · exact trim _ v721 _ (by decide +kernel) ok721

def v723 : List Nat := [1,4,21,22,23,25,31,33,35,56,59,60,61,63,100,113]
theorem ok723 : bound v723 10 := leaf _ [[100],[25,63],[4,35,56],[33,60],[23,59],[1,21],[22,31],[61,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v724 : List Nat := [1,2,4,21,22,23,25,27,30,31,33,35,37,55,56,59,60,61,63,64,70,73,74,80,83,100,113]
theorem ok724 : bound v724 11 := by
  apply branch v724 [64] v722 10 (by decide +kernel) ok722
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v723 _ (by decide +kernel) ok723

def v725 : List Nat := [2,4,21,23,25,27,30,33,37,70,73,74,80,83,100,113]
theorem ok725 : bound v725 10 := leaf _ [[100],[4,37],[30,113],[80],[2,70],[74],[21,27],[23,83],[25,33],[73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v726 : List Nat := [1,2,4,21,22,23,25,27,30,31,33,35,37,55,56,59,60,61,63,64,70,73,74,80,83,84,100,113]
theorem ok726 : bound v726 11 := by
  apply branch v726 [84] v724 10 (by decide +kernel) ok724
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v725 _ (by decide +kernel) ok725

def v727 : List Nat := [1,2,4,55,56,59,60,61,63,64,70,73,74,80,83,84,100,113]
theorem ok727 : bound v727 10 := leaf _ [[100],[4,55],[56,60,74],[1,83],[2,63],[61,84],[59,70],[64,73],[80,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v728 : List Nat := [1,2,4,21,22,23,25,27,30,31,33,35,37,55,56,59,60,61,63,64,70,73,74,80,83,84,100,104,113]
theorem ok728 : bound v728 11 := by
  apply branch v728 [104] v726 10 (by decide +kernel) ok726
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v727 _ (by decide +kernel) ok727

def v729 : List Nat := [1,2,4,10,12,13,14,21,22,23,25,27,30,31,33,35,37,46,48,49,55,56,59,60,61,63,64,70,73,74,75,77,79,80,83,84,100,101,104,105,108,113]
theorem ok729 : bound v729 12 := by
  apply branch v729 [13,79,101] v707 11 (by decide +kernel) ok707
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v712 _ (by decide +kernel) ok712
  · exact trim _ v716 _ (by decide +kernel) ok716
  · exact trim _ v728 _ (by decide +kernel) ok728

def v730 : List Nat := [1,4,21,23,25,27,35,48,49,55,56,59,60,61,64,75,79,80,83,84,100,101,105,108,113]
theorem ok730 : bound v730 11 := leaf _ [[25],[100],[48,84],[1,21,83],[49,80],[55,61,113],[64,105],[75,101,108],[23,27,79],[56,60],[4,35,59]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v731 : List Nat := [2,4,12,13,14,21,23,30,33,37,46,48,55,56,75,79,80,83,84,100,101,104,113]
theorem ok731 : bound v731 11 := leaf _ [[2],[100],[13,21],[23,75,83],[56,84],[4,37,55],[30,104],[33,46],[48,79,101],[12,80,113],[14]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v732 : List Nat := [1,4,12,13,48,49,55,56,59,61,63,64,73,74,75,77,79,80,83,84,100,104,105,108,113]
theorem ok732 : bound v732 11 := leaf _ [[100],[104],[1,83],[56,74],[4,55,79],[59,75,108],[12,48],[49,73],[63,84],[13,64,77,80],[61,105,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v733 : List Nat := [1,4,12,13,56,59,61,64,73,74,75,79,83,84,100,104,108]
theorem ok733 : bound v733 10 := leaf _ [[12],[100],[104],[1,83],[59,73],[4,75],[56,79,108],[13,61],[64,74],[84]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v734 : List Nat := [1,4,12,13,14,48,49,55,56,59,61,63,64,73,74,75,77,79,80,83,84,100,104,105,108,113]
theorem ok734 : bound v734 11 := by
  apply branch v734 [14] v732 10 (by decide +kernel) ok732
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v733 _ (by decide +kernel) ok733

def v735 : List Nat := [1,2,4,10,12,13,14,21,22,23,25,27,28,30,31,33,35,37,46,48,49,55,56,59,60,61,63,64,70,73,74,75,77,79,80,82,83,84,100,101,104,105,108,109,113]
theorem ok735 : bound v735 12 := by
  apply branch v735 [28,82,109] v729 11 (by decide +kernel) ok729
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v730 _ (by decide +kernel) ok730
  · exact trim _ v731 _ (by decide +kernel) ok731
  · exact trim _ v734 _ (by decide +kernel) ok734

def v736 : List Nat := [1,2,21,22,25,27,28,31,33,35,37,56,59,60,61,63,64,70,73,74,82,83,84,100,101,113]
theorem ok736 : bound v736 11 := leaf _ [[100],[101],[35,56,84],[1,113],[21,27,61],[25,33],[22,31,83],[59,70,82],[2,60,74],[28,37,63],[64,73]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v737 : List Nat := [2,4,10,12,13,46,48,49,56,59,60,63,64,70,74,75,77,79,82,83,84,100,101,104,108,109,113]
theorem ok737 : bound v737 11 := leaf _ [[100],[104],[4,56,79],[74,113],[12,63],[2,64,70],[13,48,101],[46,60,84],[10,82,109],[49,75,83],[59,77,108]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v738 : List Nat := [1,2,4,10,12,13,14,21,22,23,25,27,28,30,31,33,35,36,37,46,48,49,55,56,59,60,61,63,64,70,73,74,75,77,79,80,82,83,84,100,101,104,105,108,109,113,114]
theorem ok738 : bound v738 12 := by
  apply branch v738 [36,114] v735 11 (by decide +kernel) ok735
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v736 _ (by decide +kernel) ok736
  · exact trim _ v737 _ (by decide +kernel) ok737

def v739 : List Nat := [2,4,10,12,13,21,22,23,25,27,28,35,36,37,48,49,60,64,70,74,75,100,101,104,113,114]
theorem ok739 : bound v739 11 := leaf _ [[100],[4,35],[13,21],[2,27,60],[22,25,104],[23,37,114],[64,74],[10,28,70],[12,113],[36,48],[49,75,101]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v740 : List Nat := [2,10,12,21,22,25,28,35,37,74,75,100,104,113,114]
theorem ok740 : bound v740 10 := leaf _ [[75],[100],[21,104],[35,114],[2,25],[28,37,74],[10,22],[12,113]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v741 : List Nat := [2,4,10,12,13,21,22,23,25,27,28,35,36,37,48,49,60,64,70,74,75,79,100,101,104,113,114]
theorem ok741 : bound v741 11 := by
  apply branch v741 [79] v739 10 (by decide +kernel) ok739
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v740 _ (by decide +kernel) ok740

def v742 : List Nat := [2,4,10,12,13,21,22,23,35,37,48,49,75,100,104,113,114]
theorem ok742 : bound v742 10 := leaf _ [[2],[100],[49,75],[4,35],[10,22],[12,48],[13,113],[21,104],[23,37,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v743 : List Nat := [4,21,22,23,35,36,48,49,60,64,70,75,100,101,104,113,114]
theorem ok743 : bound v743 10 := leaf _ [[60],[100],[70,113],[64,75],[4,35],[21,104],[22,114],[23,36],[48,101],[49]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v744 : List Nat := [2,4,10,12,13,21,22,23,25,27,28,35,36,37,46,48,49,60,63,64,70,74,75,79,100,101,104,113,114]
theorem ok744 : bound v744 11 := by
  apply branch v744 [46,63] v741 10 (by decide +kernel) ok741
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v742 _ (by decide +kernel) ok742
  · exact trim _ v743 _ (by decide +kernel) ok743

def v745 : List Nat := [2,21,22,35,37,46,48,60,63,74,75,79,100,104,113,114]
theorem ok745 : bound v745 10 := leaf _ [[75],[100],[74,113],[48,79],[2,60],[46,63],[21,104],[22,114],[35],[37]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v746 : List Nat := [2,4,10,12,13,21,22,23,25,27,28,35,36,37,46,48,49,60,63,64,70,74,75,77,79,100,101,104,113,114]
theorem ok746 : bound v746 11 := by
  apply branch v746 [77] v744 10 (by decide +kernel) ok744
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v745 _ (by decide +kernel) ok745

def v747 : List Nat := [1,2,4,10,12,13,14,21,22,23,25,27,28,30,31,33,35,36,37,46,48,49,55,56,59,60,61,63,64,70,73,74,75,77,79,80,82,83,84,100,101,104,105,108,109,110,113,114]
theorem ok747 : bound v747 12 := by
  apply branch v747 [110] v738 11 (by decide +kernel) ok738
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v746 _ (by decide +kernel) ok746

def v748 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,39,45,46,48,49,50,52,53,54,55,56,57,59,60,61,63,64,70,72,73,74,75,76,77,79,80,82,83,84,85,86,88,89,95,96,97,100,101,102,104,105,106,108,109,110,112,113,114]
theorem ok748 : bound v748 13 := by
  apply branch v748 [53,102] v630 12 (by decide +kernel) ok630
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v681 _ (by decide +kernel) ok681
  · exact trim _ v747 _ (by decide +kernel) ok747

def v749 : List Nat := [1,2,3,5,6,7,9,10,11,13,45,46,48,49,50,52,53,54,57,60,61,70,72,73,74,79,82,84,85,89,95,97,100,101,106,110,114]
theorem ok749 : bound v749 12 := leaf _ [[1,53,114],[50,84,95],[2,61,74],[5,60,97],[7,57,110],[3,45,100],[46,72,89],[6,49,85],[10,70,82,106],[9,54,73],[11,48,52,101],[13,79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v750 : List Nat := [2,3,5,6,7,9,45,46,48,50,52,53,57,70,72,73,74,79,82,84,97,100,101,106]
theorem ok750 : bound v750 11 := leaf _ [[2,70,106],[72,82],[5,97],[3,46,101],[52,57,100],[7,45,53],[48,50,84],[9,74],[6,73],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v751 : List Nat := [1,2,6,7,9,45,46,48,50,52,53,60,61,70,73,74,79,82,84,85,89,95,97,106,110,114]
theorem ok751 : bound v751 11 := leaf _ [[73,114],[2,61,74],[7,60,97],[84,85],[1,50],[70,82,106],[52,95],[9,45,53],[6,110],[46,79],[48,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v752 : List Nat := [1,2,3,5,6,7,9,10,11,13,45,46,48,49,50,52,53,54,57,60,61,70,72,73,74,79,80,82,84,85,86,89,95,97,100,101,106,110,114]
theorem ok752 : bound v752 12 := by
  apply branch v752 [80,86] v749 11 (by decide +kernel) ok749
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v750 _ (by decide +kernel) ok750
  · exact trim _ v751 _ (by decide +kernel) ok751

def v753 : List Nat := [1,3,5,7,9,11,13,45,48,49,50,52,53,54,57,61,72,73,74,79,80,84,86,89,95,97,100,106,114]
theorem ok753 : bound v753 11 := leaf _ [[7,97],[3,48,89],[5,73,106],[1,53,114],[50,84,95],[9,13,52],[54,61,74],[45,57,79],[49,72,86],[11,80],[100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v754 : List Nat := [1,2,3,5,6,7,9,10,11,13,45,46,48,49,50,52,53,54,57,60,61,70,72,73,74,79,80,82,84,85,86,89,95,97,100,101,106,109,110,114]
theorem ok754 : bound v754 12 := by
  apply branch v754 [109] v752 11 (by decide +kernel) ok752
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v753 _ (by decide +kernel) ok753

def v755 : List Nat := [1,2,3,5,6,9,11,13,45,46,48,49,50,53,54,57,61,95,97,100,101,106,109,114]
theorem ok755 : bound v755 11 := leaf _ [[2,61],[5,97],[6,46,109],[9,13],[100,106],[11,48,101],[3,45],[49,57],[1,50],[54,95],[53,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v756 : List Nat := [1,2,3,5,7,10,11,45,46,48,50,52,53,57,60,61,72,73,74,79,80,84,85,86,89,95,100,106,110,114]
theorem ok756 : bound v756 11 := leaf _ [[2,61,74],[1,50,84],[52,95],[80,114],[10,48,57],[45,53,79],[5,73,106,110],[7,60],[3,85],[46,72,89],[11,86,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v757 : List Nat := [2,3,5,7,11,45,46,48,50,52,53,57,79,80,84,86,89,100,114]
theorem ok757 : bound v757 10 := leaf _ [[2],[80,114],[48,50,79],[3,46,89],[5,11,86],[52,57,84],[7,45,53],[100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v758 : List Nat := [1,2,3,5,7,10,11,45,46,48,50,52,53,57,60,61,72,73,74,79,80,82,84,85,86,89,95,100,106,110,114]
theorem ok758 : bound v758 11 := by
  apply branch v758 [82] v756 10 (by decide +kernel) ok756
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v757 _ (by decide +kernel) ok757

def v759 : List Nat := [1,3,5,7,11,45,48,50,52,53,57,61,72,73,74,79,80,84,86,89,95,100,106,114]
theorem ok759 : bound v759 10 := leaf _ [[3,48,89],[45,72,100],[57,86],[7,53],[50,61,79],[74,106],[5,11,73],[1,52,84],[80,95,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v760 : List Nat := [1,2,3,5,7,10,11,45,46,48,50,52,53,57,60,61,72,73,74,79,80,82,84,85,86,89,95,100,106,109,110,114]
theorem ok760 : bound v760 11 := by
  apply branch v760 [109] v758 10 (by decide +kernel) ok758
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v759 _ (by decide +kernel) ok759

def v761 : List Nat := [1,2,3,5,7,46,48,57,61,79,80,82,84,86,89,95,100,109,114]
theorem ok761 : bound v761 10 := leaf _ [[2,61],[7,57,100],[46,79],[82,109],[1,84],[3,48,89],[5,86],[80,95,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v762 : List Nat := [1,2,3,5,7,9,10,11,45,46,48,50,52,53,57,60,61,72,73,74,79,80,82,84,85,86,89,95,100,106,109,110,114]
theorem ok762 : bound v762 11 := by
  apply branch v762 [9] v760 10 (by decide +kernel) ok760
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v761 _ (by decide +kernel) ok761

def v763 : List Nat := [2,3,11,13,45,46,48,50,53,57,70,72,73,74,80,82,84,86,89,97,100,101,106,109,114]
theorem ok763 : bound v763 11 := leaf _ [[97],[53,114],[48,50,74],[45,57,84],[13,70],[80,89],[2,109],[72,82,106],[11,73],[3,46,101],[86,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v764 : List Nat := [2,3,45,46,50,53,70,72,73,80,82,86,97,106,109,114]
theorem ok764 : bound v764 10 := leaf _ [[50],[97],[80,86],[3,45],[46,53],[73,114],[2,72,106],[70,82,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v765 : List Nat := [2,3,11,13,45,46,48,50,52,53,57,70,72,73,74,80,82,84,86,89,97,100,101,106,109,114]
theorem ok765 : bound v765 11 := by
  apply branch v765 [52] v763 10 (by decide +kernel) ok763
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v764 _ (by decide +kernel) ok764

def v766 : List Nat := [1,2,3,5,6,7,9,10,11,13,45,46,48,49,50,52,53,54,57,59,60,61,70,72,73,74,75,79,80,82,83,84,85,86,89,95,97,100,101,106,109,110,114]
theorem ok766 : bound v766 12 := by
  apply branch v766 [59,75,83] v754 11 (by decide +kernel) ok754
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v755 _ (by decide +kernel) ok755
  · exact trim _ v762 _ (by decide +kernel) ok762
  · exact trim _ v765 _ (by decide +kernel) ok765

def v767 : List Nat := [1,2,3,5,6,7,9,45,46,48,50,52,54,60,61,70,73,75,79,80,82,85,86,89,97,114]
theorem ok767 : bound v767 11 := leaf _ [[2,60],[7,85],[6,75,97],[3,86],[5,45,73],[1,80,114],[54,61,82],[9,50],[46,89],[48,52,79],[70]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v768 : List Nat := [1,3,5,7,9,45,48,50,52,54,61,73,75,79,80,86,89,97,114]
theorem ok768 : bound v768 10 := leaf _ [[54,75],[7,97],[3,86],[1,50],[9,52],[48,73],[45,79],[5,61,89],[80,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v769 : List Nat := [2,3,45,46,48,50,52,54,60,70,75,79,85,86,89,97,114]
theorem ok769 : bound v769 10 := leaf _ [[114],[2,60],[3,85],[54,86],[70,75],[79,97],[45,89],[46],[48,50],[52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v770 : List Nat := [1,2,3,5,6,7,9,45,46,48,50,52,54,60,61,70,73,75,79,80,82,85,86,89,97,109,110,114]
theorem ok770 : bound v770 11 := by
  apply branch v770 [109,110] v767 10 (by decide +kernel) ok767
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v768 _ (by decide +kernel) ok768
  · exact trim _ v769 _ (by decide +kernel) ok769

def v771 : List Nat := [1,2,5,7,9,45,46,48,50,52,54,60,61,97,109,110,114]
theorem ok771 : bound v771 10 := leaf _ [[2,61],[46,60,109],[1,114],[9,50],[48,52],[54],[5,45],[7,97],[110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v772 : List Nat := [1,3,5,6,7,50,52,60,61,70,73,75,79,80,97,109,110,114]
theorem ok772 : bound v772 10 := leaf _ [[3],[1,50],[52,61,79],[70,75],[60,80],[6,109,110],[7,73],[5,97],[114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v773 : List Nat := [1,2,3,5,6,7,9,45,46,48,49,50,52,54,60,61,70,72,73,75,79,80,82,85,86,89,97,109,110,114]
theorem ok773 : bound v773 11 := by
  apply branch v773 [49,72] v770 10 (by decide +kernel) ok770
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v771 _ (by decide +kernel) ok771
  · exact trim _ v772 _ (by decide +kernel) ok772

def v774 : List Nat := [2,3,50,52,54,60,70,72,73,75,80,82,85,86,97,109]
theorem ok774 : bound v774 10 := leaf _ [[50],[52],[3,85],[60,97],[54,70,75],[80,86],[2,72],[73,82],[109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v775 : List Nat := [2,3,5,6,7,9,70,72,73,75,79,80,82,86,89,97,109,114]
theorem ok775 : bound v775 10 := leaf _ [[3,86],[7,73],[80,89],[5,114],[2,72],[9,70],[82,109],[6,75,97],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v776 : List Nat := [1,2,3,5,6,7,9,45,46,48,49,60,61,70,72,73,75,79,85,86,89,109]
theorem ok776 : bound v776 10 := leaf _ [[1],[6,49,75],[3,86],[7,60],[5,85],[2,70,109],[9,45,72],[46,73],[48,79],[61,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v777 : List Nat := [1,2,3,45,46,48,49,70,72,73,85,86,89,109]
theorem ok777 : bound v777 9 := leaf _ [[1],[3,49,86],[72,85],[2,73],[45,70],[48,89],[46,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v778 : List Nat := [1,2,3,5,6,7,9,45,46,48,49,60,61,70,72,73,75,79,85,86,89,97,109]
theorem ok778 : bound v778 10 := by
  apply branch v778 [97] v776 9 (by decide +kernel) ok776
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v777 _ (by decide +kernel) ok777

def v779 : List Nat := [1,2,3,5,6,7,9,45,46,48,49,50,52,53,54,60,61,70,72,73,75,79,80,82,84,85,86,89,95,97,109,110,114]
theorem ok779 : bound v779 11 := by
  apply branch v779 [53,84,95] v773 10 (by decide +kernel) ok773
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v774 _ (by decide +kernel) ok774
  · exact trim _ v775 _ (by decide +kernel) ok775
  · exact trim _ v778 _ (by decide +kernel) ok778

def v780 : List Nat := [2,3,45,46,48,50,52,53,70,72,73,80,82,84,86,89,97,109,114]
theorem ok780 : bound v780 10 := leaf _ [[97],[48,50,84],[52,89],[80,86],[3,45],[46,53],[73,114],[2,72],[70,82,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v781 : List Nat := [1,2,3,5,6,7,9,45,46,48,49,50,52,53,54,60,61,70,72,73,75,79,80,82,83,84,85,86,89,95,97,109,110,114]
theorem ok781 : bound v781 11 := by
  apply branch v781 [83] v779 10 (by decide +kernel) ok779
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v780 _ (by decide +kernel) ok780

def v782 : List Nat := [1,3,45,48,49,50,52,53,54,61,75,79,80,83,84,86,89,95,97,109,114]
theorem ok782 : bound v782 10 := leaf _ [[109],[75,97],[3,49,86],[45,53,79],[1,54,83],[61,80,114],[48,50,89],[52,84,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v783 : List Nat := [1,2,3,5,6,7,9,45,46,48,49,50,52,53,54,60,61,70,72,73,75,79,80,82,83,84,85,86,89,95,97,106,109,110,114]
theorem ok783 : bound v783 11 := by
  apply branch v783 [106] v781 10 (by decide +kernel) ok781
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v782 _ (by decide +kernel) ok782

def v784 : List Nat := [1,3,5,6,7,70,72,73,75,79,80,83,84,85,86,89,95,97,109,110,114]
theorem ok784 : bound v784 10 := leaf _ [[3,85],[72,86],[5,89],[70,75],[6,109,110],[7,73],[79,97],[1,83],[84,95],[80,114]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v785 : List Nat := [1,2,3,5,6,7,9,45,46,48,49,50,52,53,54,60,61,70,72,73,74,75,79,80,82,83,84,85,86,89,95,97,106,109,110,114]
theorem ok785 : bound v785 11 := by
  apply branch v785 [74] v783 10 (by decide +kernel) ok783
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v784 _ (by decide +kernel) ok784

def v786 : List Nat := [1,2,5,6,9,10,13,48,49,50,53,54,59,60,61,70,73,74,75,79,80,82,83,85,97,100,109,114]
theorem ok786 : bound v786 11 := leaf _ [[100],[2,73],[1,53,114],[9,50,74],[6,10,48],[60,82,109],[75,97],[5,13,61],[49,70,79],[54,80,85],[59,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v787 : List Nat := [2,5,6,9,13,70,73,74,75,79,80,82,83,97,100,109,114]
theorem ok787 : bound v787 10 := leaf _ [[100],[13,80],[5,73,114],[2,74],[70,82,109],[9,83],[6,75,97],[79]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v788 : List Nat := [1,2,5,6,9,10,13,48,49,59,60,61,70,73,74,75,79,85,100,109]
theorem ok788 : bound v788 10 := leaf _ [[1],[100],[2,61,74],[5,10],[70,109],[9,73],[6,13,48,79],[59,60],[49,75],[85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v789 : List Nat := [1,2,10,13,48,49,59,70,73,74,85,100,109]
theorem ok789 : bound v789 9 := leaf _ [[1],[100],[13,48,70],[10,59],[2,73],[49,74],[85,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v790 : List Nat := [1,2,5,6,9,10,13,48,49,59,60,61,70,73,74,75,79,85,97,100,109]
theorem ok790 : bound v790 10 := by
  apply branch v790 [97] v788 9 (by decide +kernel) ok788
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v789 _ (by decide +kernel) ok789

def v791 : List Nat := [1,2,5,6,9,10,13,48,49,50,53,54,59,60,61,70,73,74,75,79,80,82,83,84,85,95,97,100,109,114]
theorem ok791 : bound v791 11 := by
  apply branch v791 [84,95] v786 10 (by decide +kernel) ok786
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v787 _ (by decide +kernel) ok787
  · exact trim _ v790 _ (by decide +kernel) ok790

def v792 : List Nat := [1,2,6,9,10,13,70,73,74,75,79,82,83,84,85,95,97,100,109,114]
theorem ok792 : bound v792 10 := leaf _ [[100],[2,74],[1,114],[6,73],[10,84],[82,95],[70,109],[9,83,85],[13,75],[79,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v793 : List Nat := [1,2,5,6,9,10,13,48,49,50,53,54,59,60,61,70,73,74,75,79,80,82,83,84,85,89,95,97,100,109,114]
theorem ok793 : bound v793 11 := by
  apply branch v793 [89] v791 10 (by decide +kernel) ok791
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v792 _ (by decide +kernel) ok792

def v794 : List Nat := [2,10,13,48,49,50,54,60,70,74,75,79,85,89,97,100,114]
theorem ok794 : bound v794 10 := leaf _ [[100],[114],[10,48,70],[2,60,74],[13,75],[79,97],[50,89],[49,85],[54]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v795 : List Nat := [1,2,5,6,9,10,13,48,49,50,53,54,59,60,61,70,73,74,75,79,80,82,83,84,85,89,95,97,100,109,110,114]
theorem ok795 : bound v795 11 := by
  apply branch v795 [110] v793 10 (by decide +kernel) ok793
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v794 _ (by decide +kernel) ok794

def v796 : List Nat := [1,2,5,9,10,13,48,49,50,54,59,75,80,82,83,85,95,97,100,110,114]
theorem ok796 : bound v796 10 := leaf _ [[2],[100],[5,97],[1,80,114],[9,13],[48,50],[10,59,82],[83,95,110],[49,75],[54,85]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v797 : List Nat := [1,2,5,6,9,50,53,54,59,60,61,70,73,74,80,82,83,84,85,89,95,97,100,110,114]
theorem ok797 : bound v797 10 := leaf _ [[100],[2,70],[6,60,97],[1,50,84],[59,74,82],[9,54,73],[80,85],[5,53,61,89],[95,114],[83,110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v798 : List Nat := [1,2,5,6,9,10,13,46,48,49,50,53,54,59,60,61,70,73,74,75,79,80,82,83,84,85,89,95,97,100,101,109,110,114]
theorem ok798 : bound v798 11 := by
  apply branch v798 [46,101] v795 10 (by decide +kernel) ok795
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v796 _ (by decide +kernel) ok796
  · exact trim _ v797 _ (by decide +kernel) ok797

def v799 : List Nat := [1,2,3,5,6,7,9,10,11,13,45,46,48,49,50,52,53,54,57,59,60,61,70,72,73,74,75,79,80,82,83,84,85,86,89,95,96,97,100,101,104,106,109,110,114]
theorem ok799 : bound v799 12 := by
  apply branch v799 [96,104] v766 11 (by decide +kernel) ok766
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v785 _ (by decide +kernel) ok785
  · exact trim _ v798 _ (by decide +kernel) ok798

def v800 : List Nat := [1,2,3,10,11,13,50,54,57,59,60,61,72,73,74,75,79,82,83,85,89,97,100,106,109]
theorem ok800 : bound v800 11 := leaf _ [[3,85],[1,50],[11,73],[57,100],[13,75],[60,79,97],[2,109],[10,59,83],[54,61,89],[72,82,106],[74]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v801 : List Nat := [1,2,10,13,50,54,59,60,61,73,74,75,79,82,83,85,89,97,100,109]
theorem ok801 : bound v801 10 := leaf _ [[100],[1,50],[10,59,83],[2,73],[13,75],[54,82,85],[60,109],[61,74],[89],[79,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v802 : List Nat := [1,2,3,10,11,13,50,54,57,59,60,61,72,73,74,75,79,82,83,85,89,97,100,104,106,109]
theorem ok802 : bound v802 11 := by
  apply branch v802 [104] v800 10 (by decide +kernel) ok800
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v801 _ (by decide +kernel) ok801

def v803 : List Nat := [2,3,10,11,13,50,54,57,59,60,72,73,75,82,83,85,97,100,106,109]
theorem ok803 : bound v803 10 := leaf _ [[50],[3,85],[13,60],[75,97],[10,57],[54,83],[2,109],[11,73],[59,72,82],[100,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v804 : List Nat := [2,10,13,50,54,59,60,73,75,82,83,85,97,100,109]
theorem ok804 : bound v804 9 := leaf _ [[50],[100],[13,60],[75,97],[2,73],[54,82,85],[10,109],[59,83]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v805 : List Nat := [2,3,10,11,13,50,54,57,59,60,72,73,75,82,83,85,97,100,104,106,109]
theorem ok805 : bound v805 10 := by
  apply branch v805 [104] v803 9 (by decide +kernel) ok803
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v804 _ (by decide +kernel) ok804

def v806 : List Nat := [2,3,11,13,72,73,74,75,79,82,83,89,97,100,104,106,109]
theorem ok806 : bound v806 10 := leaf _ [[13,75],[79,83],[97],[3,89],[2,109],[11,73],[74,82,106],[72,100],[104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v807 : List Nat := [1,2,3,10,11,13,57,59,60,61,72,73,74,75,79,85,89,97,100,106,109]
theorem ok807 : bound v807 10 := leaf _ [[1],[3,85],[13,75],[60,79,97],[2,109],[61,74],[10,57],[59,72,89],[11,73],[100,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v808 : List Nat := [1,2,10,13,59,60,61,73,74,75,79,85,89,97,100,109]
theorem ok808 : bound v808 9 := leaf _ [[1],[100],[10,59],[2,73],[85,109],[60,74],[61,89],[13,75],[79,97]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v809 : List Nat := [1,2,3,10,11,13,57,59,60,61,72,73,74,75,79,85,89,97,100,104,106,109]
theorem ok809 : bound v809 10 := by
  apply branch v809 [104] v807 9 (by decide +kernel) ok807
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v808 _ (by decide +kernel) ok808

def v810 : List Nat := [1,2,3,10,11,13,50,53,54,57,59,60,61,72,73,74,75,79,82,83,84,85,89,95,97,100,104,106,109]
theorem ok810 : bound v810 11 := by
  apply branch v810 [53,84,95] v802 10 (by decide +kernel) ok802
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v805 _ (by decide +kernel) ok805
  · exact trim _ v806 _ (by decide +kernel) ok806
  · exact trim _ v809 _ (by decide +kernel) ok809

def v811 : List Nat := [1,2,3,5,6,9,45,46,48,49,50,53,54,57,70,72,73,80,82,95,97,100,101,104,106,109]
theorem ok811 : bound v811 11 := leaf _ [[5,97],[1,50],[49,80],[53,95],[2,72,106],[3,45,100],[57,104],[9,54,70],[73,82],[6,48],[46,101,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v812 : List Nat := [1,2,3,5,6,9,45,48,49,50,53,54,57,95,97,100,101,104,106]
theorem ok812 : bound v812 10 := leaf _ [[2,106],[1,50],[53,95],[5,45],[9,54],[6,97],[3,100],[57,104],[48,101],[49]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v813 : List Nat := [1,2,5,9,45,48,49,50,54,95,97,100,104]
theorem ok813 : bound v813 9 := leaf _ [[2],[49],[45,100],[104],[5,97],[1,50],[9,54],[48],[95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v814 : List Nat := [1,3,5,9,45,48,49,50,53,54,57,95,97,100,104,106]
theorem ok814 : bound v814 9 := leaf _ [[5,97],[1,50],[53,95],[3,49],[48,54],[9,45],[57,100],[104,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v815 : List Nat := [1,2,3,5,6,9,45,46,48,49,50,53,54,57,95,97,100,101,104,106,109]
theorem ok815 : bound v815 10 := by
  apply branch v815 [46,109] v812 9 (by decide +kernel) ok812
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v813 _ (by decide +kernel) ok813
  · exact trim _ v814 _ (by decide +kernel) ok814

def v816 : List Nat := [1,2,3,5,9,45,46,48,50,53,57,72,73,80,82,95,100,104,106,109]
theorem ok816 : bound v816 10 := leaf _ [[1,80],[9,50],[53,95],[5,45,73],[2,109],[72,82,106],[3,46],[48,57],[100],[104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v817 : List Nat := [2,3,45,46,48,50,53,57,70,72,73,80,82,97,100,101,104,106,109]
theorem ok817 : bound v817 10 := leaf _ [[80],[97],[48,50],[45,53],[3,100],[57,104],[2,73,106],[46,70,109],[72,82],[101]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v818 : List Nat := [1,2,3,5,6,9,45,46,48,49,50,53,54,57,59,70,72,73,75,80,82,83,95,97,100,101,104,106,109]
theorem ok818 : bound v818 11 := by
  apply branch v818 [59,75,83] v811 10 (by decide +kernel) ok811
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v815 _ (by decide +kernel) ok815
  · exact trim _ v816 _ (by decide +kernel) ok816
  · exact trim _ v817 _ (by decide +kernel) ok817

def v819 : List Nat := [2,3,6,7,9,10,11,13,50,52,54,57,60,70,72,74,75,79,82,96,97,106,109,110,114]
theorem ok819 : bound v819 11 := leaf _ [[3],[114],[50,79],[11,96],[9,13,52],[2,72,106],[54,74,82],[70,75],[6,60,97],[10,109],[7,57,110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v820 : List Nat := [2,3,6,7,9,11,13,70,72,74,75,79,82,96,97,106,109,114]
theorem ok820 : bound v820 10 := leaf _ [[3],[114],[11,96],[7,13],[70,75],[6,79,97],[2,109],[9,72,106],[74,82]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v821 : List Nat := [2,3,6,7,9,10,11,13,50,52,54,57,60,70,72,74,75,79,82,84,96,97,106,109,110,114]
theorem ok821 : bound v821 11 := by
  apply branch v821 [84] v819 10 (by decide +kernel) ok819
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v820 _ (by decide +kernel) ok820

def v822 : List Nat := [2,3,6,9,11,13,50,54,57,97,106,109,114]
theorem ok822 : bound v822 10 := leaf _ [[3],[57],[114],[9,50],[54],[6,11],[13],[97],[2,106],[109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v823 : List Nat := [2,3,11,13,50,52,57,70,72,74,82,84,96,97,106,109,114]
theorem ok823 : bound v823 10 := leaf _ [[3],[97],[114],[50,74],[52,57,84],[13,70],[11,96],[2,109],[72,82,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v824 : List Nat := [2,3,6,7,9,10,11,13,50,52,54,57,59,60,70,72,74,75,79,82,83,84,96,97,106,109,110,114]
theorem ok824 : bound v824 11 := by
  apply branch v824 [59,83] v821 10 (by decide +kernel) ok821
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v822 _ (by decide +kernel) ok822
  · exact trim _ v823 _ (by decide +kernel) ok823

def v825 : List Nat := [1,2,3,5,6,7,9,10,11,13,14,45,46,48,49,50,52,53,54,55,57,59,60,61,70,72,73,74,75,79,80,82,83,84,85,86,89,95,96,97,100,101,104,106,109,110,112,114]
theorem ok825 : bound v825 12 := by
  apply branch v825 [14,55,112] v799 11 (by decide +kernel) ok799
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v810 _ (by decide +kernel) ok810
  · exact trim _ v818 _ (by decide +kernel) ok818
  · exact trim _ v824 _ (by decide +kernel) ok824

def v826 : List Nat := [1,3,6,7,9,10,11,14,45,48,50,52,53,54,57,59,60,61,95,96,100,101,104,106,109,110,114]
theorem ok826 : bound v826 11 := leaf _ [[3,48,101],[1,50],[9,54],[52,61],[53,95,110],[14,114],[6,10,109],[59,96],[7,11,100],[45,57,104],[60,106]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v827 : List Nat := [1,7,9,10,11,45,48,50,52,54,59,60,61,95,96,100,104,106,109,110,114]
theorem ok827 : bound v827 10 := leaf _ [[10,109],[1,114],[9,45],[48,50],[54,61],[52,95],[7,59,60],[106,110],[11,96,100],[104]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v828 : List Nat := [3,6,7,9,10,11,50,52,54,57,59,60,96,106,109,110,114]
theorem ok828 : bound v828 10 := leaf _ [[3],[114],[9,50],[54],[6,11],[10,52,57],[59,96],[60,109],[7,106,110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v829 : List Nat := [1,3,6,7,9,10,11,14,45,48,49,50,52,53,54,57,59,60,61,95,96,100,101,104,106,109,110,112,114]
theorem ok829 : bound v829 11 := by
  apply branch v829 [49,112] v826 10 (by decide +kernel) ok826
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v827 _ (by decide +kernel) ok827
  · exact trim _ v828 _ (by decide +kernel) ok828

def v830 : List Nat := [1,2,3,10,11,14,45,46,48,50,52,53,55,57,60,61,75,79,80,84,85,86,89,95,96,112,114]
theorem ok830 : bound v830 11 := leaf _ [[75],[2,60],[11,55,96],[3,85],[10,57,86],[14,45,112],[46,53,61,79],[1,80,114],[48,50,89],[52,84,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v831 : List Nat := [2,3,11,14,45,46,48,50,52,53,55,57,75,79,80,84,86,89,96,112,114]
theorem ok831 : bound v831 10 := leaf _ [[2],[75],[48,50,79],[3,86],[11,80],[57,96],[53,114],[45,84],[14,46,112],[52,55,89]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v832 : List Nat := [1,3,11,14,45,48,50,52,53,55,57,61,75,79,80,84,86,89,95,96,112,114]
theorem ok832 : bound v832 10 := leaf _ [[75],[3,86],[57,96],[11,80],[1,50,84],[52,95],[14,55,114],[45,53,79],[48,89,112],[61]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v833 : List Nat := [2,3,10,11,45,46,48,50,52,60,75,79,85,86,89,96,112,114]
theorem ok833 : bound v833 10 := leaf _ [[75],[114],[2,60],[3,85],[10,96],[11,86],[45,79],[46,89,112],[48,50],[52]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v834 : List Nat := [1,2,3,10,11,14,45,46,48,50,52,53,55,57,60,61,75,79,80,82,84,85,86,89,95,96,106,110,112,114]
theorem ok834 : bound v834 11 := by
  apply branch v834 [82,106,110] v830 10 (by decide +kernel) ok830
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v831 _ (by decide +kernel) ok831
  · exact trim _ v832 _ (by decide +kernel) ok832
  · exact trim _ v833 _ (by decide +kernel) ok833

def v835 : List Nat := [1,3,11,14,45,48,50,52,53,55,57,75,79,80,84,86,95,96,106,112,114]
theorem ok835 : bound v835 10 := leaf _ [[75],[106],[3,45],[57,96],[11,48,52],[50,79],[55,84],[14,80,86,112],[1,53,114],[95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v836 : List Nat := [1,11,14,75,79,84,86,95,96,106,114]
theorem ok836 : bound v836 9 := leaf _ [[75],[79],[106],[1,84],[95,114],[11,86],[14,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v837 : List Nat := [1,3,11,14,45,48,50,52,53,55,57,75,79,80,84,86,89,95,96,106,112,114]
theorem ok837 : bound v837 10 := by
  apply branch v837 [89] v835 9 (by decide +kernel) ok835
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v836 _ (by decide +kernel) ok836

def v838 : List Nat := [1,3,11,14,45,48,57,75,86,95,96,106]
theorem ok838 : bound v838 9 := leaf _ [[1],[75],[95],[106],[3,45],[11,48],[14,86],[57,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v839 : List Nat := [1,3,11,14,45,48,50,52,53,55,57,61,75,79,80,84,86,89,95,96,106,112,114]
theorem ok839 : bound v839 10 := by
  apply branch v839 [61] v837 9 (by decide +kernel) ok837
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v838 _ (by decide +kernel) ok838

def v840 : List Nat := [1,2,3,10,11,14,45,46,48,50,52,53,55,57,60,61,75,79,80,82,84,85,86,89,95,96,106,109,110,112,114]
theorem ok840 : bound v840 11 := by
  apply branch v840 [109] v834 10 (by decide +kernel) ok834
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v839 _ (by decide +kernel) ok839

def v841 : List Nat := [1,2,3,5,6,7,9,10,11,13,14,45,46,48,49,50,52,53,54,55,57,59,60,61,64,70,72,73,74,75,76,79,80,82,83,84,85,86,89,95,96,97,100,101,104,106,109,110,112,114]
theorem ok841 : bound v841 12 := by
  apply branch v841 [64,76] v825 11 (by decide +kernel) ok825
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v829 _ (by decide +kernel) ok829
  · exact trim _ v840 _ (by decide +kernel) ok840

def v842 : List Nat := [1,3,5,7,45,48,49,50,52,53,55,57,59,73,74,75,76,79,80,84,95,96,97,100,109]
theorem ok842 : bound v842 11 := leaf _ [[109],[49,75],[3,48],[1,80],[50,74],[52,84,95],[7,55],[5,45,53],[59,73,76],[79,97],[57,96,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v843 : List Nat := [1,3,5,7,50,52,53,55,57,73,74,75,79,80,84,95,96,97,109]
theorem ok843 : bound v843 10 := leaf _ [[3],[109],[75,97],[5,53],[7,73],[1,80],[55,96],[50,74],[52,57,79],[84,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v844 : List Nat := [1,3,45,48,49,50,52,53,55,57,59,75,76,79,80,84,95,96,97,109]
theorem ok844 : bound v844 10 := leaf _ [[109],[3,45],[49,75],[59,76],[79,97],[1,80],[55,96],[48,50,84],[53,95],[52,57]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v845 : List Nat := [1,3,5,7,45,48,49,50,52,53,55,57,59,72,73,74,75,76,79,80,84,95,96,97,100,106,109]
theorem ok845 : bound v845 11 := by
  apply branch v845 [72,106] v842 10 (by decide +kernel) ok842
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v843 _ (by decide +kernel) ok843
  · exact trim _ v844 _ (by decide +kernel) ok844

def v846 : List Nat := [1,3,5,7,48,49,55,57,59,75,79,80,84,95,96,100,109]
theorem ok846 : bound v846 10 := leaf _ [[5],[109],[1,80],[84,95],[49,75],[3,48],[7,55],[59,79],[57,96,100]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v847 : List Nat := [3,5,7,45,49,50,52,53,55,57,59,96,97,100,106,109]
theorem ok847 : bound v847 10 := leaf _ [[50],[109],[5,97],[7,100,106],[3,45],[49,53],[52,55],[57,96],[59]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v848 : List Nat := [1,3,5,7,9,45,48,49,50,52,53,54,55,57,59,72,73,74,75,76,79,80,84,95,96,97,100,106,109]
theorem ok848 : bound v848 11 := by
  apply branch v848 [9,54] v845 10 (by decide +kernel) ok845
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v846 _ (by decide +kernel) ok846
  · exact trim _ v847 _ (by decide +kernel) ok847

def v849 : List Nat := [1,5,9,48,49,50,53,54,55,59,73,74,75,79,80,84,95,97,100,109]
theorem ok849 : bound v849 10 := leaf _ [[100],[109],[5,53],[55,74],[9,97],[49,75],[59,73],[48,50,79],[1,54,80],[84,95]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v850 : List Nat := [1,3,5,7,9,45,48,49,50,52,53,54,55,57,59,72,73,74,75,76,79,80,84,95,96,97,100,104,106,109]
theorem ok850 : bound v850 11 := by
  apply branch v850 [104] v848 10 (by decide +kernel) ok848
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v849 _ (by decide +kernel) ok849

def v851 : List Nat := [3,45,48,50,52,53,55,57,72,73,74,80,84,96,97,100,104,106,109]
theorem ok851 : bound v851 10 := leaf _ [[80],[97],[109],[48,50,74],[45,53,84],[73,106],[3,100],[72,104],[52,55],[57,96]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v852 : List Nat := [1,3,5,7,9,45,48,49,50,52,53,54,55,57,59,72,73,74,75,76,79,80,83,84,95,96,97,100,104,106,109]
theorem ok852 : bound v852 11 := by
  apply branch v852 [83] v850 10 (by decide +kernel) ok850
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v851 _ (by decide +kernel) ok851

def v853 : List Nat := [2,3,6,7,9,45,46,48,49,57,59,60,64,75,76,79,82,83,84,85,89,96,97,101,106,109,110,114]
theorem ok853 : bound v853 11 := leaf _ [[114],[59,96],[2,64],[6,75,97],[9,76,83],[48,57,84],[7,106,110],[45,79,101],[3,46,89],[49,82,85],[60,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v854 : List Nat := [2,6,7,9,45,46,48,60,75,76,79,82,83,84,85,89,96,97,106,109,110,114]
theorem ok854 : bound v854 10 := leaf _ [[96],[114],[2,60,106],[6,75,83],[48,79],[45,89],[46,84],[7,76,97],[9,85],[82,109,110]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v855 : List Nat := [2,6,9,46,48,49,59,60,64,75,79,82,83,84,85,89,97,101,109,110,114]
theorem ok855 : bound v855 10 := leaf _ [[114],[2,64],[9,83,85],[6,75,97],[48,84],[59,82,110],[49,89],[46,60,79],[101,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v856 : List Nat := [2,3,6,7,9,57,59,60,64,75,76,79,82,83,84,96,97,106,109,110,114]
theorem ok856 : bound v856 10 := leaf _ [[3],[114],[57,96],[2,64],[59,60,84],[6,75,83],[79,97],[7,76],[9,106,110],[82,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v857 : List Nat := [2,3,6,7,9,45,46,48,49,57,59,60,64,75,76,79,82,83,84,85,86,89,96,97,100,101,106,109,110,112,114]
theorem ok857 : bound v857 11 := by
  apply branch v857 [86,100,112] v853 10 (by decide +kernel) ok853
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact trim _ v854 _ (by decide +kernel) ok854
  · exact trim _ v855 _ (by decide +kernel) ok855
  · exact trim _ v856 _ (by decide +kernel) ok856

def v858 : List Nat := [2,6,9,46,48,49,59,60,64,75,79,82,83,84,85,89,97,100,101,109,110,114]
theorem ok858 : bound v858 10 := leaf _ [[100],[114],[2,64],[9,83,85],[6,75,97],[48,84],[59,82,110],[49,89],[46,60,79],[101,109]] _ (by decide +kernel) (by decide +kernel) (by decide)

def v859 : List Nat := [2,3,6,7,9,45,46,48,49,57,59,60,64,75,76,79,82,83,84,85,86,89,96,97,100,101,104,106,109,110,112,114]
theorem ok859 : bound v859 11 := by
  apply branch v859 [104] v857 10 (by decide +kernel) ok857
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v858 _ (by decide +kernel) ok858

def v860 : List Nat := [1,2,3,5,6,7,9,10,11,13,14,45,46,48,49,50,52,53,54,55,57,59,60,61,64,70,72,73,74,75,76,79,80,82,83,84,85,86,89,95,96,97,100,101,104,105,106,109,110,112,113,114]
theorem ok860 : bound v860 12 := by
  apply branch v860 [105,113] v841 11 (by decide +kernel) ok841
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact trim _ v852 _ (by decide +kernel) ok852
  · exact trim _ v859 _ (by decide +kernel) ok859

def v861 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,27,28,29,30,31,33,34,35,36,37,39,45,46,48,49,50,52,53,54,55,56,57,59,60,61,63,64,70,72,73,74,75,76,77,79,80,82,83,84,85,86,88,89,95,96,97,99,100,101,102,104,105,106,108,109,110,112,113,114]
theorem ok861 : bound v861 13 := by
  apply branch v861 [99] v748 12 (by decide +kernel) ok748
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact trim _ v860 _ (by decide +kernel) ok860


theorem physical_bound (B : Box) (leg : legal B) : (marked B).card ≤ 14 :=
  physical ok861 B leg
end PEqualNP.Outside.L_meta_10025.AntipodalRoot
namespace PEqualNP.Outside.L_meta_10025.Antipodal
open Finset
def toP (c : Point) (p : Point) : Point := ((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],#[4,0,1,2,3,9,5,6,7,8,14,10,11,12,13,19,15,16,17,18,24,20,21,22,23],#[3,4,0,1,2,8,9,5,6,7,13,14,10,11,12,18,19,15,16,17,23,24,20,21,22],#[2,3,4,0,1,7,8,9,5,6,12,13,14,10,11,17,18,19,15,16,22,23,24,20,21],#[1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20],#[20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],#[24,20,21,22,23,4,0,1,2,3,9,5,6,7,8,14,10,11,12,13,19,15,16,17,18],#[23,24,20,21,22,3,4,0,1,2,8,9,5,6,7,13,14,10,11,12,18,19,15,16,17],#[22,23,24,20,21,2,3,4,0,1,7,8,9,5,6,12,13,14,10,11,17,18,19,15,16],#[21,22,23,24,20,1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15],#[15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],#[19,15,16,17,18,24,20,21,22,23,4,0,1,2,3,9,5,6,7,8,14,10,11,12,13],#[18,19,15,16,17,23,24,20,21,22,3,4,0,1,2,8,9,5,6,7,13,14,10,11,12],#[17,18,19,15,16,22,23,24,20,21,2,3,4,0,1,7,8,9,5,6,12,13,14,10,11],#[16,17,18,19,15,21,22,23,24,20,1,2,3,4,0,6,7,8,9,5,11,12,13,14,10],#[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9],#[14,10,11,12,13,19,15,16,17,18,24,20,21,22,23,4,0,1,2,3,9,5,6,7,8],#[13,14,10,11,12,18,19,15,16,17,23,24,20,21,22,3,4,0,1,2,8,9,5,6,7],#[12,13,14,10,11,17,18,19,15,16,22,23,24,20,21,2,3,4,0,1,7,8,9,5,6],#[11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,1,2,3,4,0,6,7,8,9,5],#[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4],#[9,5,6,7,8,14,10,11,12,13,19,15,16,17,18,24,20,21,22,23,4,0,1,2,3],#[8,9,5,6,7,13,14,10,11,12,18,19,15,16,17,23,24,20,21,22,3,4,0,1,2],#[7,8,9,5,6,12,13,14,10,11,17,18,19,15,16,22,23,24,20,21,2,3,4,0,1],#[6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,1,2,3,4,0]] : Array (Array Point))[c.val]!)[p.val]!
def toL (c : Point) (p : Line) : Line := ((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],#[4,0,1,2,3,9,5,6,7,8,14,10,11,12,13,19,15,16,17,18,24,20,21,22,23,25,26,27,28,29],#[3,4,0,1,2,8,9,5,6,7,13,14,10,11,12,18,19,15,16,17,23,24,20,21,22,25,26,27,28,29],#[2,3,4,0,1,7,8,9,5,6,12,13,14,10,11,17,18,19,15,16,22,23,24,20,21,25,26,27,28,29],#[1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,25,26,27,28,29],#[0,1,2,3,4,6,7,8,9,5,12,13,14,10,11,18,19,15,16,17,24,20,21,22,23,29,25,26,27,28],#[4,0,1,2,3,5,6,7,8,9,11,12,13,14,10,17,18,19,15,16,23,24,20,21,22,29,25,26,27,28],#[3,4,0,1,2,9,5,6,7,8,10,11,12,13,14,16,17,18,19,15,22,23,24,20,21,29,25,26,27,28],#[2,3,4,0,1,8,9,5,6,7,14,10,11,12,13,15,16,17,18,19,21,22,23,24,20,29,25,26,27,28],#[1,2,3,4,0,7,8,9,5,6,13,14,10,11,12,19,15,16,17,18,20,21,22,23,24,29,25,26,27,28],#[0,1,2,3,4,7,8,9,5,6,14,10,11,12,13,16,17,18,19,15,23,24,20,21,22,28,29,25,26,27],#[4,0,1,2,3,6,7,8,9,5,13,14,10,11,12,15,16,17,18,19,22,23,24,20,21,28,29,25,26,27],#[3,4,0,1,2,5,6,7,8,9,12,13,14,10,11,19,15,16,17,18,21,22,23,24,20,28,29,25,26,27],#[2,3,4,0,1,9,5,6,7,8,11,12,13,14,10,18,19,15,16,17,20,21,22,23,24,28,29,25,26,27],#[1,2,3,4,0,8,9,5,6,7,10,11,12,13,14,17,18,19,15,16,24,20,21,22,23,28,29,25,26,27],#[0,1,2,3,4,8,9,5,6,7,11,12,13,14,10,19,15,16,17,18,22,23,24,20,21,27,28,29,25,26],#[4,0,1,2,3,7,8,9,5,6,10,11,12,13,14,18,19,15,16,17,21,22,23,24,20,27,28,29,25,26],#[3,4,0,1,2,6,7,8,9,5,14,10,11,12,13,17,18,19,15,16,20,21,22,23,24,27,28,29,25,26],#[2,3,4,0,1,5,6,7,8,9,13,14,10,11,12,16,17,18,19,15,24,20,21,22,23,27,28,29,25,26],#[1,2,3,4,0,9,5,6,7,8,12,13,14,10,11,15,16,17,18,19,23,24,20,21,22,27,28,29,25,26],#[0,1,2,3,4,9,5,6,7,8,13,14,10,11,12,17,18,19,15,16,21,22,23,24,20,26,27,28,29,25],#[4,0,1,2,3,8,9,5,6,7,12,13,14,10,11,16,17,18,19,15,20,21,22,23,24,26,27,28,29,25],#[3,4,0,1,2,7,8,9,5,6,11,12,13,14,10,15,16,17,18,19,24,20,21,22,23,26,27,28,29,25],#[2,3,4,0,1,6,7,8,9,5,10,11,12,13,14,19,15,16,17,18,23,24,20,21,22,26,27,28,29,25],#[1,2,3,4,0,5,6,7,8,9,14,10,11,12,13,18,19,15,16,17,22,23,24,20,21,26,27,28,29,25]] : Array (Array Line))[c.val]!)[p.val]!
def fromP (c : Point) (p : Point) : Point := ((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],#[1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20],#[2,3,4,0,1,7,8,9,5,6,12,13,14,10,11,17,18,19,15,16,22,23,24,20,21],#[3,4,0,1,2,8,9,5,6,7,13,14,10,11,12,18,19,15,16,17,23,24,20,21,22],#[4,0,1,2,3,9,5,6,7,8,14,10,11,12,13,19,15,16,17,18,24,20,21,22,23],#[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4],#[6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,1,2,3,4,0],#[7,8,9,5,6,12,13,14,10,11,17,18,19,15,16,22,23,24,20,21,2,3,4,0,1],#[8,9,5,6,7,13,14,10,11,12,18,19,15,16,17,23,24,20,21,22,3,4,0,1,2],#[9,5,6,7,8,14,10,11,12,13,19,15,16,17,18,24,20,21,22,23,4,0,1,2,3],#[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9],#[11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,1,2,3,4,0,6,7,8,9,5],#[12,13,14,10,11,17,18,19,15,16,22,23,24,20,21,2,3,4,0,1,7,8,9,5,6],#[13,14,10,11,12,18,19,15,16,17,23,24,20,21,22,3,4,0,1,2,8,9,5,6,7],#[14,10,11,12,13,19,15,16,17,18,24,20,21,22,23,4,0,1,2,3,9,5,6,7,8],#[15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],#[16,17,18,19,15,21,22,23,24,20,1,2,3,4,0,6,7,8,9,5,11,12,13,14,10],#[17,18,19,15,16,22,23,24,20,21,2,3,4,0,1,7,8,9,5,6,12,13,14,10,11],#[18,19,15,16,17,23,24,20,21,22,3,4,0,1,2,8,9,5,6,7,13,14,10,11,12],#[19,15,16,17,18,24,20,21,22,23,4,0,1,2,3,9,5,6,7,8,14,10,11,12,13],#[20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],#[21,22,23,24,20,1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15],#[22,23,24,20,21,2,3,4,0,1,7,8,9,5,6,12,13,14,10,11,17,18,19,15,16],#[23,24,20,21,22,3,4,0,1,2,8,9,5,6,7,13,14,10,11,12,18,19,15,16,17],#[24,20,21,22,23,4,0,1,2,3,9,5,6,7,8,14,10,11,12,13,19,15,16,17,18]] : Array (Array Point))[c.val]!)[p.val]!
def fromL (c : Point) (p : Line) : Line := ((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],#[1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,25,26,27,28,29],#[2,3,4,0,1,7,8,9,5,6,12,13,14,10,11,17,18,19,15,16,22,23,24,20,21,25,26,27,28,29],#[3,4,0,1,2,8,9,5,6,7,13,14,10,11,12,18,19,15,16,17,23,24,20,21,22,25,26,27,28,29],#[4,0,1,2,3,9,5,6,7,8,14,10,11,12,13,19,15,16,17,18,24,20,21,22,23,25,26,27,28,29],#[0,1,2,3,4,9,5,6,7,8,13,14,10,11,12,17,18,19,15,16,21,22,23,24,20,26,27,28,29,25],#[1,2,3,4,0,5,6,7,8,9,14,10,11,12,13,18,19,15,16,17,22,23,24,20,21,26,27,28,29,25],#[2,3,4,0,1,6,7,8,9,5,10,11,12,13,14,19,15,16,17,18,23,24,20,21,22,26,27,28,29,25],#[3,4,0,1,2,7,8,9,5,6,11,12,13,14,10,15,16,17,18,19,24,20,21,22,23,26,27,28,29,25],#[4,0,1,2,3,8,9,5,6,7,12,13,14,10,11,16,17,18,19,15,20,21,22,23,24,26,27,28,29,25],#[0,1,2,3,4,8,9,5,6,7,11,12,13,14,10,19,15,16,17,18,22,23,24,20,21,27,28,29,25,26],#[1,2,3,4,0,9,5,6,7,8,12,13,14,10,11,15,16,17,18,19,23,24,20,21,22,27,28,29,25,26],#[2,3,4,0,1,5,6,7,8,9,13,14,10,11,12,16,17,18,19,15,24,20,21,22,23,27,28,29,25,26],#[3,4,0,1,2,6,7,8,9,5,14,10,11,12,13,17,18,19,15,16,20,21,22,23,24,27,28,29,25,26],#[4,0,1,2,3,7,8,9,5,6,10,11,12,13,14,18,19,15,16,17,21,22,23,24,20,27,28,29,25,26],#[0,1,2,3,4,7,8,9,5,6,14,10,11,12,13,16,17,18,19,15,23,24,20,21,22,28,29,25,26,27],#[1,2,3,4,0,8,9,5,6,7,10,11,12,13,14,17,18,19,15,16,24,20,21,22,23,28,29,25,26,27],#[2,3,4,0,1,9,5,6,7,8,11,12,13,14,10,18,19,15,16,17,20,21,22,23,24,28,29,25,26,27],#[3,4,0,1,2,5,6,7,8,9,12,13,14,10,11,19,15,16,17,18,21,22,23,24,20,28,29,25,26,27],#[4,0,1,2,3,6,7,8,9,5,13,14,10,11,12,15,16,17,18,19,22,23,24,20,21,28,29,25,26,27],#[0,1,2,3,4,6,7,8,9,5,12,13,14,10,11,18,19,15,16,17,24,20,21,22,23,29,25,26,27,28],#[1,2,3,4,0,7,8,9,5,6,13,14,10,11,12,19,15,16,17,18,20,21,22,23,24,29,25,26,27,28],#[2,3,4,0,1,8,9,5,6,7,14,10,11,12,13,15,16,17,18,19,21,22,23,24,20,29,25,26,27,28],#[3,4,0,1,2,9,5,6,7,8,10,11,12,13,14,16,17,18,19,15,22,23,24,20,21,29,25,26,27,28],#[4,0,1,2,3,5,6,7,8,9,11,12,13,14,10,17,18,19,15,16,23,24,20,21,22,29,25,26,27,28]] : Array (Array Line))[c.val]!)[p.val]!
set_option maxHeartbeats 0 in
theorem move_inc : ∀ c p j, inc (toP c p) (toL c j) = inc p j := by decide +kernel
theorem undoP : ∀ c p, toP c (fromP c p) = p := by decide +kernel
theorem undoL : ∀ c j, toL c (fromL c j) = j := by decide +kernel
def shift (c : Point) (B : Box) : Box := (B.1.image (toP c),B.2.image (toL c))
theorem shift_legal (c : Point) {B : Box} (h : legal B) : legal (shift c B) := by
  intro p hp j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  rw [move_inc]
  exact h _ hx _ hy
theorem shift_cover {k : Nat} (B : Fin k → Box) (c : Point)
    (h : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2) :
    ∀ p j, inc p j = false → ∃ i, p ∈ (shift c (B i)).1 ∧ j ∈ (shift c (B i)).2 := by
  intro p j h0
  have inv : inc (fromP c p) (fromL c j) = false := by
    rw [← move_inc c (fromP c p) (fromL c j),undoP,undoL]
    exact h0
  obtain ⟨i,hp,hj⟩ := h _ _ inv
  exact ⟨i,mem_image.mpr ⟨_,hp,undoP _ _⟩,mem_image.mpr ⟨_,hj,undoL _ _⟩⟩

def flipAtP (c p : Point) : Point := fromP c (flip (toP c p))
def flipAtL (c : Point) (j : Line) : Line := fromL c (flipL (toL c j))
def bothAsymmetric (c : Point) (B : Box) := (¬ ∀ p ∈ B.1, flipAtP c p ∈ B.1) ∧ (¬ ∀ j ∈ B.2, flipAtL c j ∈ B.2)
noncomputable def asymmetricSlots {k : Nat} (c : Point) (B : Fin k → Box) : Finset (Fin k) := by
  classical
  exact univ.filter fun i => bothAsymmetric c (B i)

theorem nine_at_every_center {k : Nat} (B : Fin k → Box) (leg : ∀ i, legal (B i))
    (cover : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2)
    (c : Point) : 9 ≤ (asymmetricSlots c B).card := by
  classical
  let T (i : Fin k) := shift c (B i)
  have bd := nine_of_fourteen T (shift_cover B c cover) (fun i =>
    PEqualNP.Outside.L_meta_10025.AntipodalRoot.physical_bound (T i) (shift_legal c (leg i)))
  apply bd.trans
  apply card_le_card
  intro i hi
  have act : (marked (T i)).Nonempty := (mem_filter.mp hi).2
  obtain ⟨ap,al⟩ := asymmetric (shift_legal c (leg i)) act
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_⟩
  · intro h
    apply ap
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨flipAtP c p,h p hp,undoP c _⟩
  · intro h
    apply al
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨flipAtL c j,h j hj,undoL c _⟩
end PEqualNP.Outside.L_meta_10025.Antipodal
