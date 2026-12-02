import PEqualNP.Defs
namespace PEqualNP.Outside.SyndromeTariffDec02
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
abbrev Entry := Fin 41
def words : Entry → Nat := ![1,3,5,6,15,17,18,20,51,60,85,90,102,105,255,257,258,260,272,771,780,816,1285,1290,1360,1542,1545,1632,3855,4369,4386,4420,4626,4641,4680,5140,5160,5185,13107,21845,65535]
def before : Entry → Nat := ![1766874025136433896750911497805568136923323180981774075523881651146915841,5300622075409301690252734493416704410769969542945322226571644953440747523,8834370125682169483754557489027840684616615904908870377619408255734579205,10601244150818603380505468986833408821539939085890644453143289906881495046,26503110377046508451263672467083522053849847714726611132858224767203737615,30036858427319376244765495462694658327696494076690159283905988069497569297,31803732452455810141516406960500226464619817257671933359429869720644485138,35337480502728677935018229956111362738466463619635481510477633022938316820,90110575281958128734296486388083974983089482230070477851717964208492707891,106012441508186033805054689868334088215399390858906444531432899068814950460,150184292136596881223827477313473291638482470383450796419529940347487846485,159018662262279050707582034802501132323099086288359666797149348603222425690,180221150563916257468592972776167949966178964460140955703435928416985415782,185521772639325559158845707269584654376948934003086277930007573370426163305,450552876409790643671482431940419874915447411150352389258589821042463539455,454086624460063511464984254936031011189294057512315937409637584344757371137,455853498485199945361735166433836579326217380693297711485161465995904286978,459387246535472813155236989429447715600064027055261259636209229298198118660,480589734837110019916247927403114533243143905227042548542495809111961108752,1362259873380190534394952764808093033567882172536947812228912753034272113411,1378161739606418439465710968288343146800192081165783778908627687894594355980,1441769204511330059748743782209343599729431715681127645627487427335883326256,2270433122300317557324921274680155055946470287561579687048187921723786855685,2279267492425999726808675832169182896631086903466488557425807329979521434890,2402948674185550099581239637015572666215719526135212742712479045559805543760,2724519746760381068789905529616186067135764345073895624457825506068544226822,2729820368835790370480158264109602771546534314616840946684397151021984974345,2883538409022660119497487564418687199458863431362255291254974854671766652512,6811299366900952671974763824040465167839410862684739061144563765171360567055,7719472615821079694904732333912527190217998977709370935963838933860875309329,7749509474248399071149497829375221848545695471786061095247744921930372878626,7809583191103037823639028820300611165201088459939441413815556898069368017220,8173559240281143206369716588848558201407293035221686873373476518205632680466,8200062350658189714820980261315641723461142882936413484506334742972836418081,8268970437638510636794265809730058880801152486994702673451766127367566135880,9081732489201270229299685098720620223785881150246318748192751686895147422740,9117069969703998907234703328676731586524347613865954229703229319918085739560,9161241820332409754653476116121870789947430693390498581591326361196758635585,23158417847463239084714197001737581570653996933128112807891516801582625927987,38597363079105398474523661669562635951089994888546854679819194669304376546645,115792089237316195423570985008687907853269984665640564039457584007913129639935]
def afterMerge : Entry → Nat := ![57896486333794311352466587372716853682903935386526539088661048023915243372545,86845392068340797489336539256271187196824865840259774146931384137312794509315,72370607929880460607092752159105580700848162621714555217200096736493993328645,43423027330632635391496116669943060531865157688921251186809384825976301092870,108556740104382498610858934294278053658453366453944904105413992351276163072015,61515016729656455815122063838766767018644151289971410837696716959320035688465,32567436130408630599525428349604246849661146357178106807306005048802343452690,18092651991948293717281641252438640353684443138632887877574717647983542272020,92273229072612097337109580870230885310496023050304555905567044456820790984755,27139185040313000969295436651966564575299657823729911717118268533471365038140,76893770925497989398943942613800974979744823671294902707042578143049123758165,40709295170119566795617372589867867236501864881810696378056377021337300172890,46136966538797175105809395806498326252952544141656636937216188681229843365990,67847651981914402933676096760890258847675595217759038669011411380553404252265,115341536360906404779899502576747487978016902999374105392676968798173775462655,58122644483535695381187159979641528892772918769506509384128187180586564190465,29175063884287870165590524490479008723789913836713205353737475270068871954690,14700279745827533283346737393313402227813210618167986424006187869250070774020,3844688545603528491376049072974588545609199286424842044502808092076113133840,87184631881107753729529260112740996522067674747594426895873498048891113898755,22050587848808657361715115894476675786871309521019782707424722125541687952140,5767076817038256087965762470429507438913966117379434507577774231086315864880,72653305617106556156339208222227086875673525613713204369039604767081911420165,36468829861728133553012638198293979132430566824228998040053403645370087834890,4805860682843624341097646517816900453722024041578996641681989437143048521040,43592648531142919123494148375685025612195362822294612496656728454799896937990,65303333974260146951360849330076958206918413898397014228451951154123457824265,2883560408674823446311310842297230801417591586108747060254147484077138118240,108980789870415242746057602006365077305875714635644006196556466494707084496655,61755309763756676345649884400636949702491503634160234601077217529529960108305,30998505377055862052515337593334300975699224104521968831250828067710679716130,15619047229941754114349699336904390644948024725512315632726361753939012489540,32694652677793039312804824554094888439013340842741642728694341217247945626130,59833009489587875450863548725117280050187071178689985019649375576464049705505,8269075587095344909371340444754261976192913010196125492138708140980558893640,18163326413791841739614772663580978792619191708860420201860447935438743147540,9117207470208255274346926810670262660549963255324556163829281172943023641640,58871793355393243703995432772504673064995129102889547153753590782520782361665,92633671373676988342332665170505224706511310651437579708653901380897782051635,77194137218175715920033567389636135038485418924065823633183412467609633445205,115792089237316195423570985008687907853269984665640564039457584007913129639935]
def guards : Fin 4 → Nat := ![77193548278140634891019811440146998174790848071037937906728435596610513797120,92633671368284999010157957558356857514476418291079289201016512772420208164864,108980789870415242745688360727812919613905390691156551611106029578171438858240,115341536360906404779899502576747487978015578943471689289706294188806336675840]
def rowFault : Nat := 65535
-- A board is (a,b), encoded as a+16*b. Both syndromes have four holes.
def agrees (i : Entry) (w : Fin 256) : Bool :=
  ((before i).testBit w.val == (words i).testBit (w.val % 16)) &&
    ((afterMerge i).testBit w.val == (words i).testBit ((w.val % 16) ^^^ (w.val / 16)))
theorem grounds0 : ∀ w : Fin 256, agrees 0 w = true := by decide +kernel
theorem grounds1 : ∀ w : Fin 256, agrees 1 w = true := by decide +kernel
theorem grounds2 : ∀ w : Fin 256, agrees 2 w = true := by decide +kernel
theorem grounds3 : ∀ w : Fin 256, agrees 3 w = true := by decide +kernel
theorem grounds4 : ∀ w : Fin 256, agrees 4 w = true := by decide +kernel
theorem grounds5 : ∀ w : Fin 256, agrees 5 w = true := by decide +kernel
theorem grounds6 : ∀ w : Fin 256, agrees 6 w = true := by decide +kernel
theorem grounds7 : ∀ w : Fin 256, agrees 7 w = true := by decide +kernel
theorem grounds8 : ∀ w : Fin 256, agrees 8 w = true := by decide +kernel
theorem grounds9 : ∀ w : Fin 256, agrees 9 w = true := by decide +kernel
theorem grounds10 : ∀ w : Fin 256, agrees 10 w = true := by decide +kernel
theorem grounds11 : ∀ w : Fin 256, agrees 11 w = true := by decide +kernel
theorem grounds12 : ∀ w : Fin 256, agrees 12 w = true := by decide +kernel
theorem grounds13 : ∀ w : Fin 256, agrees 13 w = true := by decide +kernel
theorem grounds14 : ∀ w : Fin 256, agrees 14 w = true := by decide +kernel
theorem grounds15 : ∀ w : Fin 256, agrees 15 w = true := by decide +kernel
theorem grounds16 : ∀ w : Fin 256, agrees 16 w = true := by decide +kernel
theorem grounds17 : ∀ w : Fin 256, agrees 17 w = true := by decide +kernel
theorem grounds18 : ∀ w : Fin 256, agrees 18 w = true := by decide +kernel
theorem grounds19 : ∀ w : Fin 256, agrees 19 w = true := by decide +kernel
theorem grounds20 : ∀ w : Fin 256, agrees 20 w = true := by decide +kernel
theorem grounds21 : ∀ w : Fin 256, agrees 21 w = true := by decide +kernel
theorem grounds22 : ∀ w : Fin 256, agrees 22 w = true := by decide +kernel
theorem grounds23 : ∀ w : Fin 256, agrees 23 w = true := by decide +kernel
theorem grounds24 : ∀ w : Fin 256, agrees 24 w = true := by decide +kernel
theorem grounds25 : ∀ w : Fin 256, agrees 25 w = true := by decide +kernel
theorem grounds26 : ∀ w : Fin 256, agrees 26 w = true := by decide +kernel
theorem grounds27 : ∀ w : Fin 256, agrees 27 w = true := by decide +kernel
theorem grounds28 : ∀ w : Fin 256, agrees 28 w = true := by decide +kernel
theorem grounds29 : ∀ w : Fin 256, agrees 29 w = true := by decide +kernel
theorem grounds30 : ∀ w : Fin 256, agrees 30 w = true := by decide +kernel
theorem grounds31 : ∀ w : Fin 256, agrees 31 w = true := by decide +kernel
theorem grounds32 : ∀ w : Fin 256, agrees 32 w = true := by decide +kernel
theorem grounds33 : ∀ w : Fin 256, agrees 33 w = true := by decide +kernel
theorem grounds34 : ∀ w : Fin 256, agrees 34 w = true := by decide +kernel
theorem grounds35 : ∀ w : Fin 256, agrees 35 w = true := by decide +kernel
theorem grounds36 : ∀ w : Fin 256, agrees 36 w = true := by decide +kernel
theorem grounds37 : ∀ w : Fin 256, agrees 37 w = true := by decide +kernel
theorem grounds38 : ∀ w : Fin 256, agrees 38 w = true := by decide +kernel
theorem grounds39 : ∀ w : Fin 256, agrees 39 w = true := by decide +kernel
theorem grounds40 : ∀ w : Fin 256, agrees 40 w = true := by decide +kernel
theorem grounds (i : Entry) (w : Fin 256) : agrees i w = true := by
  fin_cases i
  · exact grounds0 w
  · exact grounds1 w
  · exact grounds2 w
  · exact grounds3 w
  · exact grounds4 w
  · exact grounds5 w
  · exact grounds6 w
  · exact grounds7 w
  · exact grounds8 w
  · exact grounds9 w
  · exact grounds10 w
  · exact grounds11 w
  · exact grounds12 w
  · exact grounds13 w
  · exact grounds14 w
  · exact grounds15 w
  · exact grounds16 w
  · exact grounds17 w
  · exact grounds18 w
  · exact grounds19 w
  · exact grounds20 w
  · exact grounds21 w
  · exact grounds22 w
  · exact grounds23 w
  · exact grounds24 w
  · exact grounds25 w
  · exact grounds26 w
  · exact grounds27 w
  · exact grounds28 w
  · exact grounds29 w
  · exact grounds30 w
  · exact grounds31 w
  · exact grounds32 w
  · exact grounds33 w
  · exact grounds34 w
  · exact grounds35 w
  · exact grounds36 w
  · exact grounds37 w
  · exact grounds38 w
  · exact grounds39 w
  · exact grounds40 w
theorem rowGrounds : ∀ w : Fin 256, rowFault.testBit w.val = decide (w.val / 16 = 0) := by decide +kernel
theorem guardGrounds : ∀ h : Fin 4, ∀ w : Fin 256, (guards h).testBit w.val =
    (((w.val % 16).testBit h.val) && ((w.val / 16).testBit h.val)) := by decide +kernel
-- Sources consist of the previous threshold clauses, the new row, and four collision guards.
def faults (prev : List Entry) : List Nat := prev.map before ++ [rowFault,guards 0,guards 1,guards 2,guards 3]
def coveredExcept (xs : List Nat) (i j : Nat) : Nat :=
  (xs.zipIdx.foldl (fun u s => if s.2 = i ∨ s.2 = j then u else u ||| s.1) 0)
def detects (available : Nat) (goal : Entry) : Bool :=
  (available &&& afterMerge goal) != afterMerge goal
def singleOmit (prev goal : List Entry) : Bool :=
  let fs := faults prev
  (List.range fs.length).all (fun i => goal.all (detects (coveredExcept fs i i)))
def doubleOmit (prev goal : List Entry) : Bool :=
  let fs := faults prev
  (List.range fs.length).all (fun i => (List.range i).all
    (fun j => goal.all (detects (coveredExcept fs i j))))
def twoGoals : List Entry := [1,2,3,5,6,7,15,16,17,18]
def threeGoals : List Entry := [4,8,9,10,11,12,13,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37]
def coordinates : List Entry := [39,38,28,14]
def menus2 : Fin 30 → List Entry := ![[1,2,18],[1,3,18],[1,5,17],[1,6,17],[1,7,15],[1,7,16],[1,7,17],[1,7,18],[1,17,18],[2,3,18],[2,5,16],[2,6,15],[2,6,16],[2,6,17],[2,6,18],[2,7,16],[2,16,18],[3,5,15],[3,5,16],[3,5,17],[3,5,18],[3,6,15],[3,7,15],[3,15,18],[5,6,17],[5,7,16],[5,16,17],[6,7,15],[6,15,17],[7,15,16]]
def menus3 : Fin 15 → List Entry := ![[4,21,37],[4,24,33],[4,27,29],[8,20,37],[8,22,34],[8,26,31],[9,19,37],[10,19,36],[10,23,33],[10,26,30],[11,22,33],[12,26,29],[13,19,35],[13,22,32],[13,25,29]]
theorem pairRow : singleOmit [0] twoGoals = true := by decide +kernel
theorem triple0 : doubleOmit (menus2 0) threeGoals = true := by decide +kernel
theorem triple1 : doubleOmit (menus2 1) threeGoals = true := by decide +kernel
theorem triple2 : doubleOmit (menus2 2) threeGoals = true := by decide +kernel
theorem triple3 : doubleOmit (menus2 3) threeGoals = true := by decide +kernel
theorem triple4 : doubleOmit (menus2 4) threeGoals = true := by decide +kernel
theorem triple5 : doubleOmit (menus2 5) threeGoals = true := by decide +kernel
theorem triple6 : doubleOmit (menus2 6) threeGoals = true := by decide +kernel
theorem triple7 : doubleOmit (menus2 7) threeGoals = true := by decide +kernel
theorem triple8 : doubleOmit (menus2 8) threeGoals = true := by decide +kernel
theorem triple9 : doubleOmit (menus2 9) threeGoals = true := by decide +kernel
theorem triple10 : doubleOmit (menus2 10) threeGoals = true := by decide +kernel
theorem triple11 : doubleOmit (menus2 11) threeGoals = true := by decide +kernel
theorem triple12 : doubleOmit (menus2 12) threeGoals = true := by decide +kernel
theorem triple13 : doubleOmit (menus2 13) threeGoals = true := by decide +kernel
theorem triple14 : doubleOmit (menus2 14) threeGoals = true := by decide +kernel
theorem triple15 : doubleOmit (menus2 15) threeGoals = true := by decide +kernel
theorem triple16 : doubleOmit (menus2 16) threeGoals = true := by decide +kernel
theorem triple17 : doubleOmit (menus2 17) threeGoals = true := by decide +kernel
theorem triple18 : doubleOmit (menus2 18) threeGoals = true := by decide +kernel
theorem triple19 : doubleOmit (menus2 19) threeGoals = true := by decide +kernel
theorem triple20 : doubleOmit (menus2 20) threeGoals = true := by decide +kernel
theorem triple21 : doubleOmit (menus2 21) threeGoals = true := by decide +kernel
theorem triple22 : doubleOmit (menus2 22) threeGoals = true := by decide +kernel
theorem triple23 : doubleOmit (menus2 23) threeGoals = true := by decide +kernel
theorem triple24 : doubleOmit (menus2 24) threeGoals = true := by decide +kernel
theorem triple25 : doubleOmit (menus2 25) threeGoals = true := by decide +kernel
theorem triple26 : doubleOmit (menus2 26) threeGoals = true := by decide +kernel
theorem triple27 : doubleOmit (menus2 27) threeGoals = true := by decide +kernel
theorem triple28 : doubleOmit (menus2 28) threeGoals = true := by decide +kernel
theorem triple29 : doubleOmit (menus2 29) threeGoals = true := by decide +kernel
theorem triple (i : Fin 30) : doubleOmit (menus2 i) threeGoals = true := by
  fin_cases i
  · exact triple0
  · exact triple1
  · exact triple2
  · exact triple3
  · exact triple4
  · exact triple5
  · exact triple6
  · exact triple7
  · exact triple8
  · exact triple9
  · exact triple10
  · exact triple11
  · exact triple12
  · exact triple13
  · exact triple14
  · exact triple15
  · exact triple16
  · exact triple17
  · exact triple18
  · exact triple19
  · exact triple20
  · exact triple21
  · exact triple22
  · exact triple23
  · exact triple24
  · exact triple25
  · exact triple26
  · exact triple27
  · exact triple28
  · exact triple29
theorem four : ∀ i : Fin 15, singleOmit (menus3 i) coordinates = true := by decide +kernel
theorem five : singleOmit coordinates [40] = true := by decide +kernel
-- In a component containing r first-occurrence outputs, the first costs at least m−1
-- binary lines if it needs m sources. Each of the remaining r−1 outputs is a distinct line.
-- Thus each component saves at most overlapping prefixes as (m−2)*components + roots.
theorem phaseAccounting (n2 n3 n4 n5 c2 c3 c4 total : Nat)
    (a : 4*c2+3 ≤ n2) (b : 5*c3+3 ≤ n3) (c : 6*c4+4 ≤ n4)
    (last : 8 ≤ n5) (bank : 81+n2+n3+n4+n5 ≤ total) :
    99+4*c2+5*c3+6*c4 ≤ total := by omega
theorem finalUnitsMustShare (n2 n3 n4 n5 c2 c3 c4 total : Nat)
    (a : 4*c2+3 ≤ n2) (b : 5*c3+3 ≤ n3) (c : 6*c4+4 ≤ n4)
    (last : 8 ≤ n5) (bank : 81+n2+n3+n4+n5 ≤ total)
    (h2 : 1 ≤ c2) (h3 : 1 ≤ c3) (budget : total ≤ 123) :
    c4 ≤ 2 ∧ (c4 = 2 → c2 = 1 ∧ c3 = 1) := by omega
end PEqualNP.Outside.SyndromeTariffDec02
