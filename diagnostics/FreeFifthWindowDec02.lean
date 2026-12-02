import PEqualNP.Defs
namespace PEqualNP.Outside.FreeFifthWindowDec02
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev Cell := Fin 5 × Fin 4
abbrev Cl := PEqualNP.ProofComplexity.Clause Cell
def idx (v : Cell) : Fin 20 := ⟨4*v.1.val+v.2.val,by have := v.1.isLt; have := v.2.isLt; omega⟩
def sat (c : Cl) (w : Nat) := ∃ l ∈ c, w.testBit (idx l.1).val = l.2
def properWord (w : Nat) : Bool := decide (w < 2^20) && (List.range 5).all (fun p =>
 let m := (w >>> (4*p)) % 16
 m == 0 || m == 1 || m == 2 || m == 4 || m == 8)
def satisfies (w p n : Nat) : Bool := (w &&& p != 0) || (w &&& n != n)
def live (w : Nat) : Bool := properWord w && satisfies w 720931 0 && satisfies w 493587 524288 &&
 satisfies w 860748 131072 && satisfies w 917644 0
def chart (w : Nat) : List Nat → Bool
 | [] => (List.range 5).any (fun p => ((w >>> (4*p)) % 16) == 0)
 | v::vs => ((w >>> (4*(v/4))) % 16 == 0) || (w.testBit v &&
    ((w &&& (69905 <<< (v%4)) != (1 <<< v)) || chart w vs))
def guard (h w : Nat) := if h=8 then w.testBit 8 else if h=9 then !(w.testBit 8) else true
def decode (n : Nat) : List Nat := [n%20,(n/20)%20,(n/400)%20,(n/8000)%20]
def certBit {a b : Nat} (e : a &&& b = a) {i : Nat} (h : a.testBit i = true) :
    b.testBit i = true := by
 have q := congrArg (fun n : Nat => n.testBit i) e
 simpa [Nat.testBit_and,h] using q
def catalog8 : Array Nat := #[122428,114828,122048,106848,114068,106468,154428,146828,154048,138848,146068,138468,61628,54028,61248,46048,53268,45668,157628,150028,157248,142048,149268,141668,63228,55628,62848,47648,54868,47268,127228,119628,126848,111648,118868,111268,120908,113308,120528,105328,112548,104948,152908,145308,152528,137328,144548,136948,29708,22108,29328,14128,21348,13748,157708,150108,157328,142128,149348,141748,31308,23708,30928,15728,22948,15348,127308,119708,126928,111728,118948,111348,57068,49468,56688,41488,48708,41108,153068,145468,152688,137488,144708,137108,26668,19068,26288,11088,18308,10708,154668,147068,154288,139088,146308,138708,31468,23868,31088,15888,23108,15508,63468,55868,63088,47888,55108,47508,57148,49548,56768,41568,48788,41188,121148,113548,120768,105568,112788,105188,26748,19148,26368,11168,18388,10788,122748,115148,122368,107168,114388,106788,29948,22348,29568,14368,21588,13988,61948,54348,61568,46368,53588,45988]
def hit8 (i : Fin 144) (w : Nat) := chart w (decode (catalog8[i.val]!))
def catalog9 : Array Nat := #[122409,114809,121649,98849,113669,98469,154409,146809,153649,130849,145669,130469,61609,54009,60849,38049,52869,37669,157609,150009,156849,134049,148869,133669,63209,55609,62449,39649,54469,39269,127209,119609,126449,103649,118469,103269,120889,113289,120129,97329,112149,96949,152889,145289,152129,129329,144149,128949,29689,22089,28929,6129,20949,5749,157689,150089,156929,134129,148949,133749,31289,23689,30529,7729,22549,7349,127289,119689,126529,103729,118549,103349,57049,49449,56289,33489,48309,33109,153049,145449,152289,129489,144309,129109,26649,19049,25889,3089,17909,2709,154649,147049,153889,131089,145909,130709,31449,23849,30689,7889,22709,7509,63449,55849,62689,39889,54709,39509,57129,49529,56369,33569,48389,33189,121129,113529,120369,97569,112389,97189,26729,19129,25969,3169,17989,2789,122729,115129,121969,99169,113989,98789,29929,22329,29169,6369,21189,5989,61929,54329,61169,38369,53189,37989]
def hit9 (i : Fin 144) (w : Nat) := chart w (decode (catalog9[i.val]!))
def catalog10 : Array Nat := #[122010,106810,121630,98830,105670,98070,154010,138810,153630,130830,137670,130070,61210,46010,60830,38030,44870,37270,157210,142010,156830,134030,140870,133270,62810,47610,62430,39630,46470,38870,126810,111610,126430,103630,110470,102870,120490,105290,120110,97310,104150,96550,152490,137290,152110,129310,136150,128550,29290,14090,28910,6110,12950,5350,157290,142090,156910,134110,140950,133350,30890,15690,30510,7710,14550,6950,126890,111690,126510,103710,110550,102950,56650,41450,56270,33470,40310,32710,152650,137450,152270,129470,136310,128710,26250,11050,25870,3070,9910,2310,154250,139050,153870,131070,137910,130310,31050,15850,30670,7870,14710,7110,63050,47850,62670,39870,46710,39110,56730,41530,56350,33550,40390,32790,120730,105530,120350,97550,104390,96790,26330,11130,25950,3150,9990,2390,122330,107130,121950,99150,105990,98390,29530,14330,29150,6350,13190,5590,61530,46330,61150,38350,45190,37590]
def hit10 (i : Fin 144) (w : Nat) := chart w (decode (catalog10[i.val]!))
def catalog11 : Array Nat := #[114011,106411,113631,98431,105651,98051,146011,138411,145631,130431,137651,130051,53211,45611,52831,37631,44851,37251,149211,141611,148831,133631,140851,133251,54811,47211,54431,39231,46451,38851,118811,111211,118431,103231,110451,102851,112491,104891,112111,96911,104131,96531,144491,136891,144111,128911,136131,128531,21291,13691,20911,5711,12931,5331,149291,141691,148911,133711,140931,133331,22891,15291,22511,7311,14531,6931,118891,111291,118511,103311,110531,102931,48651,41051,48271,33071,40291,32691,144651,137051,144271,129071,136291,128691,18251,10651,17871,2671,9891,2291,146251,138651,145871,130671,137891,130291,23051,15451,22671,7471,14691,7091,55051,47451,54671,39471,46691,39091,48731,41131,48351,33151,40371,32771,112731,105131,112351,97151,104371,96771,18331,10731,17951,2751,9971,2371,114331,106731,113951,98751,105971,98371,21531,13931,21151,5951,13171,5571,53531,45931,53151,37951,45171,37571]
def hit11 (i : Fin 144) (w : Nat) := chart w (decode (catalog11[i.val]!))
def catalog12 : Array Nat := #[90432,82832,90052,74852,82072,74472,154432,146832,154052,138852,146072,138472,60032,52432,59652,44452,51672,44072,156032,148432,155652,140452,147672,140072,63232,55632,62852,47652,54872,47272,95232,87632,94852,79652,86872,79272,88912,81312,88532,73332,80552,72952,152912,145312,152532,137332,144552,136952,28112,20512,27732,12532,19752,12152,156112,148512,155732,140532,147752,140152,31312,23712,30932,15732,22952,15352,95312,87712,94932,79732,86952,79352,56992,49392,56612,41412,48632,41032,152992,145392,152612,137412,144632,137032,26592,18992,26212,11012,18232,10632,154592,146992,154212,139012,146232,138632,31392,23792,31012,15812,23032,15432,63392,55792,63012,47812,55032,47432,57152,49552,56772,41572,48792,41192,89152,81552,88772,73572,80792,73192,26752,19152,26372,11172,18392,10792,90752,83152,90372,75172,82392,74792,28352,20752,27972,12772,19992,12392,60352,52752,59972,44772,51992,44392]
def hit12 (i : Fin 144) (w : Nat) := chart w (decode (catalog12[i.val]!))
def catalog13 : Array Nat := #[90413,82813,89653,66853,81673,66473,154413,146813,153653,130853,145673,130473,60013,52413,59253,36453,51273,36073,156013,148413,155253,132453,147273,132073,63213,55613,62453,39653,54473,39273,95213,87613,94453,71653,86473,71273,88893,81293,88133,65333,80153,64953,152893,145293,152133,129333,144153,128953,28093,20493,27333,4533,19353,4153,156093,148493,155333,132533,147353,132153,31293,23693,30533,7733,22553,7353,95293,87693,94533,71733,86553,71353,56973,49373,56213,33413,48233,33033,152973,145373,152213,129413,144233,129033,26573,18973,25813,3013,17833,2633,154573,146973,153813,131013,145833,130633,31373,23773,30613,7813,22633,7433,63373,55773,62613,39813,54633,39433,57133,49533,56373,33573,48393,33193,89133,81533,88373,65573,80393,65193,26733,19133,25973,3173,17993,2793,90733,83133,89973,67173,81993,66793,28333,20733,27573,4773,19593,4393,60333,52733,59573,36773,51593,36393]
def hit13 (i : Fin 144) (w : Nat) := chart w (decode (catalog13[i.val]!))
def catalog14 : Array Nat := #[90014,74814,89634,66834,73674,66074,154014,138814,153634,130834,137674,130074,59614,44414,59234,36434,43274,35674,155614,140414,155234,132434,139274,131674,62814,47614,62434,39634,46474,38874,94814,79614,94434,71634,78474,70874,88494,73294,88114,65314,72154,64554,152494,137294,152114,129314,136154,128554,27694,12494,27314,4514,11354,3754,155694,140494,155314,132514,139354,131754,30894,15694,30514,7714,14554,6954,94894,79694,94514,71714,78554,70954,56574,41374,56194,33394,40234,32634,152574,137374,152194,129394,136234,128634,26174,10974,25794,2994,9834,2234,154174,138974,153794,130994,137834,130234,30974,15774,30594,7794,14634,7034,62974,47774,62594,39794,46634,39034,56734,41534,56354,33554,40394,32794,88734,73534,88354,65554,72394,64794,26334,11134,25954,3154,9994,2394,90334,75134,89954,67154,73994,66394,27934,12734,27554,4754,11594,3994,59934,44734,59554,36754,43594,35994]
def hit14 (i : Fin 144) (w : Nat) := chart w (decode (catalog14[i.val]!))
def catalog15 : Array Nat := #[82015,74415,81635,66435,73655,66055,146015,138415,145635,130435,137655,130055,51615,44015,51235,36035,43255,35655,147615,140015,147235,132035,139255,131655,54815,47215,54435,39235,46455,38855,86815,79215,86435,71235,78455,70855,80495,72895,80115,64915,72135,64535,144495,136895,144115,128915,136135,128535,19695,12095,19315,4115,11335,3735,147695,140095,147315,132115,139335,131735,22895,15295,22515,7315,14535,6935,86895,79295,86515,71315,78535,70935,48575,40975,48195,32995,40215,32615,144575,136975,144195,128995,136215,128615,18175,10575,17795,2595,9815,2215,146175,138575,145795,130595,137815,130215,22975,15375,22595,7395,14615,7015,54975,47375,54595,39395,46615,39015,48735,41135,48355,33155,40375,32775,80735,73135,80355,65155,72375,64775,18335,10735,17955,2755,9975,2375,82335,74735,81955,66755,73975,66375,19935,12335,19555,4355,11575,3975,51935,44335,51555,36355,43575,35975]
def hit15 (i : Fin 144) (w : Nat) := chart w (decode (catalog15[i.val]!))
namespace H8
def words : Array Nat := #[74116,75844,82568,98836,147736,147848,270721,272401,295489,540962,541201,541313]
def word (i : Fin 12) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[593,113]
def map8 : Array Nat := #[0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0]
def fee8 (k : Fin 2) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 12), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[3072,2052,1280,1032,12]
def map9 : Array Nat := #[2,0,3,0,1,1,2,0,3,0,1,1,0,2,0,3,1,1,0,2,0,3,1,1,2,0,3,0,1,1,2,0,3,0,1,1,3,3,2,2,1,1,3,3,2,2,1,1,3,3,2,2,1,1,3,3,2,2,1,1,3,3,2,2,1,1,3,3,2,2,1,1,0,0,0,1,2,3,0,0,0,1,2,3,0,0,0,1,3,2,0,0,0,1,3,2,0,0,1,0,3,2,0,0,1,0,3,2,3,4,2,2,0,0,3,4,2,2,0,0,3,4,2,2,0,0,3,4,2,2,0,0,4,3,2,2,0,0,4,3,2,2,0,0]
def fee9 (k : Fin 5) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 5 := Fin.ofNat 5 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 12), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[0]
def map10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee10 (k : Fin 1) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 12), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[128,2]
def map11 : Array Nat := #[0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0]
def fee11 (k : Fin 2) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 12), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[0]
def map12 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee12 (k : Fin 1) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 12), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[192,65,3]
def map13 : Array Nat := #[0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,1,0,0,2,2,0,1,0,0,2,2,1,0,0,0,2,2,1,0,0,0,2,2,1,0,0,0,2,2,1,0,1,1,0,0,0,2,1,1,0,0,0,2,1,1,0,0,0,2,1,1,0,0,0,2,1,1,0,0,2,0,1,1,0,0,2,0,2,1,0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,1,2,0,0,0,0,1,2,0,0,0,0]
def fee13 (k : Fin 3) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 12), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[2084,52,3072,2560,1040,528]
def map14 : Array Nat := #[2,2,3,3,1,0,2,2,3,3,1,0,2,2,3,3,1,0,2,2,3,3,1,0,2,2,3,3,0,1,2,2,3,3,0,1,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,5,1,2,0,0,0,5,1,2,0,0,0,5,1,2,0,0,0,5,1,2,0,0,0,1,5,0,2,0,0,1,5,0,2,0,0,0,0,0,1,2,3,0,0,0,1,2,3,0,0,1,0,2,3,0,0,1,0,2,3,0,0,1,0,3,2,0,0,1,0,3,2]
def fee14 (k : Fin 6) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 6 := Fin.ofNat 6 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 12), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[256,8]
def map15 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee15 (k : Fin 2) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 12), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[3574,3573,3566,3565,3511,3503,3447,3439,3326,3325,3263,3199,1534,1533,1471,1407,4050,4049,4042,4041,3987,3979,3923,3915,3802,3801,3739,3675,3030,3029,3022,3021,2967,2959,2903,2895,2782,2781,2719,2655,2010,2009,1947,1883,990,989,927,863]
def bound (j : Fin 48) := upper[j.val]!
def joined (x9 : Fin 5) (x10 : Fin 1) (x11 : Fin 2) (x12 : Fin 1) (x13 : Fin 3) (x14 : Fin 6) (x15 : Fin 2) : Nat := fee9 x9 ||| fee10 x10 ||| fee11 x11 ||| fee12 x12 ||| fee13 x13 ||| fee14 x14 ||| fee15 x15
theorem liftUnion : ∀ (x9 : Fin 5) (x10 : Fin 1) (x11 : Fin 2) (x12 : Fin 1) (x13 : Fin 3) (x14 : Fin 6) (x15 : Fin 2), ∃ q : Fin 48, joined x9 x10 x11 x12 x13 x14 x15 &&& bound q = joined x9 x10 x11 x12 x13 x14 x15 := by decide +kernel
theorem separates : ∀ (owner : Fin 2) (q : Fin 48), ∃ e : Fin 12, (fee8 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 12, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit8 k8 (word i) = true) ∧
        (sat c (word i) → hit9 k9 (word i) = true ∨ hit10 k10 (word i) = true ∨ hit11 k11 (word i) = true ∨ hit12 k12 (word i) = true ∨ hit13 k13 (word i) = true ∨ hit14 k14 (word i) = true ∨ hit15 k15 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)
 obtain ⟨e,he,dist⟩ := separates (choice8 k8) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers8 k8 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers9 k9 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers10 k10 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers11 k11 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers12 k12 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers13 k13 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers14 k14 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers15 k15 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H8
namespace H9
def words : Array Nat := #[74776,74881,82456,82504,98836,136232,136328,266818,295489,528930,529026,533505,541313,557588]
def word (i : Fin 14) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[0]
def map8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee8 (k : Fin 1) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 14), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[9876,1692,13952,10112,5768,1928]
def map9 : Array Nat := #[3,2,0,0,0,1,3,2,0,0,0,1,2,3,0,0,0,1,2,3,0,0,0,1,3,2,0,0,1,0,3,2,0,0,1,0,0,0,5,5,2,2,0,0,5,5,2,2,0,0,5,5,2,2,0,0,5,5,2,2,0,0,5,5,2,2,0,0,5,5,2,2,0,0,4,1,3,0,0,0,4,1,3,0,0,0,1,4,0,3,0,0,1,4,0,3,0,0,1,4,0,3,0,0,1,4,0,3,0,1,3,3,2,2,0,1,3,3,2,2,1,0,3,3,2,2,1,0,3,3,2,2,1,0,3,3,2,2,1,0,3,3,2,2]
def fee9 (k : Fin 6) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 6 := Fin.ofNat 6 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 14), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[2114,2080,2049,96,65,3]
def map10 : Array Nat := #[0,0,0,0,4,3,0,0,0,0,4,3,0,0,0,0,3,4,0,0,0,0,3,4,0,0,0,0,4,3,0,0,0,0,4,3,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,0,3,0,2,0,0,0,3,0,2,0,0,1,0,2,0,0,0,1,0,2,0,0,0,3,0,5,0,0,0,3,0,5,0,0,0,5,5,1,3,0,0,5,5,1,3,0,0,5,5,1,3,0,0,5,5,1,3,0,0,5,5,3,1,0,0,5,5,3,1,0,0]
def fee10 (k : Fin 6) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 6 := Fin.ofNat 6 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 14), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[0]
def map11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee11 (k : Fin 1) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 14), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[1664,1088,544,96]
def map12 : Array Nat := #[0,0,0,0,3,1,0,0,0,0,3,1,0,0,0,0,1,3,0,0,0,0,1,3,0,0,0,0,3,1,0,0,0,0,3,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,0,0,0,3,0,0,0,0,0,3,0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,3,0,0,0,0,0,3,0,0,0,2,3,0,0,0,0,2,3,0,0,0,0,2,3,0,0,0,0,2,3,0,0,0,0,3,2,0,0,0,0,3,2,0,0,0,0]
def fee12 (k : Fin 4) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 4 := Fin.ofNat 4 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 14), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[2050,2049,3]
def map13 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0]
def fee13 (k : Fin 3) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 14), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[4104,12]
def map14 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee14 (k : Fin 2) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 14), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[8448,8208]
def map15 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee15 (k : Fin 2) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 14), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[16362,16361,16331,16299,16122,16121,16091,16059,14315,14075,12270,12269,12239,12207,12030,12029,11999,11967,10223,9983,15723,15483,15211,14971,11631,11391,11119,10879]
def bound (j : Fin 28) := upper[j.val]!
def joined (x8 : Fin 1) (x10 : Fin 6) (x11 : Fin 1) (x12 : Fin 4) (x13 : Fin 3) (x14 : Fin 2) (x15 : Fin 2) : Nat := fee8 x8 ||| fee10 x10 ||| fee11 x11 ||| fee12 x12 ||| fee13 x13 ||| fee14 x14 ||| fee15 x15
theorem liftUnion : ∀ (x8 : Fin 1) (x10 : Fin 6) (x11 : Fin 1) (x12 : Fin 4) (x13 : Fin 3) (x14 : Fin 2) (x15 : Fin 2), ∃ q : Fin 28, joined x8 x10 x11 x12 x13 x14 x15 &&& bound q = joined x8 x10 x11 x12 x13 x14 x15 := by decide +kernel
theorem separates : ∀ (owner : Fin 6) (q : Fin 28), ∃ e : Fin 14, (fee9 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 14, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit9 k9 (word i) = true) ∧
        (sat c (word i) → hit8 k8 (word i) = true ∨ hit10 k10 (word i) = true ∨ hit11 k11 (word i) = true ∨ hit12 k12 (word i) = true ∨ hit13 k13 (word i) = true ∨ hit14 k14 (word i) = true ∨ hit15 k15 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice8 k8) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)
 obtain ⟨e,he,dist⟩ := separates (choice9 k9) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers9 k9 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice8 k8) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers8 k8 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers10 k10 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers11 k11 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers12 k12 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers13 k13 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers14 k14 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers15 k15 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H9
namespace H10
def words : Array Nat := #[70785,74884,75796,75844,136232,136260,137282,140417,268322,268354,271489,529442,529538,533528,533520,525329,5250,6180]
def word (i : Fin 18) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[0]
def map8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee8 (k : Fin 1) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 18), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[0]
def map9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee9 (k : Fin 1) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 18), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[128034,113698,105507,97314,99379,58530,50339,35891,70818,66738,25650,5283]
def map10 : Array Nat := #[6,6,3,3,0,10,6,6,3,3,0,10,6,6,3,3,10,0,6,6,3,3,10,0,6,6,3,3,0,10,6,6,3,3,0,10,0,0,7,7,11,0,0,0,7,7,11,0,0,0,7,7,2,8,0,0,7,7,2,8,0,0,7,7,2,8,0,0,7,7,2,8,2,4,5,5,0,0,2,4,5,5,0,0,7,2,5,5,0,0,7,2,5,5,0,0,4,2,5,5,0,0,4,2,5,5,0,0,2,2,9,9,0,3,2,2,9,9,0,3,2,2,9,9,0,1,2,2,9,9,0,1,2,2,9,9,1,0,2,2,9,9,1,0]
def fee10 (k : Fin 12) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 12 := Fin.ofNat 12 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 18), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[131840,131084,832,584,131136]
def map11 : Array Nat := #[0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,1,1,0,0,3,3,1,1,0,0,3,3,1,1,0,0,3,3,1,1,0,0,3,3,1,1,0,0,3,3,1,1,0,0,3,3,2,0,0,1,0,0,2,0,0,1,0,0,0,2,1,1,0,0,0,2,1,1,0,0,4,0,1,0,0,0,4,0,1,0,0,0,1,1,4,4,0,0,1,1,4,4,0,0,1,1,4,4,0,0,1,1,4,4,0,0,1,1,4,4,0,0,1,1,4,4,0,0]
def fee11 (k : Fin 5) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 5 := Fin.ofNat 5 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 18), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[229489,104769,101185,235521,230145,166161,104481,34865,33377]
def map12 : Array Nat := #[2,1,0,0,0,0,2,1,0,0,0,0,1,2,0,0,0,0,1,2,0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,5,5,8,8,1,1,5,5,8,8,1,1,5,5,8,8,1,1,5,5,8,8,1,1,5,5,8,8,1,1,5,5,8,8,1,1,0,0,6,0,2,0,0,0,6,0,2,0,0,0,7,6,4,2,0,0,7,6,4,2,0,0,0,6,0,4,0,0,0,6,0,4,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3]
def fee12 (k : Fin 9) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 9 := Fin.ofNat 9 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 18), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[58498,49294,57476]
def map13 : Array Nat := #[0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,1,2,1,1,0,0,1,2,1,1,0,0,2,1,1,1,0,0,2,1,1,1,0,0,1,2,1,1,0,0,1,2,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee13 (k : Fin 3) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 18), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[32768]
def map14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee14 (k : Fin 1) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 18), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[32768]
def map15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee15 (k : Fin 1) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 18), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[261583,257999,262083,262051,261835,261295,255987,255739,255231,252879,252847,246783,192475,131043,131019,130795,121839,261347,261061,261029,260813,254965,254717,252143,192435,191903,191679,191453,190191,183263,183231,130021,129997,129773,61427,61179,52223,260325,191731,191413,182527,60405,60157,190709]
def bound (j : Fin 44) := upper[j.val]!
def joined (x8 : Fin 1) (x9 : Fin 1) (x11 : Fin 5) (x12 : Fin 9) (x13 : Fin 3) (x14 : Fin 1) (x15 : Fin 1) : Nat := fee8 x8 ||| fee9 x9 ||| fee11 x11 ||| fee12 x12 ||| fee13 x13 ||| fee14 x14 ||| fee15 x15
theorem liftUnion : ∀ (x8 : Fin 1) (x9 : Fin 1) (x11 : Fin 5) (x12 : Fin 9) (x13 : Fin 3) (x14 : Fin 1) (x15 : Fin 1), ∃ q : Fin 44, joined x8 x9 x11 x12 x13 x14 x15 &&& bound q = joined x8 x9 x11 x12 x13 x14 x15 := by decide +kernel
theorem separates : ∀ (owner : Fin 12) (q : Fin 44), ∃ e : Fin 18, (fee10 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 18, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit10 k10 (word i) = true) ∧
        (sat c (word i) → hit8 k8 (word i) = true ∨ hit9 k9 (word i) = true ∨ hit11 k11 (word i) = true ∨ hit12 k12 (word i) = true ∨ hit13 k13 (word i) = true ∨ hit14 k14 (word i) = true ∨ hit15 k15 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice8 k8) (choice9 k9) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)
 obtain ⟨e,he,dist⟩ := separates (choice10 k10) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers10 k10 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice8 k8) (choice9 k9) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers8 k8 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers9 k9 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers11 k11 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers12 k12 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers13 k13 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers14 k14 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers15 k15 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H10
namespace H11
def words : Array Nat := #[74776,74881,136232,136328,137284,268328,268354,529442,530468,533521,5160,5250,6180]
def word (i : Fin 13) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[0]
def map8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee8 (k : Fin 1) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 13), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[0]
def map9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee9 (k : Fin 1) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 13), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[3084,3075,3584,3200,2058,1156,1033,514,513]
def map10 : Array Nat := #[7,7,3,3,6,0,7,7,3,3,6,0,7,7,3,3,0,6,7,7,3,3,0,6,7,7,3,3,6,0,7,7,3,3,6,0,8,8,5,5,4,0,8,8,5,5,4,0,8,8,5,5,0,4,8,8,5,5,0,4,8,8,5,5,4,0,8,8,5,5,4,0,3,0,7,1,0,0,3,0,7,1,0,0,5,0,8,1,0,0,5,0,8,1,0,0,0,3,1,2,0,0,0,3,1,2,0,0,1,1,0,0,2,3,1,1,0,0,2,3,1,1,0,0,2,3,1,1,0,0,2,3,1,1,0,0,3,2,1,1,0,0,3,2]
def fee10 (k : Fin 9) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 9 := Fin.ofNat 9 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 13), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[4448,4400,368]
def map11 : Array Nat := #[0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,1,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0]
def fee11 (k : Fin 3) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 13), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[7552,7264,7188,7180,5508,5284,4516,4448,4400,1068,368,2240]
def map12 : Array Nat := #[11,0,8,2,9,9,11,0,8,2,9,9,0,11,2,8,9,9,0,11,2,8,9,9,11,0,2,8,9,9,11,0,2,8,9,9,4,5,10,10,3,3,4,5,10,10,3,3,4,6,10,10,3,3,4,6,10,10,3,3,5,4,10,10,3,3,5,4,10,10,3,3,0,0,0,3,7,8,0,0,0,3,7,8,0,0,4,3,6,10,0,0,4,3,6,10,0,0,3,0,8,7,0,0,3,0,8,7,2,3,1,1,0,0,2,3,1,1,0,0,2,3,1,1,0,0,2,3,1,1,0,0,3,2,1,1,0,0,3,2,1,1,0,0]
def fee12 (k : Fin 12) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 12 := Fin.ofNat 12 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 13), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[514,513,3]
def map13 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0]
def fee13 (k : Fin 3) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 13), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[0]
def map14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee14 (k : Fin 1) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 13), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[0]
def map15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee15 (k : Fin 1) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 13), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[8110,8109,8103,8079,8046,8045,7998,7997,7855,7599,7535,7487,7087,6063,3966,3965,3455,8162,8161,8114,8113,8035,7987,7910,7909,7787,7711,7651,7603,7399,7019,6971,6118,6117,6070,6069,5995,5947,5607,5559,4082,4081,3955,3571,2939,2038,2037,1915,1527,7830,7829,7319,3790,3789,3787,3279]
def bound (j : Fin 56) := upper[j.val]!
def joined (x8 : Fin 1) (x9 : Fin 1) (x10 : Fin 9) (x12 : Fin 12) (x13 : Fin 3) (x14 : Fin 1) (x15 : Fin 1) : Nat := fee8 x8 ||| fee9 x9 ||| fee10 x10 ||| fee12 x12 ||| fee13 x13 ||| fee14 x14 ||| fee15 x15
theorem liftUnion : ∀ (x8 : Fin 1) (x9 : Fin 1) (x10 : Fin 9) (x12 : Fin 12) (x13 : Fin 3) (x14 : Fin 1) (x15 : Fin 1), ∃ q : Fin 56, joined x8 x9 x10 x12 x13 x14 x15 &&& bound q = joined x8 x9 x10 x12 x13 x14 x15 := by decide +kernel
theorem separates : ∀ (owner : Fin 3) (q : Fin 56), ∃ e : Fin 13, (fee11 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 13, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit11 k11 (word i) = true) ∧
        (sat c (word i) → hit8 k8 (word i) = true ∨ hit9 k9 (word i) = true ∨ hit10 k10 (word i) = true ∨ hit12 k12 (word i) = true ∨ hit13 k13 (word i) = true ∨ hit14 k14 (word i) = true ∨ hit15 k15 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice8 k8) (choice9 k9) (choice10 k10) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)
 obtain ⟨e,he,dist⟩ := separates (choice11 k11) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers11 k11 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice8 k8) (choice9 k9) (choice10 k10) (choice12 k12) (choice13 k13) (choice14 k14) (choice15 k15)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers8 k8 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers9 k9 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers10 k10 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers12 k12 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers13 k13 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers14 k14 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers15 k15 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H11
namespace H12
def words : Array Nat := #[136328,137284,268324,268354,529442,529538,530468,5160]
def word (i : Fin 8) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[0]
def map8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee8 (k : Fin 1) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 8), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[0]
def map9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee9 (k : Fin 1) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 8), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[176,129,33]
def map10 : Array Nat := #[0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,1,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0]
def fee10 (k : Fin 3) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 8), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[76,74,70]
def map11 : Array Nat := #[0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,2,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0]
def fee11 (k : Fin 3) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 8), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[240,148,140,84,76,74,70,130,129,33,24]
def map12 : Array Nat := #[10,0,6,6,8,8,10,0,6,6,8,8,0,10,6,6,8,8,0,10,6,6,8,8,10,0,6,6,8,8,10,0,6,6,8,8,3,0,5,5,9,9,3,0,5,5,9,9,0,3,5,5,9,9,0,3,5,5,9,9,1,0,5,5,9,9,1,0,5,5,9,9,0,0,0,8,4,6,0,0,0,8,4,6,0,0,0,9,3,5,0,0,0,9,3,5,0,0,8,0,5,4,0,0,8,0,5,4,7,8,2,2,0,0,7,8,2,2,0,0,7,8,2,2,0,0,7,8,2,2,0,0,8,7,2,2,0,0,8,7,2,2,0,0]
def fee12 (k : Fin 11) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 11 := Fin.ofNat 11 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 8), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[0]
def map13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee13 (k : Fin 1) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 8), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[0]
def map14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee14 (k : Fin 1) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 8), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[0]
def map15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee15 (k : Fin 1) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 8), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[252,250,246,205,203,199,109,107,103]
def bound (j : Fin 9) := upper[j.val]!
def joined (x8 : Fin 1) (x9 : Fin 1) (x10 : Fin 3) (x11 : Fin 3) (x13 : Fin 1) (x14 : Fin 1) (x15 : Fin 1) : Nat := fee8 x8 ||| fee9 x9 ||| fee10 x10 ||| fee11 x11 ||| fee13 x13 ||| fee14 x14 ||| fee15 x15
theorem liftUnion : ∀ (x8 : Fin 1) (x9 : Fin 1) (x10 : Fin 3) (x11 : Fin 3) (x13 : Fin 1) (x14 : Fin 1) (x15 : Fin 1), ∃ q : Fin 9, joined x8 x9 x10 x11 x13 x14 x15 &&& bound q = joined x8 x9 x10 x11 x13 x14 x15 := by decide +kernel
theorem separates : ∀ (owner : Fin 11) (q : Fin 9), ∃ e : Fin 8, (fee12 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 8, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit12 k12 (word i) = true) ∧
        (sat c (word i) → hit8 k8 (word i) = true ∨ hit9 k9 (word i) = true ∨ hit10 k10 (word i) = true ∨ hit11 k11 (word i) = true ∨ hit13 k13 (word i) = true ∨ hit14 k14 (word i) = true ∨ hit15 k15 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice13 k13) (choice14 k14) (choice15 k15)
 obtain ⟨e,he,dist⟩ := separates (choice12 k12) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers12 k12 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice13 k13) (choice14 k14) (choice15 k15)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers8 k8 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers9 k9 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers10 k10 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers11 k11 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers13 k13 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers14 k14 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers15 k15 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H12
namespace H13
def words : Array Nat := #[74776,74881,75844,136232,137282,140417,268322,272401,533528,533633,5250]
def word (i : Fin 11) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[0]
def map8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee8 (k : Fin 1) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 11), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[0]
def map9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee9 (k : Fin 1) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 11), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[1792,1568,1538,1064,1027,800,546,289,35,264]
def map10 : Array Nat := #[2,6,0,0,7,9,2,6,0,0,7,9,6,2,0,0,9,7,6,2,0,0,9,7,6,2,0,0,7,9,6,2,0,0,7,9,4,7,3,3,6,0,4,7,3,3,6,0,7,4,3,3,0,6,7,4,3,3,0,6,4,7,3,3,2,1,4,7,3,3,2,1,0,3,6,7,0,0,0,3,6,7,0,0,3,0,7,6,0,0,3,0,7,6,0,0,3,0,8,5,0,0,3,0,8,5,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0,4,4,3,3,0,0]
def fee10 (k : Fin 10) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 10 := Fin.ofNat 10 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 11), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[80,20,128]
def map11 : Array Nat := #[2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,0,0,2,1,0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,1,2,0,0,0,0,1,2,0,0,0,1,0,0,2,0,0,1,0,0,2,0,0,1,0,0,2,0,0,1,0,0,2,0,1,0,0,0,0,2,1,0,0,0,0,2]
def fee11 (k : Fin 3) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 11), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[1104,1048,72]
def map12 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee12 (k : Fin 3) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 11), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[674,417,39,800]
def map13 : Array Nat := #[0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,1,1,2,2,0,0,0,0,0,1,0,2,0,0,0,1,0,2,0,0,1,0,0,2,0,0,1,0,0,2,0,0,2,3,2,0,0,0,2,3,2,0,2,2,0,0,3,3,2,2,0,0,3,3,2,2,0,0,3,3,2,2,0,0,3,3,2,2,0,0,3,3,2,2,0,0,3,3]
def fee13 (k : Fin 4) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 4 := Fin.ofNat 4 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 11), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[0]
def map14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee14 (k : Fin 1) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 11), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[0]
def map15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee15 (k : Fin 1) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 11), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[2032,1976,1912,1908,1884,1852,1778,1722,1660,1658,1654,1630,1598,1521,1465,1401,1397,1341,1267,1211,1147,1143,1119,1087,892,638,381,127,1992,1768,1738,1496,1272,1227,1000,746,489,235]
def bound (j : Fin 38) := upper[j.val]!
def joined (x8 : Fin 1) (x9 : Fin 1) (x10 : Fin 10) (x11 : Fin 3) (x12 : Fin 3) (x14 : Fin 1) (x15 : Fin 1) : Nat := fee8 x8 ||| fee9 x9 ||| fee10 x10 ||| fee11 x11 ||| fee12 x12 ||| fee14 x14 ||| fee15 x15
theorem liftUnion : ∀ (x8 : Fin 1) (x9 : Fin 1) (x10 : Fin 10) (x11 : Fin 3) (x12 : Fin 3) (x14 : Fin 1) (x15 : Fin 1), ∃ q : Fin 38, joined x8 x9 x10 x11 x12 x14 x15 &&& bound q = joined x8 x9 x10 x11 x12 x14 x15 := by decide +kernel
theorem separates : ∀ (owner : Fin 4) (q : Fin 38), ∃ e : Fin 11, (fee13 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 11, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit13 k13 (word i) = true) ∧
        (sat c (word i) → hit8 k8 (word i) = true ∨ hit9 k9 (word i) = true ∨ hit10 k10 (word i) = true ∨ hit11 k11 (word i) = true ∨ hit12 k12 (word i) = true ∨ hit14 k14 (word i) = true ∨ hit15 k15 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice14 k14) (choice15 k15)
 obtain ⟨e,he,dist⟩ := separates (choice13 k13) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers13 k13 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice14 k14) (choice15 k15)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers8 k8 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers9 k9 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers10 k10 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers11 k11 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers12 k12 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers14 k14 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers15 k15 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H13
namespace H14
def words : Array Nat := #[82456,82504,82568,83988,98836,98820,137282,268324,280594,295441,295489,541313]
def word (i : Fin 12) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[0]
def map8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee8 (k : Fin 1) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 12), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[561,53,51,23,2084,2054,1058,2560,1536]
def map9 : Array Nat := #[8,7,0,0,1,3,8,7,0,0,1,3,7,8,0,0,1,3,7,8,0,0,1,3,8,7,0,0,3,1,8,7,0,0,3,1,0,0,6,6,4,4,0,0,6,6,4,4,0,0,6,6,4,4,0,0,6,6,4,4,0,0,6,6,4,4,0,0,6,6,4,4,0,0,5,3,8,0,0,0,5,3,8,0,0,0,2,5,0,6,0,0,2,5,0,6,0,0,3,5,0,8,0,0,3,5,0,8,0,3,8,6,4,4,0,3,8,6,4,4,2,1,8,6,4,4,2,1,8,6,4,4,3,0,6,8,4,4,3,0,6,8,4,4]
def fee9 (k : Fin 9) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 9 := Fin.ofNat 9 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 12), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[0]
def map10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee10 (k : Fin 1) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 12), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[384,320,264,136]
def map11 : Array Nat := #[0,0,1,1,3,3,0,0,1,1,3,3,0,0,1,1,3,3,0,0,1,1,3,3,0,0,1,1,3,3,0,0,1,1,3,3,2,2,0,0,0,1,2,2,0,0,0,1,2,2,0,0,1,0,2,2,0,0,1,0,2,2,0,0,0,1,2,2,0,0,0,1,1,0,0,0,2,2,1,0,0,0,2,2,0,1,0,0,2,2,0,1,0,0,2,2,1,0,0,0,2,2,1,0,0,0,2,2,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0,2,2,1,1,0,0]
def fee11 (k : Fin 4) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 4 := Fin.ofNat 4 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 12), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[128,64]
def map12 : Array Nat := #[1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee12 (k : Fin 2) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 12), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[0]
def map13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee13 (k : Fin 1) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 12), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[2318,271]
def map14 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee14 (k : Fin 2) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 12), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[560,1536,1056]
def map15 : Array Nat := #[0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,0,0,2,2,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1]
def fee15 (k : Fin 3) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 12), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[3062,3006,2942,2814,2037,2035,2007,1981,1979,1951,1917,1915,1887,1789,1787,1759,1527,1471,1407,1279,1015,959,895,767,4068,4038,4012,3982,3948,3918,3820,3790,3558,3502,3438,3310]
def bound (j : Fin 36) := upper[j.val]!
def joined (x8 : Fin 1) (x9 : Fin 9) (x10 : Fin 1) (x11 : Fin 4) (x12 : Fin 2) (x13 : Fin 1) (x15 : Fin 3) : Nat := fee8 x8 ||| fee9 x9 ||| fee10 x10 ||| fee11 x11 ||| fee12 x12 ||| fee13 x13 ||| fee15 x15
theorem liftUnion : ∀ (x8 : Fin 1) (x9 : Fin 9) (x10 : Fin 1) (x11 : Fin 4) (x12 : Fin 2) (x13 : Fin 1) (x15 : Fin 3), ∃ q : Fin 36, joined x8 x9 x10 x11 x12 x13 x15 &&& bound q = joined x8 x9 x10 x11 x12 x13 x15 := by decide +kernel
theorem separates : ∀ (owner : Fin 2) (q : Fin 36), ∃ e : Fin 12, (fee14 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 12, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit14 k14 (word i) = true) ∧
        (sat c (word i) → hit8 k8 (word i) = true ∨ hit9 k9 (word i) = true ∨ hit10 k10 (word i) = true ∨ hit11 k11 (word i) = true ∨ hit12 k12 (word i) = true ∨ hit13 k13 (word i) = true ∨ hit15 k15 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice15 k15)
 obtain ⟨e,he,dist⟩ := separates (choice14 k14) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers14 k14 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice15 k15)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers8 k8 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers9 k9 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers10 k10 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers11 k11 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers12 k12 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers13 k13 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers15 k15 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H14
namespace H15
def words : Array Nat := #[74881,82456,82568,98884,164888,295441,295489,295553,533528,541201,541185,558098]
def word (i : Fin 12) := words[i.val]!
theorem inputs : ∀ j, live (word j) = true := by decide +kernel
def fees8 : Array Nat := #[0]
def map8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee8 (k : Fin 1) := fees8[k.val]!
def choice8 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map8[k.val]!)
theorem covers8 : ∀ (k : Fin 144) (j : Fin 12), hit8 k (word j) = true → (fee8 (choice8 k)).testBit j.val = true := by decide +kernel
def fees9 : Array Nat := #[1696,1632,1570,736,1156,1096,200,10,6]
def map9 : Array Nat := #[1,0,5,5,8,4,1,0,5,5,8,4,0,3,5,5,4,8,0,3,5,5,4,8,3,0,5,5,8,4,3,0,5,5,8,4,2,2,5,5,4,4,2,2,5,5,4,4,2,2,5,5,4,4,2,2,5,5,4,4,2,2,5,5,4,4,2,2,5,5,4,4,0,0,0,8,3,6,0,0,0,8,3,6,0,0,2,4,0,6,0,0,2,4,0,6,0,0,8,0,6,3,0,0,8,0,6,3,7,8,3,1,0,0,7,8,3,1,0,0,7,8,1,3,0,0,7,8,1,3,0,0,8,7,1,3,0,0,8,7,1,3,0,0]
def fee9 (k : Fin 9) := fees9[k.val]!
def choice9 (k : Fin 144) : Fin 9 := Fin.ofNat 9 (map9[k.val]!)
theorem covers9 : ∀ (k : Fin 144) (j : Fin 12), hit9 k (word j) = true → (fee9 (choice9 k)).testBit j.val = true := by decide +kernel
def fees10 : Array Nat := #[2304,2064,272,1]
def map10 : Array Nat := #[3,3,0,0,2,2,3,3,0,0,2,2,3,3,0,0,2,2,3,3,0,0,2,2,3,3,0,0,2,2,3,3,0,0,2,2,0,2,0,0,3,0,0,2,0,0,3,0,0,1,0,0,0,3,0,1,0,0,0,3,1,0,0,0,3,0,1,0,0,0,3,0,0,0,3,0,1,1,0,0,3,0,1,1,0,0,0,3,1,1,0,0,0,3,1,1,0,0,3,0,1,1,0,0,3,0,1,1,3,3,0,1,0,0,3,3,0,1,0,0,3,3,1,0,0,0,3,3,1,0,0,0,3,3,0,1,0,0,3,3,0,1,0,0]
def fee10 (k : Fin 4) := fees10[k.val]!
def choice10 (k : Fin 144) : Fin 4 := Fin.ofNat 4 (map10[k.val]!)
theorem covers10 : ∀ (k : Fin 144) (j : Fin 12), hit10 k (word j) = true → (fee10 (choice10 k)).testBit j.val = true := by decide +kernel
def fees11 : Array Nat := #[0]
def map11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee11 (k : Fin 1) := fees11[k.val]!
def choice11 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map11[k.val]!)
theorem covers11 : ∀ (k : Fin 144) (j : Fin 12), hit11 k (word j) = true → (fee11 (choice11 k)).testBit j.val = true := by decide +kernel
def fees12 : Array Nat := #[0]
def map12 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def fee12 (k : Fin 1) := fees12[k.val]!
def choice12 (k : Fin 144) : Fin 1 := Fin.ofNat 1 (map12[k.val]!)
theorem covers12 : ∀ (k : Fin 144) (j : Fin 12), hit12 k (word j) = true → (fee12 (choice12 k)).testBit j.val = true := by decide +kernel
def fees13 : Array Nat := #[256,1]
def map13 : Array Nat := #[1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0]
def fee13 (k : Fin 2) := fees13[k.val]!
def choice13 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map13[k.val]!)
theorem covers13 : ∀ (k : Fin 144) (j : Fin 12), hit13 k (word j) = true → (fee13 (choice13 k)).testBit j.val = true := by decide +kernel
def fees14 : Array Nat := #[1538,1028,6]
def map14 : Array Nat := #[0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,1,2,0,0,0,0,1,2,0,0,0,0,2,1,0,0,0,0,2,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0]
def fee14 (k : Fin 3) := fees14[k.val]!
def choice14 (k : Fin 144) : Fin 3 := Fin.ofNat 3 (map14[k.val]!)
theorem covers14 : ∀ (k : Fin 144) (j : Fin 12), hit14 k (word j) = true → (fee14 (choice14 k)).testBit j.val = true := by decide +kernel
def fees15 : Array Nat := #[2288,2264]
def map15 : Array Nat := #[0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0]
def fee15 (k : Fin 2) := fees15[k.val]!
def choice15 (k : Fin 144) : Fin 2 := Fin.ofNat 2 (map15[k.val]!)
theorem covers15 : ∀ (k : Fin 144) (j : Fin 12), hit15 k (word j) = true → (fee15 (choice15 k)).testBit j.val = true := by decide +kernel
def upper : Array Nat := #[4084,4082,4069,4067,4058,4043,4022,4007,3958,3943,3829,3827,3803,3767,3703,3062,3047,2807,2037,2035,2011,1975,1911,1015,3548,3533,3422,3407,3293,3167,2526,2511,2271,1501,1375,479]
def bound (j : Fin 36) := upper[j.val]!
def joined (x8 : Fin 1) (x9 : Fin 9) (x10 : Fin 4) (x11 : Fin 1) (x12 : Fin 1) (x13 : Fin 2) (x14 : Fin 3) : Nat := fee8 x8 ||| fee9 x9 ||| fee10 x10 ||| fee11 x11 ||| fee12 x12 ||| fee13 x13 ||| fee14 x14
theorem liftUnion : ∀ (x8 : Fin 1) (x9 : Fin 9) (x10 : Fin 4) (x11 : Fin 1) (x12 : Fin 1) (x13 : Fin 2) (x14 : Fin 3), ∃ q : Fin 36, joined x8 x9 x10 x11 x12 x13 x14 &&& bound q = joined x8 x9 x10 x11 x12 x13 x14 := by decide +kernel
theorem separates : ∀ (owner : Fin 2) (q : Fin 36), ∃ e : Fin 12, (fee15 owner).testBit e.val = false ∧ ∀ v : Fin 20, ∃ j : Fin 12, (bound q).testBit j.val = false ∧ (word e).testBit v.val = (word j).testBit v.val := by decide +kernel
theorem obstruction (c : Cl) (k8 : Fin 144) (k9 : Fin 144) (k10 : Fin 144) (k11 : Fin 144) (k12 : Fin 144) (k13 : Fin 144) (k14 : Fin 144) (k15 : Fin 144) :
    ¬ (∀ i, (¬ sat c (word i) → hit15 k15 (word i) = true) ∧
        (sat c (word i) → hit8 k8 (word i) = true ∨ hit9 k9 (word i) = true ∨ hit10 k10 (word i) = true ∨ hit11 k11 (word i) = true ∨ hit12 k12 (word i) = true ∨ hit13 k13 (word i) = true ∨ hit14 k14 (word i) = true)) := by
 intro cover
 obtain ⟨q,hq⟩ := liftUnion (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14)
 obtain ⟨e,he,dist⟩ := separates (choice15 k15) q
 have hits : sat c (word e) := by
  by_contra hn
  have t := covers15 k15 e ((cover e).1 hn)
  simp [he] at t
 obtain ⟨l,mem,hl⟩ := hits
 obtain ⟨i,hi,eq⟩ := dist (idx l.1)
 have usable : sat c (word i) := ⟨l,mem,eq.symm.trans hl⟩
 have tt := (cover i).2 usable
 have hu : (joined (choice8 k8) (choice9 k9) (choice10 k10) (choice11 k11) (choice12 k12) (choice13 k13) (choice14 k14)).testBit i.val = true := by
  rcases tt with t | t | t | t | t | t | t
  · have hh := covers8 k8 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers9 k9 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers10 k10 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers11 k11 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers12 k12 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers13 k13 i t
    simp [joined,Nat.testBit_or,hh]
  · have hh := covers14 k14 i t
    simp [joined,Nat.testBit_or,hh]
 have contradiction := certBit hq hu
 simp [hi] at contradiction
end H15
end PEqualNP.Outside.FreeFifthWindowDec02
