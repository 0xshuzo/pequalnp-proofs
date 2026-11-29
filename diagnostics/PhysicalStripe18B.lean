import PEqualNP.Defs
namespace StripeCover
open Finset
def colour (x : Finset (Fin 3)) : Fin 3 :=
  if x={1} ∨ x={1,2} then 1 else if x={2} ∨ x={0,2} then 2 else 0
theorem chain : ∀ x y : Finset (Fin 3), colour x=colour y → x⊆y ∨ y⊆x := by decide +kernel
theorem crownSlots {k : Nat} (pool : Finset (Fin k)) (reads : Fin k → Fin 5 → Bool)
    (dist : ∀ a b : Fin 5, a≠b → ∃ t∈pool, reads t a=true ∧ reads t b=false) :
    4 ≤ pool.card := by
  classical
  by_contra! small
  have bound : pool.card ≤ 3 := by omega
  let idx (t : pool) : Fin 3 := Fin.castLE bound ((pool.orderIsoOfFin rfl).symm t)
  have inj : Function.Injective idx := (Fin.castLE_injective bound).comp (pool.orderIsoOfFin rfl).symm.injective
  let code (a : Fin 5) := (univ.filter (fun t : pool => reads t.val a=true)).image idx
  have cut (a b : Fin 5) (ne : a≠b) : ¬code a ⊆ code b := by
    intro sub
    obtain ⟨t,ht,yes,no⟩ := dist a b ne
    let u : pool := ⟨t,ht⟩
    have hu : idx u ∈ code a := mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,yes⟩,rfl⟩
    obtain ⟨v,hv,eq⟩ := mem_image.mp (sub hu)
    have vu := inj eq
    subst v
    have bad := (mem_filter.mp hv).2
    change reads t b=true at bad
    simp [no] at bad
  have unique : Function.Injective (fun a => colour (code a)) := by
    intro a b eq
    by_contra ne
    rcases chain _ _ eq with h|h
    · exact cut a b ne h
    · exact cut b a (Ne.symm ne) h
  have h := Fintype.card_le_of_injective _ unique
  simp at h
end StripeCover
namespace TwoStripes
open Finset
abbrev X := Fin 32
abbrev Y := Fin 16
abbrev Point := Fin 25
abbrev Line := Fin 30
abbrev Extra := Fin 20
def masks : Array (Array Nat) := #[#[0,31,992,1023,31744,31775,32736,32767,1015808,1015839,1016800,1016831,1047552,1047583,1048544,1048575],#[1082401,1082430,1083329,1083358,1112097,1112126,1113025,1113054,2032673,2032702,2033601,2033630,2062369,2062398,2063297,2063326],#[2164802,2164829,2165666,2165693,2192450,2192477,2193314,2193341,3049538,3049565,3050402,3050429,3077186,3077213,3078050,3078077],#[3247203,3247228,3248003,3248028,3272803,3272828,3273603,3273628,4066403,4066428,4067203,4067228,4092003,4092028,4092803,4092828],#[4329604,4329627,4330340,4330363,4353156,4353179,4353892,4353915,5083268,5083291,5084004,5084027,5106820,5106843,5107556,5107579],#[5412005,5412026,5412677,5412698,5433509,5433530,5434181,5434202,6100133,6100154,6100805,6100826,6121637,6121658,6122309,6122330],#[6494406,6494425,6495014,6495033,6513862,6513881,6514470,6514489,7116998,7117017,7117606,7117625,7136454,7136473,7137062,7137081],#[7576807,7576824,7577351,7577368,7594215,7594232,7594759,7594776,8133863,8133880,8134407,8134424,8151271,8151288,8151815,8151832],#[8659208,8659223,8659688,8659703,8674568,8674583,8675048,8675063,9150728,9150743,9151208,9151223,9166088,9166103,9166568,9166583],#[9741609,9741622,9742025,9742038,9754921,9754934,9755337,9755350,10167593,10167606,10168009,10168022,10180905,10180918,10181321,10181334],#[10824010,10824021,10824362,10824373,10835274,10835285,10835626,10835637,11184458,11184469,11184810,11184821,11195722,11195733,11196074,11196085],#[11906411,11906420,11906699,11906708,11915627,11915636,11915915,11915924,12201323,12201332,12201611,12201620,12210539,12210548,12210827,12210836],#[12988812,12988819,12989036,12989043,12995980,12995987,12996204,12996211,13218188,13218195,13218412,13218419,13225356,13225363,13225580,13225587],#[14071213,14071218,14071373,14071378,14076333,14076338,14076493,14076498,14235053,14235058,14235213,14235218,14240173,14240178,14240333,14240338],#[15153614,15153617,15153710,15153713,15156686,15156689,15156782,15156785,15251918,15251921,15252014,15252017,15254990,15254993,15255086,15255089],#[16236015,16236016,16236047,16236048,16237039,16237040,16237071,16237072,16268783,16268784,16268815,16268816,16269807,16269808,16269839,16269840],#[17318416,17318415,17318384,17318383,17317392,17317391,17317360,17317359,17285648,17285647,17285616,17285615,17284624,17284623,17284592,17284591],#[18400817,18400814,18400721,18400718,18397745,18397742,18397649,18397646,18302513,18302510,18302417,18302414,18299441,18299438,18299345,18299342],#[19483218,19483213,19483058,19483053,19478098,19478093,19477938,19477933,19319378,19319373,19319218,19319213,19314258,19314253,19314098,19314093],#[20565619,20565612,20565395,20565388,20558451,20558444,20558227,20558220,20336243,20336236,20336019,20336012,20329075,20329068,20328851,20328844],#[21648020,21648011,21647732,21647723,21638804,21638795,21638516,21638507,21353108,21353099,21352820,21352811,21343892,21343883,21343604,21343595],#[22730421,22730410,22730069,22730058,22719157,22719146,22718805,22718794,22369973,22369962,22369621,22369610,22358709,22358698,22358357,22358346],#[23812822,23812809,23812406,23812393,23799510,23799497,23799094,23799081,23386838,23386825,23386422,23386409,23373526,23373513,23373110,23373097],#[24895223,24895208,24894743,24894728,24879863,24879848,24879383,24879368,24403703,24403688,24403223,24403208,24388343,24388328,24387863,24387848],#[25977624,25977607,25977080,25977063,25960216,25960199,25959672,25959655,25420568,25420551,25420024,25420007,25403160,25403143,25402616,25402599],#[27060025,27060006,27059417,27059398,27040569,27040550,27039961,27039942,26437433,26437414,26436825,26436806,26417977,26417958,26417369,26417350],#[28142426,28142405,28141754,28141733,28120922,28120901,28120250,28120229,27454298,27454277,27453626,27453605,27432794,27432773,27432122,27432101],#[29224827,29224804,29224091,29224068,29201275,29201252,29200539,29200516,28471163,28471140,28470427,28470404,28447611,28447588,28446875,28446852],#[30307228,30307203,30306428,30306403,30281628,30281603,30280828,30280803,29488028,29488003,29487228,29487203,29462428,29462403,29461628,29461603],#[31389629,31389602,31388765,31388738,31361981,31361954,31361117,31361090,30504893,30504866,30504029,30504002,30477245,30477218,30476381,30476354],#[32472030,32472001,32471102,32471073,32442334,32442305,32441406,32441377,31521758,31521729,31520830,31520801,31492062,31492033,31491134,31491105],#[33554431,33554400,33553439,33553408,33522687,33522656,33521695,33521664,32538623,32538592,32537631,32537600,32506879,32506848,32505887,32505856]]
def forbidden : Array Nat := #[1082401,2164802,4329604,8659208,17318416,31,992,31744,1015808,32505856,2236929,4472866,8913988,16812168,1118480,8470657,2625576,16909570,4235344,1313284,4720897,16850980,2360464,8425986,1196104,17043521,8521776,4261384,2146564,1581186]

def mask (a : X) (b : Y) : Nat := (masks[a.val]!)[b.val]!
def has (a : X) (b : Y) (p : Point) := (mask a b).testBit p.val
def blank (p : Point) (c : Line) := !(forbidden[c.val]!).testBit p.val
def ok (a : X) (b : Y) (c : Line) := decide (mask a b ≠ 0) && ((mask a b &&& forbidden[c.val]!) == 0)
def kind (a : X) (b : Y) : Fin 3 := if b=0 then 0 else if a=0 ∨ a=31 then 1 else 2
def kindD (d : Bool) : Fin 3 := if d then 1 else 0
def point (d : Bool) (v : Fin 5) : Point := if d then ⟨5*v.val,by omega⟩ else v.castLE (by decide)
def line (d : Bool) (v : Fin 5) : Line := if d then ⟨5+v.val,by omega⟩ else v.castLE (by decide)
def other (e : Extra) : Line := ⟨10+e.val,by omega⟩
def ports (a : X) (b : Y) : Finset Extra := univ.filter (fun e => ok a b (other e) = true)
theorem off : ∀ d a b, a ≠ b → blank (point d a) (line d b) = true := by decide +kernel
theorem anchor : ∀ e, ∃ p, blank p (other e) = true := by decide +kernel
def CrownRow (a : X) : Prop := ∀ (b : Y) (d : Bool) (v : Fin 5),
  ok a b (line d v) = true → kind a b = kindD d ∧ has a b (point d v) = false
def PortRow (a : X) : Prop := ∀ (b : Y), (ports a b).card ≤ (if kind a b = 2 then 4 else 0)
def EscapeRow (a : X) : Prop := ∀ (b : Y) (e : Extra), ok a b (other e) = true →
  ∃ p, blank p (other e) = true ∧ has a b p = false
instance (a : X) : Decidable (CrownRow a) := by unfold CrownRow; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt0 : CrownRow 0 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt1 : CrownRow 1 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt2 : CrownRow 2 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt3 : CrownRow 3 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt4 : CrownRow 4 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt5 : CrownRow 5 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt6 : CrownRow 6 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt7 : CrownRow 7 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt8 : CrownRow 8 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt9 : CrownRow 9 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt10 : CrownRow 10 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt11 : CrownRow 11 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt12 : CrownRow 12 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt13 : CrownRow 13 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt14 : CrownRow 14 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt15 : CrownRow 15 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt16 : CrownRow 16 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt17 : CrownRow 17 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt18 : CrownRow 18 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt19 : CrownRow 19 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt20 : CrownRow 20 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt21 : CrownRow 21 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt22 : CrownRow 22 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt23 : CrownRow 23 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt24 : CrownRow 24 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt25 : CrownRow 25 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt26 : CrownRow 26 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt27 : CrownRow 27 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt28 : CrownRow 28 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt29 : CrownRow 29 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt30 : CrownRow 30 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem CrownRowAt31 : CrownRow 31 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem allCrownRow (a : X) : CrownRow a := by
  fin_cases a
  · exact CrownRowAt0
  · exact CrownRowAt1
  · exact CrownRowAt2
  · exact CrownRowAt3
  · exact CrownRowAt4
  · exact CrownRowAt5
  · exact CrownRowAt6
  · exact CrownRowAt7
  · exact CrownRowAt8
  · exact CrownRowAt9
  · exact CrownRowAt10
  · exact CrownRowAt11
  · exact CrownRowAt12
  · exact CrownRowAt13
  · exact CrownRowAt14
  · exact CrownRowAt15
  · exact CrownRowAt16
  · exact CrownRowAt17
  · exact CrownRowAt18
  · exact CrownRowAt19
  · exact CrownRowAt20
  · exact CrownRowAt21
  · exact CrownRowAt22
  · exact CrownRowAt23
  · exact CrownRowAt24
  · exact CrownRowAt25
  · exact CrownRowAt26
  · exact CrownRowAt27
  · exact CrownRowAt28
  · exact CrownRowAt29
  · exact CrownRowAt30
  · exact CrownRowAt31
instance (a : X) : Decidable (PortRow a) := by unfold PortRow; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt0 : PortRow 0 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt1 : PortRow 1 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt2 : PortRow 2 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt3 : PortRow 3 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt4 : PortRow 4 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt5 : PortRow 5 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt6 : PortRow 6 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt7 : PortRow 7 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt8 : PortRow 8 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt9 : PortRow 9 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt10 : PortRow 10 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt11 : PortRow 11 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt12 : PortRow 12 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt13 : PortRow 13 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt14 : PortRow 14 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt15 : PortRow 15 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt16 : PortRow 16 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt17 : PortRow 17 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt18 : PortRow 18 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt19 : PortRow 19 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt20 : PortRow 20 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt21 : PortRow 21 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt22 : PortRow 22 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt23 : PortRow 23 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt24 : PortRow 24 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt25 : PortRow 25 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt26 : PortRow 26 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt27 : PortRow 27 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt28 : PortRow 28 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt29 : PortRow 29 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt30 : PortRow 30 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem PortRowAt31 : PortRow 31 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem allPortRow (a : X) : PortRow a := by
  fin_cases a
  · exact PortRowAt0
  · exact PortRowAt1
  · exact PortRowAt2
  · exact PortRowAt3
  · exact PortRowAt4
  · exact PortRowAt5
  · exact PortRowAt6
  · exact PortRowAt7
  · exact PortRowAt8
  · exact PortRowAt9
  · exact PortRowAt10
  · exact PortRowAt11
  · exact PortRowAt12
  · exact PortRowAt13
  · exact PortRowAt14
  · exact PortRowAt15
  · exact PortRowAt16
  · exact PortRowAt17
  · exact PortRowAt18
  · exact PortRowAt19
  · exact PortRowAt20
  · exact PortRowAt21
  · exact PortRowAt22
  · exact PortRowAt23
  · exact PortRowAt24
  · exact PortRowAt25
  · exact PortRowAt26
  · exact PortRowAt27
  · exact PortRowAt28
  · exact PortRowAt29
  · exact PortRowAt30
  · exact PortRowAt31
instance (a : X) : Decidable (EscapeRow a) := by unfold EscapeRow; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt0 : EscapeRow 0 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt1 : EscapeRow 1 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt2 : EscapeRow 2 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt3 : EscapeRow 3 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt4 : EscapeRow 4 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt5 : EscapeRow 5 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt6 : EscapeRow 6 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt7 : EscapeRow 7 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt8 : EscapeRow 8 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt9 : EscapeRow 9 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt10 : EscapeRow 10 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt11 : EscapeRow 11 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt12 : EscapeRow 12 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt13 : EscapeRow 13 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt14 : EscapeRow 14 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt15 : EscapeRow 15 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt16 : EscapeRow 16 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt17 : EscapeRow 17 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt18 : EscapeRow 18 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt19 : EscapeRow 19 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt20 : EscapeRow 20 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt21 : EscapeRow 21 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt22 : EscapeRow 22 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt23 : EscapeRow 23 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt24 : EscapeRow 24 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt25 : EscapeRow 25 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt26 : EscapeRow 26 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt27 : EscapeRow 27 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt28 : EscapeRow 28 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt29 : EscapeRow 29 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt30 : EscapeRow 30 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem EscapeRowAt31 : EscapeRow 31 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem allEscapeRow (a : X) : EscapeRow a := by
  fin_cases a
  · exact EscapeRowAt0
  · exact EscapeRowAt1
  · exact EscapeRowAt2
  · exact EscapeRowAt3
  · exact EscapeRowAt4
  · exact EscapeRowAt5
  · exact EscapeRowAt6
  · exact EscapeRowAt7
  · exact EscapeRowAt8
  · exact EscapeRowAt9
  · exact EscapeRowAt10
  · exact EscapeRowAt11
  · exact EscapeRowAt12
  · exact EscapeRowAt13
  · exact EscapeRowAt14
  · exact EscapeRowAt15
  · exact EscapeRowAt16
  · exact EscapeRowAt17
  · exact EscapeRowAt18
  · exact EscapeRowAt19
  · exact EscapeRowAt20
  · exact EscapeRowAt21
  · exact EscapeRowAt22
  · exact EscapeRowAt23
  · exact EscapeRowAt24
  · exact EscapeRowAt25
  · exact EscapeRowAt26
  · exact EscapeRowAt27
  · exact EscapeRowAt28
  · exact EscapeRowAt29
  · exact EscapeRowAt30
  · exact EscapeRowAt31
end TwoStripes
namespace TwoStripes
open Finset
open scoped BigOperators
theorem eighteen {k : Nat} (a : Fin k → X) (b : Fin k → Y)
    (cover : ∀ p c, blank p c = true → ∃ i, has (a i) (b i) p = true ∧ ok (a i) (b i) c = true) :
    18 ≤ k := by
  classical
  let group (d : Fin 3) := univ.filter (fun i => kind (a i) (b i) = d)
  have separate (d : Bool) : 4 ≤ (group (kindD d)).card := by
    apply StripeCover.crownSlots _ (fun i z => has (a i) (b i) (point d z))
    intro u v ne
    obtain ⟨i,yes,h⟩ := cover _ _ (off d u v ne)
    obtain ⟨g,no⟩ := allCrownRow (a i) (b i) d v h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩,yes,no⟩
  have twice (e : Extra) : 2 ≤ (univ.filter (fun i => ok (a i) (b i) (other e) = true)).card := by
    obtain ⟨p,h⟩ := anchor e
    obtain ⟨i,_,hi⟩ := cover _ _ h
    obtain ⟨q,hq,miss⟩ := allEscapeRow (a i) (b i) e hi
    obtain ⟨j,hj,yes⟩ := cover _ _ hq
    have ne : i ≠ j := by
      intro eq
      subst j
      simp [miss] at hj
    have sub : {i,j} ⊆ (univ.filter (fun u => ok (a u) (b u) (other e) = true)) := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl|rfl <;> simp [hi,yes]
    simpa [ne] using card_le_card sub
  have col := sum_le_sum (s := (univ : Finset Extra)) (fun e _ => twice e)
  have row := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => allPortRow (a i) (b i))
  simp only [card_filter] at col
  rw [sum_comm] at col
  simp only [ports,card_filter] at row
  have reduced : 40 ≤ ∑ i, if kind (a i) (b i) = 2 then 4 else 0 := by
    apply le_trans _ row
    simpa using col
  have mul : (∑ i, if kind (a i) (b i) = 2 then 4 else 0) = (group 2).card * 4 := by
    simp [group,← Finset.sum_filter]
  rw [mul] at reduced
  have cells (i : Fin k) :
      (if kind (a i) (b i) = 0 then 1 else 0) +
      (if kind (a i) (b i) = 1 then 1 else 0) +
      (if kind (a i) (b i) = 2 then 1 else 0) = 1 := by
    generalize kind (a i) (b i) = v
    fin_cases v <;> decide
  have h := sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun i _ => cells i)
  have partition : (group 0).card + (group 1).card + (group 2).card = k := by
    simpa only [group,card_filter,sum_add_distrib, sum_const, card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using h
  have h0 : 4 ≤ (group 0).card := separate false
  have h1 : 4 ≤ (group 1).card := separate true
  omega
end TwoStripes
namespace TwoStripes
open Finset
abbrev V := Fin 31
abbrev Box := Finset V × Finset V
def postedRows : Array Nat := #[1141899472,136315297,272630594,545261188,1090522376,33561105,67122210,134244420,268488840,536977680,1073955360,427073,854146,1708292,3416584,6833168,13666336,27332672,54665344,109330688,218661376,437322752,874645504,1749291008,1351098369,554713091,1109426182,71368717,142737434,285474868,570949736]
def pointLabels : Array Nat := #[0,3,12,18,8,11,5,25,27,24,7,20,28,23,21,17,14,26,15,22,30,10,6,16,29]
def lineLabels : Array Nat := #[6,9,1,22,28,7,0,27,21,5,30,10,11,24,3,20,17,2,12,19,26,18,14,23,25,4,15,13,16,29]

def posted (p c : V) := (postedRows[p.val]!).testBit c.val
def labelP (p : Point) : V := Fin.ofNat 31 (pointLabels[p.val]!)
def labelL (c : Line) : V := Fin.ofNat 31 (lineLabels[c.val]!)
set_option maxRecDepth 6000 in
theorem link : ∀ p c, blank p c = !(posted (labelP p) (labelL c)) := by decide +kernel
def badPoint (a : X) (b : Y) (c : Line) : Point :=
  Fin.ofNat 25 (Nat.log2 (mask a b &&& forbidden[c.val]!))
def ConflictRow (a : X) : Prop := ∀ (b : Y) (c : Line),
  mask a b ≠ 0 → ok a b c = false →
  has a b (badPoint a b c) = true ∧ blank (badPoint a b c) c = false
instance (a : X) : Decidable (ConflictRow a) := by unfold ConflictRow; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt0 : ConflictRow 0 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt1 : ConflictRow 1 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt2 : ConflictRow 2 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt3 : ConflictRow 3 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt4 : ConflictRow 4 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt5 : ConflictRow 5 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt6 : ConflictRow 6 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt7 : ConflictRow 7 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt8 : ConflictRow 8 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt9 : ConflictRow 9 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt10 : ConflictRow 10 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt11 : ConflictRow 11 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt12 : ConflictRow 12 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt13 : ConflictRow 13 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt14 : ConflictRow 14 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt15 : ConflictRow 15 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt16 : ConflictRow 16 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt17 : ConflictRow 17 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt18 : ConflictRow 18 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt19 : ConflictRow 19 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt20 : ConflictRow 20 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt21 : ConflictRow 21 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt22 : ConflictRow 22 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt23 : ConflictRow 23 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt24 : ConflictRow 24 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt25 : ConflictRow 25 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt26 : ConflictRow 26 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt27 : ConflictRow 27 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt28 : ConflictRow 28 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt29 : ConflictRow 29 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt30 : ConflictRow 30 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem ConflictAt31 : ConflictRow 31 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem allConflictRow (a : X) : ConflictRow a := by
  fin_cases a
  · exact ConflictAt0
  · exact ConflictAt1
  · exact ConflictAt2
  · exact ConflictAt3
  · exact ConflictAt4
  · exact ConflictAt5
  · exact ConflictAt6
  · exact ConflictAt7
  · exact ConflictAt8
  · exact ConflictAt9
  · exact ConflictAt10
  · exact ConflictAt11
  · exact ConflictAt12
  · exact ConflictAt13
  · exact ConflictAt14
  · exact ConflictAt15
  · exact ConflictAt16
  · exact ConflictAt17
  · exact ConflictAt18
  · exact ConflictAt19
  · exact ConflictAt20
  · exact ConflictAt21
  · exact ConflictAt22
  · exact ConflictAt23
  · exact ConflictAt24
  · exact ConflictAt25
  · exact ConflictAt26
  · exact ConflictAt27
  · exact ConflictAt28
  · exact ConflictAt29
  · exact ConflictAt30
  · exact ConflictAt31

theorem physical {k : Nat} (R : Fin k → Box) (a : Fin k → X) (b : Fin k → Y)
    (legal : ∀ i p c, p ∈ (R i).1 → c ∈ (R i).2 → posted p c = false)
    (cover : ∀ p c, posted p c = false → ∃ i, p ∈ (R i).1 ∧ c ∈ (R i).2)
    (shores : ∀ i p, labelP p ∈ (R i).1 ↔ has (a i) (b i) p = true) : 18 ≤ k := by
  apply eighteen a b
  intro p c blankCell
  have zero : posted (labelP p) (labelL c) = false := by
    rw [link] at blankCell
    simpa using blankCell
  obtain ⟨i,hp,hc⟩ := cover _ _ zero
  have hit := (shores i p).mp hp
  refine ⟨i,hit,?_⟩
  cases e : ok (a i) (b i) c with
  | true => rfl
  | false =>
    have nz : mask (a i) (b i) ≠ 0 := by
      intro h
      simp [has,h] at hit
    obtain ⟨yes,no⟩ := allConflictRow (a i) (b i) c nz e
    have h := legal i _ _ ((shores i _).mpr yes) hc
    rw [link,h] at no
    contradiction
end TwoStripes
