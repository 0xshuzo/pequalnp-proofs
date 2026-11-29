import PEqualNP.Defs
namespace PEqualNP.Outside.Lpcx119GridAction
open PEqualNP.ProofComplexity
variable {V K : Type} [DecidableEq V]

def move (e : V ≃ V) (a : V → Bool) : V → Bool := fun v => a (e.symm v)
def pullEq (e : V ≃ V) (q : LinEq V) : LinEq V := (q.1.map e.symm.toEmbedding, q.2)
def pullClause (e : V ≃ V) (D : LinClause V) : LinClause V := D.image (pullEq e)

theorem eqSat (e : V ≃ V) (a : V → Bool) (q : LinEq V) :
    LinEqSat a (pullEq e q) ↔ LinEqSat (move e a) q := by
  unfold LinEqSat pullEq move
  simp only [Finset.filter_map,Finset.card_map,Function.comp_def,Equiv.toEmbedding_apply]

theorem clauseSat (e : V ≃ V) (a : V → Bool) (D : LinClause V) :
    LinClauseSat a (pullClause e D) ↔ LinClauseSat (move e a) D := by
  constructor
  · rintro ⟨q,hq,ok⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨p,hp,(eqSat e a p).mp ok⟩
  · rintro ⟨p,hp,ok⟩
    exact ⟨_,Finset.mem_image.mpr ⟨p,hp,rfl⟩,(eqSat e a p).mpr ok⟩

/-- Mandatory points, chronological suppliers and a compulsory-root route for one proof. -/
structure Owners (bad : (V → Bool) → K → Prop) (home : K → Nat)
    (site : Nat → LinClause V) (outside : (V → Bool) → Prop) (root : Nat) : Prop where
  forced : ∀ a i, i < root → (∀ k, bad a k → home k = i) → ¬ LinClauseSat a (site i)
  paid : ∀ a i, i < root → ¬ LinClauseSat a (site i) →
    ∃ k, bad a k ∧ (home k = i ∨ (home k < i ∧ ¬ LinClauseSat a (site (home k))))
  route : ∀ a, outside a → ∃ k, bad a k ∧ home k < root ∧ ¬ LinClauseSat a (site (home k))

/-- All sites and their dependence on earlier false sites transform together. -/
theorem transport {bad : (V → Bool) → K → Prop} {home : K → Nat}
    {site : Nat → LinClause V} {outside : (V → Bool) → Prop} {root : Nat}
    (sys : Owners bad home site outside root) (e : V ≃ V) (s : K ≃ K)
    (rename : ∀ a k, bad a k ↔ bad (move e a) (s k)) :
    Owners bad (fun k => home (s k)) (fun i => pullClause e (site i))
      (fun a => outside (move e a)) root := by
  constructor
  · intro a i hi h
    apply mt (clauseSat e a (site i)).mp
    apply sys.forced _ i hi
    intro j badj
    have bj : bad a (s.symm j) := (rename a _).mpr (by simpa using badj)
    simpa using h (s.symm j) bj
  · intro a i hi dead
    obtain ⟨j,bj,hj⟩ := sys.paid _ i hi (mt (clauseSat e a (site i)).mpr dead)
    refine ⟨s.symm j,(rename a _).mpr (by simpa using bj),?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hj.imp_right (fun h => ⟨h.1, mt (clauseSat e a (site (home j))).mp h.2⟩)
  · intro a hx
    obtain ⟨j,bj,lt,dead⟩ := sys.route (move e a) hx
    refine ⟨s.symm j,(rename a _).mpr (by simpa using bj),?_⟩
    simpa only [Equiv.apply_symm_apply] using
      And.intro lt (mt (clauseSat e a (site (home j))).mp dead)

end PEqualNP.Outside.Lpcx119GridAction


namespace PEqualNP.Outside.Lpcx119GridAction
open PEqualNP.ProofComplexity
def rowWords : Array Nat := #[228,228,228,228,228,228,180,180,180,180,180,180,216,216,216,216,216,216,120,120,120,120,120,120,156,156,156,156,156,156,108,108,108,108,108,108,225,225,225,225,225,225,177,177,177,177,177,177,201,201,201,201,201,201,57,57,57,57,57,57,141,141,141,141,141,141,45,45,45,45,45,45,210,210,210,210,210,210,114,114,114,114,114,114,198,198,198,198,198,198,54,54,54,54,54,54,78,78,78,78,78,78,30,30,30,30,30,30,147,147,147,147,147,147,99,99,99,99,99,99,135,135,135,135,135,135,39,39,39,39,39,39,75,75,75,75,75,75,27,27,27,27,27,27]
def colWords : Array Nat := #[36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6,36,24,33,9,18,6]
def slotWords : Array Nat := #[877989843404692497019985071278112,626749673298397928820772366813216,877989843170706854949760033458208,375509502958117718551334624528416,626749672830426644680322291173408,375509502724132076481109586708512,875377867290620207656823162997792,624137697184325639457610458532896,875377867056634565586598125177888,372897526844045429188172716248096,624137696716354355317160382893088,372897526610059787117947678428192,838692637284318602340861100524608,587452467178024034141648396059712,838692637050332960270636062704704,336212296837743823872210653774912,587452466710052750001198320419904,336212296603758181801985615955008,834774673113210168296118238088256,583534503006915600096905533623360,834774672879224526225893200268352,332294332666635389827467791338560,583534502538944315956455457983552,332294332432649747757242753518656,757486248929498523619451250738272,506246078823203955420238546273376,757486248695512881549226212918368,255005908482923745150800803988576,506246078355232671279788470633568,255005908248938103080575766168672,756180260872462378937870296582240,504940090766167810738657592117344,756180260638476736867645258762336,253699920425887600469219849832544,504940090298196526598207516477536,253699920191901958398994812012640,876760607630163527048800059361281,625520437523868958849587354896385,876760607396177884978575021541377,374280267183588748580149612611585,625520437055897674709137279256577,374280266949603106509924574791681,874148631516091237685638151080961,622908461409796669486425446616065,874148631282105595615413113261057,371668291069516459216987704331265,622908460941825385345975370976257,371668290835530817146762666511361,798166195389415737690552117854273,546926025283121169491339413389377,798166195155430095620327080034369,295685854942840959221901671104577,546926024815149885350889337749569,295685854708855317151676633284673,792942243161271158964228301261889,541702073054976590765015596796993,792942242927285516894003263441985,290461902714696380495577854512193,541702072587005306624565521157185,290461902480710738425352816692289,716959807034595658969142268067937,465719636928301090769929563603041,716959806800610016898917230248033,214479466588020880500491821318241,465719636460329806629479487963233,214479466354035238430266783498337,714347830920523369605980359755873,463107660814228801406767655290977,714347830686537727535755321935969,211867490473948591137329913006177,463107660346257517266317579651169,211867490239962949067104875186273,836234165735260662398491076690946,584993995628966094199278372226050,836234165501275020328266038871042,333753825288685883929840629941250,584993995160994810058828296586242,333753825054700241859615592121346,832316201564152228353748214254594,581076031457857660154535509789698,832316201330166586283523176434690,329835861117577449885097767504898,581076030989886376014085434149890,329835860883591807814872729684994,796936959614886767719367105937442,545696789508592199520154401472546,796936959380901125649142068117538,294456619168311989250716659187746,545696789040620915379704325832738,294456618934326347180491621367842,791713007386742188993043289345058,540472837280447620793830584880162,791713007152756546922818251525154,289232666940167410524392842595362,540472836812476336653380509240354,289232666706181768454167804775458,675127377082656649637252331241570,423887206976362081438039626776674,675127376848671007567027293421666,172647036636081871168601884491874,423887206508390797297589551136866,172647036402096229098376846671970,673821389025620504955671377085538,422581218919325936756458672620642,673821388791634862885446339265634,171341048579045726487020930335842,422581218451354652616008596980834,171341048345060084416795892515938,752569305831382643734711203070979,501329135725088075535498498606083,752569305597397001664486165251075,250088965384807865266060756321283,501329135257116791395048422966275,250088965150822223195835718501379,751263317774346499053130248914947,500023147668051930853917544450051,751263317540360856982905211095043,248782977327771720584479802165251,500023147200080646713467468810243,248782977093786078514254764345347,713272099711008749055587232317475,462031929604714180856374527852579,713272099477023106985362194497571,210791759264433970586936785567779,462031929136742896715924452212771,210791759030448328516711747747875,710660123596936459692425324005411,459419953490641891493212619540515,710660123362950817622200286185507,208179783150361681223774877255715,459419953022670607352762543900707,208179782916376039153549839435811,672668905533598709694882307407939,421428735427304141495669602943043,672668905299613067624657269588035,170188565087023931226231860658243,421428734959332857355219527303235,170188564853038289156006822838339,671362917476562565013301353251907,420122747370267996814088648787011,671362917242576922943076315432003,168882577029987786544650906502211,420122746902296712673638573147203,168882576796002144474425868682307]
def inverseWords : Array Nat := #[0,1,2,4,3,5,6,7,8,10,9,11,12,13,14,16,15,17,24,25,26,28,27,29,18,19,20,22,21,23,30,31,32,34,33,35,36,37,38,40,39,41,42,43,44,46,45,47,72,73,74,76,75,77,108,109,110,112,111,113,78,79,80,82,81,83,114,115,116,118,117,119,48,49,50,52,51,53,60,61,62,64,63,65,84,85,86,88,87,89,120,121,122,124,123,125,96,97,98,100,99,101,132,133,134,136,135,137,54,55,56,58,57,59,66,67,68,70,69,71,90,91,92,94,93,95,126,127,128,130,129,131,102,103,104,106,105,107,138,139,140,142,141,143]
def axWords : Array Nat := #[7,56,448,3584,9,65,72,513,520,576,18,130,144,1026,1040,1152,36,260,288,2052,2080,2304]

abbrev G := Fin 144
abbrev V12 := Fin 4 × Fin 3
abbrev Key := Fin 22
def cell (g : G) (v : V12) : V12 :=
  (⟨((rowWords[g.val]?.getD 0) >>> (2*v.1.val))%4,Nat.mod_lt _ (by decide)⟩,
   ⟨(((colWords[g.val]?.getD 0) >>> (2*v.2.val))%4)%3,Nat.mod_lt _ (by decide)⟩)
def slot (g : G) (k : Key) : Key :=
  ⟨(((slotWords[g.val]?.getD 0) >>> (5*k.val))%32)%22, Nat.mod_lt _ (by decide)⟩
def invg (g : G) : G := ⟨(inverseWords[g.val]?.getD 0)%144, Nat.mod_lt _ (by decide)⟩
def present (k : Key) (v : V12) := (axWords[k.val]?.getD 0).testBit (3*v.1.val+v.2.val)
def value (k : Key) := decide (4≤k.val)
def RowGood (g : G) : Prop :=
  (∀ v : V12, cell (invg g) (cell g v)=v ∧ cell g (cell (invg g) v)=v) ∧
  (∀ k : Key, slot (invg g) (slot g k)=k ∧ slot g (slot (invg g) k)=k ∧
    value (slot g k)=value k ∧ ∀ v : V12, present (slot g k) (cell g v)=present k v)
instance (g : G) : Decidable (RowGood g) := by unfold RowGood; infer_instance
def boardEquiv (g : G) (r : RowGood g) : V12 ≃ V12 where
  toFun := cell g
  invFun := cell (invg g)
  left_inv := fun v => (r.1 v).1
  right_inv := fun v => (r.1 v).2
def labelEquiv (g : G) (r : RowGood g) : Key ≃ Key where
  toFun := slot g
  invFun := slot (invg g)
  left_inv := fun k => (r.2 k).1
  right_inv := fun k => (r.2 k).2.1
def fault (a : V12 → Bool) (k : Key) : Prop := ∀ v, present k v=true → a v=value k

theorem conjugacy (g : G) (r : RowGood g) (a : V12 → Bool) (k : Key) :
    fault a k ↔ fault (move (boardEquiv g r) a) (slot g k) := by
  constructor
  · intro h v hit
    let z := cell (invg g) v
    have ee : cell g z=v := (r.1 v).2
    have hz : present k z=true := by rw [←(r.2 k).2.2.2 z,ee]; exact hit
    change a z=value (slot g k)
    rw [(r.2 k).2.2.1]
    exact h z hz
  · intro h v hit
    have hv := h (cell g v) (by simpa only [(r.2 k).2.2.2 v] using hit)
    change a (cell (invg g) (cell g v))=value (slot g k) at hv
    simpa only [(r.1 v).1,(r.2 k).2.2.1] using hv

theorem allSites (g : G) (r : RowGood g) {home : Key → Nat} {site : Nat → LinClause V12}
    {outside : (V12 → Bool) → Prop} {root : Nat} (sys : Owners fault home site outside root) :
    Owners fault (fun k => home (slot g k)) (fun i => pullClause (boardEquiv g r) (site i))
      (fun a => outside (move (boardEquiv g r) a)) root :=
  transport sys (boardEquiv g r) (labelEquiv g r) (conjugacy g r)
set_option maxHeartbeats 1000000 in
theorem grid0 : ∀ j : Fin 4, RowGood ⟨(0+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid4 : ∀ j : Fin 4, RowGood ⟨(4+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid8 : ∀ j : Fin 4, RowGood ⟨(8+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid12 : ∀ j : Fin 4, RowGood ⟨(12+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid16 : ∀ j : Fin 4, RowGood ⟨(16+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid20 : ∀ j : Fin 4, RowGood ⟨(20+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid24 : ∀ j : Fin 4, RowGood ⟨(24+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid28 : ∀ j : Fin 4, RowGood ⟨(28+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid32 : ∀ j : Fin 4, RowGood ⟨(32+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid36 : ∀ j : Fin 4, RowGood ⟨(36+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid40 : ∀ j : Fin 4, RowGood ⟨(40+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid44 : ∀ j : Fin 4, RowGood ⟨(44+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid48 : ∀ j : Fin 4, RowGood ⟨(48+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid52 : ∀ j : Fin 4, RowGood ⟨(52+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid56 : ∀ j : Fin 4, RowGood ⟨(56+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid60 : ∀ j : Fin 4, RowGood ⟨(60+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid64 : ∀ j : Fin 4, RowGood ⟨(64+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid68 : ∀ j : Fin 4, RowGood ⟨(68+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid72 : ∀ j : Fin 4, RowGood ⟨(72+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid76 : ∀ j : Fin 4, RowGood ⟨(76+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid80 : ∀ j : Fin 4, RowGood ⟨(80+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid84 : ∀ j : Fin 4, RowGood ⟨(84+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid88 : ∀ j : Fin 4, RowGood ⟨(88+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid92 : ∀ j : Fin 4, RowGood ⟨(92+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid96 : ∀ j : Fin 4, RowGood ⟨(96+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid100 : ∀ j : Fin 4, RowGood ⟨(100+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid104 : ∀ j : Fin 4, RowGood ⟨(104+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid108 : ∀ j : Fin 4, RowGood ⟨(108+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid112 : ∀ j : Fin 4, RowGood ⟨(112+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid116 : ∀ j : Fin 4, RowGood ⟨(116+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid120 : ∀ j : Fin 4, RowGood ⟨(120+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid124 : ∀ j : Fin 4, RowGood ⟨(124+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid128 : ∀ j : Fin 4, RowGood ⟨(128+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid132 : ∀ j : Fin 4, RowGood ⟨(132+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid136 : ∀ j : Fin 4, RowGood ⟨(136+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem grid140 : ∀ j : Fin 4, RowGood ⟨(140+j.val)%144,Nat.mod_lt _ (by decide)⟩ := by decide +kernel
end PEqualNP.Outside.Lpcx119GridAction
