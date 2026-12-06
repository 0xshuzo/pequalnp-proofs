import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_27757_aux
abbrev R := Fin 53
abbrev J := Fin 3
abbrev P := R × J
abbrev V := Fin 37
abbrev K := Fin 8
abbrev Q := Fin 256
abbrev Chart := Nat × Nat × Nat
def mix (a : J → Bool) : Prop := ∃ i j, a i ≠ a j
def raw : List (List Nat) := [[0,2,4],[7,8,11],[12,5,15],[17,12,18],[21,23,24],[26,29,30],[18,32,34],[11,35,4],[2,8,4],[36,38,40],[1,40,32],[43,34,45],[19,14,46],[48,46,30],[50,52,20],[12,41,54],[4,12,55],[57,14,58],[25,45,3],[39,5,61],[33,4,47],[16,47,63],[49,11,64],[29,16,37],[63,0,67],[2,11,45],[62,28,56],[10,6,30],[37,14,1],[4,42,58],[17,52,66],[38,27,56],[68,13,58],[49,69,36],[56,40,15],[60,71,73],[45,24,71],[25,56,19],[63,31,18],[42,60,7],[66,60,47],[49,12,15],[35,47,58],[33,11,72],[65,24,6],[65,10,50],[15,73,50],[57,36,6],[46,44,30],[23,51,65],[19,48,34],[57,49,30],[12,34,53]]
def literal (p : P) : Nat := (raw.getD p.1.val []).getD p.2.val 0
def vOf (p : P) : V := ⟨literal p / 2 % 37,Nat.mod_lt _ (by decide)⟩
def sgn (p : P) := literal p % 2 == 1
def slots : Array Nat := #[0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,0,1,1,2,1,1,3,0,0,0,1,1,1,0,2,0,2,1,0,0,1,1,0,0,1,2,2,0,4,3,1,0,2,0,1,1,2,1,5,0,2,6,2,1,3,0,1,2,0,1,2,1,1,2,0,3,3,2,2,2,1,4,1,2,2,3,3,7,1,1,3,1,1,2,1,2,0,4,2,2,1,3,3,3,4,1,0,0,3,2,1,3,4,3,3,3,4,2,2,2,2,3,4,3,5,5,3,5,3,3,5,1,1,4,3,2,6,1,6,2,2,5,4,4,6,4,4,1,3,3,5,4,4,6,5,5,6,5,2]
def key (p : P) : K := ⟨slots[3*p.1.val+p.2.val]?.getD 0 % 8,Nat.mod_lt _ (by decide)⟩
def os : Array (Array Nat) := #[#[0,30,73,86],#[1,24,56,75],#[2,7,23,26,48,58,61,87],#[3,82,119,134,143],#[4,25],#[5,21,67,76,81,130,136],#[6,10,45,49,97,124,156],#[8,37,52,85,104,125,138],#[9,63,70,90],#[11,18,36,113,116,150],#[12,44],#[13,147],#[14,54,109,111,133],#[15,94],#[16,69,79],#[17,41,83,115,146,155],#[19,32,60,129],#[20,22,34,126,152,157],#[27,71,84,101,142],#[28,57,93],#[29,31,46,103],#[33,88,117],#[35,55,77,108,145],#[38,40,62,64,122,127,144],#[39,66,99,123,151,154],#[42,137,140,148],#[43,91,158],#[47,50],#[51,80,95,102,112,141,153],#[53,89,98,128],#[59,105,118,121],#[65,72,78,114],#[68,132,135,149],#[74,92,120],#[96,100],#[106,110],#[107,131,139]]
def atSlot (v : V) (k : K) : P :=
  let z := (os[v.val]?.getD #[])[k.val]?.getD 0
  (⟨z/3%53,Nat.mod_lt _ (by decide)⟩,⟨z%3,Nat.mod_lt _ (by decide)⟩)
def deg (v : V) := (os[v.val]?.getD #[]).size
def am : Array Nat := #[1,1,1,1,1,1,3,3,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def anchorBit (v : V) (k : K) := (am[v.val]?.getD 0).testBit k.val
def anchors : List P := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(3,1),(2,2),(12,1),(3,0),(3,2),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(27,2),(6,1),(6,2),(9,0),(9,1),(9,2),(11,0),(11,2),(12,2),(13,0),(14,0),(14,1),(15,2),(17,0),(17,2),(19,2),(21,2),(22,2),(24,2),(32,0),(35,1),(35,2)]
def tables : Array (List Chart) := #[[(4,1,28937948134),(2,5,126065415398),(8,6,879422090)],[(8,1,80209406757),(2,8,42969201665),(4,8,81657455641)],[(2,128,11508804441),(128,64,59543689186),(64,32,78966908953),(16,128,11508804377),(64,9,98795349051),(8,4,42969201665),(4,144,61013425122),(128,16,125946926306),(20,1,80209406755),(32,20,64745739481)],[(8,1,94469751782),(2,8,55781498820),(4,2,59545787377),(16,12,69563315204)],[(2,1,42969201665)],[(8,16,81657455643),(16,8,55781498820),(16,64,77893166086),(64,16,59545787353),(32,65,90174784462),(72,32,47264166915),(4,48,64729248921),(36,1,94469751758),(48,4,72709704518),(2,76,68774647812)],[(4,1,11374586649),(8,1,11508804377),(32,2,128096507545),(16,40,126475408422),(64,17,76364145466)],[(4,3,125938537510),(8,2,136559531381),(16,3,118020445245),(32,14,9342445926),(64,48,47297721369)],[(8,1,77926721574),(2,9,127784000550),(4,2,64746288345)],[(16,1,128096507097),(2,16,74149552186),(8,2,94798342297),(4,8,136559531509),(32,6,71494731801)],[(2,1,77859612710)],[(2,1,77859611686)],[(2,1,59579335641),(4,2,55781493734),(16,3,94469751782),(8,16,78155343897)],[(2,1,64746263769)],[(2,1,72692665126),(4,1,70545180710)],[(16,4,81657421883),(8,17,26790472678),(32,1,3077450698),(2,40,88120952857)],[(2,1,26078800537),(8,3,90174784462),(4,10,58472044518)],[(2,16,68774647812),(20,1,94798211737),(16,4,53629737958),(4,16,83809084441),(8,16,76827657241),(32,10,76364145466)],[(8,1,28176991171),(2,8,72692665126),(4,10,879422090),(16,10,69563315204)],[(2,1,28176729027),(4,2,72692689702)],[(8,1,19418508226),(2,4,11373538073),(4,2,126064366822),(6,1,28973081561)],[(2,1,76290786329),(4,2,77893166094)],[(2,1,81657455641),(4,3,42969201667),(8,1,81657459737),(16,1,110648431641)],[(4,2,59543689190),(2,4,77886875673),(8,7,64746288601),(4,64,55773142980),(16,6,117090939929),(70,32,59529107452),(32,12,76827657241),(6,16,20339624934),(82,1,136534365685),(64,12,110648431641)],[(16,1,65944221670),(2,16,82450314265),(8,18,89872796006),(32,16,77884811267),(4,34,72826096422)],[(2,1,59545786329),(4,2,90141232102),(8,2,77859611686)],[(2,1,59512231897),(4,2,61074808005)],[(2,1,125930149094)],[(2,1,125636516902),(8,2,19418508226),(64,2,28160222169),(16,64,59283609574),(32,64,67875638267),(4,42,72692689702)],[(4,1,10963545049),(8,4,89335925542),(2,8,76290786329)],[(4,1,77893166094),(8,1,71619472166),(2,8,116017198105)],[(4,1,70545180710),(8,4,26826400729),(2,8,108501005337)],[(2,1,78155346969),(4,2,90174784486),(8,2,77859611686)],[(4,1,20348013542),(2,4,59512231897)],[(2,1,72826096422)],[(2,1,81657459737)],[(2,1,47264169009),(4,1,47297721369)]]
def choices (v : V) := tables[v.val]?.getD []
def deletion : Array Nat := #[57229546712,94469751790,125930149030,77926721830,77859613734,72692681510,42640610662,68774647812,94469751806,109261700156,126065415398,53629869030,896199178,49318000614,77859612710,126064366822,125930149094,125938537510,55781497830,72693213990,58472044518,72692664870,54988639206,72692665126,28937948134,94469751804,70545180710,55781498820,879422090,61148167142,77926721574,72692689702,126475408422,72826096422,19418508226,21421755366,55781493734,59283609574,26790472678,77893166094,20348013542,89872796006,60611296230,90174784462,94469751782,90174784486,90141232102,69563315204,26790521830,77859611686,65944221670,42909046780,76364145466]
def delAtom (d : R) (v : V) := (deletion[d.val]?.getD 0).testBit v.val
def hit (q : Q) (k : K) := q.val.testBit k.val
def alive (v : V) (q : Q) := (List.finRange 8).any (fun j => decide (j.val < deg v) && hit q j)
def anchored (v : V) (q : Q) := (List.finRange 8).any (fun j => anchorBit v j && hit q j)
def fits (a : Chart) (q : Q) :=
  (q.val &&& a.1 == a.1) && (q.val &&& a.2.1 == 0)
def atom (v : V) (q : Q) (a : Chart) (p : P) :=
  if vOf p = v then hit q (key p) else a.2.2.testBit (vOf p).val
def permits (v : V) (a : Chart) (p : P) (mono : Bool) :=
  let wanted := mono != sgn p
  if vOf p = v then
    if wanted then !(a.2.1.testBit (key p).val) else !(a.1.testBit (key p).val)
  else a.2.2.testBit (vOf p).val == wanted
def bans (v : V) (a : Chart) (r : R) (m : Bool) :=
  !(permits v a (r,0) m && permits v a (r,1) m && permits v a (r,2) m)
def dataOK (v : V) : Bool :=
  (List.finRange 256).all (fun q => !(alive v q) || anchored v q || (choices v).any (fun a => fits a q)) &&
  (choices v).all (fun a => (List.finRange 53).all (fun r => bans v a r false && bans v a r true))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data0 : dataOK 0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data1 : dataOK 1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data2 : dataOK 2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data3 : dataOK 3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data4 : dataOK 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data5 : dataOK 5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data6 : dataOK 6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data7 : dataOK 7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data8 : dataOK 8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data9 : dataOK 9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data10 : dataOK 10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data11 : dataOK 11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data12 : dataOK 12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data13 : dataOK 13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data14 : dataOK 14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data15 : dataOK 15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data16 : dataOK 16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data17 : dataOK 17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data18 : dataOK 18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data19 : dataOK 19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data20 : dataOK 20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data21 : dataOK 21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data22 : dataOK 22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data23 : dataOK 23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data24 : dataOK 24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data25 : dataOK 25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data26 : dataOK 26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data27 : dataOK 27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data28 : dataOK 28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data29 : dataOK 29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data30 : dataOK 30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data31 : dataOK 31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data32 : dataOK 32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data33 : dataOK 33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data34 : dataOK 34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data35 : dataOK 35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data36 : dataOK 36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem dataAll (v : V) : dataOK v = true := by
  fin_cases v
  · exact data0
  · exact data1
  · exact data2
  · exact data3
  · exact data4
  · exact data5
  · exact data6
  · exact data7
  · exact data8
  · exact data9
  · exact data10
  · exact data11
  · exact data12
  · exact data13
  · exact data14
  · exact data15
  · exact data16
  · exact data17
  · exact data18
  · exact data19
  · exact data20
  · exact data21
  · exact data22
  · exact data23
  · exact data24
  · exact data25
  · exact data26
  · exact data27
  · exact data28
  · exact data29
  · exact data30
  · exact data31
  · exact data32
  · exact data33
  · exact data34
  · exact data35
  · exact data36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem keyOK : ∀ p : P, atSlot (vOf p) (key p) = p ∧ (key p).val < deg (vOf p) ∧ (vOf p).val = literal p / 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem anchOK : ∀ v : V, ∀ k : K, anchorBit v k = true → atSlot v k ∈ anchors := by decide
theorem anchLen : anchors.length = 40 := by decide
def delGood (d r : R) : Bool :=
  let f := fun j : J => delAtom d (vOf (r,j)) != sgn (r,j)
  (f 0 != f 1) || (f 0 != f 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem delOk : ∀ d r : R, d ≠ r → delGood d r = true := by decide
theorem literal_ne : ∀ a b : Bool, (a != b) = true → a ≠ b := by decide
theorem delMix (d r : R) (hne : d ≠ r) : mix (fun j : J => delAtom d (vOf (r,j)) != sgn (r,j)) := by
  rcases Bool.or_eq_true_iff.mp (delOk d r hne) with h|h
  · exact ⟨0,1,literal_ne _ _ h⟩
  · exact ⟨0,2,literal_ne _ _ h⟩

theorem finmem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by simp
def enc (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Q := ⟨(1*b0.toNat+2*b1.toNat+4*b2.toNat+8*b3.toNat+16*b4.toNat+32*b5.toNat+64*b6.toNat+128*b7.toNat)%256,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem encOk : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : K), hit (enc b0 b1 b2 b3 b4 b5 b6 b7) k = (![b0,b1,b2,b3,b4,b5,b6,b7] : K → Bool) k := by decide
theorem coding (f : K → Bool) : ∃ q : Q, ∀ k, hit q k = f k := by
  have eq : (![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] : K → Bool) = f := by
    funext k; fin_cases k <;> rfl
  exact ⟨_,fun k => (encOk (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) k).trans (congrFun eq k)⟩
theorem unflip : ∀ x s : Bool, ((x != s) != s) = x := by decide

theorem goodBit : ∀ t on off : Bool, (t && on) = on → (t && off) = false →
    (if t then !off else !on) = true := by decide

theorem permits_self (v : V) (q : Q) (a : Chart) (p : P) (hf : fits a q = true) :
    permits v a p (atom v q a p != sgn p) = true := by
  have both := Bool.and_eq_true_iff.mp hf
  have hon : q.val &&& a.1 = a.1 := by simpa using both.1
  have hoff : q.val &&& a.2.1 = 0 := by simpa using both.2
  have left := congrArg (fun n : Nat => n.testBit (key p).val) hon
  have right := congrArg (fun n : Nat => n.testBit (key p).val) hoff
  simp only [Nat.testBit_and] at left right
  unfold permits
  rw [unflip]
  by_cases h : vOf p = v
  · simp only [if_pos h, atom]
    apply goodBit
    · exact left
    · exact right.trans (by simp)
  · simp [atom,h]

theorem certified (v : V) (q : Q) (hl : alive v q = true) (hn : anchored v q = false) :
    ∃ a : Chart, ∀ r : R, mix (fun j => atom v q a (r,j) != sgn (r,j)) := by
  obtain ⟨cover,shape⟩ := Bool.and_eq_true_iff.mp (dataAll v)
  have cc := List.all_eq_true.mp cover q (finmem q)
  simp only [hl,hn,Bool.not_true,Bool.false_or] at cc
  obtain ⟨a,ha,hf⟩ := List.any_eq_true.mp cc
  refine ⟨a,?_⟩
  intro r
  let g := fun j : J => atom v q a (r,j) != sgn (r,j)
  change mix g
  by_contra hm
  have same (j : J) : g j = g 0 := by
    by_contra ne
    exact hm ⟨j,0,ne⟩
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp shape a ha) r (finmem r))
  have ban : bans v a r (g 0) = true := by
    cases g 0
    · exact hh.1
    · exact hh.2
  have yes (j : J) : permits v a (r,j) (g 0) = true := by
    rw [← same j]
    exact permits_self v q a (r,j) hf
  simpa [bans,yes] using ban

structure Project (n : Nat) where
  dst : Fin n → R
  src : Fin n → J → Fin n
  tag : Fin n → V
  compatible : ∀ c j, tag (src c j) = vOf (dst c,j)
  used : ∀ x, ∃ c j, src c j = x
  bad : ∀ B : Fin n → Bool, ¬ ∀ c, mix (fun j => B (src c j) != sgn (dst c,j))

theorem dstSurj {n : Nat} (T : Project n) : Function.Surjective T.dst := by
  intro d
  by_contra miss
  apply T.bad (fun x => delAtom d (T.tag x))
  intro c
  have ne : d ≠ T.dst c := fun he => miss ⟨c,he.symm⟩
  simpa only [T.compatible] using delMix d (T.dst c) ne
theorem marked {n : Nat} (T : Project n) (rep : R → Fin n) (hr : ∀ d, T.dst (rep d) = d)
    (x : Fin n) :
    (∃ p ∈ anchors, T.src (rep p.1) p.2 = x) ∨
    ∃ c : Fin n, c ≠ rep (T.dst c) ∧ ∃ j, T.src c j = x ∨ T.src (rep (T.dst c)) j = x := by
  classical
  by_contra missing
  have notA (p : P) (hp : p ∈ anchors) : T.src (rep p.1) p.2 ≠ x :=
    fun he => missing (Or.inl ⟨p,hp,he⟩)
  let rp := fun p : P => T.src (rep p.1) p.2
  let v := T.tag x
  have tagRep (p : P) : T.tag (rp p) = vOf p := by
    rcases p with ⟨r,j⟩
    change T.tag (T.src (rep r) j) = vOf (r,j)
    rw [T.compatible,hr]
  have sync (c : Fin n) (j : J) : T.src c j = x ↔ rp (T.dst c,j) = x := by
    by_cases h : c = rep (T.dst c)
    · change T.src c j = x ↔ T.src (rep (T.dst c)) j = x
      exact iff_of_eq (congrArg (fun z => T.src z j = x) h)
    · exact iff_of_false (fun he => missing (Or.inr ⟨c,h,j,Or.inl he⟩))
                         (fun he => missing (Or.inr ⟨c,h,j,Or.inr he⟩))
  obtain ⟨q,hq⟩ := coding (fun k => decide (rp (atSlot v k) = x))
  have consistent (p : P) (hp : vOf p = v) : hit q (key p) = decide (rp p = x) := by
    rw [hq,← hp,(keyOK p).1]
  have live : alive v q = true := by
    obtain ⟨c,j,eq⟩ := T.used x
    let p : P := (T.dst c,j)
    have he : rp p = x := (sync c j).mp eq
    have hv : vOf p = v := (tagRep p).symm.trans (congrArg T.tag he)
    apply List.any_eq_true.mpr
    refine ⟨key p,finmem _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact decide_eq_true (hv ▸ (keyOK p).2.1)
    · simp [consistent p hv,he]
  have cold : anchored v q = false := by
    cases h : anchored v q
    · rfl
    · exfalso
      obtain ⟨k,_,hh⟩ := List.any_eq_true.mp h
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
      exact notA _ (anchOK v k ha) (of_decide_eq_true ((hq k).symm.trans hb))
  obtain ⟨a,good⟩ := certified v q live cold
  let B := fun w : Fin n => if T.tag w = v then decide (w = x) else a.2.2.testBit (T.tag w).val
  have value (c : Fin n) (j : J) : B (T.src c j) = atom v q a (T.dst c,j) := by
    dsimp only [B,atom]
    rw [T.compatible]
    by_cases h : vOf (T.dst c,j) = v
    · simp only [if_pos h,consistent _ h]
      simp only [sync c j]
    · simp [h]
  apply T.bad B
  intro c
  simpa only [value] using good (T.dst c)

set_option maxHeartbeats 3000000 in
theorem countGeneric {n : Nat} {D H : Type} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (dc : Fintype.card D = 53) (hc3 : Fintype.card H = 3)
    (anchors : List (D × H)) (anchLen : anchors.length = 40)
    (dst : Fin n → D) (src : Fin n → H → Fin n) (rep : D → Fin n)
    (hr : ∀ d, dst (rep d) = d) (hn : n ≤ 53)
    (covering : ∀ x : Fin n, (∃ p ∈ anchors, src (rep p.1) p.2 = x) ∨
      ∃ c : Fin n, c ≠ rep (dst c) ∧ ∃ j, src c j = x ∨ src (rep (dst c)) j = x) : False := by
  classical
  have hinj : Function.Injective rep := (show Function.LeftInverse dst rep from hr).injective
  let prim := (Finset.univ : Finset D).image rep
  let extra := (Finset.univ : Finset (Fin n)) \ prim
  let sides := extra ×ˢ (Finset.univ : Finset H)
  let A := anchors.toFinset.image (fun p => src (rep p.1) p.2)
  let B := sides.image (fun z => src z.1 z.2)
  let C := sides.image (fun z => src (rep (dst z.1)) z.2)
  have pc : prim.card = 53 := by simp only [prim,Finset.card_image_of_injective _ hinj,Finset.card_univ,dc]
  have hn0 : 53 ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ prim)
    simpa only [pc,Finset.card_univ,Fintype.card_fin] using h
  have ec : extra.card = n - 53 := by
    simp [extra,Finset.card_sdiff_of_subset (Finset.subset_univ prim),pc]
  have sc : sides.card = (n - 53) * 3 := by simp only [sides,Finset.card_product,Finset.card_univ,ec,hc3]
  have ac : A.card ≤ 40 := calc
    _ ≤ anchors.toFinset.card := Finset.card_image_le
    _ ≤ anchors.length := List.toFinset_card_le _
    _ = _ := anchLen
  have bc : B.card ≤ sides.card := Finset.card_image_le
  have cc : C.card ≤ sides.card := Finset.card_image_le
  have cover : (Finset.univ : Finset (Fin n)) ⊆ A ∪ B ∪ C := by
    intro x _
    rcases covering x with ⟨p,hp,e⟩|⟨c,hc,j,hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,e⟩))
    · have he : c ∈ extra := by
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        intro hm
        obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hm
        subst c
        exact hc (by rw [hr])
      have hz : (c,j) ∈ sides := Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩
      rcases hj with e|e
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,j),hz,e⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,j),hz,e⟩)
  have low := Finset.card_le_card cover
  rw [Finset.card_univ,Fintype.card_fin] at low
  have hi := Finset.card_union_le (A ∪ B) C
  have hi' := Finset.card_union_le A B
  omega
theorem impossible {n : Nat} (hn : n ≤ 53) (T : Project n) : False := by
  classical
  choose rep hr using dstSurj T
  exact countGeneric (D := R) (H := J) (by decide) (by decide) anchors anchLen T.dst T.src rep hr hn (marked T rep hr)
def naeL (F : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
def bad (F : List (List Nat)) := ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < F.length → naeL F A c
def img (f : Nat → Nat) (l : Nat) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def onto (Cp F : List (List Nat)) (f : Nat → Nat) :=
  ∀ c : Nat, c < Cp.length → ∃ d : Nat, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
def sq (F : List (List Nat)) :=
  (∀ c : Nat, c < F.length → ∀ p : Nat, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : Nat, v < F.length → ∃ c : Nat, c < F.length ∧ ∃ p : Nat, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

theorem getMap {α β : Type} (l : List α) (g : α → β) (i : Nat) (d : α) (b : β) (h : i < l.length) :
    (l.map g).getD i b = g (l.getD i d) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (by simpa using h)

theorem signNorm (x : Bool) (f : Nat → Nat) (l : Nat) :
    ((x != (f (l / 2) % 2 == 1)) != (l % 2 == 1)) = (x != (img f l % 2 == 1)) := by
  have k : f (l/2) % 2 = 0 ∨ f (l/2) % 2 = 1 := by omega
  have s : l % 2 = 0 ∨ l % 2 = 1 := by omega
  have eq : img f l % 2 = (f (l/2) % 2 + l % 2) % 2 := by unfold img; omega
  rw [eq]
  rcases k with k|k <;> rcases s with s|s <;> cases x <;> simp [k,s]

set_option maxRecDepth 10000 in
theorem tripleLen : ∀ d : R, (raw.getD d.val []).length = 3 := by decide

theorem physical (cp : List (List Nat)) (f : Nat → Nat) (hsq : sq cp) (hbad : bad cp)
    (ho : onto cp raw f) : Nonempty (Project cp.length) := by
  classical
  have hd (c : Fin cp.length) : ∃ d : R, (cp.getD c.val []).map (img f) = raw.getD d.val [] := by
    obtain ⟨r,hr,he⟩ := ho c.val c.isLt
    exact ⟨⟨r,hr⟩,he⟩
  choose dst hdst using hd
  have len (c : Fin cp.length) : (cp.getD c.val []).length = 3 := by
    have h := congrArg List.length (hdst c)
    simpa only [List.length_map,tripleLen] using h
  have inrow (c : Fin cp.length) (j : J) : j.val < (cp.getD c.val []).length := by
    rw [len]
    exact j.isLt
  let lit := fun (c : Fin cp.length) (j : J) => (cp.getD c.val []).getD j.val 0
  have small (c : Fin cp.length) (j : J) : lit c j / 2 < cp.length := hsq.1 _ c.isLt _ (inrow c j)
  let src := fun c j => (⟨lit c j / 2,small c j⟩ : Fin cp.length)
  let tag := fun w : Fin cp.length => (⟨f w.val / 2 % 37,Nat.mod_lt _ (by decide)⟩ : V)
  have mapped (c : Fin cp.length) (j : J) : img f (lit c j) = literal (dst c,j) := by
    have hh := congrArg (fun l : List Nat => l.getD j.val 0) (hdst c)
    change ((cp.getD c.val []).map (img f)).getD j.val 0 = _ at hh
    exact (getMap (cp.getD c.val []) (img f) j.val 0 0 (inrow c j)).symm.trans hh
  refine ⟨⟨dst,src,tag,?_,?_,?_⟩⟩
  · intro c j
    apply Fin.ext
    change (f (lit c j / 2) / 2) % 37 = (literal (dst c,j) / 2) % 37
    rw [← mapped]
    unfold img
    omega
  · intro w
    obtain ⟨c,hc,p,hp,he⟩ := hsq.2 w.val w.isLt
    let i : Fin cp.length := ⟨c,hc⟩
    have hpi : p < 3 := hp.trans_le (len i).le
    exact ⟨i,⟨p,hpi⟩,Fin.ext he⟩
  · intro B h
    apply hbad
    let A := fun w : Nat => if hw : w < cp.length then B ⟨w,hw⟩ != (f w % 2 == 1) else false
    refine ⟨A,?_⟩
    have eq (c : Fin cp.length) (j : J) :
        (A (lit c j / 2) != (lit c j % 2 == 1)) = (B (src c j) != sgn (dst c,j)) := by
      dsimp only [A]
      rw [dif_pos (small c j)]
      change ((B (src c j) != (f (lit c j / 2) % 2 == 1)) != (lit c j % 2 == 1)) = _
      rw [signNorm,mapped]
      rfl
    intro i hi
    let c : Fin cp.length := ⟨i,hi⟩
    obtain ⟨a,b,ne⟩ := h c
    refine ⟨a.val,inrow c a,b.val,inrow c b,?_⟩
    change (A (lit c a / 2) != (lit c a % 2 == 1)) ≠ (A (lit c b / 2) != (lit c b % 2 == 1))
    simpa only [eq] using ne

end PEqualNP.Outside.L_lib_27757_aux

theorem PEqualNP.Outside.L_lib_27757 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 53) := by
  intro he
  obtain ⟨cp,f,hf,hn⟩ := he PEqualNP.Outside.L_lib_27757_aux.raw rfl
  obtain ⟨T⟩ := PEqualNP.Outside.L_lib_27757_aux.physical cp f hf.1 hf.2.1 hf.2.2.2
  exact PEqualNP.Outside.L_lib_27757_aux.impossible hn T
