import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_121.Deck73
def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0

theorem smear_xor (s a b : Nat) :
    smear s (a ^^^ b) = smear s a ^^^ smear s b := by
  simp only [smear, Nat.shiftRight_xor_distrib]
  ac_rfl

theorem parity_left (a b q : Nat) :
    parity (a ^^^ b) q = (parity a q ^^ parity b q) := by
  simp only [parity, Nat.and_xor_distrib_right, smear_xor, Nat.testBit_xor]

theorem parity_right (a b q : Nat) :
    parity q (a ^^^ b) = (parity q a ^^ parity q b) := by
  simp only [parity, Nat.and_xor_distrib_left, smear_xor, Nat.testBit_xor]

open PEqualNP.ProofComplexity
abbrev V := Fin 4 × Fin 3

def idx (v : V) : Nat := 3 * v.1.val + v.2.val
def assignment (a : Nat) (v : V) : Bool := a.testBit (idx v)
def formMask (S : Finset V) : Nat := S.fold (· ^^^ ·) 0 (fun v => 2 ^ idx v)

theorem idx_lt (v : V) : idx v < 12 := by
  have h₁ := v.1.isLt
  have h₂ := v.2.isLt
  unfold idx
  omega

theorem idx_inj : Function.Injective idx := by
  intro v w h
  have hv := v.2.isLt
  have hw := w.2.isLt
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mask_insert (S : Finset V) {v : V} (h : v ∉ S) :
    formMask (insert v S) = 2 ^ idx v ^^^ formMask S := by
  simp [formMask, Finset.fold_insert h]

theorem mask_lt (S : Finset V) : formMask S < 4096 := by
  change formMask S < 2 ^ 12
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert v S h ih =>
    rw [mask_insert S h]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) (idx_lt v)) ih

theorem bit_mask (S : Finset V) (v : V) :
    (formMask S).testBit (idx v) = decide (v ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert w S h ih =>
    rw [mask_insert S h, Nat.testBit_xor, Nat.testBit_two_pow, ih]
    by_cases hw : v = w
    · subst w
      simp [h]
    · have hidx : idx w ≠ idx v := fun e => hw (idx_inj e.symm)
      simp [hidx, hw]

theorem mask_nz {S : Finset V} (h : S.Nonempty) : formMask S ≠ 0 := by
  obtain ⟨v,hv⟩ := h
  intro hz
  have h' := bit_mask S v
  simp [hz,hv] at h'

theorem parity_unit (a j : Nat) (hj : j < 12) : parity a (2 ^ j) = a.testBit j := by
  have hb : a &&& (2 ^ j) = if a.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : j = i
    · subst i
      cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow]
    · cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow, h]
  have hp : ∀ k : Fin 12, parity (2 ^ k.val) (2 ^ k.val) = true := by decide +kernel
  have hs := hp ⟨j,hj⟩
  unfold parity at hs ⊢
  rw [hb]
  cases ht : a.testBit j
  · simp [smear]
  · simpa only [ht, ite_true, Nat.and_self] using hs

theorem parity_form (a : Nat) (S : Finset V) :
    parity a (formMask S) = decide (Odd (S.filter (fun v => assignment a v = true)).card) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask,parity,smear]
  | @insert v S h ih =>
    rw [mask_insert S h, parity_right, parity_unit _ _ (idx_lt v), ih]
    change (assignment a v ^^ _) = _
    cases hv : assignment a v with
    | false => simp [Finset.filter_insert,hv]
    | true =>
      have hv' : v ∉ S.filter (fun w => assignment a w = true) := by
        intro hh
        exact h (Finset.mem_filter.mp hh).1
      rw [Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem hv']
      cases hd : decide (Odd (S.filter (fun w => assignment a w = true)).card) with
      | false =>
        have ho : ¬ Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_false hd
        have he : Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]
      | true =>
        have ho : Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_true hd
        have he : ¬ Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]

theorem linEqSat_iff (a : Nat) (e : LinEq V) :
    LinEqSat (assignment a) e ↔ parity a (formMask e.1) = e.2 := by
  rw [parity_form]
  unfold LinEqSat
  cases he : e.2 <;> simp [he]
theorem zero_false (f : Finset V) : LinEqSat (assignment 0) (f,false) := by
  rw [linEqSat_iff]
  simp [parity,smear]
theorem left_on_blank {C D R : LinClause V} (step : IsLinResolvent C D R) : LinClauseSat (assignment 0) C := by
  obtain ⟨f,hn,_,_⟩:=step
  exact ⟨_,hn,zero_false f⟩
/-- If the left parent and the child both fail on x and y, and the right
parent fails on blank, the right parent must fail on x XOR y as well. -/
theorem rectangle {C D R : LinClause V} (step : IsLinResolvent C D R) (x y : Nat)
    (cx : ¬LinClauseSat (assignment x) C) (cy : ¬LinClauseSat (assignment y) C)
    (rx : ¬LinClauseSat (assignment x) R) (ry : ¬LinClauseSat (assignment y) R)
    (d0 : ¬LinClauseSat (assignment 0) D) : ¬LinClauseSat (assignment (x ^^^ y)) D := by
  obtain ⟨f,hn,hp,rfl⟩:=step
  rintro ⟨⟨g,b⟩,hd,hq⟩
  have positive : b=true := by
    cases b
    · exact False.elim (d0 ⟨_,hd,zero_false g⟩)
    · rfl
  subst b
  have eq:= (linEqSat_iff ..).mp hq
  change parity (x ^^^ y) (formMask g)=true at eq
  rw [parity_left] at eq
  by_cases pivot : g=f
  · subst g
    have X : parity x (formMask f)=true := by
      cases h:parity x (formMask f)
      · exact False.elim (cx ⟨_,hn,(linEqSat_iff ..).mpr h⟩)
      · rfl
    have Y : parity y (formMask f)=true := by
      cases h:parity y (formMask f)
      · exact False.elim (cy ⟨_,hn,(linEqSat_iff ..).mpr h⟩)
      · rfl
    simp [X,Y] at eq
  · have ne : (g,true)≠(f,true) := fun e=>pivot (congrArg Prod.fst e)
    have mem : (g,true)∈C.erase (f,false) ∪ D.erase (f,true) := Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hd⟩)
    have X : parity x (formMask g)=false := by
      cases h:parity x (formMask g)
      · rfl
      · exact False.elim (rx ⟨_,mem,(linEqSat_iff ..).mpr h⟩)
    have Y : parity y (formMask g)=false := by
      cases h:parity y (formMask g)
      · rfl
      · exact False.elim (ry ⟨_,mem,(linEqSat_iff ..).mpr h⟩)
    simp [X,Y] at eq
theorem real_res {C D R : LinClause V} {x : V → Bool} (step : IsLinResolvent C D R)
    (hc : LinClauseSat x C) (hd : LinClauseSat x D) : LinClauseSat x R := by
  obtain ⟨f,_,_,rfl⟩ := step
  obtain ⟨q,hq,sq⟩ := hc
  obtain ⟨t,ht,st⟩ := hd
  by_cases a : q=(f,false)
  · by_cases b : t=(f,true)
    · subst q; subst t
      have no : false=true := sq.mp (st.mpr rfl)
      contradiction
    · exact ⟨t,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨b,ht⟩),st⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨a,hq⟩),sq⟩

theorem zeroReject {g : Finset V} {x y : Nat} (nx : ¬LinEqSat (assignment x) (g,false))
    (ny : ¬LinEqSat (assignment y) (g,false)) (nz : ¬LinEqSat (assignment (x ^^^ y)) (g,false)) : False := by
  have X : parity x (formMask g)=true := by
    cases h:parity x (formMask g)
    · exact False.elim (nx ((linEqSat_iff ..).mpr h))
    · rfl
  have Y : parity y (formMask g)=true := by
    cases h:parity y (formMask g)
    · exact False.elim (ny ((linEqSat_iff ..).mpr h))
    · rfl
  apply nz
  apply (linEqSat_iff ..).mpr
  rw [parity_left,X,Y] <;>rfl
theorem noUnion {C D R : LinClause V} (sub : R⊆C∪D) (dc : ¬LinClauseSat (assignment 0) C)
    (x y : Nat)
    (close : ∀a∈[x,y,x ^^^ y],¬LinClauseSat (assignment a) D ∨ ¬LinClauseSat (assignment a) R) :
    ¬LinClauseSat (assignment 0) R := by
  rintro ⟨⟨g,b⟩,mem,sat⟩
  have zero := (linEqSat_iff ..).mp sat
  change parity 0 (formMask g)=b at zero
  have eqb : b=false := by simpa [parity,smear] using zero.symm
  clear zero
  subst b
  rcases Finset.mem_union.mp (sub mem) with left|right
  · exact dc ⟨_,left,sat⟩
  · have no (r) (hr : r∈[x,y,x ^^^ y]) : ¬LinEqSat (assignment r) (g,false) := by
      intro yes
      exact (close r hr).elim (fun h=>h ⟨_,right,yes⟩) (fun h=>h ⟨_,mem,yes⟩)
    exact zeroReject (no x (by simp)) (no y (by simp)) (no _ (by simp))
theorem res_subset {C D R : LinClause V} (step : IsLinResolvent C D R) : R⊆C∪D := by
  obtain ⟨f,hn,hp,rfl⟩:=step
  exact Finset.union_subset_union (Finset.erase_subset _ _) (Finset.erase_subset _ _)
def sample : Fin 70 → Nat := ![259,196,526,2273,1361,906,1045,610,1441,980,2496,86,2081,900,149,272,1102,2376,100,290,1165,72,2181,1346,2322,392,160,513,576,0,520,144,1152,1040,288,2304,2080,32,64,96,128,8,136,256,264,1024,1088,1280,672,644,532,84,1289,1121,673,1100,652,596,786,674,1122,660,1108,1164,676,788,2132,802,2146,2314]
def sig : Fin 73 → BitVec 70 := ![562949787911168,819450647421955,1163499795386436,2286866714642435,4503599628419072,9007199254741016,18014398643699712,36028797021257728,72057595111669796,144115188344291968,288230376168491008,576460752303423520,1152921504615301120,2305843011361194496,4611686027017322576,9223372041150791936,18446744073709813760,36893488147419111936,73786976294842400768,147573952606856806656,295147905248072306696,590295810393082299392,180143985365549696,11529215052511986432,737869762999939106048,4611932321925300304,295147905952514838536,4614194294905948243,149585146709265,295147916157898200075,1106025399562,184984795648065,186090821046593,72081784403132452,295147906004257473674,72654905778642983,737869789388234957857,295147908411183861892,1033017697799385256069,4794152447236966930,11601841094095036962,4795315740865529924,16397156834927003718,4503599632634177,13510798887375193,31525197531074905,1033305898503903905925,1033882359256207329445,1035035280760822630565,34843787367013500998,71737275514432612934,145524251809275013702,32088147313726744,1035067368908136289721,1180591620717411303423,4758123650215840274,4650037258892675090,4614008461871548434,295147906004255245450,295147906003989038090,295147906003986809866,1103877899530,1101730432010,1099582931978,9295998082733842466,2378469052944245282,72626041583050786,149567966315537,149550770192657,149533589798929,590295836781378151457,147573978995169435681,26388312629281]
def inside : Fin 73 → BitVec 58 := ![288230376151711742,288230376151711741,288230376151711739,288230376151711735,288230376151711727,288230376151711711,288230376151711679,288230376151711615,288230376151711487,288230376151711231,288230376151710719,288230376151709695,288230376151707647,288230376151703551,288230376151695359,288230376151678975,288230376151646207,288230376151580671,288230376151449599,288230376151187455,288230376150663167,288230376149614591,288230376151711103,288230376151670783,288230376149090303,288230376147501055,288230376142274559,288230376130723831,216172782059257855,288230376075165695,270215977432514559,216172781790822399,198158382534754303,288230375077969663,279223174672941055,288230370783002365,144115174114590719,279223157493071871,135107921096212479,283726707783875959,252201436325043965,283726432905969011,247696943323487345,198157283023126511,198155083999870927,198150685953359759,135099125003189247,135081532817142783,135046348445049855,247626574579244145,247485837090757745,247204362113784945,197587735999938446,43277808461931406,0,283726776503352823,283726776503353207,283726776503353335,279223176820424703,279223176820424703,279223176820424703,270215977566732287,270215977566732287,270215977566732287,252201573764005629,252201573764030205,252201573764038397,216172782092812287,216172782092812287,216172782092812287,144115182705049599,144115182706622463,144115182707146751]
def ban : Fin 73 → BitVec 58 := ![1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,0,0,0,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,4503599627370496,4503599627370496,9007199254740992,9007199254740992,9007199254740992,18014398509481984,18014398509481984,18014398509481984,36028797018963968,36028797018963968,36028797018963968,72057594037927936,72057594037927936,72057594037927936,144115188075855872,144115188075855872,144115188075855872]
abbrev O := Fin 73
abbrev J := Fin 70
abbrev G := Fin 58
abbrev miss (i : O) (j : J) := (sig i).getLsbD j.val
def blank : J := 29
def sx : Fin 3 → Fin 70 := ![21,31,34]
def sy : Fin 3 → Fin 70 := ![28,32,35]
def sr : Fin 3 → Fin 70 := ![30,33,36]
def jx : Fin 6 → Fin 70 := ![37,37,41,41,38,43]
def jy : Fin 6 → Fin 70 := ![38,40,40,43,45,45]
def jr : Fin 6 → Fin 70 := ![39,26,42,44,46,47]
def pos : Fin 73 → Nat := ![7,56,448,3584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40,1536,2600,520,1560,520,712,584,3072,1040,3120,1040,1424,1168,2080,2080,2464,2336,576,512,0,1152,1024,0,2304,2048,0,6,4,0,2080,2080,2080,1040,1040,1040,520,520,520,2080,2080,2080,520,520,520,1040,1040,1040]
def neg : Fin 73 → Nat := ![0,0,0,0,9,65,513,72,520,576,18,130,1026,144,1040,1152,36,260,2052,288,2080,2304,64,128,256,1024,32,0,256,0,128,0,0,8,64,0,256,0,0,64,128,0,0,1,1,1,2,2,2,4,4,4,0,0,0,64,64,64,64,64,64,128,128,128,128,128,128,256,256,256,256,256,256]
def both : Fin 73 → Nat := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,520,1040,2080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def extra : Fin 73 → Nat := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,512,520,8,512,520,16,1024,1040,16,1024,1040,32,2048,2080,32,2048,2080]
def donor (i : O) (r : Nat) : Bool := ((r &&& pos i)!=0) || (((4095 ^^^ r) &&& neg i)!=0) || ((both i)!=0 && (r &&& both i)==0) || parity r (extra i)
set_option maxHeartbeats 0 in
theorem donorBinding : ∀i j,miss i j= !(donor i (sample j)) := by decide +kernel
abbrev sq (a b t : O) (h : Fin 3) := miss a (sx h)=true ∧ miss a (sy h)=true ∧
  miss t (sx h)=true ∧ miss t (sy h)=true ∧ miss b blank=true ∧ miss b (sr h)=false
abbrev mix (b t : O) (i : J) := miss b i=true ∨ miss t i=true
abbrev joinRule (a b t : O) (h : Fin 6) := miss a blank=true ∧ miss t blank=false ∧
  mix b t (jx h) ∧ mix b t (jy h) ∧ mix b t (jr h)
abbrev pt (a b t : O) := (sig t &&& ~~~(sig a ||| sig b))≠0
abbrev crosses (a b t : O) := (inside a &&& inside b &&& ~~~(inside t ||| ban t))≠0
abbrev RowCheck (a : O) := ∀ b t : O,crosses a b t →
    pt a b t ∨ (∃ h : Fin 3,sq a b t h) ∨ (∃ h : Fin 3,sq b a t h) ∨
    (∃h : Fin 6,joinRule a b t h) ∨ ∃ h : Fin 6,joinRule b a t h
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem check0 : RowCheck 0 := by decide +kernel
private theorem check1 : RowCheck 1 := by decide +kernel
private theorem check2 : RowCheck 2 := by decide +kernel
private theorem check3 : RowCheck 3 := by decide +kernel
private theorem check4 : RowCheck 4 := by decide +kernel
private theorem check5 : RowCheck 5 := by decide +kernel
private theorem check6 : RowCheck 6 := by decide +kernel
private theorem check7 : RowCheck 7 := by decide +kernel
private theorem check8 : RowCheck 8 := by decide +kernel
private theorem check9 : RowCheck 9 := by decide +kernel
private theorem check10 : RowCheck 10 := by decide +kernel
private theorem check11 : RowCheck 11 := by decide +kernel
private theorem check12 : RowCheck 12 := by decide +kernel
private theorem check13 : RowCheck 13 := by decide +kernel
private theorem check14 : RowCheck 14 := by decide +kernel
private theorem check15 : RowCheck 15 := by decide +kernel
private theorem check16 : RowCheck 16 := by decide +kernel
private theorem check17 : RowCheck 17 := by decide +kernel
private theorem check18 : RowCheck 18 := by decide +kernel
private theorem check19 : RowCheck 19 := by decide +kernel
private theorem check20 : RowCheck 20 := by decide +kernel
private theorem check21 : RowCheck 21 := by decide +kernel
private theorem check22 : RowCheck 22 := by decide +kernel
private theorem check23 : RowCheck 23 := by decide +kernel
private theorem check24 : RowCheck 24 := by decide +kernel
private theorem check25 : RowCheck 25 := by decide +kernel
private theorem check26 : RowCheck 26 := by decide +kernel
private theorem check27 : RowCheck 27 := by decide +kernel
private theorem check28 : RowCheck 28 := by decide +kernel
private theorem check29 : RowCheck 29 := by decide +kernel
private theorem check30 : RowCheck 30 := by decide +kernel
private theorem check31 : RowCheck 31 := by decide +kernel
private theorem check32 : RowCheck 32 := by decide +kernel
private theorem check33 : RowCheck 33 := by decide +kernel
private theorem check34 : RowCheck 34 := by decide +kernel
private theorem check35 : RowCheck 35 := by decide +kernel
private theorem check36 : RowCheck 36 := by decide +kernel
private theorem check37 : RowCheck 37 := by decide +kernel
private theorem check38 : RowCheck 38 := by decide +kernel
private theorem check39 : RowCheck 39 := by decide +kernel
private theorem check40 : RowCheck 40 := by decide +kernel
private theorem check41 : RowCheck 41 := by decide +kernel
private theorem check42 : RowCheck 42 := by decide +kernel
private theorem check43 : RowCheck 43 := by decide +kernel
private theorem check44 : RowCheck 44 := by decide +kernel
private theorem check45 : RowCheck 45 := by decide +kernel
private theorem check46 : RowCheck 46 := by decide +kernel
private theorem check47 : RowCheck 47 := by decide +kernel
private theorem check48 : RowCheck 48 := by decide +kernel
private theorem check49 : RowCheck 49 := by decide +kernel
private theorem check50 : RowCheck 50 := by decide +kernel
private theorem check51 : RowCheck 51 := by decide +kernel
private theorem check52 : RowCheck 52 := by decide +kernel
private theorem check53 : RowCheck 53 := by decide +kernel
private theorem check54 : RowCheck 54 := by decide +kernel
private theorem check55 : RowCheck 55 := by decide +kernel
private theorem check56 : RowCheck 56 := by decide +kernel
private theorem check57 : RowCheck 57 := by decide +kernel
private theorem check58 : RowCheck 58 := by decide +kernel
private theorem check59 : RowCheck 59 := by decide +kernel
private theorem check60 : RowCheck 60 := by decide +kernel
private theorem check61 : RowCheck 61 := by decide +kernel
private theorem check62 : RowCheck 62 := by decide +kernel
private theorem check63 : RowCheck 63 := by decide +kernel
private theorem check64 : RowCheck 64 := by decide +kernel
private theorem check65 : RowCheck 65 := by decide +kernel
private theorem check66 : RowCheck 66 := by decide +kernel
private theorem check67 : RowCheck 67 := by decide +kernel
private theorem check68 : RowCheck 68 := by decide +kernel
private theorem check69 : RowCheck 69 := by decide +kernel
private theorem check70 : RowCheck 70 := by decide +kernel
private theorem check71 : RowCheck 71 := by decide +kernel
private theorem check72 : RowCheck 72 := by decide +kernel
theorem table (a : O) : RowCheck a := by
  fin_cases a
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
theorem weakTable : ∀a t : O,crosses a a t → pt a a t := by decide +kernel
theorem special : ∀h : Fin 3,sample (sr h)=sample (sx h) ^^^ sample (sy h) := by decide +kernel
theorem joins : ∀h : Fin 6,sample (jr h)=sample (jx h) ^^^ sample (jy h) := by decide +kernel
theorem bitPoint {a b t : O} (h : pt a b t) : ∃j : J,miss a j=false ∧ miss b j=false ∧ miss t j=true := by
  by_contra! no
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have H := no ⟨j,hj⟩
  change (sig a).getLsbD j=false → (sig b).getLsbD j=false → _ at H
  cases ea:(sig a).getLsbD j <;> cases eb:(sig b).getLsbD j <;> cases et:(sig t).getLsbD j <;>
    simp [ea,eb,et,hj] at H ⊢
  all_goals cases bb : (sig b)[j] <;> simp_all
def Matches (c : LinClause V) (i : O) := ∀ j : J, (¬LinClauseSat (assignment (sample j)) c) ↔ miss i j=true
theorem on {c : LinClause V} {i : O} (h : Matches c i) {j : J} (yes : miss i j=false) :
    LinClauseSat (assignment (sample j)) c := by classical by_contra no;have z:=(h j).mp no;rw [yes] at z;contradiction
theorem unavoidable (g : G) {a b t : O} (ha : (inside a).getLsbD g.val=true)
    (hb : (inside b).getLsbD g.val=true) (ht : (inside t).getLsbD g.val=false)
    (no : (ban t).getLsbD g.val=false) : crosses a b t := by
  intro z
  have A : (inside a)[g.val]=true := by simpa [g.isLt] using ha
  have B : (inside b)[g.val]=true := by simpa [g.isLt] using hb
  have T : (inside t)[g.val]=false := by simpa [g.isLt] using ht
  have N : (ban t)[g.val]=false := by simpa [g.isLt] using no
  have e:=congrArg (fun v : BitVec 58=>v[g.val]) z
  simpa [A,B,T,N] using e
theorem joinImpossible {C D R : LinClause V} {a b t : O} (sub : R⊆C∪D)
    (ca : Matches C a) (db : Matches D b) (rt : Matches R t) {h : Fin 6}
    (j : joinRule a b t h) : False := by
  obtain ⟨zero,yes,x,y,r⟩:=j
  have get (i : J) (hi : mix b t i) :
      ¬LinClauseSat (assignment (sample i)) D ∨ ¬LinClauseSat (assignment (sample i)) R :=
    hi.elim (fun v=>Or.inl ((db i).mpr v)) (fun v=>Or.inr ((rt i).mpr v))
  have no:=noUnion sub ((ca blank).mpr zero) (sample (jx h)) (sample (jy h)) (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact get _ x
    · exact get _ y
    · rw [←joins];exact get _ r)
  exact no (on rt yes)
theorem closedRes {C D R : LinClause V} {a b t : O} (step : IsLinResolvent C D R)
    (ca : Matches C a) (db : Matches D b) (rt : Matches R t) (u : crosses a b t) : False := by
  rcases table a b t u with hit|⟨h,sl,sr',tl,tr,blankB,wrong⟩|⟨h,_,_,_,_,blankA,_⟩|⟨h,j⟩|⟨h,j⟩
  · obtain ⟨k,x,y,z⟩:=bitPoint hit
    exact ((rt k).mpr z) (real_res step (on ca x) (on db y))
  · have deny:=rectangle step (sample (sx h)) (sample (sy h)) ((ca _).mpr sl) ((ca _).mpr sr')
          ((rt _).mpr tl) ((rt _).mpr tr) ((db blank).mpr blankB)
    rw [←special h] at deny
    exact deny (on db wrong)
  · exact ((ca blank).mpr blankA) (left_on_blank step)
  · exact joinImpossible (res_subset step) ca db rt j
  · apply joinImpossible _ db ca rt j
    rw [Finset.union_comm]
    exact res_subset step
def row (p : Fin 4) := Finset.univ.image fun h : Fin 3=>((p,h),true)
def collision (p q : Fin 4) (h : Fin 3) : PEqualNP.ProofComplexity.Clause V := {((p,h),false),((q,h),false)}
def rawSet : Set (LinClause V) := (fun c => linOfClause c) '' (PHP 4 3)
def yesB (c : LinClause V) (j : J) : Bool := decide (∃q∈c,parity (sample j) (formMask q.1)=q.2)
theorem yesB_ok (c : LinClause V) (j : J) : yesB c j=true ↔ LinClauseSat (assignment (sample j)) c := by
  simp only [yesB,decide_eq_true_eq,LinClauseSat,linEqSat_iff]
theorem liftMatch {c : LinClause V} {a : O} (eq : ∀j : J,yesB c j= !miss a j) : Matches c a := by
  intro j
  rw [←yesB_ok,eq]
  cases miss a j <;> decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checkRow : ∀p : Fin 4,∃a : O,a.val<22 ∧ ∀j : J,yesB (linOfClause (row p)) j= !miss a j := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checkCollision : ∀p q : Fin 4,∀h : Fin 3,p≠q →
    ∃a : O,a.val<22 ∧ ∀j : J,yesB (linOfClause (collision p q h)) j= !miss a j := by decide +kernel
theorem rawMatch (c : LinClause V) (hc : c∈rawSet) : ∃a : O,a.val<22 ∧ Matches c a := by
  obtain ⟨r,raw,rfl⟩:=hc
  rcases raw with ⟨p,hp⟩|⟨p,q,h,ne,hpq⟩
  · subst r
    obtain ⟨a,ok,eq⟩:=checkRow p
    exact ⟨a,ok,liftMatch eq⟩
  · subst r
    obtain ⟨a,ok,eq⟩:=checkCollision p q h ne
    exact ⟨a,ok,liftMatch eq⟩

abbrev safe (g : G) (i : O) := (inside i).getLsbD g.val=true
abbrev owns (g : G) (i : O) := (ban i).getLsbD g.val=true
theorem rawAllowed : ∀j : O,j.val<22 →∀g : G,(ban j).getLsbD g.val=false → safe g j := by decide +kernel
def ownTag : O → Nat := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,58,58,58,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,52,52,53,53,53,54,54,54,55,55,55,56,56,56,57,57,57]
theorem ownTable : ∀i : O,∀g : G,owns g i → ownTag i = g.val := by decide +kernel
theorem eachOwn (i : O) (g h : G) (Gg : owns g i) (Hh : owns h i) : g=h :=
  Fin.ext ((ownTable i g Gg).symm.trans (ownTable i h Hh))
theorem separates : ∀a b : O,sig a=sig b → a=b := by decide +kernel
theorem matched_unique {c : LinClause V} {a b : O} (ca : Matches c a) (cb : Matches c b) : a=b := by
  apply separates a b
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  apply Bool.eq_iff_iff.mpr
  exact ((ca ⟨j,hj⟩).symm.trans (cb ⟨j,hj⟩))
theorem safeNonempty : ∀g : G,∀i : O,safe g i →∃ j : J,miss i j=false := by decide +kernel
theorem locked (g : G) {t : List (LinClause V)} (proof : IsLinDerivation rawSet t) :
    (∀c∈t,∃i : O,Matches c i) →
    (∀c∈t,∀i : O,Matches c i → (ban i).getLsbD g.val=false) →
    ∀c∈t,∃i : O,safe g i ∧ Matches c i := by
  induction proof with
  | nil => simp
  | ax prev raw ih =>
    intro typed free c mem
    rcases List.mem_cons.mp mem with rfl|earlier
    · obtain ⟨i,hi,ci⟩:=rawMatch _ raw
      exact ⟨i,rawAllowed _ hi _ (free _ (List.mem_cons_self ..) i ci),ci⟩
    · exact ih (fun q h=>typed q (List.mem_cons_of_mem _ h))
        (fun q h=>free q (List.mem_cons_of_mem _ h)) c earlier
  | @weak t C R prev hc step ih =>
    intro typed free c mem
    have old:=ih (fun q h=>typed q (List.mem_cons_of_mem _ h)) (fun q h=>free q (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp mem with rfl|earlier
    · obtain ⟨i,hi,ci⟩:=old _ hc
      obtain ⟨k,rk⟩:=typed _ (List.mem_cons_self ..)
      refine ⟨k,?_,rk⟩
      cases h:(inside k).getLsbD g.val with
      | true => first | rfl | exact h
      | false =>
        have u:=unavoidable g hi hi h (free _ (List.mem_cons_self ..) k rk)
        obtain ⟨j,x,_,z⟩:=bitPoint (weakTable i k u)
        exact False.elim (((rk j).mpr z) (step _ (on ci x)))
    · exact old c earlier
  | @res t C D R prev hc hd step ih =>
    intro typed free c mem
    have old:=ih (fun q h=>typed q (List.mem_cons_of_mem _ h)) (fun q h=>free q (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp mem with rfl|earlier
    · obtain ⟨i,hi,ci⟩:=old _ hc
      obtain ⟨j,hj,dj⟩:=old _ hd
      obtain ⟨k,rk⟩:=typed _ (List.mem_cons_self ..)
      refine ⟨k,?_,rk⟩
      cases h:(inside k).getLsbD g.val with
      | true => first | rfl | exact h
      | false => exact False.elim (closedRes step ci dj rk
          (unavoidable g hi hj h (free _ (List.mem_cons_self ..) k rk)))
    · exact old c earlier
theorem mustOwn (g : G) {t : List (LinClause V)} (refute : IsLinRefutation (PHP 4 3) t)
    (typed : ∀c∈t,∃i : O,Matches c i) : ∃c∈t,∃i : O,Matches c i ∧ owns g i := by
  classical
  by_contra! no
  have free : ∀c∈t,∀i : O,Matches c i → (ban i).getLsbD g.val=false := by
    intro c hc i ci
    cases v:(ban i).getLsbD g.val with
    | false => rfl
    | true => exact False.elim (no c hc i ci v)
  obtain ⟨i,hi,ci⟩:=locked g refute.1 typed free _ refute.2
  obtain ⟨j,hj⟩:=safeNonempty g i hi
  have impossible:=on ci hj
  simpa [LinClauseSat] using impossible
/-- Restricted physical optimum lower bound. The 73 signatures include the original
55 Res(2) labels plus every local first affine resolvent for its six compound cuts. -/
theorem restricted_lower {t : List (LinClause V)} (refute : IsLinRefutation (PHP 4 3) t)
    (typed : ∀c∈t,∃i : O,Matches c i) : 58≤t.length := by
  classical
  have produce (g : G) : ∃c : ↥t.toFinset,∃i : O,Matches c.val i ∧ owns g i := by
    obtain ⟨c,hc,i,ci,o⟩:=mustOwn g refute typed
    exact ⟨⟨c,List.mem_toFinset.mpr hc⟩,i,ci,o⟩
  let pick (g : G) : ↥t.toFinset:=Classical.choose (produce g)
  have spec (g : G) : ∃i : O,Matches (pick g).val i ∧ owns g i:=Classical.choose_spec (produce g)
  have injection : Function.Injective pick := by
    intro a b eq
    obtain ⟨i,ci,oi⟩:=spec a
    obtain ⟨j,cj,oj⟩:=spec b
    rw [←eq] at cj
    obtain rfl:=matched_unique ci cj
    exact eachOwn _ a b oi oj
  have h:=Fintype.card_le_of_injective pick injection
  have lower : 58≤t.toFinset.card:=by simpa only [Fintype.card_fin,Fintype.card_coe] using h
  exact lower.trans (List.toFinset_card_le t)
end PEqualNP.Outside.L_pcx_121.Deck73
