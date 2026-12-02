import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_121.Rect121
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

def sample : Fin 29 → Nat := ![23,449,582,1313,102,208,906,2433,526,1189,2378,1228,1296,1096,2048,416,1088,40,2112,0,72,576,520,144,1152,1040,288,2304,2080]
def sig : Fin 55 → BitVec 29 := ![536866848,153960582,306856193,77234227,0,2,0,1059840,4194624,2097156,1,64,0,8388640,33558528,16779776,528,0,0,67141640,268435456,134218880,3156996,25168416,201360520,50401280,335708176,59314211,201363594,470597778,25199266,503861257,529060489,5374272,3408918,7864646,201360578,276709652,478037268,3221542,25167970,41492741,66660645,649,651,651,1301,1365,1365,2837,2837,2837,536866986,536868074,536870911]
def allowed : Fin 55 → Bool := ![true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
abbrev O := Fin 55
abbrev J := Fin 29
abbrev miss (i : O) (j : J) := (sig i).getLsbD j.val
def sx : Fin 3 → Fin 29 := ![20,23,26]
def sy : Fin 3 → Fin 29 := ![21,24,27]
def sr : Fin 3 → Fin 29 := ![22,25,28]
def blank : J := 19
def pos : Fin 55 → Nat := ![7,56,448,3584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40,1536,2600,520,1560,520,712,584,3072,1040,3120,1040,1424,1168,2080,2080,2464,2336,576,512,0,1152,1024,0,2304,2048,0,6,4,0]
def neg : Fin 55 → Nat := ![0,0,0,0,9,65,513,72,520,576,18,130,1026,144,1040,1152,36,260,2052,288,2080,2304,64,128,256,1024,32,0,256,0,128,0,0,8,64,0,256,0,0,64,128,0,0,1,1,1,2,2,2,4,4,4,0,0,0]
def both : Fin 55 → Nat := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,520,1040,2080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def donor (i : O) (r : Nat) : Bool := ((r &&& pos i)!=0) || (((4095 ^^^ r) &&& neg i)!=0) || ((both i)!=0 && (r &&& both i)==0)
set_option maxHeartbeats 0 in
theorem donorBinding : ∀i j,miss i j= !(donor i (sample j)) := by decide +kernel
abbrev sq (a b t : O) (h : Fin 3) := miss a (sx h)=true ∧ miss a (sy h)=true ∧
  miss t (sx h)=true ∧ miss t (sy h)=true ∧ miss b blank=true ∧ miss b (sr h)=false
abbrev pt (a b t : O) := (sig t &&& ~~~(sig a ||| sig b))≠0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table : ∀a b t : O,allowed a=true → allowed b=true → allowed t=false →
  pt a b t ∨ (∃h : Fin 3,sq a b t h) ∨ ∃ h : Fin 3,sq b a t h := by decide +kernel
theorem special : ∀h : Fin 3,sample (sr h)=sample (sx h) ^^^ sample (sy h) := by decide +kernel
theorem bitPoint {a b t : O} (h : pt a b t) : ∃j : J,miss a j=false ∧ miss b j=false ∧ miss t j=true := by
  by_contra! no
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have H := no ⟨j,hj⟩
  change (sig a).getLsbD j=false → (sig b).getLsbD j=false → (sig t).getLsbD j≠true at H
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and,BitVec.getLsbD_zero]
  cases ea:(sig a).getLsbD j <;> cases eb:(sig b).getLsbD j <;> cases et:(sig t).getLsbD j <;>
    first | rfl | exact False.elim (H ea eb et)
def Matches (c : LinClause V) (i : O) := ∀ j : J, (¬LinClauseSat (assignment (sample j)) c) ↔ miss i j=true
theorem on {c : LinClause V} {i : O} (h : Matches c i) {j : J} (yes : miss i j=false) :
    LinClauseSat (assignment (sample j)) c := by classical by_contra no;have z:=(h j).mp no;rw [yes] at z;contradiction
theorem closedRes {C D R : LinClause V} {a b t : O} (step : IsLinResolvent C D R)
    (ca : Matches C a) (db : Matches D b) (rt : Matches R t) (ha : allowed a=true) (hb : allowed b=true) :
    allowed t=true := by
  cases ht:allowed t with
  | true => rfl
  | false =>
    exfalso
    rcases table a b t ha hb ht with hit|⟨h,sl,sr',tl,tr,blankB,wrong⟩|⟨h,_,_,_,_,blankA,_⟩
    · obtain ⟨j,x,y,z⟩:=bitPoint hit
      exact ((rt j).mpr z) (real_res step (on ca x) (on db y))
    · have deny:=rectangle step (sample (sx h)) (sample (sy h)) ((ca _).mpr sl) ((ca _).mpr sr')
          ((rt _).mpr tl) ((rt _).mpr tr) ((db blank).mpr blankB)
      rw [←special h] at deny
      exact deny (on db wrong)
    · exact ((ca blank).mpr blankA) (left_on_blank step)
theorem weakTable : ∀ a t : O,allowed a=true → allowed t=false → pt a a t := by decide +kernel
theorem closedWeak {C R : LinClause V} {a t : O} (step : ∀x,LinClauseSat x C → LinClauseSat x R)
    (ca : Matches C a) (rt : Matches R t) (ha : allowed a=true) : allowed t=true := by
  cases ht:allowed t with
  | true => rfl
  | false =>
    obtain ⟨j,x,_,z⟩:=bitPoint (weakTable a t ha ht)
    exact False.elim (((rt j).mpr z) (step _ (on ca x)))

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
theorem checkRow : ∀p : Fin 4,∃a : O,allowed a=true ∧ ∀j : J,yesB (linOfClause (row p)) j= !miss a j := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checkCollision : ∀p q : Fin 4,∀h : Fin 3,p≠q →
    ∃a : O,allowed a=true ∧ ∀j : J,yesB (linOfClause (collision p q h)) j= !miss a j := by decide +kernel
theorem rawMatch (c : LinClause V) (hc : c∈rawSet) : ∃a : O,allowed a=true ∧ Matches c a := by
  obtain ⟨r,raw,rfl⟩:=hc
  rcases raw with ⟨p,hp⟩|⟨p,q,h,ne,hpq⟩
  · subst r
    obtain ⟨a,ok,eq⟩:=checkRow p
    exact ⟨a,ok,liftMatch eq⟩
  · subst r
    obtain ⟨a,ok,eq⟩:=checkCollision p q h ne
    exact ⟨a,ok,liftMatch eq⟩

theorem closure {t : List (LinClause V)} (proof : IsLinDerivation rawSet t) :
    (∀ c∈t,∃ i : O,Matches c i) → ∀c∈t,∃i : O,allowed i=true ∧ Matches c i := by
  induction proof with
  | ax prev raw ih =>
    intro typed c mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact rawMatch _ raw
    · exact ih (fun q h=>typed q (List.mem_cons_of_mem _ h)) c old
  | nil => simp
  | @weak t C R prev hc step ih =>
    intro typed c mem
    have old:=ih (fun q h=>typed q (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp mem with rfl|earlier
    · obtain ⟨i,ok,ci⟩:=old _ hc
      obtain ⟨j,rj⟩:=typed _ (List.mem_cons_self ..)
      exact ⟨j,closedWeak step ci rj ok,rj⟩
    · exact old c earlier
  | @res t C D R prev hc hd step ih =>
    intro typed c mem
    have old:=ih (fun q h=>typed q (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp mem with rfl|earlier
    · obtain ⟨i,oi,ci⟩:=old _ hc
      obtain ⟨j,oj,dj⟩:=old _ hd
      obtain ⟨k,rk⟩:=typed _ (List.mem_cons_self ..)
      exact ⟨k,closedRes step ci dj rk oi oj,rk⟩
    · exact old c earlier
/-- Every physical affine PHP refutation must leave the entire 55-label
Res(2) vocabulary already on these 29 concrete boards. The number of
lines, affine supports, multiplicity of presentations and sharing are arbitrary. -/
theorem must_leave {t : List (LinClause V)} (refute : IsLinRefutation (PHP 4 3) t) :
    ∃c∈t,∀i : O,¬Matches c i := by
  classical
  by_contra! deny
  obtain ⟨a,ok,empty⟩:=closure refute.1 deny _ refute.2
  have some_point : ∀a : O,allowed a=true → ∃j : J,miss a j=false := by decide +kernel
  obtain ⟨j,onJ⟩:=some_point _ ok
  have impossible:=on empty onJ
  simpa [LinClauseSat] using impossible
end PEqualNP.Outside.L_pcx_121.Rect121
