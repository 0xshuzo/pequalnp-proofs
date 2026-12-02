import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search

namespace RUP9248
variable {V : Type} [DecidableEq V]

abbrev BoardClause (V : Type) := Clause V
def conflict (G : Set (Clause V)) (A : Set (Literal V)) : Prop :=
  ∃ d ∈ G, ∀ l ∈ d, UPForces G A (negLit l)
def db (F : Set (Clause V)) (cs : List (Clause V)) := F ∪ {d | d ∈ cs}

@[simp] theorem inv (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨x,b⟩
  cases b <;> rfl

theorem not_inv (l : Literal V) : negLit l ≠ l := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [negLit]

theorem carry {G H : Set (Clause V)} {A B : Set (Literal V)}
    (sub : G ⊆ H) (initial : ∀ l ∈ A, UPForces H B l)
    {l} (force : UPForces G A l) : UPForces H B l := by
  induction force with
  | hyp h => exact initial _ h
  | unit hd hl _ ih => exact .unit (sub hd) hl ih

theorem substitute {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (learn : IsRUP G c) (assumeC : ∀ l ∈ c, UPForces G B (negLit l)) : conflict G B := by
  obtain ⟨d,hd,h⟩ := learn
  refine ⟨d, hd, fun l hl => carry (fun _ hs => hs) ?_ (h l hl)⟩
  rintro _ ⟨m,hm,rfl⟩
  exact assumeC _ hm

theorem splitClause {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (extra : ∀ k ∈ c, (∀ m ∈ c, m ≠ k → UPForces G B (negLit m)) → UPForces G B k)
    {l} (force : UPForces (G ∪ {c}) ∅ l) : UPForces G B l := by
  induction force with
  | hyp h => simp at h
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hd
    · exact .unit hd hk ih
    · have e : d = c := hd
      subst d
      exact extra k hk ih

theorem terminalPair {G : Set (Clause V)} {c : Clause V}
    (base : ¬ conflict G ∅) (learn : IsRUP G c) (finish : conflict (G ∪ {c}) ∅) :
    ∃ l ∈ c, IsRUP G {l} ∧ IsRUP G {negLit l} := by
  classical
  have unitExists : ∃ l ∈ c, ∀ m ∈ c, m ≠ l → UPForces G ∅ (negLit m) := by
    by_contra missing
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G ∅ z :=
      splitClause (fun k hk other => False.elim (missing ⟨k,hk,other⟩)) h
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact base ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact base (substitute learn (fun k hk => pass (dead k hk)))
  obtain ⟨l,ml,other⟩ := unitExists
  refine ⟨l,ml,?_,?_⟩
  · have bad : conflict G {negLit l} := by
      apply substitute learn
      intro m hm
      by_cases eq : m = l
      · subst m
        exact .hyp (by simp)
      · exact carry (fun _ h => h) (by simp) (other m hm eq)
    simpa [IsRUP,conflict] using bad
  · suffices bad : conflict G {l} by simpa [IsRUP,conflict] using bad
    by_contra clean
    have notOpp (h : UPForces G {l} (negLit l)) : False := by
      generalize e : negLit l = z at h
      cases h with
      | hyp hz =>
        have eq : _ = l := hz
        exact not_inv l (e.trans eq)
      | @unit d k hd hk rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m = negLit l
        · subst m
          rw [inv]
          exact .hyp (by simp)
        · exact rest m hm (fun hk => eq (hk.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G {l} z := by
      apply splitClause (c:=c) (B:={l}) _ h
      intro k hk other'
      by_cases eq : k = l
      · subst k
        exact .hyp (by simp)
      · exact False.elim (notOpp (other' l ml (Ne.symm eq)))
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact clean ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact notOpp (pass (dead l ml))

theorem dbCons (F : Set (Clause V)) (c : Clause V) (cs : List (Clause V)) :
    db F (c :: cs) = db F cs ∪ {c} := by
  ext d
  simp [db,or_comm,or_left_comm,or_assoc]

theorem preceding {F : Set (Clause V)} {cs : List (Clause V)}
    (run : IsRUPRun F cs) (member : (∅ : Clause V) ∈ cs) :
    ∃ ps, IsRUPRun F ps ∧ ps.length < cs.length ∧ conflict (db F ps) ∅ := by
  induction run with
  | nil => simp at member
  | @learn ps c prev learn ih =>
    rcases List.mem_cons.mp member with eq | inTail
    · subst c
      exact ⟨ps,prev,by simp,by simpa [db,conflict,IsRUP] using learn⟩
    · obtain ⟨ts,tv,tl,tc⟩ := ih inTail
      exact ⟨ts,tv,by simp only [List.length_cons]; omega,tc⟩

theorem pairFromRoot {F : Set (Clause V)} (clean : ¬conflict F ∅) {cs : List (Clause V)}
    (run : IsRUPRun F cs) (root : conflict (db F cs) ∅) :
    ∃ ps, IsRUPRun F ps ∧ ps.length < cs.length ∧
      ∃ l : Literal V, IsRUP (db F ps) {l} ∧ IsRUP (db F ps) {negLit l} := by
  induction run with
  | nil => exact False.elim (clean (by simpa [db] using root))
  | @learn ps c prev learn ih =>
    by_cases earlier : conflict (db F ps) ∅
    · obtain ⟨ts,tv,tl,more⟩ := ih earlier
      exact ⟨ts,tv,by simp only [List.length_cons]; omega,more⟩
    · rw [dbCons] at root
      obtain ⟨l,_,a,b⟩ := terminalPair earlier learn root
      exact ⟨ps,prev,by simp,l,a,b⟩

theorem pairPrefix {F : Set (Clause V)} (clean : ¬conflict F ∅) {cs : List (Clause V)}
    (run : IsRUPRun F cs) (member : (∅ : Clause V) ∈ cs) :
    ∃ ps, IsRUPRun F ps ∧ ps.length + 2 ≤ cs.length ∧
      ∃ l : Literal V, IsRUP (db F ps) {l} ∧ IsRUP (db F ps) {negLit l} := by
  obtain ⟨qs,qv,ql,qc⟩ := preceding run member
  obtain ⟨ps,pv,pl,goal⟩ := pairFromRoot clean qv qc
  exact ⟨ps,pv,by omega,goal⟩

theorem pairSuffices {F : Set (Clause V)} {ps : List (Clause V)} (run : IsRUPRun F ps)
    (l : Literal V) (left : IsRUP (db F ps) {l}) (right : IsRUP (db F ps) {negLit l}) :
    IsRUPRun F ((∅ : Clause V) :: {l} :: ps) := by
  have one : IsRUPRun F ({l} :: ps) := .learn run left
  apply IsRUPRun.learn one
  change IsRUP (db F ({l} :: ps)) ∅
  rw [dbCons]
  have assumeL : UPForces (db F ps ∪ {{l}}) ∅ l :=
    .unit (D:={l}) (Or.inr rfl) (by simp) (by simp)
  obtain ⟨d,hd,dead⟩ := right
  have bad : conflict (db F ps ∪ {{l}}) ∅ := by
    refine ⟨d,Or.inl hd,fun k hk => carry (fun _ h => Or.inl h) ?_ (dead k hk)⟩
    rintro _ ⟨q,hq,rfl⟩
    have e : q = negLit l := Finset.mem_singleton.mp hq
    simpa [e] using assumeL
  simpa [conflict,IsRUP] using bad

end RUP9248
namespace PEqualNP.Outside.L_meta_9248.First

abbrev V := Fin 5 × Fin 4
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 5 4, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit

def cellId (z : V) := 4*z.1.val+z.2.val
def readV (k : Nat) (z : V) : Option Bool := if k.testBit (cellId z) then some true else if k.testBit (20+cellId z) then some false else none
def tiny (v : Val) (ls : List L) :=
  ls.any (fun l => v l.1 == some l.2) ||
  ls.any (fun a => ls.any (fun b => a != b && (v a.1).isNone && (v b.1).isNone))
theorem tinySound {v : Val} {ls : List L} (ok : tiny v ls=true) : Safe v ls.toFinset := by
  rcases Bool.or_eq_true_iff.mp ok with yes|wide
  · obtain ⟨l,m,t⟩ := List.any_eq_true.mp yes
    exact Or.inl ⟨l,List.mem_toFinset.mpr m,beq_iff_eq.mp t⟩
  · obtain ⟨a,ma,rest⟩ := List.any_eq_true.mp wide
    obtain ⟨b,mb,info⟩ := List.any_eq_true.mp rest
    have facts : a≠b ∧ v a.1=none ∧ v b.1=none := by
      simpa [Bool.and_eq_true,and_assoc] using info
    exact Or.inr ⟨a,List.mem_toFinset.mpr ma,b,List.mem_toFinset.mpr mb,facts⟩
def rawRow (p : Fin 5) : List L := (List.finRange 4).map (fun h => ((p,h),true))
def rawTest (v : Val) := (List.finRange 5).all (fun p => tiny v (rawRow p)) &&
  (List.finRange 5).all (fun p => (List.finRange 5).all (fun q => (List.finRange 4).all (fun h =>
    p == q || tiny v [((p,h),false),((q,h),false)])))
theorem rawSound {v : Val} (test : rawTest v=true) : BaseSafe v := by
  have all := Bool.and_eq_true_iff.mp test
  rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
  · have eq : (rawRow p).toFinset=Finset.univ.image (fun h : Fin 4 => ((p,h),true)) := by ext l; simp [rawRow]
    rw [← eq]
    exact tinySound (List.all_eq_true.mp all.1 p (by simp))
  · have a := List.all_eq_true.mp all.2 p (by simp)
    have b := List.all_eq_true.mp a q (by simp)
    have c := List.all_eq_true.mp b h (by simp)
    have hit := (Bool.or_eq_true_iff.mp c).resolve_left (fun eq => ne (beq_iff_eq.mp eq))
    simpa using tinySound hit

abbrev Ix := Fin 50
def witnesses : Array Nat := #[146904449056, 146971557920, 147776864288, 148783497248, 150930980896, 150998089760, 151937613856, 153011355680, 163882991648, 164017209376, 165896257568, 180995751968, 181197078560, 182002384928, 215355490336, 215422599200, 216362123296, 217435865120, 232468250656, 249648119840, 421581029408, 421715247136, 423594295328, 425741778976, 455806550048, 696391827488, 696593154080, 697398460448, 700619685920, 713504587808, 439767531556, 439775920164, 439784308772, 439901749284, 732970352680, 732982935592, 733033267240, 733037461544, 219851784240, 219918893104, 219986001968, 220673868064, 221747609888, 222821351712, 232753467424, 249933336608, 267113205792, 426027057184, 700904964128, 975782871072]
def board (i : Ix) : Val := readV witnesses[i.val]!
def hard : Set C := PHP 5 4 ∪ { {(((0,0) : V),false)}, {(((1,1) : V),true)} }
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem boardOK : ∀ i : Ix, rawTest (board i)=true ∧ board i (0,0)=some false ∧ board i (1,1)=some true := by decide +kernel
theorem baseOK (i : Ix) : ∀ c∈hard, Safe (board i) c := by
  rintro c (h|h)
  · exact rawSound (boardOK i).1 _ h
  · rcases h with e|e
    · subst c
      exact Or.inl ⟨_,Finset.mem_singleton_self _,(boardOK i).2.1⟩
    · have h' : c={(((1,1) : V),true)} := e
      subst c
      exact Or.inl ⟨_,Finset.mem_singleton_self _,(boardOK i).2.2⟩
def allL : List L := (List.finRange 5).flatMap (fun p => (List.finRange 4).flatMap
  (fun h => [((p,h),true),((p,h),false)]))
theorem inAll (l : L) : l∈allL := by
  rcases l with ⟨⟨p,h⟩,s⟩
  apply List.mem_flatMap.mpr ⟨p,by simp,?_⟩
  apply List.mem_flatMap.mpr ⟨h,by simp,?_⟩
  cases s <;> simp
def menu (v : Val) := allL.filter (fun l => v l.1 != some (!l.2))
def permitted (p : V) (tests : List Ix) (chosen : List L) :=
  tests.all (fun i => !(board i p).isSome || !(tiny (board i) chosen))
def smallMenu (p : V) (tests : List Ix) (i : Ix) :=
  (menu (board i)).filter (fun l => permitted p tests [l])
def hitSearch (p : V) (tests : List Ix) : List (List L) → List L → Bool
  | [], chosen => permitted p tests chosen
  | m::ms, chosen => permitted p tests chosen &&
      (if m.any (fun l => chosen.contains l) then hitSearch p tests ms chosen
        else m.any (fun l => hitSearch p tests ms (l::chosen)))
theorem searchSound (p : V) (tests : List Ix) (c : C)
    (ok : ∀ ls : List L,(∀ l∈ls,l∈c) → permitted p tests ls=true)
    (ms : List (List L)) (covers : ∀ m∈ms,∃ l∈m,l∈c)
    (chosen : List L) (sub : ∀ l∈chosen,l∈c) : hitSearch p tests ms chosen=true := by
  induction ms generalizing chosen with
  | nil => exact ok chosen sub
  | cons m ms ih =>
    obtain ⟨l,ml,yes⟩ := covers m List.mem_cons_self
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok chosen sub,?_⟩
    split
    · exact ih (fun s mem => covers s (List.mem_cons_of_mem _ mem)) _ sub
    · exact List.any_eq_true.mpr ⟨l,ml,ih (fun s mem => covers s (List.mem_cons_of_mem _ mem))
          _ (fun k hk => (List.mem_cons.mp hk).elim (fun eq => eq ▸ yes) (sub k))⟩
theorem excludes (p : V) (tests : List Ix)
    (stop : hitSearch p tests (tests.map (smallMenu p tests)) []=false)
    {a : C} (pay : IsRUP hard a) : ¬∀ s : Bool, IsRUP (hard∪{a}) {(p,s)} := by
  classical
  intro both
  have no (i : Ix) (f : (board i p).isSome=true) : ¬Safe (board i) a := by
    intro yes
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp f
    have pool : ∀ q∈hard∪{a},Safe (board i) q := by
      rintro q (old|new)
      · exact baseOK i q old
      · obtain rfl : q=a := new
        exact yes
    apply rup_not_dead pool (both (!s))
    intro l mem
    obtain rfl := Finset.mem_singleton.mp mem
    simpa [Holds,negLit] using hs
  have ok (ls : List L) (sub : ∀ l∈ls,l∈a) : permitted p tests ls=true := by
    apply List.all_eq_true.mpr
    intro i _
    by_cases h : (board i p).isSome=true
    · have off : tiny (board i) ls=false := Bool.eq_false_iff.mpr (by
        intro on
        apply no i h
        rcases tinySound on with ⟨l,m,hit⟩|⟨l,m,k,n,ne,x,y⟩
        · exact Or.inl ⟨l,sub l (List.mem_toFinset.mp m),hit⟩
        · exact Or.inr ⟨l,sub l (List.mem_toFinset.mp m),k,sub k (List.mem_toFinset.mp n),ne,x,y⟩)
      simp [off]
    · have off := Bool.eq_false_iff.mpr h
      simp [off]
  have covers (m) (mem : m∈tests.map (smallMenu p tests)) : ∃ l∈m,l∈a := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have nd := rup_not_dead (baseOK i) pay
    push Not at nd
    obtain ⟨l,ml,alive⟩ := nd
    refine ⟨l,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inAll l,bne_iff_ne.mpr alive⟩,?_⟩,ml⟩
    exact ok [l] (fun k h => (List.mem_singleton.mp h) ▸ ml)
  have impossible := searchSound p tests a ok _ covers [] (by simp)
  rw [stop] at impossible
  contradiction
def suite0 : List Ix := [34, 30, 38]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no0 : hitSearch (0,0) suite0 (suite0.map (smallMenu (0,0) suite0)) []=false := by decide +kernel
def suite1 : List Ix := [34, 30, 38]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no1 : hitSearch (0,1) suite1 (suite1.map (smallMenu (0,1) suite1)) []=false := by decide +kernel
def suite2 : List Ix := [49, 43, 46, 36, 34, 31, 38, 27, 29, 8, 24, 10, 2, 13, 22, 20]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no2 : hitSearch (0,2) suite2 (suite2.map (smallMenu (0,2) suite2)) []=false := by decide +kernel
def suite3 : List Ix := [49, 43, 46, 33, 31, 34, 38, 25, 29, 27, 10, 24, 3, 13, 11, 22]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no3 : hitSearch (0,3) suite3 (suite3.map (smallMenu (0,3) suite3)) []=false := by decide +kernel
def suite4 : List Ix := [32, 35, 38]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no4 : hitSearch (1,0) suite4 (suite4.map (smallMenu (1,0) suite4)) []=false := by decide +kernel
def suite5 : List Ix := [34, 30, 38]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no5 : hitSearch (1,1) suite5 (suite5.map (smallMenu (1,1) suite5)) []=false := by decide +kernel
def suite6 : List Ix := [37, 39, 30]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no6 : hitSearch (1,2) suite6 (suite6.map (smallMenu (1,2) suite6)) []=false := by decide +kernel
def suite7 : List Ix := [34, 33, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no7 : hitSearch (1,3) suite7 (suite7.map (smallMenu (1,3) suite7)) []=false := by decide +kernel
def suite8 : List Ix := [34, 31, 41, 42, 26, 21, 0, 1, 9, 12]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no8 : hitSearch (2,0) suite8 (suite8.map (smallMenu (2,0) suite8)) []=false := by decide +kernel
def suite9 : List Ix := [34, 30, 38]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no9 : hitSearch (2,1) suite9 (suite9.map (smallMenu (2,1) suite9)) []=false := by decide +kernel
def suite10 : List Ix := [31, 43, 27, 2, 13]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no10 : hitSearch (2,2) suite10 (suite10.map (smallMenu (2,2) suite10)) []=false := by decide +kernel
def suite11 : List Ix := [34, 43, 22, 3, 10]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no11 : hitSearch (2,3) suite11 (suite11.map (smallMenu (2,3) suite11)) []=false := by decide +kernel
def suite12 : List Ix := [34, 31, 44, 45, 28, 23, 4, 5, 6, 7]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no12 : hitSearch (3,0) suite12 (suite12.map (smallMenu (3,0) suite12)) []=false := by decide +kernel
def suite13 : List Ix := [34, 30, 38]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no13 : hitSearch (3,1) suite13 (suite13.map (smallMenu (3,1) suite13)) []=false := by decide +kernel
def suite14 : List Ix := [31, 46, 29, 8, 10]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no14 : hitSearch (3,2) suite14 (suite14.map (smallMenu (3,2) suite14)) []=false := by decide +kernel
def suite15 : List Ix := [34, 46, 24, 11, 13]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no15 : hitSearch (3,3) suite15 (suite15.map (smallMenu (3,3) suite15)) []=false := by decide +kernel
def suite16 : List Ix := [34, 31, 48, 47, 19, 14, 15, 16, 17, 18]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no16 : hitSearch (4,0) suite16 (suite16.map (smallMenu (4,0) suite16)) []=false := by decide +kernel
def suite17 : List Ix := [34, 30, 38]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no17 : hitSearch (4,1) suite17 (suite17.map (smallMenu (4,1) suite17)) []=false := by decide +kernel
def suite18 : List Ix := [49, 31, 24, 20, 22]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no18 : hitSearch (4,2) suite18 (suite18.map (smallMenu (4,2) suite18)) []=false := by decide +kernel
def suite19 : List Ix := [34, 49, 25, 27, 29]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem no19 : hitSearch (4,3) suite19 (suite19.map (smallMenu (4,3) suite19)) []=false := by decide +kernel
theorem allPivots (p : V) {a : C} (pay : IsRUP hard a) : ¬∀ b : Bool, IsRUP (hard ∪ {a}) {(p,b)} := by
  rcases p with ⟨r,h⟩
  fin_cases r <;> fin_cases h
  · exact excludes _ _ no0 pay
  · exact excludes _ _ no1 pay
  · exact excludes _ _ no2 pay
  · exact excludes _ _ no3 pay
  · exact excludes _ _ no4 pay
  · exact excludes _ _ no5 pay
  · exact excludes _ _ no6 pay
  · exact excludes _ _ no7 pay
  · exact excludes _ _ no8 pay
  · exact excludes _ _ no9 pay
  · exact excludes _ _ no10 pay
  · exact excludes _ _ no11 pay
  · exact excludes _ _ no12 pay
  · exact excludes _ _ no13 pay
  · exact excludes _ _ no14 pay
  · exact excludes _ _ no15 pay
  · exact excludes _ _ no16 pay
  · exact excludes _ _ no17 pay
  · exact excludes _ _ no18 pay
  · exact excludes _ _ no19 pay
open RUP9248
theorem smallMixedFloor {cs : List C} (run : IsRUPRun hard cs) (last : (∅ : C)∈cs) :
    4 ≤ cs.length := by
  by_contra few
  have clean : ¬conflict hard ∅ := by
    intro blank
    apply rup_not_dead (baseOK 0) (c:=(∅ : C)) (by simpa [IsRUP,conflict] using blank)
    simp
  obtain ⟨ps,prev,len,⟨p,b⟩,on,off⟩ := pairPrefix clean run last
  have twos : ∀ e : Bool, IsRUP (db hard ps) {(p,e)} := by
    intro e
    cases b <;> cases e <;> first | exact on | exact off
  cases ps with
  | nil =>
    let a : C := {(((0,0) : V),false)}
    have ma : a∈hard := Or.inr (Or.inl rfl)
    have pay : IsRUP hard a := ⟨a,ma,fun l h => .hyp ⟨l,h,rfl⟩⟩
    apply allPivots p pay
    intro e
    have old : IsRUP hard {(p,e)} := by simpa [db] using twos e
    obtain ⟨d,hd,dead⟩ := old
    exact ⟨d,Or.inl hd,fun l hl => carry (fun _ z => Or.inl z) (fun _ z => .hyp z) (dead l hl)⟩
  | cons a rs =>
    have zero : rs.length=0 := by simp only [List.length_cons] at len; omega
    obtain rfl : rs=[] := List.length_eq_zero_iff.mp zero
    cases prev with
    | learn prev paid =>
      apply allPivots p (a:=a) (by simpa using paid)
      simpa [db] using twos
end PEqualNP.Outside.L_meta_9248.First
