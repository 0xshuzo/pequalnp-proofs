import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.RUP54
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

abbrev V54 := Fin 5 × Fin 4

theorem clean54 : ¬conflict (PHP 5 4) ∅ := by
  have rows : ∀ p : Fin 5, 1 < (Finset.univ.image
      (fun h : Fin 4 => (((p,h),true) : Literal V54))).card := by decide +kernel
  have cols : ∀ p q : Fin 5, ∀ h : Fin 4, p ≠ q →
      1 < ({((p,h),false),((q,h),false)} : Clause V54).card := by decide +kernel
  have wide : ∀ d ∈ PHP 5 4, 1 < d.card := by
    rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
    · exact rows p
    · exact cols p q h ne
  have impossible {l : Literal V54} (f : UPForces (PHP 5 4) ∅ l) : False := by
    induction f with
    | hyp h => simp at h
    | @unit d k hd hk rest ih =>
      obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (wide d hd)
      by_cases e : a=k
      · subst k
        exact ih b hb (Ne.symm ne)
      · exact ih a ha e
  rintro ⟨d,hd,dead⟩
  obtain ⟨k,hk,_,_,_⟩ := Finset.one_lt_card.mp (wide d hd)
  exact impossible (dead k hk)

theorem exact54 :
    (∃ cs : List (Clause V54), IsRUPRun (PHP 5 4) cs ∧ (∅ : Clause V54) ∈ cs ∧ cs.length ≤ 12) ↔
    ∃ ps : List (Clause V54), IsRUPRun (PHP 5 4) ps ∧ ps.length ≤ 10 ∧
      ∃ l : Literal V54, IsRUP (db (PHP 5 4) ps) {l} ∧ IsRUP (db (PHP 5 4) ps) {negLit l} := by
  constructor
  · rintro ⟨cs,run,member,length⟩
    obtain ⟨ps,prev,lim,more⟩ := pairPrefix clean54 run member
    exact ⟨ps,prev,by omega,more⟩
  · rintro ⟨ps,run,lim,l,one,two⟩
    exact ⟨_,pairSuffices run l one two,by simp,by simp only [List.length_cons]; omega⟩

end PEqualNP.Outside.L_meta_9246.RUP54
namespace PEqualNP.Outside.L_meta_9246.StablePivot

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

theorem single_of_not_safe {s : Val} {c : C} (ns : ¬ Safe s c) (nd : ¬ ∀ l ∈ c, Holds s (negLit l)) :
    Single s c := by
  classical
  push Not at nd
  obtain ⟨a,ha,hna⟩ := nd
  have noyes : ∀ l ∈ c, ¬ Holds s l := fun l hl yes => ns (Or.inl ⟨l,hl,yes⟩)
  have ua := unknown_of_neither (noyes a ha) hna
  refine ⟨a,ha,ua,?_⟩
  intro b hb ne
  by_contra nb
  exact ns (Or.inr ⟨a,ha,b,hb,Ne.symm ne,ua,unknown_of_neither (noyes b hb) nb⟩)

def Proper (c : C) : Prop := ∀ l∈c, negLit l∉c
def Dead (s : Val) (c : C) : Prop := ∀ l∈c, Holds s (negLit l)

theorem negneg (l : L) : negLit (negLit l)=l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem capture {G : Set C} {c : C} (ok : Proper c) (bad : ¬ IsRUP G c) :
    ∃ s : Val, (∀ d∈G, Safe s d) ∧ Dead s c := by
  classical
  let A := negLit '' (↑c : Set L)
  let F := UPForces G A
  have fromAssum {l : L} (hl : F l) (hn : F (negLit l)) : l∈A := by
    cases hl with
    | hyp a => exact a
    | @unit d p hd hp other =>
      exfalso
      apply bad
      refine ⟨d,hd,?_⟩
      intro u hu
      by_cases e : u=l
      · subst u
        exact hn
      · exact other u hu e
  have noPair {l : L} (hl : F l) (hn : F (negLit l)) : False := by
    obtain ⟨a,ha,ra⟩ := fromAssum hl hn
    obtain ⟨b,hb,rb⟩ := fromAssum hn (by simpa only [negneg] using hl)
    have eq : b=l := by simpa only [negneg] using congrArg negLit rb
    exact ok a ha ((ra.trans eq.symm).symm ▸ hb)
  let s : Val := fun i => if F (i,true) then some true else if F (i,false) then some false else none
  have same (l : L) : Holds s l ↔ F l := by
    rcases l with ⟨v,b⟩
    have imp : F (v,true) → ¬ F (v,false) := fun x y => noPair x y
    cases b <;> by_cases ht : F (v,true) <;> by_cases hf : F (v,false) <;>
      simp_all [Holds,s]
  refine ⟨s,?_,?_⟩
  · intro d hd
    have live : ¬Dead s d := fun dead => bad ⟨d,hd,fun l hl => (same _).1 (dead l hl)⟩
    by_contra ns
    obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns live
    have h : Holds s l := (same l).2 (.unit hd hl (fun k hk ne => (same _).1 (rest k hk ne)))
    simp [Holds,unknown] at h
  · intro l hl
    exact (same _).2 (.hyp ⟨l,hl,rfl⟩)

def Ordered (s : Val) : List C → Prop
  | [] => True
  | c::cs => Ordered s cs ∧ ((∀ d∈cs, Safe s d) → ¬Dead s c)

theorem simulate {G : Set C} {cs} (h : IsRUPRun G cs) (s : Val)
    (base : ∀ c∈G, Safe s c) : Ordered s cs := by
  induction h with
  | nil => trivial
  | learn _ learn ih =>
    refine ⟨ih,fun old => rup_not_dead ?_ learn⟩
    rintro d (hd|hd)
    · exact base d hd
    · exact old d hd

theorem reconstruct (G : Set C) (cs : List C) (proper : ∀ c∈cs, Proper c)
    (test : ∀ s : Val,(∀ d∈G, Safe s d) → Ordered s cs) : IsRUPRun G cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    refine .learn (ih (fun d hd => proper d (List.mem_cons_of_mem _ hd))
      (fun s base => (test s base).1)) ?_
    by_contra bad
    obtain ⟨s,all,dead⟩ := capture (proper c List.mem_cons_self) bad
    exact (test s (fun d hd => all d (Or.inl hd))).2 (fun d hd => all d (Or.inr hd)) dead

theorem taut_safe (s : Val) (c : C) (nt : ¬ Proper c) : Safe s c := by
  classical
  unfold Proper at nt
  push Not at nt
  obtain ⟨l,hl,hn⟩ := nt
  cases val : s l.1 with
  | none =>
    refine Or.inr ⟨l,hl,negLit l,hn,?_,val,val⟩
    intro e
    have off := congrArg Prod.snd e
    cases b : l.2 <;> simp [negLit,b] at off
  | some b =>
    by_cases yes : b=l.2
    · exact Or.inl ⟨l,hl,by simp [Holds,val,yes]⟩
    · refine Or.inl ⟨negLit l,hn,?_⟩
      cases b <;> cases h : l.2 <;> simp_all [Holds,negLit]

noncomputable section
open Classical
def scrub : List C → List C
  | [] => []
  | c::cs => if Proper c then c::scrub cs else scrub cs

theorem scrubbed (cs : List C) :
    (∀ c, c∈scrub cs ↔ c∈cs ∧ Proper c) ∧ (scrub cs).length≤cs.length := by
  induction cs with
  | nil => simp [scrub]
  | cons c cs ih =>
    by_cases q : Proper c
    · constructor
      · intro d
        simp only [scrub,if_pos q,List.mem_cons,ih.1]
        aesop
      · simpa [scrub,q] using ih.2
    · constructor
      · intro d
        simp only [scrub,if_neg q,ih.1,List.mem_cons]
        aesop
      · simp only [scrub,if_neg q,List.length_cons]
        exact ih.2.trans (Nat.le_succ _)

theorem removeTaut (s : Val) (cs : List C) (h : Ordered s cs) : Ordered s (scrub cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    by_cases q : Proper c
    · simp only [scrub,if_pos q,Ordered]
      refine ⟨ih h.1,fun good => h.2 ?_⟩
      intro d hd
      by_cases p : Proper d
      · exact good d (((scrubbed cs).1 d).2 ⟨hd,p⟩)
      · exact taut_safe s d p
    · simpa only [scrub,if_neg q] using ih h.1


theorem unit_proper (v : V) (b : Bool) : Proper {((v,b) : L)} := by
  rintro l hl hn
  obtain rfl : l=(v,b) := Finset.mem_singleton.mp hl
  have e := congrArg Prod.snd (Finset.mem_singleton.mp hn)
  cases b <;> contradiction

theorem stablePivot {G : Set C} (v : V) :
    (∀ b : Bool, IsRUP G {((v,b) : L)}) ↔
       ∀ s : Val, (∀ c ∈ G, Safe s c) → s v=none := by
  constructor
  · intro learn s safe
    cases e : s v with
    | none => rfl
    | some z =>
      exfalso
      apply rup_not_dead safe (learn (!z))
      intro l hl
      obtain rfl : l=(v,!z) := Finset.mem_singleton.mp hl
      simpa [Holds,negLit] using e
  · intro test b
    by_contra fail
    obtain ⟨s,safe,dead⟩ := capture (unit_proper v b) fail
    have miss := dead (v,b) (Finset.mem_singleton_self _)
    have no := test s safe
    simp [Holds,negLit,no] at miss

theorem exactTerminalBoards :
    (∃ cs : List C, IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) ↔
    ∃ ps : List C, ∃ v : V, ps.length≤10 ∧
      (∀ c∈ps,Proper c) ∧ ∀ s : Val, BaseSafe s →
      Ordered s ps ∧ ((∀ c∈ps,Safe s c) → s v=none) := by
  constructor
  · intro pr
    obtain ⟨ps,paid,lim,⟨v,b⟩,oa,ob⟩ := PEqualNP.Outside.L_meta_9246.RUP54.exact54.mp pr
    have units : ∀ z : Bool, IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,z) : L)} := by
      intro z; cases b <;> cases z <;> first | exact oa | exact ob
    refine ⟨scrub ps,v,(scrubbed ps).2.trans lim,fun c hc => (((scrubbed ps).1 c).mp hc).2,?_⟩
    intro s base
    refine ⟨removeTaut s ps (simulate paid s base),?_⟩
    intro safe
    apply (stablePivot v).mp units s
    rintro c (hc | hc)
    · exact base c hc
    · by_cases p : Proper c
      · exact safe c (((scrubbed ps).1 c).mpr ⟨hc,p⟩)
      · exact taut_safe s c p
  · rintro ⟨ps,v,lim,proper,test⟩
    have run := reconstruct (PHP 5 4) ps proper (fun s h => (test s h).1)
    have pairs : ∀ b : Bool, IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,b) : L)} := by
      apply (stablePivot v).mpr
      intro s safe
      exact (test s (fun c h => safe c (Or.inl h))).2 (fun c h => safe c (Or.inr h))
    exact PEqualNP.Outside.L_meta_9246.RUP54.exact54.mpr ⟨ps,run,lim,(v,true),pairs true,pairs false⟩

end
end PEqualNP.Outside.L_meta_9246.StablePivot
namespace PEqualNP.Outside.L_meta_9246.StablePivot
open PEqualNP.ProofComplexity PEqualNP.Search
def Ready (s : Val) (c : C) (a : L) : Prop :=
  a∈c ∧ s a.1=none ∧ ∀ b∈c, b≠a → Holds s (negLit b)

theorem firstPaid {s : Val} (cs : List C) (chain : Ordered s cs)
    (blocked : ¬ ∀ c∈cs, Safe s c) :
    ∃ (c : C) (a : L), c∈cs ∧ Ready s c a := by
  induction cs with
  | nil => simp at blocked
  | cons c cs ih =>
    by_cases stable : ∀ e∈cs,Safe s e
    · have no : ¬ Safe s c := by
        intro hc
        apply blocked
        intro e he
        rcases List.mem_cons.mp he with rfl|h
        · exact hc
        · exact stable _ h
      obtain ⟨a,ha,un,other⟩ := single_of_not_safe no (chain.2 stable)
      exact ⟨c,a,List.mem_cons_self,ha,un,other⟩
    · obtain ⟨e,a,he,h⟩ := ih chain.1 stable
      exact ⟨e,a,List.mem_cons_of_mem _ he,h⟩

theorem paid_again {s t : Val} {cs : List C} {c : C} {a : L}
    (previous : Ready s c a) (placed : Holds t a) (order : Ordered t cs)
    (blocked : ¬ ∀ d∈cs,Safe t d) :
    ∃ (d : C) (b : L), d∈cs ∧ d≠c ∧ Ready t d b := by
  obtain ⟨d,b,hd,hb⟩ := firstPaid cs order blocked
  refine ⟨d,b,hd,?_,hb⟩
  intro eq
  subst d
  by_cases same : a=b
  · subst b; have h := hb.2.1; simp [Holds,h] at placed
  · exact clash_holds placed (hb.2.2 _ previous.1 same)

def seed (v : V) (b : Bool) (q : V) : Option Bool :=
  if q=v then some b else if b=true ∧ q.2=v.2 then some false else none

def advance (s : Val) (a : L) (q : V) : Option Bool :=
  if q=a.1 then some a.2 else if a.2=true ∧ q.2=a.1.2 then some false else s q

theorem pairedStart {ps : List C} {v : V}
    (refute : ∀ s : Val,BaseSafe s → Ordered s ps ∧ ((∀ c∈ps, Safe s c) → s v=none))
    (side : Bool) (initial : BaseSafe (seed v side))
    (next : ∀ a : L, seed v side a.1 = none →
        BaseSafe (advance (seed v side) a) ∧ advance (seed v side) a v ≠ none) :
    ∃ (c d : C) (a b : L), c∈ps ∧ d∈ps ∧ d≠c ∧
      Ready (seed v side) c a ∧ Ready (advance (seed v side) a) d b := by
  obtain ⟨order,miss⟩ := refute _ initial
  have block : ¬∀ c∈ps, Safe (seed v side) c := by
    intro good
    have bad := miss good
    simp [seed] at bad
  obtain ⟨c,a,hc,first⟩ := firstPaid ps order block
  obtain ⟨safe,on⟩ := next a first.2.1
  obtain ⟨order',miss'⟩ := refute _ safe
  have yes : Holds (advance (seed v side) a) a := by simp [Holds,advance]
  obtain ⟨d,b,hd,ne,second⟩ := paid_again first yes order' (fun h=>on (miss' h))
  exact ⟨c,d,a,b,hc,hd,ne,first,second⟩

end PEqualNP.Outside.L_meta_9246.StablePivot
