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

end RUP9248

namespace PEqualNP.Outside.L_meta_9246.FixedCell
open RUP9248
variable {V : Type} [DecidableEq V]
def lit (f : V → V) (l : Literal V) : Literal V := (f l.1,l.2)
def image (f : V → V) (c : Clause V) := c.image (lit f)
theorem flip (f : V → V) (l : Literal V) : lit f (negLit l)=negLit (lit f l) := rfl
theorem mapForce (f : V → V) {G H : Set (Clause V)} {A B : Set (Literal V)}
    (inc : ∀ d∈G, image f d∈H) (hyp : ∀ l∈A, UPForces H B (lit f l))
    {l} (h : UPForces G A l) : UPForces H B (lit f l) := by
  induction h with
  | hyp h => exact hyp _ h
  | @unit d k hd hk other ih =>
    refine .unit (inc d hd) (Finset.mem_image_of_mem _ hk) ?_
    intro t ht ne
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact ih j hj (fun eq => ne (congrArg (lit f) eq))
theorem mapRup (f : V → V) {G H : Set (Clause V)} (inc : ∀ d∈G,image f d∈H)
    {c} (ok : IsRUP G c) : IsRUP H (image f c) := by
  obtain ⟨d,hd,dead⟩ := ok
  refine ⟨image f d,inc d hd,?_⟩
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  apply mapForce f inc _ (dead j hj)
  rintro _ ⟨k,hk,rfl⟩
  exact .hyp ⟨lit f k,Finset.mem_image_of_mem _ hk,rfl⟩
theorem mapDB (f : V → V) {F H : Set (Clause V)} (inc : ∀d∈F,image f d∈H)
    (cs : List (Clause V)) : ∀ d∈db F cs, image f d∈db H (cs.map (image f)) := by
  rintro d (h|h)
  · exact Or.inl (inc d h)
  · exact Or.inr (List.mem_map_of_mem h)
theorem mapRun (f : V → V) {F H : Set (Clause V)} (inc : ∀d∈F,image f d∈H)
    {cs : List (Clause V)} (ok : IsRUPRun F cs) : IsRUPRun H (cs.map (image f)) := by
  induction ok with
  | nil => exact .nil
  | @learn cs c step rule ih => exact .learn ih (mapRup f (mapDB f inc cs) rule)

def exchange {n : Nat} (a b i : Fin n) : Fin n := if i=a then b else if i=b then a else i
def place (a : V54) (v : V54) : V54 := (exchange a.1 0 v.1,exchange a.2 3 v.2)
def row (p : Fin 5) : Clause V54 := Finset.univ.image (fun h : Fin 4 => (((p,h),true) : Literal V54))
def collision (p q : Fin 5) (h : Fin 4) : Clause V54 := {((p,h),false),((q,h),false)}
theorem rowEq : ∀ (a : V54) (p : Fin 5), image (place a) (row p) = row (exchange a.1 0 p) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem blockEq : ∀ (a : V54) (p q : Fin 5) (h : Fin 4), p≠q →
    exchange a.1 0 p≠exchange a.1 0 q ∧
    image (place a) (collision p q h)=collision (exchange a.1 0 p) (exchange a.1 0 q) (exchange a.2 3 h) := by decide +kernel
theorem shiftPHP (a : V54) : ∀d∈PHP 5 4, image (place a) d∈ PHP 5 4 := by
  rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
  · exact Or.inl ⟨_,rowEq a p⟩
  · obtain ⟨neq,eq⟩ := blockEq a p q h ne
    exact Or.inr ⟨_,_,_,neq,eq⟩
def site : V54 := (0,3)
theorem site_image : ∀ l : Literal V54, image (place l.1) {l} = {(site,l.2)} ∧
    image (place l.1) {negLit l} = {(site,!l.2)} := by decide +kernel
def posted : Prop := ∃ cs : List (Clause V54), IsRUPRun (PHP 5 4) cs ∧
    (∅ : Clause V54)∈cs ∧ cs.length≤12
theorem fixed : posted ↔ ∃ cs : List (Clause V54), IsRUPRun (PHP 5 4) cs ∧ cs.length≤10 ∧
    ∀ b : Bool, IsRUP (db (PHP 5 4) cs) {(site,b)} := by
  change (∃ cs : List (Clause V54), _ ∧ _ ∧ _) ↔ _
  rw [exact54]
  constructor
  · rintro ⟨cs,ok,sz,l,yes,no⟩
    let f := place l.1
    refine ⟨cs.map (image f),mapRun f (shiftPHP _) ok,by simpa using sz,?_⟩
    have a := mapRup f (mapDB f (shiftPHP _) cs) yes
    have b := mapRup f (mapDB f (shiftPHP _) cs) no
    change IsRUP _ (image (place l.1) {l}) at a
    change IsRUP _ (image (place l.1) {negLit l}) at b
    rw [(site_image l).1] at a
    rw [(site_image l).2] at b
    intro v
    cases hv : l.2 <;> cases v <;> simp_all
  · rintro ⟨cs,ok,sz,both⟩
    exact ⟨cs,ok,sz,(site,true),both true,both false⟩

end PEqualNP.Outside.L_meta_9246.FixedCell
namespace PEqualNP.Outside.L_meta_9248.SharedLast
open RUP9248 PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type} [DecidableEq V]

theorem replaceLearned {G : Set (Clause V)} {c : Clause V} {A B : Set (Literal V)}
    (keep : ∀ l∈A, UPForces G B l)
    (use : ∀ k∈c, (∀ m∈c, m≠k → UPForces G B (negLit m)) → UPForces G B k)
    {l} (f : UPForces (G∪{c}) A l) : UPForces G B l := by
  induction f with
  | hyp h => exact keep _ h
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hc
    · exact .unit hd hk ih
    · have eq : d=c := hc
      subst d
      exact use k hk ih

def Branch (G : Set (Clause V)) (c : Clause V) (A : Set (Literal V)) : Prop :=
  conflict G A ∨ ∃ l∈c, (¬ UPForces G A l) ∧ (¬ UPForces G A (negLit l)) ∧
    (∀ m∈c, m≠l → UPForces G A (negLit m)) ∧ conflict G (insert l A)

theorem exactBranch {G : Set (Clause V)} {c : Clause V} (buy : IsRUP G c)
    (A : Set (Literal V)) : conflict (G∪{c}) A ↔ Branch G c A := by
  classical
  constructor
  · intro finish
    by_cases earlier : conflict G A
    · exact Or.inl earlier
    right
    have starts : ∃ l∈c, ∀ m∈c, m≠l → UPForces G A (negLit m) := by
      by_contra no
      have pass {z} (h : UPForces (G∪{c}) A z) : UPForces G A z :=
        replaceLearned (fun _ m => .hyp m) (fun k hk other => False.elim (no ⟨k,hk,other⟩)) h
      obtain ⟨d,hd,dead⟩ := finish
      rcases hd with hd | hc
      · exact earlier ⟨d,hd,fun m hm => pass (dead m hm)⟩
      · have eq : d=c := hc
        subst d
        exact earlier (substitute buy (fun m hm => pass (dead m hm)))
    obtain ⟨l,hl,others⟩ := starts
    have notneg (f : UPForces G A (negLit l)) : False := by
      apply earlier (substitute buy ?_)
      intro m hm
      by_cases eq : m=l
      · exact eq ▸ f
      · exact others _ hm eq
    have close : conflict G (insert l A) := by
      by_contra openArm
      have anti (f : UPForces G (insert l A) (negLit l)) : False := by
        generalize e : negLit l = z at f
        cases f with
        | hyp hz =>
          rcases Set.mem_insert_iff.mp hz with he|ha
          · exact not_inv l (e.trans he)
          · exact notneg (.hyp (e.symm ▸ ha))
        | @unit d k hd hk rest =>
          apply openArm
          refine ⟨d,hd,?_⟩
          intro m hm
          by_cases eq : m=negLit l
          · subst m
            rw [inv]
            exact .hyp (Set.mem_insert _ _)
          · exact rest m hm (fun hk => eq (hk.trans e.symm))
      have pass {z} (h : UPForces (G∪{c}) A z) : UPForces G (insert l A) z := by
        apply replaceLearned (fun k hk => .hyp (Set.mem_insert_of_mem _ hk)) _ h
        intro k hk rest
        by_cases eq : k=l
        · exact eq ▸ UPForces.hyp (Set.mem_insert _ _)
        · exact False.elim (anti (rest l hl (Ne.symm eq)))
      obtain ⟨d,hd,dead⟩ := finish
      rcases hd with hd | hc
      · exact openArm ⟨d,hd,fun m hm => pass (dead m hm)⟩
      · have eq : d=c := hc
        subst d
        exact anti (pass (dead l hl))
    refine ⟨l,hl,?_,notneg,others,close⟩
    intro f
    apply earlier
    obtain ⟨d,hd,dead⟩ := close
    refine ⟨d,hd,fun m hm => carry (fun _ z => z) ?_ (dead m hm)⟩
    intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl|ha
    · exact f
    · exact .hyp ha
  · rintro (done|⟨l,hl,_,_,others,d,hd,dead⟩)
    · obtain ⟨d,hd,kill⟩ := done
      exact ⟨d,Or.inl hd,fun m hm => carry (fun _ h => Or.inl h) (fun _ h => .hyp h) (kill m hm)⟩
    · have force : UPForces (G∪{c}) A l :=
        .unit (D:=c) (Or.inr rfl) hl (fun m hm ne =>
          carry (fun _ h => Or.inl h) (fun _ h => .hyp h) (others m hm ne))
      refine ⟨d,Or.inl hd,fun m hm => carry (fun _ h => Or.inl h) ?_ (dead m hm)⟩
      intro k hk
      rcases Set.mem_insert_iff.mp hk with rfl|ha
      · exact force
      · exact .hyp ha

abbrev X := Fin 5 × Fin 4
open PEqualNP.Outside.L_meta_9246.FixedCell

theorem postedIff : posted ↔ ∃ ps : List (Clause X), ∃ c : Clause X,
    IsRUPRun (PHP 5 4) ps ∧ ps.length≤9 ∧ IsRUP (db (PHP 5 4) ps) c ∧
    ∀ b : Bool, Branch (db (PHP 5 4) ps) c {(site,b)} := by
  constructor
  · intro can
    obtain ⟨xs,run,len,both⟩ := fixed.mp can
    cases xs with
    | nil =>
      let c : Clause X := Finset.univ.image (fun h : Fin 4 => (((0 : Fin 5),h),true))
      have hc : c ∈ PHP 5 4 := Or.inl ⟨0,rfl⟩
      have paid : IsRUP (db (PHP 5 4) []) c :=
        ⟨c,Or.inl hc,fun l hl => .hyp ⟨l,hl,rfl⟩⟩
      refine ⟨[],c,.nil,by decide,paid,fun b => Or.inl ?_⟩
      simpa [IsRUP,conflict,negLit] using both (!b)
    | cons c ps =>
      cases run with
      | learn old paid =>
        refine ⟨ps,c,old,by simp only [List.length_cons] at len; omega,paid,?_⟩
        intro b
        apply (exactBranch paid _).mp
        change conflict (db (PHP 5 4) ps ∪ {c}) _
        rw [←dbCons]
        simpa [IsRUP,conflict,negLit] using both (!b)
  · rintro ⟨ps,c,run,len,paid,arms⟩
    apply fixed.mpr
    refine ⟨c::ps,.learn run paid,by simp only [List.length_cons]; omega,?_⟩
    intro b
    have arm := (exactBranch paid _).mpr (arms (!b))
    rw [←dbCons] at arm
    simpa [IsRUP,conflict,negLit] using arm

variable [Fintype V]
noncomputable def falses (G : Set (Clause V)) (A : Set (Literal V)) : Clause V :=
  open Classical in Finset.univ.filter (fun k => UPForces G A (negLit k))

def usable (G : Set (Clause V)) (A : Set (Literal V)) : Option (Literal V) → Prop
  | none => conflict G A
  | some l => ¬ UPForces G A l ∧ ¬ UPForces G A (negLit l) ∧ conflict G (insert l A)

noncomputable def roof (G : Set (Clause V)) (A : Set (Literal V)) : Option (Literal V) → Clause V
  | none => Finset.univ
  | some l => insert l (falses G A)

theorem bracket {G : Set (Clause V)} {c : Clause V} {A : Set (Literal V)}
    (arm : Branch G c A) :
    ∃ choice, usable G A choice ∧ c ⊆ roof G A choice := by
  classical
  rcases arm with done|⟨l,_,u,v,rest,conf⟩
  · exact ⟨none,done,Finset.subset_univ _⟩
  · refine ⟨some l,⟨u,v,conf⟩,?_⟩
    intro k hk
    by_cases e : k=l
    · simp [roof,e]
    · simp [roof,falses,e,rest k hk e]

theorem closedBelow {G : Set (Clause V)} {A : Set (Literal V)} {c : Clause V}
    {choice} (buy : IsRUP G c) (ok : usable G A choice) (below : c ⊆ roof G A choice) :
    Branch G c A := by
  classical
  cases choice with
  | none => exact Or.inl ok
  | some l =>
    obtain ⟨nf,nn,conf⟩ := ok
    have others (k) (hk : k∈c) (ne : k≠l) : UPForces G A (negLit k) := by
      have m := below hk
      simpa [roof,falses,ne] using m
    by_cases yes : l∈c
    · exact Or.inr ⟨l,yes,nf,nn,others,conf⟩
    · exact Or.inl (substitute buy (fun k hk => others k hk (fun eq => yes (eq ▸ hk))))

theorem larger {G : Set (Clause V)} {a b : Clause V} (h : a⊆b) (pay : IsRUP G a) :
    IsRUP G b := by
  obtain ⟨d,m,dead⟩ := pay
  refine ⟨d,m,fun l hl => carry (fun _ z => z) ?_ (dead l hl)⟩
  rintro _ ⟨k,hk,rfl⟩
  exact UPForces.hyp ⟨k,h hk,rfl⟩

theorem exactLastRoof (G : Set (Clause V)) (A B : Set (Literal V)) :
    (∃ c : Clause V, IsRUP G c ∧ Branch G c A ∧ Branch G c B) ↔
    ∃ a b : Option (Literal V), usable G A a ∧ usable G B b ∧
        IsRUP G (roof G A a ∩ roof G B b) := by
  classical
  constructor
  · rintro ⟨c,paid,left,right⟩
    obtain ⟨a,okA,ha⟩ := bracket left
    obtain ⟨b,okB,hb⟩ := bracket right
    exact ⟨a,b,okA,okB,larger (fun k hk => Finset.mem_inter.mpr ⟨ha hk,hb hk⟩) paid⟩
  · rintro ⟨a,b,okA,okB,paid⟩
    exact ⟨_,paid,closedBelow paid okA Finset.inter_subset_left,
      closedBelow paid okB Finset.inter_subset_right⟩

theorem nineThenTwoLiterals : posted ↔ ∃ ps : List (Clause X), IsRUPRun (PHP 5 4) ps ∧
    ps.length≤9 ∧ ∃ a b : Option (Literal X),
    let G := db (PHP 5 4) ps
    usable G {(site,false)} a ∧ usable G {(site,true)} b ∧
    IsRUP G (roof G {(site,false)} a ∩ roof G {(site,true)} b) := by
  constructor
  · intro h
    obtain ⟨ps,c,run,len,paid,arms⟩ := postedIff.mp h
    exact ⟨ps,run,len,(exactLastRoof _ _ _).mp ⟨c,paid,arms false,arms true⟩⟩
  · rintro ⟨ps,run,len,choices⟩
    obtain ⟨c,paid,off,on⟩ := (exactLastRoof (db (PHP 5 4) ps) {(site,false)} {(site,true)}).mpr choices
    exact postedIff.mpr ⟨ps,c,run,len,paid,fun b => by cases b <;> assumption⟩

end PEqualNP.Outside.L_meta_9248.SharedLast
