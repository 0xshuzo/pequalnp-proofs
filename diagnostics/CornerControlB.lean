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

theorem liftRun {F H : Set (Clause V)} (inc : F⊆H) {cs} (ok : IsRUPRun F cs) : IsRUPRun H cs := by
  induction ok with
  | nil => exact .nil
  | @learn cs c prev good ih =>
    apply IsRUPRun.learn ih
    obtain ⟨d,hd,dead⟩ := good
    have sub : db F cs ⊆ db H cs := fun _ z => z.elim (fun r => Or.inl (inc r)) Or.inr
    exact ⟨d,sub hd,fun l hl => carry sub (fun _ p => .hyp p) (dead l hl)⟩
theorem both_conditioned (h : posted) : ∃ cs : List (Clause V54),
    cs.length≤11 ∧ (∅ : Clause V54)∈cs ∧
    ∀ b : Bool, IsRUPRun (PHP 5 4 ∪ {{(site,b)}}) cs := by
  obtain ⟨ps,run,len,dual⟩ := fixed.mp h
  refine ⟨∅::ps,by simp; omega,by simp,?_⟩
  intro b
  let H : Set (Clause V54) := PHP 5 4 ∪ {{(site,b)}}
  have sub : db (PHP 5 4) ps ⊆ db H ps := by
    rintro d (h|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  apply IsRUPRun.learn (liftRun (H:=H) (fun _ h => Or.inl h) run)
  obtain ⟨d,hd,dead⟩ := dual (!b)
  refine ⟨d,sub hd,fun l hl => carry sub ?_ (dead l hl)⟩
  rintro _ ⟨k,m,rfl⟩
  have eq : k=(site,!b) := Finset.mem_singleton.mp m
  subst k
  have un : UPForces (db H ps) (negLit '' (↑(∅ : Clause V54) : Set (Literal V54))) (site,b) :=
    .unit (D:={(site,b)}) (Or.inl (Or.inr rfl)) (by simp) (by simp)
  simpa [negLit] using un
end PEqualNP.Outside.L_meta_9246.FixedCell

namespace UnitContraction
variable {V : Type} [DecidableEq V]
abbrev assumptions (c : Clause V) := negLit '' (↑c : Set (Literal V))
def clashes (G : Set (Clause V)) (B : Set (Literal V)) :=
  ∃ d∈G, ∀ l∈d, UPForces G B (negLit l)

theorem simulate {G H : Set (Clause V)} {A B : Set (Literal V)}
    (shrinks : ∀ d∈G, ∃ e∈H, e⊆d)
    (hypotheses : ∀ l∈A, UPForces H B l)
    (clean : ¬clashes H B) {l} (old : UPForces G A l) : UPForces H B l := by
  induction old with
  | hyp m => exact hypotheses _ m
  | @unit d k md hk other ih =>
    obtain ⟨e,he,sub⟩ := shrinks d md
    by_cases member : k∈e
    · exact .unit he member (fun z hz ne => ih z (sub hz) ne)
    · exact False.elim (clean ⟨e,he,fun z hz => ih z (sub hz) (fun eq => member (eq ▸ hz))⟩)

theorem shortenClause {G H : Set (Clause V)} {c e : Clause V}
    (shrinks : ∀ d∈G, ∃ f∈H, f⊆d)
    (reconstruct : ∀ l∈c, UPForces H (assumptions e) (negLit l))
    (old : IsRUP G c) : IsRUP H e := by
  change clashes H (assumptions e)
  by_contra clean
  obtain ⟨d,hd,dead⟩ := old
  obtain ⟨f,hf,sub⟩ := shrinks d hd
  apply clean
  refine ⟨f,hf,fun l hl => simulate shrinks ?_ clean (dead l (sub hl))⟩
  rintro _ ⟨z,hz,rfl⟩
  exact reconstruct z hz

def eraseUnit (u : Literal V) (c : Clause V) : Option (Clause V) :=
  if u∈c then none else some (c.erase (negLit u))

theorem coversOld {F : Set (Clause V)} (u : Literal V) (raw : {u} ∈ F) (xs : List (Clause V)) :
    ∀d∈ F∪{q | q∈xs}, ∃e∈ F∪{q | q∈xs.filterMap (eraseUnit u)},e⊆d := by
  rintro d (hd|hd)
  · exact ⟨d,Or.inl hd,Finset.Subset.rfl⟩
  · by_cases inside : u∈d
    · exact ⟨{u},Or.inl raw,Finset.singleton_subset_iff.mpr inside⟩
    · exact ⟨d.erase (negLit u),Or.inr (List.mem_filterMap.mpr ⟨d,hd,by simp [eraseUnit,inside]⟩),Finset.erase_subset _ _⟩

/-- Remove every learned clause made true by a raw singleton, and erase its
opposite literal from every other entry. The very same raw database is kept. -/
theorem contractRun {F : Set (Clause V)} (u : Literal V) (raw : {u} ∈ F)
    {xs : List (Clause V)} (run : IsRUPRun F xs) : IsRUPRun F (xs.filterMap (eraseUnit u)) := by
  induction run with
  | nil => exact .nil
  | @learn xs c old step ih =>
    by_cases inside : u∈c
    · simpa [eraseUnit,inside] using ih
    · rw [List.filterMap_cons]
      simp only [eraseUnit,if_neg inside]
      apply IsRUPRun.learn ih
      apply shortenClause (coversOld u raw xs) _ step
      intro l hl
      by_cases drop : l=negLit u
      · subst l
        have h : UPForces (F∪{q | q∈xs.filterMap (eraseUnit u)})
            (assumptions (c.erase (negLit u))) u :=
          .unit (D:={u}) (Or.inl raw) (by simp) (by simp)
        simpa only [RUP9248.inv] using h
      · exact .hyp ⟨l,Finset.mem_erase.mpr ⟨drop,hl⟩,rfl⟩

def directHits (u : Literal V) (xs : List (Clause V)) :=
  (xs.filter (fun c => decide (u∈c))).length

theorem countCharges (u : Literal V) (xs : List (Clause V)) :
    (xs.filterMap (eraseUnit u)).length + directHits u xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    by_cases h : u∈c <;>
      simp [eraseUnit,directHits,List.filter_cons,h] at ih ⊢ <;> omega

end UnitContraction
namespace PEqualNP.Outside.L_meta_9248.Projection
open RUP9248 UnitContraction
open PEqualNP.Outside.L_meta_9246.FixedCell
abbrev X := Fin 5 × Fin 4
theorem sharedResidues (h : posted) : ∃ps : List (Clause X),
    IsRUPRun (PHP 5 4) ps ∧ ps.length≤10 ∧ ∀ b : Bool,
    IsRUPRun (PHP 5 4 ∪ {{(site,b)}}) (∅ :: ps.filterMap (eraseUnit (site,b))) := by
  obtain ⟨ps,run,len,dual⟩ := fixed.mp h
  refine ⟨ps,run,len,?_⟩
  intro b
  let H : Set (Clause X) := PHP 5 4 ∪ {{(site,b)}}
  have sub : db (PHP 5 4) ps ⊆ db H ps := by
    rintro d (q|q)
    · exact Or.inl (Or.inl q)
    · exact Or.inr q
  have go : IsRUPRun H (∅::ps) := by
    apply IsRUPRun.learn (liftRun (H:=H) (fun _ z => Or.inl z) run)
    obtain ⟨d,m,die⟩ := dual (!b)
    refine ⟨d,sub m,fun l hl => carry sub ?_ (die l hl)⟩
    rintro _ ⟨k,hk,rfl⟩
    have e : k=(site,!b) := Finset.mem_singleton.mp hk
    subst k
    have un : UPForces (db H ps) (negLit '' (↑(∅ : Clause X) : Set (Literal X))) (site,b) :=
      .unit (D:={(site,b)}) (Or.inl (Or.inr rfl)) (by simp) (by simp)
    simpa [negLit] using un
  have shrink := contractRun (F:=H) (site,b) (Or.inr rfl) go
  simpa [H,eraseUnit] using shrink

end PEqualNP.Outside.L_meta_9248.Projection

namespace PEqualNP.Outside.L_meta_9248.CornerControl

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type} [DecidableEq V]

def replay (db : List (List (Literal V))) (fs : List (Literal V)) : List Nat → Bool
  | [] => false
  | i :: trail =>
    match db[i]? with
    | none => false
    | some d =>
      match d.filter (fun l => !fs.contains l) with
      | [] => true
      | [l] => replay db (negLit l :: fs) trail
      | _ => false

theorem replay_sound (db : List (List (Literal V))) (Γ : Set (Clause V))
    (A : Set (Literal V)) (hd : ∀ d ∈ db, d.toFinset ∈ Γ)
    (trail : List Nat) (fs : List (Literal V))
    (hf : ∀ l ∈ fs, UPForces Γ A (negLit l)) (h : replay db fs trail = true) :
    ∃ D ∈ Γ, ∀ l ∈ D, UPForces Γ A (negLit l) := by
  induction trail generalizing fs with
  | nil => simp [replay] at h
  | cons i trail ih =>
    simp only [replay] at h
    split at h
    · contradiction
    next d he =>
      have hm := hd d (List.mem_of_getElem? he)
      split at h
      next hnil =>
        refine ⟨d.toFinset, hm, ?_⟩
        intro l hl
        have hld : l ∈ d := List.mem_toFinset.mp hl
        apply hf
        by_contra hn
        have : l ∈ d.filter (fun l => !fs.contains l) := by simp [hld, hn]
        rw [hnil] at this
        exact List.not_mem_nil this
      next l hsingle =>
        have hld : l ∈ d.filter (fun v => !fs.contains v) := by
          rw [hsingle]
          exact List.mem_cons_self
        have hu : UPForces Γ A l := by
          apply UPForces.unit hm (List.mem_toFinset.mpr (List.mem_filter.mp hld).1)
          intro v hv hne
          apply hf
          by_contra hn
          have hvd : v ∈ d := List.mem_toFinset.mp hv
          have : v ∈ d.filter (fun x => !fs.contains x) := by simp [hvd, hn]
          rw [hsingle] at this
          exact hne (List.mem_singleton.mp this)
        apply ih (negLit l :: fs) _ h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simpa [negLit] using hu
        · exact hf v hv
      next => contradiction

def verify (db : List (List (Literal V))) :
    List (List (Literal V) × List Nat) → Bool
  | [] => true
  | (c, trail) :: steps => replay db c trail && verify (db ++ [c]) steps

def learned (s : List (List (Literal V) × List Nat)) (ρ : List (Clause V)) :=
  s.foldl (fun acc p => p.1.toFinset :: acc) ρ

theorem verify_sound (F : Set (Clause V)) (steps : List (List (Literal V) × List Nat))
    (db : List (List (Literal V))) (ρ : List (Clause V)) (hr : IsRUPRun F ρ)
    (hd : ∀ d ∈ db, d.toFinset ∈ F ∪ {D | D ∈ ρ}) (h : verify db steps = true) :
    IsRUPRun F (learned steps ρ) := by
  induction steps generalizing db ρ with
  | nil => exact hr
  | cons head steps ih =>
    obtain ⟨c, trail⟩ := head
    have ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp h
    have hc : IsRUP (F ∪ {D | D ∈ ρ}) c.toFinset := by
      apply replay_sound db _ _ hd trail c _ ht
      intro l hl
      exact UPForces.hyp ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    apply ih (db ++ [c]) (c.toFinset :: ρ) (IsRUPRun.learn hr hc) _ hs
    intro d hmem
    rcases List.mem_append.mp hmem with hm | hm
    · rcases hd d hm with hF | hρ
      · exact Or.inl hF
      · exact Or.inr (List.mem_cons_of_mem _ hρ)
    · have he : d = c := by simpa using hm
      exact Or.inr (he ▸ List.mem_cons_self)

abbrev Board := Fin 5 × Fin 4

def row (p : Fin 5) : List (Literal Board) :=
  (List.finRange 4).map (fun h => ((p, h), true))

def block (p q : Fin 5) (h : Fin 4) : List (Literal Board) :=
  [((p, h), false), ((q, h), false)]

def input : List (List (Literal Board)) :=
  (List.finRange 5).map row ++ (List.finRange 4).flatMap (fun h =>
    (List.finRange 5).flatMap (fun p =>
      ((List.finRange 5).filter (fun q => p < q)).map (fun q => block p q h)))

theorem input_sound (d : List (Literal Board)) (hd : d ∈ input) :
    d.toFinset ∈ PHP 5 4 := by
  rcases List.mem_append.mp hd with hr | hb
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    left
    refine ⟨p, ?_⟩
    ext l
    simp [row]
  · obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    right
    exact ⟨p, q, h, ne_of_lt (of_decide_eq_true (List.mem_filter.mp hq).2), by simp [block]⟩

def readLiteral (k : Nat) : Literal Board :=
  ((Fin.ofNat 5 (k / 2 / 4), Fin.ofNat 4 (k / 2)), decide (k % 2 = 0))


abbrev site : Board := PEqualNP.Outside.L_meta_9246.FixedCell.site
def extra : List (Literal Board) := [(site,false)]
abbrev fixedDB : Set (Clause Board) := PHP 5 4 ∪ {{(site,false)}}

def steps : List (List (Literal Board) × List Nat) :=
  ([([30, 24, 21], [26, 29, 32, 3, 17, 20, 22, 24, 33, 45, 0, 5, 1, 6, 8, 4, 39, 41]),
    ([10, 12, 38, 34, 36], [4, 8, 11, 1, 13, 14, 35, 39, 40, 46, 2, 16, 0, 22, 3, 27]),
    ([0, 30, 28, 24], [3, 17, 20, 22, 24, 45, 0, 25, 26, 28, 47, 41, 1, 9, 2, 11, 43]),
    ([0, 30, 24], [45, 46, 48, 27, 0, 15, 16, 17, 18, 30, 34, 47, 41, 1, 9, 2, 11, 43]),
    ([4, 0, 22, 16], [45, 0, 15, 16, 2, 17, 18, 29, 32, 33, 47, 41, 1, 10, 3, 11, 44]),
    ([9], [5, 9, 10, 11, 45, 49, 40, 42, 44, 50, 25, 26, 2, 16, 19, 22, 23, 4, 27, 28]),
    ([22, 25], [7, 10, 12, 14, 45, 50, 25, 26, 2, 16, 19, 1, 22, 23, 27, 28, 4, 40, 41]),
    ([33], [8, 11, 13, 14, 45, 49, 40, 42, 44, 50, 25, 1, 15, 19, 2, 20, 21, 26]),
    ([39], [38, 41, 43, 44, 51, 52, 46, 49, 6, 2, 8, 16, 19, 1, 22, 3, 23, 25, 30]),
    ([13], [25, 29, 30, 31, 45, 51, 53, 54, 4, 18, 0, 6, 7, 21, 23, 2, 24, 3, 39, 42]),
    ([10], [45, 51, 53, 54, 55, 1, 39, 40, 52, 46, 49, 6, 2, 16, 22, 3, 23, 4, 27, 34]),
    ([], [45, 51, 53, 54, 55, 56, 15, 19, 20, 21, 4, 28, 0, 6, 7, 33, 2, 34, 3, 39, 42])] : List (List Nat × List Nat)).map (fun p => (p.1.map readLiteral,p.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem checked : verify (input ++ [extra]) steps = true := by decide +kernel

theorem upper : ∃ cs : List (Clause Board), IsRUPRun fixedDB cs ∧
    (∅ : Clause Board) ∈ cs ∧ cs.length = 12 := by
  refine ⟨learned steps [],verify_sound _ _ _ _ IsRUPRun.nil ?_ checked,
    by decide +kernel,by decide +kernel⟩
  intro d hd
  refine Or.inl ?_
  rcases List.mem_append.mp hd with h|h
  · exact Or.inl (input_sound d h)
  · have eq : d=extra := List.mem_singleton.mp h
    subst d
    exact Or.inr (by simp [extra])

theorem oneShort (h : PEqualNP.Outside.L_meta_9246.FixedCell.posted) :
    ∃ cs : List (Clause Board), IsRUPRun fixedDB cs ∧ (∅ : Clause Board)∈cs ∧ cs.length ≤ 11 := by
  obtain ⟨ps,_,bound,both⟩ := PEqualNP.Outside.L_meta_9248.Projection.sharedResidues h
  refine ⟨_,both false,List.mem_cons_self,?_⟩
  have short := List.length_filterMap_le (f:=UnitContraction.eraseUnit (PEqualNP.Outside.L_meta_9246.FixedCell.site,false)) (l:=ps)
  simp only [List.length_cons]
  omega

end PEqualNP.Outside.L_meta_9248.CornerControl
