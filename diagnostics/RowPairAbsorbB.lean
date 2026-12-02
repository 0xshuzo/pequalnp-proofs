import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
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

abbrev P := Fin 5
abbrev H := Fin 4
def UsedR (s : List V) (p : P) := ∃ h,(p,h)∈s
def UsedH (s : List V) (h : H) := ∃ p,(p,h)∈s
def Free (c : C) (s : List V) (p : P) (h : H) := ¬UsedH s h ∧ ((p,h),true)∉c
def Separate (s : List V) := ∀ p q h, (p,h)∈s → (q,h)∈s → p=q
def Clean (c : C) (s : List V) := ∀ v∈s,(v,true)∉c
def Paid (c : C) (s : List V) := ∀ p h,((p,h),false)∈c → (p,h)∈s

def Blocked (c : C) (s : List V) (r : P) := ¬UsedR s r ∧ ∀ h,¬UsedH s h → ((r,h),true)∈c
def Mark (c : C) (s : List V) (b : Bool) (x : V) := ¬UsedH s x.2 ∧
  if b then (x,false)∈c else ¬UsedR s x.1 ∧ ∀ j,¬UsedH s j → j≠x.2 → ((x.1,j),true)∈c

def Three (c : C) (a b k : Bool) (n : Nat) := ∃ x y z,
  Mark c [] a x ∧ Mark c [x] b y ∧ Mark c [y,x] k z ∧
  (if k then ({x.1,y.1,z.1} : Finset P).card else if b then ({x.1,y.1} : Finset P).card else 0)=n

def PairEnd (c : C) (b : Bool) := ∃ x, Mark c [] b x ∧ ∃ p,Blocked c [x] p
inductive HasPattern (c : C) : Prop
  | doubleThree : PairEnd c false → HasPattern c
  | stair321 : Three c false false false 0 → HasPattern c
  | reservedThree : PairEnd c true → HasPattern c
  | reservedStair21 : Three c true false false 0 → HasPattern c
  | doubleReserveSame : Three c true true false 1 → HasPattern c
  | tripleReserveSame : Three c true true true 1 → HasPattern c
  | doubleReserveDifferent : Three c true true false 2 → HasPattern c
  | tripleReservePair : Three c true true true 2 → HasPattern c
  | tripleReserveDifferent : Three c true true true 3 → HasPattern c

theorem uniqueOccupied {v : Val} (hs : BaseSafe v) {p q : P} {h : H} (ne : p≠q)
    (ht : v (p,h)=some true) : v (q,h)=some false := by
  have st := hs {((p,h),false),((q,h),false)} (Or.inr ⟨p,q,h,ne,rfl⟩)
  rcases st with ⟨l,m,vl⟩|⟨a,ma,b,mb,diff,ua,ub⟩
  · rcases (show l=((p,h),false) ∨ l=((q,h),false) by simpa using m) with rfl|rfl
    · simp [Holds,ht] at vl
    · exact vl
  · have ac : a=((p,h),false) ∨ a=((q,h),false) := by simpa using ma
    have bc : b=((p,h),false) ∨ b=((q,h),false) := by simpa using mb
    rcases ac with rfl|rfl <;> rcases bc with rfl|rfl <;> simp_all

theorem rowUnit {v : Val} (hs : BaseSafe v) (p : P) (h : H)
    (only : ∀ j,j≠h → v (p,j)=some false) : v (p,h)=some true := by
  have st := hs (Finset.univ.image (fun j : H => ((p,j),true))) (Or.inl ⟨p,rfl⟩)
  rcases st with ⟨l,ml,yes⟩|⟨a,ma,b,mb,ne,ua,ub⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ml
    by_cases eq : j=h
    · simpa [eq,Holds] using yes
    · simp [Holds,only j eq] at yes
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ma
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mb
    have iH : i = h := by
      by_contra n
      simp [only i n] at ua
    have jH : j = h := by
      by_contra n
      simp [only j n] at ub
    exact (ne (by rw [iH,jH])).elim

def AllTrue (v : Val) (s : List V) := ∀ w∈s,v w=some true
theorem true_cons {v : Val} {s : List V} {x : V} (hx : v x=some true) (hs : AllTrue v s) :
    AllTrue v (x::s) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|m
  · exact hx
  · exact hs _ m

theorem occupiedFalse {v : Val} {s : List V} {p : P} {h : H} (hs : BaseSafe v) (all : AllTrue v s)
    (row : ¬ UsedR s p) (taken : UsedH s h) : v (p,h)=some false := by
  obtain ⟨q,hq⟩ := taken
  exact uniqueOccupied hs (fun eq => row ⟨h,eq ▸ hq⟩) (all _ hq)

theorem markedTrue {v : Val} {c : C} {s : List V} {b : Bool} {x : V}
    (hs : BaseSafe v) (dead : Dead v c) (all : AllTrue v s) (mark : Mark c s b x) : v x=some true := by
  obtain ⟨p,h⟩ := x
  cases b with
  | true => exact dead _ mark.2
  | false =>
    obtain ⟨_,row,forced⟩ := mark
    apply rowUnit hs p h
    intro j ne
    by_cases taken : UsedH s j
    · exact occupiedFalse hs all row taken
    · exact dead _ (forced j taken ne)

theorem blockedFalse {v : Val} {c : C} {s : List V} {p : P}
    (hs : BaseSafe v) (dead : Dead v c) (all : AllTrue v s) (block : Blocked c s p) : False := by
  have every (j : H) : v (p,j)=some false := by
    by_cases taken : UsedH s j
    · exact occupiedFalse hs all block.1 taken
    · exact dead _ (block.2 j taken)
  have both := rowUnit hs p 0 (fun j _ => every j)
  rw [every] at both
  contradiction

theorem threeTaken {v : Val} (hs : BaseSafe v) (x y z : V)
    (xY : x.2≠y.2) (xZ : x.2≠z.2) (yZ : y.2≠z.2)
    (vx : v x=some true) (vy : v y=some true) (vz : v z=some true) : False := by
  obtain ⟨p,q,pq,px,py,pz,qx,qy,qz⟩ := (by decide : ∀ a b d : P, ∃ p q : P,
    p≠q ∧ p≠a ∧ p≠b ∧ p≠d ∧ q≠a ∧ q≠b ∧ q≠d) x.1 y.1 z.1
  obtain ⟨h,all⟩ := (by decide : ∀ a b d : H, a≠b → a≠d → b≠d → ∃ h : H,
      ∀ j : H, j≠h → j=a ∨ j=b ∨ j=d) x.2 y.2 z.2 xY xZ yZ
  have unit (r : P) (rx : r≠x.1) (ry : r≠y.1) (rz : r≠z.1) : v (r,h)=some true := by
    apply rowUnit hs
    intro j ne
    rcases all j ne with eq|eq|eq
    · rw [eq]; exact uniqueOccupied hs rx.symm vx
    · rw [eq]; exact uniqueOccupied hs ry.symm vy
    · rw [eq]; exact uniqueOccupied hs rz.symm vz
  have bad := uniqueOccupied hs pq (unit p px py pz)
  rw [unit q qx qy qz] at bad
  contradiction

def Occupied (v : Val) (p : P) := ∃ h,v (p,h)=some true
noncomputable def fill (v : Val) (x : V) : Option Bool := by
  classical
  exact match v x with
    | some b => some b
    | none => if Occupied v x.1 then some false else none

theorem preserves {v : Val} {x : V} {b : Bool} (h : v x=some b) : fill v x=some b := by simp [fill,h]
theorem true_old {v : Val} {x : V} (h : fill v x=some true) : v x=some true := by
  cases e : v x with
  | none => by_cases o : Occupied v x.1 <;> simp [fill,e,o] at h
  | some b => simpa [fill,e] using h
theorem unknown_or_false {v : Val} {x : V} (e : v x=none) : fill v x=none ∨ fill v x=some false := by
  by_cases o : Occupied v x.1 <;> simp [fill,e,o]

def Negative (c : C) := ∀ l∈c,l.2=false
theorem preserveNegative {v : Val} {c : C} (neg : Negative c) (safe : Safe v c) : Safe (fill v) c := by
  rcases safe with ⟨l,m,vl⟩|⟨a,ma,b,mb,diff,ua,ub⟩
  · exact Or.inl ⟨l,m,preserves vl⟩
  · rcases unknown_or_false ua with f|f
    · rcases unknown_or_false ub with g|g
      · exact Or.inr ⟨a,ma,b,mb,diff,f,g⟩
      · exact Or.inl ⟨b,mb,by simpa only [Holds,neg b mb] using g⟩
    · exact Or.inl ⟨a,ma,by simpa only [Holds,neg a ma] using f⟩

theorem fillSafe {v : Val} (hs : BaseSafe v) : BaseSafe (fill v) := by
  rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
  · let row : C := Finset.univ.image (fun h : H => ((p,h),true))
    have base := hs row (Or.inl ⟨p,rfl⟩)
    by_cases occ : Occupied v p
    · obtain ⟨h,vh⟩ := occ
      exact Or.inl ⟨((p,h),true),Finset.mem_image.mpr ⟨h,by simp,rfl⟩,preserves vh⟩
    · rcases base with ⟨l,ml,yes⟩|⟨a,ma,b,mb,ne,va,vb⟩
      · exact Or.inl ⟨l,ml,preserves yes⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ma
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mb
        refine Or.inr ⟨((p,i),true),Finset.mem_image.mpr ⟨_,by simp,rfl⟩,
          ((p,j),true),Finset.mem_image.mpr ⟨_,by simp,rfl⟩,ne,?_,?_⟩
        · change fill v (p,i)=none
          change v (p,i)=none at va
          simp [fill,va,occ]
        · change fill v (p,j)=none
          change v (p,j)=none at vb
          simp [fill,vb,occ]
  · apply preserveNegative _ (hs _ (Or.inr ⟨p,q,h,ne,rfl⟩))
    intro l ml
    rcases (show l=((p,h),false) ∨ l=((q,h),false) by simpa using ml) with rfl|rfl <;> rfl

def threeNeg : Set C := {c | ∃ (p : P) (a b d : H), a≠b ∧ a≠d ∧ b≠d ∧
  c={((p,a),false),((p,b),false),((p,d),false)}}
theorem safeThree {v : Val} (hs : BaseSafe v) {c : C} (m : c∈threeNeg) : Safe (fill v) c := by
  obtain ⟨p,a,b,d,ab,ad,bd,rfl⟩ := m
  by_cases fa : fill v (p,a)=some false
  · exact Or.inl ⟨((p,a),false),by simp,fa⟩
  by_cases fb : fill v (p,b)=some false
  · exact Or.inl ⟨((p,b),false),by simp,fb⟩
  by_cases fd : fill v (p,d)=some false
  · exact Or.inl ⟨((p,d),false),by simp,fd⟩
  by_cases occ : Occupied v p
  · have forced (h : H) (f : fill v (p,h)≠some false) : v (p,h)=some true := by
      cases vt : v (p,h) with
      | none => simp [fill,vt,occ] at f
      | some x => cases x <;> simp_all [fill]
    exact (threeTaken hs (p,a) (p,b) (p,d) ab ad bd (forced a fa) (forced b fb) (forced d fd)).elim
  · have void (h : H) (f : fill v (p,h)≠some false) : fill v (p,h)=none := by
      cases e : fill v (p,h) with
      | none => rfl
      | some x =>
        cases x with
        | false => exact (f e).elim
        | true => exact (occ ⟨h,true_old e⟩).elim
    exact Or.inr ⟨((p,a),false),by simp,((p,b),false),by simp,
      fun e => ab (congrArg (fun l : L => l.1.2) e),void a fa,void b fb⟩

theorem noGain {G Q : Set C} (allNegative : ∀ c∈G,Negative c)
    (same : ∀ d∈Q,d∈threeNeg) {c : C} (proper : Proper c)
    (after : IsRUP ((PHP 5 4 ∪ G) ∪ Q) c) : IsRUP (PHP 5 4 ∪ G) c := by
  by_contra absent
  obtain ⟨v,base,dead⟩ := capture proper absent
  have raw : BaseSafe v := fun d md => base d (Or.inl md)
  apply rup_not_dead (s:=fill v) _ after
  · exact fun l ml => preserves (dead l ml)
  · rintro d (old|added)
    ·
      rcases old with hd|hd
      · exact fillSafe raw d hd
      · exact preserveNegative (allNegative d hd) (base d (Or.inr hd))
    · exact safeThree raw (same d added)

end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
theorem captureExact {G : Set C} {c : C} (ok : Proper c) (bad : ¬ IsRUP G c) :
    ∃ s : Val, (∀ d∈G, Safe s d) ∧ Dead s c ∧ (∀ l : L,Holds s l ↔ UPForces G (negLit '' (↑c : Set L)) l) := by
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
  refine ⟨s,?_,?_,same⟩
  · intro d hd
    have live : ¬Dead s d := fun dead => bad ⟨d,hd,fun l hl => (same _).1 (dead l hl)⟩
    by_contra ns
    obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns live
    have h : Holds s l := (same l).2 (.unit hd hl (fun k hk ne => (same _).1 (rest k hk ne)))
    simp [Holds,unknown] at h
  · intro l hl
    exact (same _).2 (.hyp ⟨l,hl,rfl⟩)

end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
def rowBad (d : C) : Prop := ∃ (p : P) (h j : H),h≠j ∧ ((p,h),false)∈d ∧ ((p,j),false)∈d
def rowUnique (v : Val) : Prop := ∀ p : P,∀ h j : H,v (p,h)=some true → v (p,j)=some true → h=j

theorem twoRequires (d : C) (v : Val)
    (same : ∀ l : L,Holds v l ↔ UPForces (PHP 5 4) (negLit '' (↑d : Set L)) l)
    {p : P} {h j : H} (ne : h≠j) (vh : v (p,h)=some true) (vj : v (p,j)=some true) :
    ((p,h),false)∈d := by
  have yes := (same ((p,h),true)).mp vh
  generalize e : (((p,h),true) : L)=l at yes
  cases yes with
  | hyp mem =>
    obtain ⟨m,hm,eq⟩ := mem
    have old := congrArg negLit (eq.trans e.symm)
    rw [negneg] at old
    rw [old] at hm
    exact hm
  | @unit q l hq hl others =>
    subst l
    rcases hq with ⟨r,rfl⟩|⟨r,u,c,ru,rfl⟩
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hl
      have rp : r=p := congrArg (fun v : L => v.1.1) eq
      subst r
      have off := others ((p,j),true) (Finset.mem_image.mpr ⟨j,by simp,rfl⟩)
        (fun eq => ne (congrArg (fun v : L => v.1.2) eq).symm)
      have no : v (p,j)=some false := (same _).mpr off
      rw [vj] at no
      contradiction
    · simp at hl

theorem safeDouble {v : Val} (uni : rowUnique v) {d : C} (bad : rowBad d) : Safe (fill v) d := by
  obtain ⟨p,h,j,ne,mh,mj⟩ := bad
  by_cases a : fill v (p,h)=some false
  · exact Or.inl ⟨((p,h),false),mh,a⟩
  by_cases b : fill v (p,j)=some false
  · exact Or.inl ⟨((p,j),false),mj,b⟩
  by_cases occ : Occupied v p
  · have forced (k : H) (f : fill v (p,k)≠some false) : v (p,k)=some true := by
      cases vt : v (p,k) with
      | none => simp [fill,vt,occ] at f
      | some x => cases x <;> simp_all [fill]
    exact (ne (uni p h j (forced h a) (forced j b))).elim
  · have void (k : H) (f : fill v (p,k)≠some false) : fill v (p,k)=none := by
      cases e : fill v (p,k) with
      | none => rfl
      | some x =>
        cases x with
        | false => exact (f e).elim
        | true => exact (occ ⟨k,true_old e⟩).elim
    exact Or.inr ⟨((p,h),false),mh,((p,j),false),mj,
      fun e => ne (congrArg (fun l : L => l.1.2) e),void h a,void j b⟩

def rowSkip : Set C := {q | (∀ v,BaseSafe v → Safe v q) ∨ rowBad q}
theorem onlyRowBad {Q : Set C} (old : Q⊆rowSkip) {d : C} (prop : Proper d) (good : ¬rowBad d)
    (paid : IsRUP (PHP 5 4 ∪ Q) d) : IsRUP (PHP 5 4) d := by
  by_contra missing
  obtain ⟨v,base,dead,same⟩ := captureExact prop missing
  have unique : rowUnique v := by
    intro p h j vh vj
    by_contra ne
    exact good ⟨p,h,j,ne,twoRequires d v same ne vh vj,twoRequires d v same (Ne.symm ne) vj vh⟩
  apply rup_not_dead (s:=fill v) _ paid
  · exact fun l ml => preserves (dead l ml)
  · rintro q (given|added)
    · exact fillSafe base q given
    · rcases old added with harmless|pair
      · exact harmless _ (fillSafe base)
      · exact safeDouble unique pair
end PEqualNP.Outside.L_meta_9248.First
