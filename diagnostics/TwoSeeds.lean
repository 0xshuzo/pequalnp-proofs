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

end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
def Forces (d : C) (l : L) := UPForces (PHP 5 4) (negLit '' (↑d : Set L)) l
def negHit (d : C) (s : List V) (x : V) := (x,true)∈d ∨ ∃ p,p≠x.1 ∧ (p,x.2)∈s
def nextSeed (d : C) (s : List V) (x : V) := (x,false)∈d ∨ ∀ j,j≠x.2 → negHit d s (x.1,j)
def seedOK (d : C) (s : List V) := ∀ x∈s,Forces d (x,true)
def closedSeed (d : C) (s : List V) := ∀ x,nextSeed d s x → x∈s

theorem forcedNegHit {d s} (ok : seedOK d s) {x : V} (hit : negHit d s x) : Forces d (x,false) := by
  rcases hit with direct|⟨p,ne,used⟩
  · exact .hyp ⟨(x,true),direct,rfl⟩
  · let row : C := {((p,x.2),false),(x,false)}
    have base : row∈PHP 5 4 := Or.inr ⟨p,x.1,x.2,ne,by simp [row]⟩
    apply UPForces.unit base (by simp [row])
    intro l ml no
    rcases (show l=((p,x.2),false) ∨ l=(x,false) by simpa [row] using ml) with rfl|eq
    · exact ok _ used
    · exact (no eq).elim

theorem forcedNext {d s} (ok : seedOK d s) {x : V} (step : nextSeed d s x) : Forces d (x,true) := by
  rcases step with a|all
  · exact .hyp ⟨(x,false),a,rfl⟩
  · let row : C := Finset.univ.image (fun j : H => ((x.1,j),true))
    have base : row∈PHP 5 4 := Or.inl ⟨x.1,rfl⟩
    apply UPForces.unit base (Finset.mem_image.mpr ⟨x.2,by simp,by simp⟩)
    intro l ml no
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ml
    exact forcedNegHit ok (all j (fun e => no (by simp [e])))

theorem trueCols {v : Val} (hs : BaseSafe v) {x y : V}
    (xt : v x=some true) (yt : v y=some true) (ne : x≠y) : x.2≠y.2 := by
  rcases x with ⟨p,i⟩
  rcases y with ⟨q,j⟩
  change i≠j
  rintro rfl
  have pq : p≠q := fun e => ne (by rw [e])
  have off := uniqueOccupied hs pq xt
  rw [yt] at off
  contradiction

inductive seeds (d : C) : List V → Prop
  | nil : seeds d []
  | cons {s x} : seeds d s → x∉s → nextSeed d s x → seeds d (x::s)
theorem seedSound {d s} (p : seeds d s) : seedOK d s := by
  induction p with
  | nil => simp [seedOK]
  | @cons s x prev ne new ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact forcedNext ih new
    · exact ih _ m

theorem twoSeeds {d : C} (pr : Proper d) (live : ¬IsRUP (PHP 5 4) d) :
    ∃ s : List V, seeds d s ∧ s.length≤2 ∧ closedSeed d s := by
  classical
  obtain ⟨v,base,dead⟩ := capture pr live
  have holds {l} (f : Forces d l) : Holds v l := safe_forces base (by
    rintro z ⟨m,hm,rfl⟩
    exact dead _ hm) f
  by_cases a : ∃ x,nextSeed d [] x
  · obtain ⟨x,nx⟩ := a
    have sx : seeds d [x] := .cons .nil (by simp) nx
    by_cases b : ∃ y,y∉[x] ∧ nextSeed d [x] y
    · obtain ⟨y,yx,ny⟩ := b
      have sy : seeds d [y,x] := .cons sx yx ny
      refine ⟨[y,x],sy,by simp,?_⟩
      intro z nz
      by_contra no
      have st := seedSound sy
      have vx : v x=some true := holds (st x (by simp))
      have vy : v y=some true := holds (st y (by simp))
      have vz : v z=some true := holds (forcedNext st nz)
      have xy : x≠y := fun e => yx (by simp [e])
      have xz : x≠z := fun e => no (by simp [e])
      have yz : y≠z := fun e => no (by simp [e])
      exact threeTaken base x y z (trueCols base vx vy xy) (trueCols base vx vz xz) (trueCols base vy vz yz) vx vy vz
    · exact ⟨[x],sx,by simp,fun y hy => by by_contra ne; exact b ⟨y,ne,hy⟩⟩
  · exact ⟨[],.nil,by decide,fun x nx => (a ⟨x,nx⟩).elim⟩

def hit (d : C) (s : List V) (l : L) := if l.2 then l.1∈s else negHit d s l.1

theorem seenAll {d s} (closed : closedSeed d s) {l} (how : Forces d l) : hit d s l := by
  induction how with
  | hyp source =>
    obtain ⟨⟨x,b⟩,mb,rfl⟩ := source
    cases b with
    | false => exact closed x (Or.inl mb)
    | true => exact Or.inl mb
  | @unit b l db ml others ih =>
    rcases db with ⟨p,rfl⟩|⟨p,q,h,pq,rfl⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ml
      apply closed (p,j) (Or.inr _)
      intro k ne
      exact ih ((p,k),true) (Finset.mem_image.mpr ⟨k,by simp,rfl⟩) (fun e => ne (congrArg (fun z : L => z.1.2) e))
    · rcases (show l=((p,h),false) ∨ l=((q,h),false) by simpa using ml) with rfl|rfl
      · exact Or.inr ⟨q,pq.symm,ih ((q,h),false) (by simp) (fun e => pq.symm (congrArg (fun z : L => z.1.1) e))⟩
      · exact Or.inr ⟨p,pq,ih ((p,h),false) (by simp) (fun e => pq (congrArg (fun z : L => z.1.1) e))⟩

theorem exactClosure {d : C} (pr : Proper d) (live : ¬IsRUP (PHP 5 4) d) :
    ∃ s : List V,seeds d s ∧ s.length≤2 ∧ ∀ l,Forces d l ↔ hit d s l := by
  obtain ⟨s,seed,sz,closed⟩ := twoSeeds pr live
  refine ⟨s,seed,sz,fun l => ⟨seenAll closed,?_⟩⟩
  obtain ⟨x,b⟩ := l
  cases b with
  | false => exact forcedNegHit (seedSound seed)
  | true => exact seedSound seed x
end PEqualNP.Outside.L_meta_9248.First
