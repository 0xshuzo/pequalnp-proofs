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

noncomputable def value (c : C) (s : List V) (v : V) : Option Bool := by
  classical
  exact if v∈s then some true else if UsedR s v.1 ∨ UsedH s v.2 ∨ (v,true)∈c then some false else none

theorem on {c s v} (h : v∈s) : value c s v=some true := by simp [value,h]
theorem off {c s v} (h : v∉s) (why : UsedR s v.1 ∨ UsedH s v.2 ∨ (v,true)∈c) :
    value c s v=some false := by simp [value,h,why]
theorem unassigned {c s p h} (r : ¬ UsedR s p) (o : Free c s p h) :
    value c s (p,h)=none := by
  have n : (p,h)∉s := fun m => r ⟨h,m⟩
  rcases o with ⟨u,b⟩
  simp [value,n,r,u,b]
theorem unassigned_of_not_false {c s v} (ns : v∉s) (nf : value c s v ≠ some false) :
    value c s v=none := by
  unfold value at *
  split_ifs at * <;> simp_all

theorem rawSafe {c s} (unique : Separate s)
    (room : ∀ p, ¬ UsedR s p → ∃ h j, h≠j ∧ Free c s p h ∧ Free c s p j) : BaseSafe (value c s) := by
  rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
  · by_cases used : UsedR s p
    · obtain ⟨h,hh⟩ := used
      exact Or.inl ⟨((p,h),true),Finset.mem_image.mpr ⟨h,by simp,rfl⟩,on hh⟩
    · obtain ⟨h,j,ne,a,b⟩ := room p used
      exact Or.inr ⟨((p,h),true),Finset.mem_image.mpr ⟨h,by simp,rfl⟩,
        ((p,j),true),Finset.mem_image.mpr ⟨j,by simp,rfl⟩,
        fun e => ne (congrArg (fun z : L => z.1.2) e),unassigned used a,unassigned used b⟩
  · by_cases a : (p,h)∈s
    · have b : (q,h)∉s := fun x => ne (unique _ _ _ a x)
      exact Or.inl ⟨((q,h),false),by simp,off b (Or.inr (Or.inl ⟨p,a⟩))⟩
    · by_cases b : (q,h)∈s
      · exact Or.inl ⟨((p,h),false),by simp,off a (Or.inr (Or.inl ⟨q,b⟩))⟩
      · by_cases x : value c s (p,h)=some false
        · exact Or.inl ⟨((p,h),false),by simp,x⟩
        · by_cases y : value c s (q,h)=some false
          · exact Or.inl ⟨((q,h),false),by simp,y⟩
          · exact Or.inr ⟨((p,h),false),by simp,((q,h),false),by simp,
              fun e => ne (congrArg (fun z : L => z.1.1) e),
              unassigned_of_not_false a x,unassigned_of_not_false b y⟩

theorem tightRow {c s} (rup : IsRUP (PHP 5 4) c)
    (unique : Separate s) (clean : Clean c s) (paid : Paid c s) :
    ∃ p, ¬UsedR s p ∧ ¬∃ h j, h≠j ∧ Free c s p h ∧ Free c s p j := by
  classical
  by_contra! no
  apply rup_not_dead (rawSafe unique no) rup
  rintro ⟨⟨p,h⟩,b⟩ m
  cases b with
  | false => exact on (paid p h m)
  | true => exact off (fun ins => clean _ ins m) (Or.inr (Or.inr m))

inductive Peel (c : C) : List V → Prop
  | three {s} : 3≤s.length → Peel c s
  | blocked {s} (p) : ¬UsedR s p → (∀ h, ¬UsedH s h → ((p,h),true)∈c) → Peel c s
  | next {s} (p h) : ¬UsedR s p → ¬UsedH s h →
      (∀ j, ¬UsedH s j → j≠h → ((p,j),true)∈c) → Peel c ((p,h)::s) → Peel c s
inductive Start (c : C) : List V → Prop
  | finish {s} : Peel c s → Start c s
  | reserve {s} (p h) : ¬UsedH s h → ((p,h),false)∈c → Start c ((p,h)::s) → Start c s

theorem separate_cons {s p h} (old : Separate s) (fresh : ¬UsedH s h) : Separate ((p,h)::s) := by
  intro a b j ha hb
  rcases List.mem_cons.mp ha with e|ha <;> rcases List.mem_cons.mp hb with f|hb
  · exact congrArg Prod.fst (e.trans f.symm)
  · cases e
    exact (fresh ⟨b,hb⟩).elim
  · cases f
    exact (fresh ⟨a,ha⟩).elim
  · exact old a b j ha hb

theorem peel_of_rup {c} (rup : IsRUP (PHP 5 4) c) (fuel : Nat) (s : List V)
    (size : s.length+fuel=3) (unique : Separate s) (clean : Clean c s) (paid : Paid c s) : Peel c s := by
  classical
  induction fuel generalizing s with
  | zero => exact .three (by omega)
  | succ k ih =>
    obtain ⟨p,r,small⟩ := tightRow rup unique clean paid
    by_cases opens : ∃ h,Free c s p h
    · obtain ⟨h,fh⟩ := opens
      apply Peel.next p h r fh.1
      · intro j u ne
        by_contra blocked
        exact small ⟨j,h,ne,⟨u,blocked⟩,fh⟩
      · apply ih ((p,h)::s) (by simp; omega) (separate_cons unique fh.1)
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|a
          · exact fh.2
          · exact clean _ a
        · exact fun a b m => List.mem_cons_of_mem _ (paid a b m)
    · apply Peel.blocked p r
      intro h free
      by_contra n
      exact opens ⟨h,free,n⟩

def Collision (c : C) := ∃ p q h, p≠q ∧ ((p,h),false)∈c ∧ ((q,h),false)∈c

theorem start_of_rup {c} (rup : IsRUP (PHP 5 4) c) (proper : Proper c) (nc : ¬Collision c)
    (fuel : Nat) (s : List V) (size : s.length+fuel=3) (unique : Separate s)
    (neg : ∀ v∈s,(v,false)∈c) : Start c s := by
  classical
  induction fuel generalizing s with
  | zero => exact .finish (.three (by omega))
  | succ k ih =>
    by_cases paid : Paid c s
    · apply Start.finish (peel_of_rup rup (k+1) s size unique _ paid)
      intro v mem
      exact proper (v,false) (neg _ mem)
    · have off : ∃ p h,((p,h),false)∈c ∧ (p,h)∉s := by
        simpa [Paid] using paid
      obtain ⟨p,h,lit,old⟩ := off
      have fresh : ¬UsedH s h := by
        rintro ⟨q,m⟩
        by_cases e : p=q
        · exact old (e ▸ m)
        · exact nc ⟨p,q,h,e,lit,neg _ m⟩
      apply Start.reserve p h fresh lit
      apply ih ((p,h)::s) (by simp; omega) (separate_cons unique fresh)
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hb
      · exact lit
      · exact neg _ hb

theorem first_trace {c} (rup : IsRUP (PHP 5 4) c) (proper : Proper c) :
    Collision c ∨ Start c [] := by
  by_cases coll : Collision c
  · exact Or.inl coll
  · exact Or.inr (start_of_rup rup proper coll 3 [] rfl (by simp [Separate]) (by simp))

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

theorem third_of_peel {c x y} (s : Peel c [y,x]) : ∃ z,Mark c [y,x] false z := by
  cases s with
  | three sz => simp at sz
  | blocked p row all =>
    have unused : ∃ h : H, h≠y.2 ∧ h≠x.2 := by
      exact (by decide : ∀ a b : H,∃ h : H,h≠a ∧ h≠b) y.2 x.2
    obtain ⟨h,hy,hx⟩ := unused
    have free : ¬ UsedH [y,x] h := by
      rintro ⟨q,m⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with e|e
      · exact hy (congrArg Prod.snd e)
      · exact hx (congrArg Prod.snd e)
    exact ⟨(p,h),free,row,fun j fj _ => all j fj⟩
  | next p h row free step _ => exact ⟨(p,h),free,row,step⟩

theorem after_one {c x} (s : Peel c [x]) :
    (∃ p, Blocked c [x] p) ∨ ∃ y z,Mark c [x] false y ∧ Mark c [y,x] false z := by
  cases s with
  | three sz => simp at sz
  | blocked r hr a => exact Or.inl ⟨r,hr,a⟩
  | next p h row free step rest =>
    obtain ⟨z,hz⟩ := third_of_peel rest
    exact Or.inr ⟨(p,h),z,⟨free,row,step⟩,hz⟩

theorem after_two {c x y} (s : Start c [y,x]) :
    (∃ z, Mark c [y,x] true z) ∨ ∃ z,Mark c [y,x] false z := by
  cases s with
  | finish run => exact Or.inr (third_of_peel run)
  | reserve p h fresh lit _ => exact Or.inl ⟨(p,h),fresh,lit⟩

theorem classifyTrace {c} (run : Start c []) :
    (∃ r,Blocked c [] r) ∨ HasPattern c := by
  cases run with
  | finish s =>
    cases s with
    | three sz => simp at sz
    | blocked p r all => exact Or.inl ⟨p,r,all⟩
    | next p h r f all s =>
      have first : Mark c [] false (p,h) := ⟨f,r,all⟩
      rcases after_one s with stopped|⟨y,z,hy,hz⟩
      · exact Or.inr (.doubleThree ⟨(p,h),first,stopped⟩)
      · exact Or.inr (.stair321 ⟨(p,h),y,z,first,hy,hz,rfl⟩)
  | reserve p h f lit s =>
    have first : Mark c [] true (p,h) := ⟨f,lit⟩
    cases s with
    | finish t =>
      rcases after_one t with stopped|⟨y,z,hy,hz⟩
      · exact Or.inr (.reservedThree ⟨(p,h),first,stopped⟩)
      · exact Or.inr (.reservedStair21 ⟨(p,h),y,z,first,hy,hz,rfl⟩)
    | reserve q j fj lj tail =>
      have second : Mark c [(p,h)] true (q,j) := ⟨fj,lj⟩
      rcases after_two tail with ⟨z,neg⟩|⟨z,pos⟩
      · have cases3 := (by decide : ∀ a b d : P, ({a,b,d}:Finset P).card=1 ∨
            ({a,b,d}:Finset P).card=2 ∨ ({a,b,d}:Finset P).card=3) p q z.1
        rcases cases3 with eq|eq|eq
        · exact Or.inr (.tripleReserveSame ⟨(p,h),(q,j),z,first,second,neg,eq⟩)
        · exact Or.inr (.tripleReservePair ⟨(p,h),(q,j),z,first,second,neg,eq⟩)
        · exact Or.inr (.tripleReserveDifferent ⟨(p,h),(q,j),z,first,second,neg,eq⟩)
      · have cases2 := (by decide : ∀ a b : P, ({a,b}:Finset P).card=1 ∨ ({a,b}:Finset P).card=2) p q
        rcases cases2 with eq|eq
        · exact Or.inr (.doubleReserveSame ⟨(p,h),(q,j),z,first,second,pos,eq⟩)
        · exact Or.inr (.doubleReserveDifferent ⟨(p,h),(q,j),z,first,second,pos,eq⟩)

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

theorem rejectTriple {v : Val} {c : C} {a b k n} (hs : BaseSafe v) (dead : Dead v c)
    (m : Three c a b k n) : False := by
  obtain ⟨x,y,z,mx,my,mz,_⟩ := m
  have nil : AllTrue v [] := by simp [AllTrue]
  have xv := markedTrue hs dead nil mx
  have yv := markedTrue hs dead (true_cons xv nil) my
  have zv := markedTrue hs dead (true_cons yv (true_cons xv nil)) mz
  have xy : x.2≠y.2 := by
    intro e
    apply my.1
    exact ⟨x.1,by simp [←e]⟩
  have xz : x.2≠z.2 := by
    intro e
    apply mz.1
    exact ⟨x.1,by simp [←e]⟩
  have yz : y.2≠z.2 := by
    intro e
    apply mz.1
    exact ⟨y.1,by simp [←e]⟩
  exact threeTaken hs x y z xy xz yz xv yv zv

theorem rejectPair {v : Val} {c : C} {b} (hs : BaseSafe v) (dead : Dead v c) (m : PairEnd c b) : False := by
  obtain ⟨x,mx,p,block⟩ := m
  have nil : AllTrue v [] := by simp [AllTrue]
  exact blockedFalse hs dead (true_cons (markedTrue hs dead nil mx) nil) block

theorem patternRup {c : C} (pr : Proper c) (pat : HasPattern c) : IsRUP (PHP 5 4) c := by
  by_contra nope
  obtain ⟨v,base,dead⟩ := capture pr nope
  cases pat with
  | doubleThree p | reservedThree p => exact rejectPair base dead p
  | stair321 p | reservedStair21 p | doubleReserveSame p | tripleReserveSame p
  | doubleReserveDifferent p | tripleReservePair p | tripleReserveDifferent p =>
    exact rejectTriple base dead p

end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
theorem nonrawStart {c : C} (rup : IsRUP (PHP 5 4) c) (proper : Proper c)
    (fresh : ∀ b∈PHP 5 4,¬b⊆c) : HasPattern c := by
  rcases first_trace rup proper with coll|run
  · obtain ⟨p,q,h,ne,a,b⟩ := coll
    apply False.elim (fresh {((p,h),false),((q,h),false)} (Or.inr ⟨p,q,h,ne,rfl⟩) _)
    intro l ml
    rcases (show l=((p,h),false) ∨ l=((q,h),false) by simpa using ml) with rfl|rfl
    · exact a
    · exact b
  · rcases classifyTrace run with ⟨p,_,row⟩|h
    · apply False.elim (fresh (Finset.univ.image (fun h : H => ((p,h),true))) (Or.inl ⟨p,rfl⟩) _)
      intro l ml
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ml
      exact row j (by simp [UsedH])
    · exact h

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

end PEqualNP.Outside.L_meta_9246.RUP54
namespace PEqualNP.Outside.L_meta_9248.Once
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246.RUP54
variable {V : Type} [DecidableEq V]
abbrev L := Literal V
abbrev C := Clause V

theorem simulateOne {G : Set (Clause V)} {c : Clause V} {A B : Set (Literal V)}
    (hyp : ∀ l∈A,UPForces G B l)
    (extra : ∀ k∈c,(∀ m∈c,m≠k → UPForces G B (negLit m)) → UPForces G B k) {l}
    (old : UPForces (G ∪ {c}) A l) : UPForces G B l := by
  induction old with
  | hyp h => exact hyp _ h
  | @unit d k hd hk other ih =>
    rcases hd with hd|hd
    · exact .unit hd hk ih
    · obtain rfl : d=c := hd
      exact extra k hk ih

theorem oneHelper {G : Set (Clause V)} (c : Clause V) (A : Set (Literal V)) :
    conflict (G ∪ {c}) A ↔ conflict G A ∨ (∀ m∈c,UPForces G A (negLit m)) ∨
      ∃ k∈c,(∀ m∈c,m≠k → UPForces G A (negLit m)) ∧ conflict G (insert k A) := by
  classical
  constructor
  · intro done
    by_cases already : conflict G A
    · exact Or.inl already
    by_cases dead : ∀ m∈c,UPForces G A (negLit m)
    · exact Or.inr (Or.inl dead)
    right; right
    have unit : ∃ k∈c,∀ m∈c,m≠k → UPForces G A (negLit m) := by
      by_contra no
      have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G A z :=
        simulateOne (fun _ hz => .hyp hz) (fun k hk other => (no ⟨k,hk,other⟩).elim) h
      obtain ⟨d,hd,fail⟩ := done
      rcases hd with base|added
      · exact already ⟨d,base,fun m hm => pass (fail m hm)⟩
      · obtain rfl : d=c := added
        exact dead (fun m hm => pass (fail m hm))
    obtain ⟨k,hk,others⟩ := unit
    refine ⟨k,hk,others,?_⟩
    by_contra clean
    have initial : ∀ z∈A,UPForces G (insert k A) z := fun _ hz => .hyp (Set.mem_insert_of_mem _ hz)
    have notOpp (h : UPForces G (insert k A) (negLit k)) : False := by
      generalize e : negLit k=z at h
      cases h with
      | hyp hz =>
        rcases Set.mem_insert_iff.mp hz with t|t
        · exact not_inv k (e.trans t)
        · apply dead
          intro m hm
          by_cases eq : m=k
          · subst m
            exact .hyp (e ▸ t)
          · exact others m hm eq
      | @unit d w hd hw rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m=negLit k
        · subst m
          rw [inv]
          exact .hyp (Set.mem_insert _ _)
        · exact rest m hm (fun h => eq (h.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G (insert k A) z := by
      apply simulateOne initial _ h
      intro m hm pay
      by_cases eq : m=k
      · subst m; exact .hyp (Set.mem_insert _ _)
      · exact (notOpp (pay k hk (Ne.symm eq))).elim
    obtain ⟨d,hd,fail⟩ := done
    rcases hd with base|added
    · exact clean ⟨d,base,fun m hm => pass (fail m hm)⟩
    · obtain rfl : d=c := added
      exact notOpp (pass (fail k hk))
  · have lift {l} (f : UPForces G A l) : UPForces (G ∪ {c}) A l :=
      carry (fun _ m => Or.inl m) (fun _ m => .hyp m) f
    rintro (⟨d,hd,fail⟩|dead|⟨k,hk,other,d,hd,fail⟩)
    · exact ⟨d,Or.inl hd,fun l ml => lift (fail l ml)⟩
    · exact ⟨c,Or.inr rfl,fun l ml => lift (dead l ml)⟩
    · have fired : UPForces (G ∪ {c}) A k :=
        .unit (Or.inr rfl) hk (fun l ml ne => lift (other l ml ne))
      refine ⟨d,Or.inl hd,?_⟩
      intro m hm
      apply carry (fun _ h => Or.inl h) _ (fail m hm)
      intro l ml
      rcases Set.mem_insert_iff.mp ml with rfl|a
      · exact fired
      · exact .hyp a

theorem boughtOnce {G : Set (Clause V)} {c d : Clause V} (bought : IsRUP G c) :
    IsRUP (G ∪ {c}) d ↔ IsRUP G d ∨
      ∃ k∈c,(∀ m∈c,m≠k → UPForces G (negLit '' (↑d : Set (Literal V))) (negLit m)) ∧
        conflict G (insert k (negLit '' (↑d : Set (Literal V)))) := by
  change conflict (G ∪ {c}) _ ↔ _
  rw [oneHelper]
  constructor
  · rintro (a|b|t)
    · exact Or.inl a
    · exact Or.inl (substitute bought b)
    · exact Or.inr t
  · rintro (a|b)
    · exact Or.inl a
    · exact Or.inr (Or.inr b)
end PEqualNP.Outside.L_meta_9248.Once
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246.RUP54
def RawShape (d : C) := (∃ g∈PHP 5 4,g⊆d) ∨ HasPattern d
theorem rawShape {d : C} (pr : Proper d) : IsRUP (PHP 5 4) d ↔ RawShape d := by
  constructor
  · intro paid
    by_cases withRaw : ∃ g∈PHP 5 4,g⊆d
    · exact Or.inl withRaw
    · exact Or.inr (nonrawStart paid pr (fun g hg le => withRaw ⟨g,hg,le⟩))
  · rintro (⟨g,hg,le⟩|shape)
    · exact ⟨g,hg,fun m hm => .hyp ⟨m,le hm,rfl⟩⟩
    · exact patternRup pr shape

theorem inserted {d : C} (k : L) :
    negLit '' (↑(insert (negLit k) d) : Set L)=insert k (negLit '' (↑d : Set L)) := by
  classical
  simp [Finset.coe_insert]

theorem properInsert {d : C} (pr : Proper d) {k : L} (hm : k∉d) : Proper (insert (negLit k) d) := by
  intro l ml neg
  rcases Finset.mem_insert.mp ml with rfl|old
  · rw [inv] at neg
    rcases Finset.mem_insert.mp neg with eq|m
    · exact not_inv k eq.symm
    · exact hm m
  · rcases Finset.mem_insert.mp neg with eq|m
    · have also : l=k := by simpa only [inv] using congrArg negLit eq
      exact hm (also ▸ old)
    · exact pr l old m

def NextShape (c d : C) : Prop := RawShape d ∨ ∃ k∈c,k∉d ∧ negLit k∉d ∧
  ∃ s : List V,seeds d s ∧ s.length≤2 ∧
    (∀ m∈c,m≠k → hit d s (negLit m)) ∧ RawShape (insert (negLit k) d)

theorem secondShape {c d : C} (paid : IsRUP (PHP 5 4) c) (pr : Proper d) :
    IsRUP (PHP 5 4 ∪ {c}) d ↔ NextShape c d := by
  classical
  rw [Once.boughtOnce paid]
  constructor
  · rintro (direct|⟨k,hk,pinned,clash⟩)
    · exact Or.inl ((rawShape pr).mp direct)
    by_cases direct : IsRUP (PHP 5 4) d
    · exact Or.inl ((rawShape pr).mp direct)
    have absent : k∉d := by
      intro contained
      apply direct (substitute paid _)
      intro m hm
      by_cases eq : m=k
      · subst m
        exact .hyp ⟨k,contained,rfl⟩
      · exact pinned m hm eq
    have na : negLit k∉d := by
      intro present
      obtain ⟨q,hq,fail⟩ := clash
      apply direct
      refine ⟨q,hq,fun m hm => carry (fun _ z => z) ?_ (fail m hm)⟩
      intro z mz
      rcases Set.mem_insert_iff.mp mz with rfl|old
      · exact .hyp ⟨negLit z,present,inv z⟩
      · exact .hyp old
    have expanded : IsRUP (PHP 5 4) (insert (negLit k) d) := by
      change conflict (PHP 5 4) _
      rwa [inserted]
    obtain ⟨s,trace,sz,eq⟩ := exactClosure pr direct
    exact Or.inr ⟨k,hk,absent,na,s,trace,sz,fun m hm ne => (eq _).mp (pinned m hm ne),
      (rawShape (properInsert pr absent)).mp expanded⟩
  · rintro (direct|⟨k,hk,absent,na,s,trace,sz,other,last⟩)
    · exact Or.inl ((rawShape pr).mpr direct)
    refine Or.inr ⟨k,hk,?_,?_⟩
    · intro m hm ne
      have seen := other m hm ne
      obtain ⟨x,b⟩ := m
      cases b with
      | false => exact seedSound trace x seen
      | true => exact forcedNegHit (seedSound trace) seen
    · have paid2 := (rawShape (properInsert pr absent)).mpr last
      change conflict (PHP 5 4) (negLit '' (↑(insert (negLit k) d) : Set L)) at paid2
      rwa [inserted] at paid2
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search

/-- The extra raw unit clauses fix each guard literal to false. -/
def fixedUnits (guard : C) : Set C := {q | ∃ l∈guard, q={negLit l}}
def guardedBank (paid : Set C) (guard : C) : Set C := {q | ∃ a∈paid, q=a∪guard}

theorem singletonSafe {s : Val} {l : L} : Safe s {l} ↔ Holds s l := by
  constructor
  · rintro (⟨a,ma,yes⟩|⟨a,ma,b,mb,ne,_,_⟩)
    · exact Finset.mem_singleton.mp ma ▸ yes
    · exact (ne ((Finset.mem_singleton.mp ma).trans (Finset.mem_singleton.mp mb).symm)).elim
  · intro yes
    exact Or.inl ⟨l,Finset.mem_singleton_self _,yes⟩

theorem safeGuard {s : Val} {a guard : C} (cut : Dead s guard) :
    Safe s (a∪guard) ↔ Safe s a := by
  have known {l : L} (m : l∈guard) : s l.1≠none := by
    have e : s l.1=some (!l.2) := cut l m
    rw [e]
    simp
  constructor
  · rintro (⟨l,h,yes⟩|⟨l,hl,m,hm,ne,x,y⟩)
    · rcases Finset.mem_union.mp h with ha|hg
      · exact Or.inl ⟨l,ha,yes⟩
      · exact (clash_holds yes (cut l hg)).elim
    · exact Or.inr ⟨l,(Finset.mem_union.mp hl).resolve_right (fun g => known g x),
        m,(Finset.mem_union.mp hm).resolve_right (fun g => known g y),ne,x,y⟩
  · rintro (⟨l,h,yes⟩|⟨l,hl,m,hm,ne,x,y⟩)
    · exact Or.inl ⟨l,Finset.mem_union_left _ h,yes⟩
    · exact Or.inr ⟨l,Finset.mem_union_left _ hl,m,Finset.mem_union_left _ hm,ne,x,y⟩

/-- Exact admission under an arbitrary fixed board, at any stage of a physical run. -/
theorem underGuard {G paid : Set C} {guard d : C} (clean : Proper (d∪guard)) :
    IsRUP ((G∪fixedUnits guard)∪paid) d ↔ IsRUP (G∪guardedBank paid guard) (d∪guard) := by
  classical
  have pr : Proper d := fun l m n => clean l (Finset.mem_union_left _ m) (Finset.mem_union_left _ n)
  constructor
  · intro rup
    by_contra no
    obtain ⟨s,safe,dead⟩ := capture clean no
    have dg : Dead s guard := fun l m => dead l (Finset.mem_union_right d m)
    have db : ∀ a∈(G∪fixedUnits guard)∪paid,Safe s a := by
      rintro a ((base|⟨l,m,rfl⟩)|p)
      · exact safe _ (Or.inl base)
      · exact singletonSafe.mpr (dg l m)
      · exact (safeGuard dg).mp (safe _ (Or.inr ⟨a,p,rfl⟩))
    exact rup_not_dead db rup (fun l m => dead l (Finset.mem_union_left _ m))
  · intro rup
    by_contra no
    obtain ⟨s,safe,dead⟩ := capture pr no
    have dg : Dead s guard := by
      intro l m
      exact singletonSafe.mp (safe _ (Or.inl (Or.inr ⟨l,m,rfl⟩)))
    have db : ∀ a∈G∪guardedBank paid guard,Safe s a := by
      rintro a (base|⟨q,hq,rfl⟩)
      · exact safe _ (Or.inl (Or.inl base))
      · exact (safeGuard dg).mpr (safe _ (Or.inr hq))
    apply rup_not_dead db rup
    intro l m
    exact (Finset.mem_union.mp m).elim (dead l) (dg l)

/-- The same finite raw templates work on every edge-deleted board. -/
theorem firstUnderGuard {guard d : C} (clean : Proper (d∪guard)) :
    IsRUP (PHP 5 4 ∪ fixedUnits guard) d ↔ RawShape (d∪guard) := by
  have z : guardedBank (∅ : Set C) guard=∅ := by ext a; simp [guardedBank]
  have e := underGuard (G:=PHP 5 4) (paid:=∅) clean
  simp only [z,Set.union_empty] at e
  exact e.trans (rawShape clean)

/-- A second conditional purchase uses the same two-seed class as on the original board. -/
theorem secondUnderGuard {guard c d : C} (first : IsRUP (PHP 5 4 ∪ fixedUnits guard) c)
    (pc : Proper (c∪guard)) (pd : Proper (d∪guard)) :
    IsRUP ((PHP 5 4 ∪ fixedUnits guard)∪{c}) d ↔ NextShape (c∪guard) (d∪guard) := by
  have original := (rawShape pc).mpr ((firstUnderGuard pc).mp first)
  have onlyOne : guardedBank {c} guard={(c∪guard)} := by ext x; simp [guardedBank]
  have e := underGuard (G:=PHP 5 4) (paid:={c}) pd
  rw [onlyOne] at e
  exact e.trans (secondShape original pd)
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246.RUP54

theorem badSafe {c : C} (bad : ¬ Proper c) (s : Val) : Safe s c := by
  classical
  by_contra un
  apply bad
  intro l m other
  rcases l with ⟨v,b⟩
  cases h : s v with
  | none =>
    apply un
    exact Or.inr ⟨(v,b),m,negLit (v,b),other,(not_inv _).symm,h,h⟩
  | some val =>
    cases b <;> cases val
    · exact un (Or.inl ⟨_,m,h⟩)
    · exact un (Or.inl ⟨_,other,h⟩)
    · exact un (Or.inl ⟨_,other,h⟩)
    · exact un (Or.inl ⟨_,m,h⟩)

noncomputable def addGuard (g c : C) : Option C :=
  open Classical in if Proper (c∪g) then some (c∪g) else none

theorem guardRun {G : Set C} {g : C} {cs : List C} (run : IsRUPRun (G∪fixedUnits g) cs) :
    IsRUPRun G (cs.filterMap (addGuard g)) := by
  classical
  induction run with
  | nil => exact .nil
  | @learn cs c prev buy ih =>
    by_cases ok : Proper (c∪g)
    · have step : IsRUP (G∪{a | a∈cs.filterMap (addGuard g)}) (c∪g) := by
        by_contra no
        obtain ⟨s,safe,dead⟩ := capture ok no
        have dg : Dead s g := fun l m => dead l (Finset.mem_union_right c m)
        have earlier : ∀ a∈(G∪fixedUnits g)∪{d | d∈cs}, Safe s a := by
          rintro a ((base|⟨l,m,rfl⟩)|old)
          · exact safe _ (Or.inl base)
          · exact singletonSafe.mpr (dg l m)
          · apply (safeGuard dg).mp
            by_cases clean : Proper (a∪g)
            · apply safe _ (Or.inr (List.mem_filterMap.mpr ⟨a,old,?_⟩))
              simp [addGuard,clean]
            · exact badSafe clean s
        exact rup_not_dead earlier buy (fun l m => dead l (Finset.mem_union_left g m))
      simpa [List.filterMap,addGuard,ok] using IsRUPRun.learn ih step
    · simpa [List.filterMap,addGuard,ok] using ih

theorem bumpRaw {G H : Set C} (sub : G⊆H) {cs : List C} (run : IsRUPRun G cs) : IsRUPRun H cs := by
  induction run with
  | nil => exact .nil
  | @learn cs c prev buy ih =>
    refine .learn ih ?_
    have inc : G∪{d | d∈cs} ⊆ H∪{d | d∈cs} := by
      rintro a (h|h)
      · exact Or.inl (sub h)
      · exact Or.inr h
    obtain ⟨d,m,forces⟩ := buy
    exact ⟨d,inc m, fun l h => carry inc (fun _ z => UPForces.hyp z) (forces l h)⟩

theorem specializeRun {G : Set C} {g : C} {cs : List C} (run : IsRUPRun G cs) (mem : g∈cs) :
    ∃ ys : List C, IsRUPRun (G∪fixedUnits g) ys ∧ (∅ : C)∈ys ∧ ys.length≤cs.length := by
  induction run with
  | nil => simp at mem
  | @learn cs c prev buy ih =>
    rcases List.mem_cons.mp mem with eq|old
    · subst c
      have inc : G∪{d | d∈cs} ⊆ (G∪fixedUnits g)∪{d | d∈cs} := by
        rintro a (h|h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have promote : IsRUP ((G∪fixedUnits g)∪{d | d∈cs}) g := by
        obtain ⟨d,m,forces⟩ := buy
        exact ⟨d,inc m,fun l h => carry inc (fun _ z => UPForces.hyp z) (forces l h)⟩
      have close : IsRUP ((G∪fixedUnits g)∪{d | d∈cs}) (∅ : C) := by
        apply substitute promote
        intro l m
        exact UPForces.unit (D:={negLit l}) (Or.inl (Or.inr ⟨l,m,rfl⟩)) (by simp) (by simp)
      exact ⟨∅::cs,.learn (bumpRaw (fun _ h => Or.inl h) prev) close,List.mem_cons_self,le_rfl⟩
    · obtain ⟨ys,ready,last,len⟩ := ih old
      exact ⟨ys,ready,last,by simp only [List.length_cons]; omega⟩

/-- Exact cost of refutation with units fixing a partial board equals the
unrestricted physical cost of buying the single clause excluding that board. -/
theorem conditionalCost (G : Set C) {g : C} (pg : Proper g) (k : Nat) :
    (∃ cs : List C, IsRUPRun (G∪fixedUnits g) cs ∧ (∅ : C)∈cs ∧ cs.length≤k) ↔
    (∃ ys : List C, IsRUPRun G ys ∧ g∈ys ∧ ys.length≤k) := by
  classical
  constructor
  · rintro ⟨cs,ok,mem,len⟩
    refine ⟨_,guardRun ok,List.mem_filterMap.mpr ⟨∅,mem,?_⟩,(List.length_filterMap_le (f:=addGuard g) (l:=cs)).trans len⟩
    simp [addGuard,pg]
  · rintro ⟨ys,ok,mem,len⟩
    obtain ⟨cs,ready,last,sz⟩ := specializeRun ok mem
    exact ⟨cs,ready,last,sz.trans len⟩

end PEqualNP.Outside.L_meta_9248.First
