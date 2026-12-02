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
def cellId (z : V) := 4*z.1.val+z.2.val
def readV (k : Nat) (z : V) : Option Bool := if k.testBit (cellId z) then some true else if k.testBit (20+cellId z) then some false else none
def certs : Array Nat := #[11845763072, 17617125376, 27935113216, 87007690752, 103365476352, 104707653632, 146315149312, 146566807552, 147179175936, 294275514368, 555259789312, 584154349568, 687200010240, 824651546624, 833795129344, 146604556290, 146612944898, 293210161156, 586400399368, 586404593672, 73518809104, 76253495552, 69005742080, 554337107968]
def board (i : Fin 24) : Val := readV certs[i.val]!
def extras : Array (Array Nat) := #[#[11845763072, 11845763072, 11847860224, 222852808962, 11849957376, 303970648068, 11854151680, 596095533064, 11862540288, 222569693712, 11845763072, 11845763072, 11912871936, 303907733568, 11979980800, 595969704064, 149555249664, 84876984576, 85413855488, 149286814208, 11845763072, 11845763072, 11845763072, 11845763072, 16140730368, 218291507712, 11845763072, 11845763072, 29025632256, 286794989568, 46205501440, 561744216064, 80565239808, 153867059712, 149284716544, 85416083712, 286723670016, 29097197568, 561601576960, 46348632064],#[17617125376, 17617125376, 17619222528, 164182884354, 17621319680, 366650327060, 17625513984, 603880161288, 293589745728, 90631569424, 17617125376, 17617125376, 90698678288, 293572968512, 17617125376, 17617125376, 17617125376, 17617125376, 18153996288, 163648111104, 18690867200, 365580780560, 19764609024, 601741068288, 21912092672, 362309226560, 26207059968, 155595055104, 17617125376, 17617125376, 51976863744, 569528844288, 86336602112, 297884778560, 155056078848, 26746159104, 292495032320, 91776876560, 567372939264, 54133260288],#[27935113216, 27935113216, 27937210368, 165944492034, 27939307520, 303953870852, 27943501824, 681172799496, 27935113216, 27935113216, 27968667648, 165913034784, 28002222080, 303890956352, 28069330944, 681046970496, 28203548672, 650848010496, 28471984128, 165409718784, 29008855040, 302884324352, 27935113216, 27935113216, 582128533504, 96923029504, 27935113216, 27935113216, 27935113216, 27935113216, 131282767872, 577833566208, 96654589952, 582397034496, 165374066688, 28507766784, 302813020160, 29080420352, 577690927104, 131425898496],#[87007690752, 87007690752, 87009787904, 233573449730, 87011885056, 361952706564, 87016079360, 673404944392, 87024467968, 91571093520, 87007690752, 87007690752, 87074799616, 361889792064, 87141908480, 673279115392, 87276126208, 91319435520, 87544561664, 233038676480, 87007690752, 87007690752, 89155174400, 671265851392, 91302658048, 87292907520, 95597625344, 224985620480, 87007690752, 87007690752, 121367429120, 639053627392, 87007690752, 87007690752, 224446644224, 96136724480, 361885597696, 87079256064, 636763504640, 123658043392],#[103365476352, 103365476352, 103367573504, 249964789762, 103369670656, 396564103172, 103373864960, 655402991624, 103365476352, 103365476352, 103399030784, 249933332512, 103432585216, 396501188672, 103499694080, 655277162624, 103365476352, 103365476352, 103902347264, 249430016512, 104439218176, 395494556672, 105512960000, 653263898624, 107660443648, 103365480448, 111955410944, 241376960512, 120545345536, 379388444672, 103365476352, 103365476352, 103365476352, 103365476352, 240804429824, 112528064512, 378243383296, 121690652672, 653121290240, 105656090624],#[104707653632, 104707653632, 104709750784, 250770096130, 104711847936, 396832538628, 104716042240, 661040136456, 104707653632, 104707653632, 104741208064, 250738638880, 104774762496, 396769624128, 104841871360, 660914307456, 654874511360, 109002621184, 104707653632, 104707653632, 104707653632, 104707653632, 111150104832, 654606075904, 109002620928, 654874515456, 113297588224, 242182266880, 121887522816, 379656880128, 104707653632, 104707653632, 104707653632, 104707653632, 242146607104, 113333370880, 379585560576, 121959088128, 654463467520, 111293235456],#[146315149312, 146315149312, 146317246464, 146885574658, 146319343616, 439513776132, 146323537920, 732712402952, 146315149312, 146315149312, 146348703744, 146854117408, 146382258176, 439450861632, 146449367040, 732586573952, 146315149312, 146315149312, 146852020224, 146350801408, 147388891136, 438444229632, 148462632960, 730573309952, 150610116608, 215034630144, 146315149312, 146315149312, 163495018496, 422338117632, 180674887680, 698361085952, 215034626048, 150610182144, 146315149312, 146315149312, 421193056256, 164640325632, 696070963200, 182965501952],#[146566807552, 146566807552, 146568904704, 146600361986, 146571001856, 439765434372, 146575196160, 732964061192, 146583584768, 219849687056, 146600361984, 146568904736, 146633916416, 439702519872, 146701025280, 732838232192, 146835243008, 219598029056, 146566807552, 146566807552, 147640549376, 438695887872, 148714291200, 730824968192, 150861774848, 215571501056, 146566807552, 146566807552, 163746676736, 422589775872, 180926545920, 698612744192, 215286284288, 151147053056, 146566807552, 146566807552, 421444714496, 164891983872, 696322621440, 183217160192],#[147179175936, 147179175936, 439239049220, 147749601282, 147753795586, 439236952068, 147179175936, 147179175936, 147195953152, 220462055440, 147212730368, 439775920164, 147179175936, 147179175936, 147313393664, 733442211968, 147447611392, 220210397440, 147716046848, 439272604164, 147179175936, 147179175936, 149326659584, 731428947968, 151474143232, 216183869440, 147179175936, 147179175936, 164359045120, 422631718914, 181538914304, 699216723968, 215898652672, 151759421440, 147179175936, 147179175936, 422057082880, 164933926914, 696934989824, 183821139968],#[294275514368, 294275514368, 294275514368, 294275514368, 878529478664, 295349256196, 295357644804, 878525284360, 294292291584, 367558393872, 294309068800, 440841273376, 294275514368, 294275514368, 294409732096, 879473197188, 294543949824, 367306735872, 294812385280, 440337957376, 295349256192, 878529479688, 294275514368, 294275514368, 298570481664, 363280207872, 302865448960, 432284901376, 294275514368, 294275514368, 328635252736, 845247709188, 362994991104, 298855759872, 431714467840, 303436005376, 294275514368, 294275514368, 844031328256, 329852125188],#[555259789312, 555259789312, 555261886464, 701859102722, 555263983616, 847384674308, 555268177920, 591767011336, 555276566528, 624247701520, 555293343744, 701827645472, 555326898176, 847321759808, 555259789312, 555259789312, 555528224768, 623996043520, 555796660224, 701324329472, 555259789312, 555259789312, 557407272960, 589627918336, 555259789312, 555259789312, 563849723904, 693271273472, 572439658496, 830209015808, 589619527680, 557415694336, 623979266048, 555545067520, 692698742784, 564422377472, 830137696256, 572511223808, 555259789312, 555259789312],#[584154349568, 584154349568, 586438148104, 730720108546, 584154349568, 584154349568, 730728497154, 586436050952, 584171126784, 657437229072, 584154349568, 584154349568, 584221458432, 877285867584, 584288567296, 732875980930, 584422785024, 657185571072, 584691220480, 732467036680, 585228091392, 876279235584, 586301833216, 730862716930, 588449316864, 653159043072, 592744284160, 724413980680, 601334218752, 860173123584, 584154349568, 584154349568, 652873826304, 588734595072, 721593303040, 595565084680, 859032256512, 602475331584, 584154349568, 584154349568],#[687200010240, 687200010240, 723843547144, 696360370178, 687200010240, 687200010240, 696368758786, 723841449992, 687216787456, 778803871760, 687233564672, 732970352680, 687267119104, 984911773760, 687334227968, 732875980930, 687468445696, 778552213760, 687736881152, 732467036680, 688273752064, 983905141760, 689347493888, 730862716930, 691494977536, 774525685760, 695789944832, 724413980680, 704379879424, 967799029760, 721559748608, 698650492930, 774240468992, 691780255744, 687200010240, 687200010240, 966658162688, 705520992256, 687200010240, 687200010240],#[824651546624, 824651546624, 824653643776, 975814328322, 824655740928, 842972266500, 824659935232, 861292986376, 824651546624, 824651546624, 824685101056, 975782871072, 824718655488, 842909352000, 824785764352, 861167157376, 824919982080, 906828579072, 825188417536, 975279555072, 825725288448, 841902720000, 826799030272, 859153893376, 828946513920, 902802051072, 833241481216, 967226499072, 841831415808, 825796608000, 859011284992, 826941669376, 902533611520, 829215014912, 966653968384, 833814134784, 824651546624, 824651546624, 824651546624, 824651546624],#[833795129344, 833795129344, 833797226496, 975814328322, 833799323648, 852115849220, 833803517952, 870436569096, 833811906560, 907080237072, 833795129344, 833795129344, 833862238208, 852052934720, 833929347072, 870310740096, 834063564800, 906828579072, 833795129344, 833795129344, 834868871168, 851046302720, 835942612992, 868297476096, 838090096640, 902802051072, 833795129344, 833795129344, 850974998528, 834940190720, 868154867712, 836085252096, 902516834304, 838375374848, 975814328320, 833797357568, 833795129344, 833795129344, 833795129344, 833795129344],#[146604556290, 146604556290, 146604556290, 146604556290, 146604556290, 146604556290, 146612944898, 733001809930, 146621333506, 219887435794, 146604556290, 146604556290, 146671665154, 439736074306, 146738774018, 732875980930, 146872991746, 219635777794, 146604556290, 146604556290, 147678298114, 438729442306, 148752039938, 730862716930, 150899523586, 215609249794, 146604556290, 146604556290, 163784425474, 422623330306, 180964294658, 698650492930, 215324033026, 151184801794, 146604556290, 146604556290, 421482463234, 164925538306, 696360370178, 183254908930],#[146612944898, 146612944898, 146612944898, 146612944898, 146612944898, 146612944898, 146612944898, 146612944898, 146629722114, 219895824402, 146612944898, 146612944898, 146680053762, 439744462914, 146747162626, 732875980930, 146881380354, 219644166402, 146612944898, 146612944898, 147686686722, 438737830914, 148760428546, 730862716930, 150907912194, 215617638402, 146612944898, 146612944898, 163792814082, 422631718914, 180972683266, 698650492930, 215332421634, 151193190402, 146612944898, 146612944898, 421490851842, 164933926914, 696368758786, 183254908930],#[293210161156, 293210161156, 293210161156, 293210161156, 293210161156, 293210161156, 293210161156, 293210161156, 293226938372, 366493040660, 293243715588, 439775920164, 293210161156, 293210161156, 293344378884, 879473197188, 293478596612, 366241382660, 293747032068, 439272604164, 293210161156, 293210161156, 295357644804, 877459933188, 297505128452, 362214854660, 301800095748, 431219548164, 293210161156, 293210161156, 327569899524, 845247709188, 361929637892, 297790406660, 430649114628, 302370652164, 293210161156, 293210161156, 842965975044, 329852125188],#[586400399368, 586400399368, 586400399368, 586400399368, 586404593672, 879599026188, 586400399368, 586400399368, 586417176584, 659683278872, 586433953800, 732966158376, 586467508232, 879536111688, 586400399368, 586400399368, 586668834824, 659431620872, 586937270280, 732462842376, 587474141192, 878529479688, 586400399368, 586400399368, 590695366664, 655405092872, 594990333960, 724409786376, 603580268552, 862423367688, 586400399368, 586400399368, 655119876104, 590980644872, 723839352840, 595560890376, 861278306312, 604725575688, 586400399368, 586400399368],#[586404593672, 586404593672, 586404593672, 586404593672, 586404593672, 586404593672, 586404593672, 586404593672, 586421370888, 659687473176, 586438148104, 732970352680, 586471702536, 879536111688, 586404593672, 586404593672, 586673029128, 659435815176, 586941464584, 732467036680, 587478335496, 878529479688, 586404593672, 586404593672, 590699560968, 655409287176, 594994528264, 724413980680, 603584462856, 862423367688, 586404593672, 586404593672, 655124070408, 590984839176, 723843547144, 595565084680, 861282500616, 604725575688, 586404593672, 586404593672],#[73518809104, 73518809104, 73520906256, 220084568082, 73523003408, 366650327060, 73527197712, 659781845016, 73518809104, 73518809104, 73518809104, 73518809104, 73518809104, 73518809104, 73518809104, 73518809104, 73518809104, 73518809104, 74055680016, 219549794832, 74592550928, 365580780560, 75666292752, 657642752016, 73518809104, 73518809104, 82108743696, 211496738832, 90698678288, 349474668560, 107878547472, 625430528016, 73518809104, 73518809104, 210957762576, 82647842832, 348396716048, 91776876560, 623274622992, 110034944016],#[76253495552, 76253495552, 76255592704, 222852808962, 76257689856, 368378380548, 76261884160, 660503265544, 76253495552, 76253495552, 76287049984, 222821351712, 76320604416, 368315466048, 76387713280, 660377436544, 76253495552, 76253495552, 76790366464, 222318035712, 76253495552, 76253495552, 76253495552, 76253495552, 76253495552, 76253495552, 84843430144, 214264979712, 93433364736, 351202722048, 110613233920, 626151948544, 76253495552, 76253495552, 213692449024, 85416083712, 351131402496, 93504930048, 626009309440, 110756364544],#[69005742080, 69005742080, 69007839232, 215605055490, 69009936384, 362204368900, 69014130688, 655402995720, 69005742080, 69005742080, 69039296512, 215573598240, 69072850944, 362141454400, 69139959808, 655277166720, 69005742080, 69005742080, 69542612992, 215070282240, 70079483904, 361134822400, 71153225728, 653263902720, 69005742080, 69005742080, 77595676672, 207017226240, 86185611264, 345028710400, 103365480448, 621051678720, 69005742080, 69005742080, 206444695552, 78168330240, 343883649024, 87330918400, 618761555968, 105656094720],#[554337107968, 554337107968, 554339205120, 700936421378, 554341302272, 847535734788, 554345496576, 590978547720, 554337107968, 554337107968, 554370662400, 700904964128, 554404216832, 847472820288, 554471325696, 590852718720, 554337107968, 554337107968, 554873978880, 700401648128, 555410849792, 846466188288, 556484591616, 588839454720, 554337107968, 554337107968, 562927042560, 692348592128, 571516977152, 830360076288, 588696846336, 556627230720, 554337107968, 554337107968, 691776061440, 563499696128, 829215014912, 572662284288, 554337107968, 554337107968]]
def other (i : Fin 24) (x : V) (b : Bool) : Val := readV (extras[i.val]!)[2*cellId x+b.toNat]!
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
theorem boardOK : ∀ i,rawTest (board i)=true := by decide +kernel
theorem otherFix : ∀ i x b,board i x=none → other i x b x=some b := by decide +kernel
theorem modelExtends : ∀ i x b y s,board i y=some s → other i x b y=some s := by decide +kernel
def Protected (v : Val) := BaseSafe v ∧ ∀ x,v x=none → ∀ b,∃ w,BaseSafe w ∧ Ext v w ∧ w x=some b
theorem rawPaidSafe {v : Val} (prot : Protected v) {c : C} (paid : IsRUP (PHP 5 4) c) : Safe v c := by
  by_contra ng
  obtain ⟨l,ml,unk,otherL⟩ := single_of_not_safe ng (rup_not_dead prot.1 paid)
  obtain ⟨w,sw,extended,flip⟩ := prot.2 l.1 unk (!l.2)
  apply rup_not_dead sw paid
  intro k hk
  by_cases eq : k=l
  · subst k
    exact flip
  · exact extended _ _ (otherL k hk eq)
theorem more0 : ∀ x b,rawTest (other 0 x b)=true := by decide +kernel
theorem more1 : ∀ x b,rawTest (other 1 x b)=true := by decide +kernel
theorem more2 : ∀ x b,rawTest (other 2 x b)=true := by decide +kernel
theorem more3 : ∀ x b,rawTest (other 3 x b)=true := by decide +kernel
theorem more4 : ∀ x b,rawTest (other 4 x b)=true := by decide +kernel
theorem more5 : ∀ x b,rawTest (other 5 x b)=true := by decide +kernel
theorem more6 : ∀ x b,rawTest (other 6 x b)=true := by decide +kernel
theorem more7 : ∀ x b,rawTest (other 7 x b)=true := by decide +kernel
theorem more8 : ∀ x b,rawTest (other 8 x b)=true := by decide +kernel
theorem more9 : ∀ x b,rawTest (other 9 x b)=true := by decide +kernel
theorem more10 : ∀ x b,rawTest (other 10 x b)=true := by decide +kernel
theorem more11 : ∀ x b,rawTest (other 11 x b)=true := by decide +kernel
theorem more12 : ∀ x b,rawTest (other 12 x b)=true := by decide +kernel
theorem more13 : ∀ x b,rawTest (other 13 x b)=true := by decide +kernel
theorem more14 : ∀ x b,rawTest (other 14 x b)=true := by decide +kernel
theorem more15 : ∀ x b,rawTest (other 15 x b)=true := by decide +kernel
theorem more16 : ∀ x b,rawTest (other 16 x b)=true := by decide +kernel
theorem more17 : ∀ x b,rawTest (other 17 x b)=true := by decide +kernel
theorem more18 : ∀ x b,rawTest (other 18 x b)=true := by decide +kernel
theorem more19 : ∀ x b,rawTest (other 19 x b)=true := by decide +kernel
theorem more20 : ∀ x b,rawTest (other 20 x b)=true := by decide +kernel
theorem more21 : ∀ x b,rawTest (other 21 x b)=true := by decide +kernel
theorem more22 : ∀ x b,rawTest (other 22 x b)=true := by decide +kernel
theorem more23 : ∀ x b,rawTest (other 23 x b)=true := by decide +kernel
theorem otherOK (i : Fin 24) : ∀ x b,rawTest (other i x b)=true := by
  fin_cases i
  · exact more0
  · exact more1
  · exact more2
  · exact more3
  · exact more4
  · exact more5
  · exact more6
  · exact more7
  · exact more8
  · exact more9
  · exact more10
  · exact more11
  · exact more12
  · exact more13
  · exact more14
  · exact more15
  · exact more16
  · exact more17
  · exact more18
  · exact more19
  · exact more20
  · exact more21
  · exact more22
  · exact more23
theorem bankProtected (i : Fin 24) : Protected (board i) := by
  refine ⟨rawSound (boardOK i),?_⟩
  intro x hx b
  exact ⟨other i x b,rawSound (otherOK i x b),modelExtends i x b,otherFix i x b hx⟩
abbrev Ix := Fin 24
def suite0 : List Ix := [8, 9, 10, 4, 1, 12, 7]
def suite1 : List Ix := [19, 16, 20, 17, 21, 23, 22]
def suite4 : List Ix := [17, 20, 18, 15, 5, 2, 6, 13]
def suite5 : List Ix := [20, 16, 14, 11, 0, 3]

abbrev fixedCorner : Set C := PHP 5 4 ∪ {{(((0,0) : V),false)}}
theorem cornerOff : ∀ i : Ix, board i (0,0)=some false := by decide +kernel
theorem extraOK {s : Val} (hs : BaseSafe s) (neg : s (0,0)=some false) :
    ∀ q∈fixedCorner,Safe s q := by
  rintro q (orig|onlyOne)
  · exact hs q orig
  · obtain rfl : q={(((0,0) : V),false)} := onlyOne
    exact singletonSafe.mpr neg

theorem conditionalSafe (i : Ix) {c : C} (paid : IsRUP fixedCorner c) : Safe (board i) c := by
  let v := board i
  have prot := bankProtected i
  have off : v (0,0)=some false := cornerOff i
  by_contra ng
  obtain ⟨l,m,unk,others⟩ := single_of_not_safe ng (rup_not_dead (extraOK prot.1 off) paid)
  obtain ⟨w,sw,extended,flip⟩ := prot.2 l.1 unk (!l.2)
  apply rup_not_dead (extraOK sw (extended _ _ off)) paid
  intro k hk
  by_cases eq : k=l
  · subst k
    exact flip
  · exact extended _ _ (others k hk eq)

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
def hitSearch (p : V) (tests : List Ix) : List (List L) → List L → Bool
  | [], chosen => permitted p tests chosen
  | m::ms, chosen => permitted p tests chosen && m.any (fun l => hitSearch p tests ms (l::chosen))

theorem searchSound (p : V) (tests : List Ix) (c : C)
    (ok : ∀ ls : List L,(∀ l∈ls,l∈c) → permitted p tests ls=true)
    (ms : List (List L)) (covers : ∀ m∈ms,∃ l∈m,l∈c)
    (chosen : List L) (sub : ∀ l∈chosen,l∈c) : hitSearch p tests ms chosen=true := by
  induction ms generalizing chosen with
  | nil => exact ok chosen sub
  | cons m ms ih =>
    obtain ⟨l,ml,yes⟩ := covers m List.mem_cons_self
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok chosen sub,List.any_eq_true.mpr ⟨l,ml,ih (fun s mem => covers s (List.mem_cons_of_mem _ mem)) _ ?_⟩⟩
    rintro k mem
    exact (List.mem_cons.mp mem).elim (fun e => e ▸ yes) (sub k)

theorem excludes (p : V) (tests : List Ix)
    (stop : hitSearch p tests (tests.map (fun i => menu (board i))) []=false)
    {G : Set C} (raw : ∀ q∈G,q∈fixedCorner ∨ IsRUP fixedCorner q) {a : C}
    (pay : IsRUP G a) : ¬∀ s : Bool, IsRUP (G∪{a}) {(p,s)} := by
  classical
  intro both
  have db (i : Ix) : ∀ q∈G,Safe (board i) q := by
    intro q m
    exact (raw q m).elim (extraOK (bankProtected i).1 (cornerOff i) q) (conditionalSafe i)
  have no (i : Ix) (f : (board i p).isSome=true) : ¬Safe (board i) a := by
    intro yes
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp f
    have pool : ∀ q∈G∪{a},Safe (board i) q := by
      rintro q (old|new)
      · exact db i q old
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
  have covers (m) (mem : m∈tests.map (fun i => menu (board i))) : ∃ l∈m,l∈a := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have nd := rup_not_dead (db i) pay
    push Not at nd
    obtain ⟨l,ml,alive⟩ := nd
    exact ⟨l,List.mem_filter.mpr ⟨inAll l,bne_iff_ne.mpr alive⟩,ml⟩
  have impossible := searchSound p tests a ok _ covers [] (by simp)
  rw [stop] at impossible
  contradiction
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem reject0 : hitSearch (0,0) suite0 (suite0.map (fun i => menu (board i))) []=false := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem reject1 : hitSearch (0,1) suite1 (suite1.map (fun i => menu (board i))) []=false := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem reject4 : hitSearch (1,0) suite4 (suite4.map (fun i => menu (board i))) []=false := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem reject5 : hitSearch (1,1) suite5 (suite5.map (fun i => menu (board i))) []=false := by decide +kernel

theorem fourGeometries (p : V) (caseP : p∈([(0,0),(0,1),(1,0),(1,1)] : List V))
    {G : Set C} (raw : ∀ q∈G,q∈fixedCorner ∨ IsRUP fixedCorner q) {a : C}
    (paid : IsRUP G a) : ¬∀ s : Bool, IsRUP (G∪{a}) {(p,s)} := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at caseP
  rcases caseP with rfl|rfl|rfl|rfl
  · exact excludes _ _ reject0 raw paid
  · exact excludes _ _ reject1 raw paid
  · exact excludes _ _ reject4 raw paid
  · exact excludes _ _ reject5 raw paid
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.CornerTransfer
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9248.First
variable {X : Type} [DecidableEq X]
def lit (f : X → X) (l : Literal X) : Literal X := (f l.1,l.2)
def image (f : X → X) (c : Clause X) := c.image (lit f)
theorem flip (f : X → X) (l : Literal X) : lit f (negLit l)=negLit (lit f l) := rfl
theorem mapForce (f : X → X) {G H : Set (Clause X)} {A B : Set (Literal X)}
    (inc : ∀ d∈G, image f d∈H) (hyp : ∀ l∈A, UPForces H B (lit f l))
    {l} (h : UPForces G A l) : UPForces H B (lit f l) := by
  induction h with
  | hyp h => exact hyp _ h
  | @unit d k hd hk other ih =>
    refine .unit (inc d hd) (Finset.mem_image_of_mem _ hk) ?_
    intro t ht ne
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact ih j hj (fun eq => ne (congrArg (lit f) eq))
theorem mapRup (f : X → X) {G H : Set (Clause X)} (inc : ∀ d∈G,image f d∈H)
    {c} (ok : IsRUP G c) : IsRUP H (image f c) := by
  obtain ⟨d,hd,dead⟩ := ok
  refine ⟨image f d,inc d hd,?_⟩
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  apply mapForce f inc _ (dead j hj)
  rintro _ ⟨k,hk,rfl⟩
  exact .hyp ⟨lit f k,Finset.mem_image_of_mem _ hk,rfl⟩
def perm {n : Nat} (x i j z : Fin n) : Fin n :=
  if x=i then z else if z=x then j else if z=j then x else z
def norm (x z : V) : V := (perm x.1 0 1 z.1,perm x.2 0 1 z.2)
theorem point : ∀ p : V,norm p p ∈ ([(0,0),(0,1),(1,0),(1,1)] : List V) := by decide +kernel
theorem origin : ∀ p : V,norm p (0,0)=(0,0) := by decide +kernel
def demand (p : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => (((p,h),true) : L))
def crash (p q : Fin 5) (h : Fin 4) : C := {((p,h),false),((q,h),false)}
theorem moveDemand : ∀ p : V,∀ r : Fin 5, image (norm p) (demand r)=demand (perm p.1 0 1 r) := by decide +kernel
theorem moveCrash : ∀ p : V,∀ r t : Fin 5,∀ h : Fin 4,r≠t →
    perm p.1 0 1 r ≠ perm p.1 0 1 t ∧ image (norm p) (crash r t h) =
    crash (perm p.1 0 1 r) (perm p.1 0 1 t) (perm p.2 0 1 h) := by decide +kernel
theorem normRaw (p : V) : ∀ d ∈ fixedCorner,image (norm p) d ∈ fixedCorner := by
  rintro d ((⟨r,rfl⟩|⟨r,t,h,ne,rfl⟩)|unit)
  · exact Or.inl (Or.inl ⟨_,moveDemand p r⟩)
  · obtain ⟨sep,eq⟩ := moveCrash p r t h ne
    exact Or.inl (Or.inr ⟨_,_,_,sep,eq⟩)
  · obtain rfl : d={(((0,0):V),false)} := unit
    exact Or.inr (by simp [image,lit,origin])

abbrev saturated : Set C := {c | c∈fixedCorner ∨ IsRUP fixedCorner c}
theorem arbitraryPivot (p : V) {G : Set C} (raw : G⊆saturated) {a : C}
    (paid : IsRUP G a) : ¬∀ s : Bool,IsRUP (G∪{a}) {(p,s)} := by
  intro both
  let f := norm p
  have inc : ∀ d∈G,image f d∈saturated := by
    intro d mem
    rcases raw mem with rd|buy
    · exact Or.inl (normRaw p d rd)
    · exact Or.inr (mapRup f (normRaw p) buy)
  have pay := mapRup f inc paid
  apply fourGeometries (f p) (point p) (G:=saturated) (fun _ m => m) pay
  intro s
  have sub : ∀ d∈G∪{a},image f d ∈ saturated∪{image f a} := by
    rintro d (m|m)
    · exact Or.inl (inc d m)
    · obtain rfl : d=a := m
      exact Or.inr rfl
  simpa [image,lit] using mapRup f sub (both s)

open PEqualNP.Outside.L_meta_9246.RUP54
noncomputable def charged (cs : List C) := open Classical in cs.filter (fun c => c∉saturated)
abbrev pool (G : Set C) (cs : List C) := G ∪ {d | d∈cs}
theorem moreRup {G H : Set C} {a : C} (inc : G⊆H) (r : IsRUP G a) : IsRUP H a := by
  obtain ⟨d,m,f⟩ := r
  exact ⟨d,inc m,fun l h => carry inc (fun _ h => .hyp h) (f l h)⟩
theorem feesInc (cs : List C) : pool fixedCorner cs ⊆ pool saturated (charged cs) := by
  classical
  rintro c (raw|paid)
  · exact Or.inl (Or.inl raw)
  · by_cases initial : c∈saturated
    · exact Or.inl initial
    · exact Or.inr (by simpa [charged] using And.intro paid initial)
theorem transfer {cs : List C} (run : IsRUPRun fixedCorner cs) : IsRUPRun saturated (charged cs) := by
  classical
  induction run with
  | nil => exact .nil
  | @learn cs c prev buy ih =>
    by_cases b : c∈saturated
    · have h : decide (c∉saturated)=false := decide_eq_false (fun n => n b)
      simpa only [charged,List.filter_cons,h,Bool.false_eq_true,ite_false] using ih
    · have h : decide (c∉saturated)=true := decide_eq_true b
      simpa only [charged,List.filter_cons,h,ite_true] using IsRUPRun.learn ih (moreRup (feesInc cs) buy)

theorem conditionalTwo (x : V) {cs : List C} (run : IsRUPRun fixedCorner cs)
    (both : ∀ s : Bool,IsRUP (pool fixedCorner cs) {(x,s)}) : 2≤(charged cs).length := by
  have ready := transfer run
  have endPay (s : Bool) : IsRUP (pool saturated (charged cs)) {(x,s)} := moreRup (feesInc cs) (both s)
  generalize he : charged cs=ds at ready endPay ⊢
  cases ds with
  | nil =>
    exfalso
    let a : C := {(((0,0):V),false)}
    have m : a∈saturated := Or.inl (Or.inr rfl)
    have pay : IsRUP saturated a := ⟨a,m,fun l ml => .hyp ⟨l,ml,rfl⟩⟩
    apply arbitraryPivot x (G:=saturated) (fun _ m => m) pay
    intro sign
    exact moreRup (fun z hz => Or.inl (by simpa [pool] using hz)) (endPay sign)
  | cons a rest =>
    cases rest with
    | nil =>
      exfalso
      cases ready with
      | learn _ pay =>
        apply arbitraryPivot x (G:=saturated) (fun _ h => h) (a:=a) (by simpa [pool] using pay)
        intro s
        simpa [pool] using endPay s
    | cons b tail => simp
end PEqualNP.Outside.L_meta_9248.CornerTransfer
