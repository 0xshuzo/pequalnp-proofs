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

end PEqualNP.Outside.L_meta_9248.First

open PEqualNP.ProofComplexity
namespace PEqualNP.Outside.L_meta_9248.Pivot
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev L := Literal V
abbrev C := Clause V
def idV (v : V) := 4*v.1.val + v.2.val

def needStep (s : List V) (b : Bool) (x : V) (l : L) : Bool :=
  if b then decide (l=(x,false)) else
    l.2 && decide (l.1.1=x.1) && !(s.map Prod.snd).contains l.1.2 && decide (l.1.2≠x.2)
def needEnd (s : List V) (p : P) (l : L) : Bool :=
  l.2 && decide (l.1.1=p) && !(s.map Prod.snd).contains l.1.2
def need (k : Nat) (x y z : V) (l : L) : Bool :=
  if k<2 then needStep [] (decide (k=1)) x l || needEnd [x] y.1 l else
    needStep [] (decide (3≤k)) x l || needStep [x] (decide (4≤k)) y l ||
    needStep [y,x] (decide (5≤k)) z l
def valid (k : Nat) (x y z : V) : Bool :=
  if k<2 then decide (x.1≠y.1 ∧ z=((0,0):V)) else
   decide (x.2≠y.2 ∧ x.2≠z.2 ∧ y.2≠z.2 ∧ (4≤k ∨ x.1≠y.1) ∧ (5≤k ∨ (x.1≠z.1 ∧ y.1≠z.1)))

def rep : Nat → List L
  | 0 => [((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true)]
  | 1 => [((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((1,3),true)]
  | 2 => [((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)]
  | 3 => [((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)]
  | 4 => [((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,1),true),((2,0),true)]
  | 5 => [((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)]
  | 6 => [((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,1),true),((2,1),true)]
  | 7 => [((0,0),true),((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true)]
  | 8 => [((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((2,1),true)]
  | 9 => [((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,1),true)]
  | 10 => [((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,1),true)]
  | 11 => [((0,1),true),((0,2),true),((1,1),true),((1,2),true),((1,3),true),((2,1),true)]
  | 12 => [((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true)]
  | 13 => [((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true)]
  | 14 => [((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true)]
  | 15 => [((0,1),true),((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true)]
  | 16 => [((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true)]
  | 17 => [((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((3,1),true)]
  | 18 => [((1,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true)]
  | 19 => [((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((3,1),true)]
  | 20 => [((0,0),true),((0,1),true),((0,2),true),((1,3),false)]
  | 21 => [((0,1),true),((0,2),true),((0,3),true),((1,0),false)]
  | 22 => [((0,3),false),((1,0),true),((1,1),true),((1,2),true)]
  | 23 => [((1,0),true),((1,1),true),((1,2),true),((2,3),false)]
  | 24 => [((0,0),false),((1,1),true),((1,2),true),((1,3),true)]
  | 25 => [((1,1),true),((1,2),true),((1,3),true),((2,0),false)]
  | 26 => [((0,0),true),((0,1),true),((1,0),true),((2,2),false)]
  | 27 => [((0,0),true),((0,1),true),((1,1),true),((2,2),false)]
  | 28 => [((0,1),true),((0,2),true),((1,1),true),((2,0),false)]
  | 29 => [((0,1),true),((0,2),true),((1,1),true),((2,3),false)]
  | 30 => [((0,0),true),((1,0),true),((1,1),true),((2,2),false)]
  | 31 => [((0,1),true),((1,0),true),((1,1),true),((2,2),false)]
  | 32 => [((0,1),true),((1,1),true),((1,2),true),((2,0),false)]
  | 33 => [((0,1),true),((1,1),true),((1,2),true),((2,3),false)]
  | 34 => [((0,2),false),((1,0),true),((1,1),true),((2,0),true)]
  | 35 => [((1,0),true),((1,1),true),((2,0),true),((3,2),false)]
  | 36 => [((0,2),false),((1,0),true),((1,1),true),((2,1),true)]
  | 37 => [((1,0),true),((1,1),true),((2,1),true),((3,2),false)]
  | 38 => [((0,0),false),((1,1),true),((1,2),true),((2,1),true)]
  | 39 => [((0,3),false),((1,1),true),((1,2),true),((2,1),true)]
  | 40 => [((1,1),true),((1,2),true),((2,1),true),((3,0),false)]
  | 41 => [((1,1),true),((1,2),true),((2,1),true),((3,3),false)]
  | 42 => [((0,0),true),((1,1),false),((1,2),false)]
  | 43 => [((0,1),true),((1,0),false),((1,2),false)]
  | 44 => [((0,1),true),((1,2),false),((1,3),false)]
  | 45 => [((0,1),false),((0,2),false),((1,0),true)]
  | 46 => [((1,0),true),((2,1),false),((2,2),false)]
  | 47 => [((0,0),false),((0,2),false),((1,1),true)]
  | 48 => [((0,2),false),((0,3),false),((1,1),true)]
  | 49 => [((1,1),true),((2,0),false),((2,2),false)]
  | 50 => [((1,1),true),((2,2),false),((2,3),false)]
  | 51 => [((0,0),false),((0,1),false),((0,2),false)]
  | 52 => [((0,1),false),((0,2),false),((0,3),false)]
  | 53 => [((1,0),false),((1,1),false),((1,2),false)]
  | 54 => [((1,1),false),((1,2),false),((1,3),false)]
  | 55 => [((0,0),true),((1,2),false),((2,1),false)]
  | 56 => [((0,1),true),((1,2),false),((2,0),false)]
  | 57 => [((0,1),true),((1,3),false),((2,2),false)]
  | 58 => [((0,2),false),((1,0),true),((2,1),false)]
  | 59 => [((1,0),true),((2,2),false),((3,1),false)]
  | 60 => [((0,2),false),((1,1),true),((2,0),false)]
  | 61 => [((0,0),false),((1,1),true),((2,2),false)]
  | 62 => [((0,3),false),((1,1),true),((2,2),false)]
  | 63 => [((1,1),true),((2,2),false),((3,0),false)]
  | 64 => [((1,1),true),((2,3),false),((3,2),false)]
  | 65 => [((0,1),false),((0,2),false),((1,0),false)]
  | 66 => [((0,0),false),((0,2),false),((1,1),false)]
  | 67 => [((0,2),false),((0,3),false),((1,1),false)]
  | 68 => [((0,2),false),((1,0),false),((1,1),false)]
  | 69 => [((0,0),false),((1,1),false),((1,2),false)]
  | 70 => [((0,3),false),((1,1),false),((1,2),false)]
  | 71 => [((1,1),false),((1,2),false),((2,0),false)]
  | 72 => [((1,0),false),((1,2),false),((2,1),false)]
  | 73 => [((1,2),false),((1,3),false),((2,1),false)]
  | 74 => [((0,2),false),((1,1),false),((2,0),false)]
  | 75 => [((0,0),false),((1,2),false),((2,1),false)]
  | 76 => [((0,3),false),((1,2),false),((2,1),false)]
  | 77 => [((1,2),false),((2,1),false),((3,0),false)]
  | 78 => [((1,3),false),((2,2),false),((3,1),false)]
  | _ => []

def rowMap (j : Fin 24) (i : P) : P := Fin.ofNat 5 ((([0x4688,0x3888,0x44c8,0x28c8,0x3508,0x2708,0x4650,0x3850,0x42d0,0x18d0,0x3310,0x1710,0x4458,0x2858,0x4298,0x1898,0x2318,0x1518,0x3460,0x2660,0x32a0,0x16a0,0x22e0,0x14e0] : List Nat).getD j.val 0 >>> (3*i.val)) &&& 7)

def holeMap (j : Fin 6) (i : H) : H := Fin.ofNat 4 ((([0x688,0x4c8,0x650,0x2d0,0x458,0x298] : List Nat).getD j.val 0 >>> (3*i.val)) &&& 7)

def rix (w : Nat) : Fin 24 := Fin.ofNat 24 (w/474)
def hix (w : Nat) : Fin 6 := Fin.ofNat 6 (w/79)
def move (w : Nat) (l : L) : L := ((rowMap (rix w) l.1.1,holeMap (hix w) l.1.2),l.2)
theorem rowOK : ∀ i : Fin 24,rowMap i 0=0 ∧
    (∀ a b,rowMap i a=rowMap i b → a=b) ∧ (∀ b,∃ a,rowMap i a=b) := by decide +kernel
theorem holeOK : ∀ i : Fin 6,holeMap i 0=0 ∧
    (∀ a b,holeMap i a=holeMap i b → a=b) ∧ (∀ b,∃ a,holeMap i a=b) := by decide +kernel

def tab0 : Nat → List Nat
  | 0 => [0x100000000000000,0xc092c74000013c0ed,0x16875c956392c70b6b,0x2154868e2418555638,0x100000000000000,0xc092c74000013c0ed,0x16875c956392c70b6b,0x2154868e2418555638,0x100000000000000,0xc092c74000013c0ed,0x16875c956392c70b6b,0x2154868e2418555638,0x100000000000000,0xc092c74000013c0ed,0x16875c956392c70b6b,0x2154868e2418555638,0x4f03b4001,0xef000c0000000000,0x405128c3b70008051,0x76a1ee48571dac3b6,0x4f03b4001,0xef000c0000000000,0x405128c3b70008051,0x76a1ee48571dac3b6,0x4f03b4001,0xef000c0000000000,0x405128c3b70008051,0x76a1ee48571dac3b6,0x4f03b4001,0xef000c0000000000,0x405128c3b70008051,0x76a1ee48571dac3b6,0x32c70b6b3024b1d,0x201440ef,0xf213efced30000000,0x12864b553734a1ced2,0x32c70b6b3024b1d,0x201440ef,0xf213efced30000000,0x12864b553734a1ced2,0x32c70b6b3024b1d,0x201440ef,0xf213efced30000000,0x12864b553734a1ced2,0x32c70b6b3024b1d,0x201440ef,0xf213efced30000000,0x12864b553734a1ced2,0x3b758e16875c95639,0xfbf3b4c3b610144a3,0x3b48f21,0x1da277c5e8f768c000,0x3b758e16875c95639,0xfbf3b4c3b610144a3,0x3b48f21,0x1da277c5e8f768c000,0x3b758e16875c95639,0xfbf3b4c3b610144a3,0x3b48f21,0x1da277c5e8f768c000,0x3b758e16875c95639,0xfbf3b4c3b610144a3,0x3b48f21,0x1da277c5e8f768c000,0x76b85521a38906155,0x13734a1c76a1ee4857,0x1df17a3dda34a192d5,0x1da2,0x76b85521a38906155,0x13734a1c76a1ee4857,0x1df17a3dda34a192d5,0x1da2,0x76b85521a38906155,0x13734a1c76a1ee4857,0x1df17a3dda34a192d5,0x1da2,0x76b85521a38906155,0x13734a1c76a1ee4857,0x1df17a3dda34a192d5,0x1da2]
  | _ => []

def tab1 : Nat → List Nat
  | 0 => [0x1500000000000000,0xc1d2cc4014018c101,0x169b5ce564d2cc0b7f,0x216886de25585a564c,0x1500000000000000,0xc1d2cc4014018c101,0x169b5ce564d2cc0b7f,0x216886de25585a564c,0x1500000000000000,0xc1d2cc4014018c101,0x169b5ce564d2cc0b7f,0x216886de25585a564c,0x1500000000000000,0xc1d2cc4014018c101,0x169b5ce564d2cc0b7f,0x216886de25585a564c,0x58065040c018,0x10400640000000000,0x41a12e03cd005c066,0x77f1f3886c1e043cb,0x58065040c018,0x10400640000000000,0x41a12e03cd005c066,0x77f1f3886c1e043cb,0x58065040c018,0x10400640000000000,0x41a12e03cd005c066,0x77f1f3886c1e043cb,0x58065040c018,0x10400640000000000,0x41a12e03cd005c066,0x77f1f3886c1e043cb,0xb352cc8b81307cb34,0xb332e08c20,0xf363f50ee90000000,0x129b4ba93884a74ee7,0xb352cc8b81307cb34,0xb332e08c20,0xf363f50ee90000000,0x129b4ba93884a74ee7,0xb352cc8b81307cb34,0xb332e08c20,0xf363f50ee90000000,0x129b4ba93884a74ee7,0xb352cc8b81307cb34,0xb332e08c20,0xf363f50ee90000000,0x129b4ba93884a74ee7,0x1651593969d5ced650,0x1af0681564f5a7973c,0x680da52,0x1db77819ea476e4000,0x1651593969d5ced650,0x1af0681564f5a7973c,0x680da52,0x1db77819ea476e4000,0x1651593969d5ced650,0x1af0681564f5a7973c,0x680da52,0x1db77819ea476e4000,0x1651593969d5ced650,0x1af0681564f5a7973c,0x680da52,0x1db77819ea476e4000,0x216d85aa1b9895e16c,0x260c948616b86ea258,0x2922a7028d5947e56e,0x28d3,0x216d85aa1b9895e16c,0x260c948616b86ea258,0x2922a7028d5947e56e,0x28d3,0x216d85aa1b9895e16c,0x260c948616b86ea258,0x2922a7028d5947e56e,0x28d3,0x216d85aa1b9895e16c,0x260c948616b86ea258,0x2922a7028d5947e56e,0x28d3]
  | _ => []

def tab2 : Nat → List Nat
  | 0 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x178100000002f1cc65,0x21ff8a7400000016e3,0x0,0xcb400000000000000,0x5f400002ca4000,0x216100022ec0001645,0x0,0xc1600000000000000,0x16945cc80000000b78,0x86c224e0000000,0x0,0x0,0x0,0x0,0x0,0xab0524000,0x1b3500000000000000,0x25b399440000001a97,0x0,0xd0000198,0x6e100000000000,0x251500026a000019f9,0x0,0x1700fa,0x1a486b980000000000,0x95926020000000,0x0,0x0,0x0,0x0,0x0,0x45f13f4000,0x3ded019,0x2967a8140000000000,0x0,0x106800003c1000054c,0x3b74000,0x28c90002a540000000,0x0,0xfca000000010404ae,0xf2c,0xa4629b60000000,0x0,0x0,0x0,0x0,0x0,0x81322c4000,0x1ee900000004cbd3cd,0x1e4b,0x0,0x141c00007750000900,0x7ce00004a44000,0x1dad,0x0,0x137e00000001f10862,0x1dfc7a6800000012e0,0x0]
  | 1 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x178200000002f20c66,0x22008a7800000016e4,0x0,0x0,0x0,0x0,0x0,0x319c0000000000,0x17832ca0000,0x216000000008a7d644,0x0,0x2f240000000000,0x169300016e50000b77,0x86bc0008804000,0x0,0xac0528000,0x1b3600000000000000,0x25b499480000001a98,0x0,0x0,0x0,0x0,0x14b00000000000000,0xc0000000,0x1b370000000,0x25140000000994d9f8,0xad00000000000000,0x16c000,0x1a470001a990000000,0x958c00096d4000,0x0,0x46013f8000,0x3df101a,0x2968a8180000000000,0x0,0x0,0x0,0x0,0x4ff00000000000000,0x406c3c00000000,0x3b70000,0x28c80000000a81c000,0x46100000000000000,0x3df4000103c000,0xf2b,0xa45c000a5a4000,0x0,0x81422c8000,0x1eea00000004cc13ce,0x1e4c,0x0,0x0,0x0,0x0,0x8b300000000000000,0x4f3c7740000000,0x1eeb4a40000,0x1dac,0x81500000000000000,0x4cc40001f0c000,0x1dfb0001e4d00012df,0x0]
  | 2 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xcb500000000000000,0x5f440002ca8000,0x216200022ed0001646,0x0,0x32d80000000000,0x17d22f18000,0x21fe00000008bb96e2,0x0,0x0,0x0,0x0,0x0,0xc152cac0000000000,0x5cc56470000000,0x224d858c000,0x0,0xe0000199,0x6e140000000000,0x251600026a100019fa,0x19a00000000000000,0xaa0000000,0x1b860000000,0x25b200000009a89a96,0x0,0x0,0x0,0x0,0xf00000000000000,0xf9,0x6b959fb0000000,0x2601945c000,0x0,0x106900003c2000054d,0x3b78000,0x28ca0002a550000000,0x54e00000000000000,0x41a845e0000000,0x3de8000,0x29660000000a958000,0x0,0x0,0x0,0x0,0x3c300000000000000,0xfc93b7c00000004ad,0x0,0x29b5a32c000,0x0,0x141d00007760000901,0x7ce40004a48000,0x1dae,0x90200000000000000,0x50788120000000,0x1f3a4cb8000,0x1e4a,0x0,0x0,0x0,0x0,0x77700000000000000,0x137d4a4c0000000861,0x7a65daf0000000,0x0]
  | 3 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc1700000000000000,0x16955ccc0000000b79,0x86c624f0000000,0x0,0x30600000000000,0x178000017340000c64,0x8a700008940000,0x0,0xcb32de80000000000,0x5f3d6960000000,0x22eb86c8000,0x0,0x0,0x0,0x0,0x0,0x1740fb,0x1a496b9c0000000000,0x95966030000000,0xfc00000000000000,0x520000,0x1b340001ae80000000,0x99400009810000,0x5e00000000000000,0x197,0x6e0da4a0000000,0x269f9598000,0x0,0x0,0x0,0x0,0x0,0xfcb000000010444af,0xf2d,0xa4669b70000000,0x4b000000000000000,0x3f3000013f0000,0x1018,0xa810000a6e0000,0x41200000000000000,0x10673cb8000000054b,0x0,0x2a53a468000,0x0,0x0,0x0,0x0,0x0,0x137f00000001f14863,0x1dfd7a6c00000012e1,0x0,0x86400000000000000,0x4e0000022c0000,0x1ee80001e9c00013cc,0x0,0x7c600000000000000,0x141b4b8800000008ff,0x7cdddfe0000000,0x0,0x0,0x0,0x0,0x0]
  | 4 => [0x0,0x0,0x0,0x0,0x0,0x0,0x177d00000002f0cc61,0x21fb8a6400000016df,0x0,0xcb000000000000000,0x5f300002c94000,0x215d00022e80001641,0x0,0xc1200000000000000,0x16905cb80000000b74,0x86b224a0000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2f00c5e0000000,0x0,0x1b3900000000000000,0x25b799540000001a9b,0x2c8800032b4000,0x0,0x6e200000000000,0x251900026a400019fd,0xb71303c000,0x0,0x1a4c6ba80000000000,0x95a26060000000,0x0,0x0,0x0,0x0,0x5b7177a0000000,0x0,0x3dfd01d,0x296ba8240000000000,0x58f80005f24000,0x106c00000000000000,0x3b84000,0x28cd0002a580000000,0x168d5cac000,0xfce00000000000000,0xf30,0xa4729ba0000000,0x0,0x0,0x0,0x0,0x87e22960000000,0x0,0x1eed00000004ccd3d1,0x1e4f,0x85680008b94000,0x142000000000000000,0x7cf00004a54000,0x1db1,0x21a9891c000,0x138200000000000000,0x1e007a7800000012e4,0x0]
  | 5 => [0x0,0x0,0x177e00000002f10c62,0x21fc8a6800000016e0,0x0,0x0,0x0,0x0,0x0,0x318c0000000000,0x177f2c84000,0x215900000008a6d63d,0x0,0x2f140000000000,0x168c00016e10000b70,0x86a000087f4000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2f04c5f0000000,0x0,0x1b3a00000000000000,0x25b899580000001a9c,0x0,0x0,0x0,0x0,0x2c800000000c60,0x0,0x1b3b0000000,0x25180000000995d9fc,0xb6f0000bc2,0x0,0x1a4b0001a9d0000000,0x959c00096e4000,0x5b7577b0000000,0x0,0x3e0101e,0x296ca8280000000000,0x0,0x0,0x0,0x0,0x58f0000000177c,0x407c0000000000,0x3b80000,0x28cc0000000a82c000,0x168b00016de,0x3e040000000000,0xf2f,0xa46c000a5b4000,0x87e62970000000,0x0,0x1eee00000004cd13d2,0x1e50,0x0,0x0,0x0,0x0,0x85600000002298,0x4f4c0000000000,0x1eef4a50000,0x1db0,0x21a700021fa,0x4cd40000000000,0x1dff0001e5100012e3,0x0]
  | 6 => [0x0,0xcb100000000000000,0x5f340002c98000,0x215e00022e90001642,0x0,0x32c80000000000,0x17ce2efc000,0x21f700000008ba96db,0x0,0x0,0x0,0x0,0x0,0xc0e2c9c0000000000,0x5ca96430000000,0x2246857c000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2c8c00032b8000,0x0,0x6e240000000000,0x251a00026a500019fe,0x2ef80000000caf,0x0,0x1b8a0000000,0x25b600000009a99a9a,0x0,0x0,0x0,0x0,0x3034b24,0x0,0x6ba59ff0000000,0x2605946c000,0x58fc0005f28000,0x106d00000000000000,0x3b88000,0x28ce0002a590000000,0x5b6800000017cb,0x41b80000000000,0x3df8000,0x296a0000000a968000,0x0,0x0,0x0,0x0,0x5ca5640,0xfcd3b8c0000000000,0x0,0x29b9a33c000,0x856c0008b98000,0x142100000000000000,0x7cf40004a58000,0x1db2,0x87d800000022e7,0x50880000000000,0x1f3e4cc8000,0x1e4e,0x0,0x0,0x0,0x0,0x891615c,0x13814a5c0000000000,0x7a75db30000000,0x0]
  | 7 => [0x0,0xc1300000000000000,0x16915cbc0000000b75,0x86b624b0000000,0x0,0x30500000000000,0x177900017300000c5d,0x8a540008930000,0x0,0xcac2dd80000000000,0x5f216920000000,0x22e486b8000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb723040000,0x0,0x1a4d6bac0000000000,0x95a66070000000,0xc5c0000c11,0x0,0x1b380001aec0000000,0x99500009820000,0x32acb73,0x0,0x6e1da4e0000000,0x26a395a8000,0x0,0x0,0x0,0x0,0x168e5cb0000,0xfcf00000000000000,0xf31,0xa4769bb0000000,0x1778000172d,0x3f400000000000,0x101c,0xa820000a6f0000,0x5f1d68f,0x106b3cc80000000000,0x0,0x2a57a478000,0x0,0x0,0x0,0x0,0x21aa8920000,0x138300000000000000,0x1e017a7c00000012e5,0x0,0x22940002249,0x4e100000000000,0x1eec0001ea000013d0,0x0,0x8b8e1ab,0x141f4b980000000000,0x7cede020000000,0x0,0x0,0x0,0x0,0x0]
  | 8 => [0x0,0x0,0x0,0x0,0x0,0xa70514000,0x1b3100000000000000,0x25af99340000001a93,0x0,0x90000194,0x6e000000000000,0x2511000269c00019f5,0x0,0x1600f6,0x1a446b880000000000,0x95825fe0000000,0x0,0x0,0x0,0x0,0x2901420000000,0x0,0x178500000000000000,0x22038a8400000016e7,0x180000644000,0x0,0x5f500000000000,0x216500022f00001649,0x5503cc000,0x0,0x16985cd80000000000,0x86d22520000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6a41b2e0000000,0x4631404000,0x0,0x2b45af8c0000000000,0x67c80006df4000,0x3c50000550,0x0,0x2aa70002c320000000,0x1a416b7c000,0x10504b2,0x0,0xabdab940000000,0x0,0x0,0x0,0x0,0x96b264a0000000,0x81722d4000,0x20c700000000000000,0x2029,0x94380009a64000,0x7790000904,0x84580000000000,0x1f8b,0x255d97ec000,0x1f20866,0x1fda81e00000000000,0x0]
  | 9 => [0x0,0xa80518000,0x1b3200000000000000,0x25b099380000001a94,0x0,0x0,0x0,0x0,0x14700000000000000,0x50000000,0x1b330000000,0x250d0000000993d9f1,0xa900000000000000,0x150000,0x1a400001a950000000,0x957000096c4000,0x2941430000000,0x0,0x178600000000000000,0x22048a8800000016e8,0x0,0x0,0x0,0x0,0x100000000144,0x0,0x17870000000,0x216400000008a8d648,0x5300000a6,0x0,0x169700016e90000000,0x86cc0008814000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6a45b2f0000000,0x4641408000,0x0,0x2b46af900000000000,0x0,0x0,0x0,0x0,0x50367c00000001b30,0x3c40000000,0x0,0x2aa60000000af94000,0x4650001a3f0001a92,0x104c000,0x0,0xabd4000ad1c000,0x96b664b0000000,0x81822d8000,0x20c800000000000000,0x202a,0x0,0x0,0x0,0x0,0x8b79430000000264c,0x7780000000,0x20c90000000,0x1f8a,0x819000255b00025ae,0x1f1c000,0x1fd9000202b0000000,0x0]
  | 10 => [0x0,0xa0000195,0x6e040000000000,0x2512000269d00019f6,0x19600000000000000,0xa30000000,0x1b820000000,0x25ab00000009a79a8f,0x0,0x0,0x0,0x0,0xb00000000000000,0xf2,0x6b799f70000000,0x25fa944c000,0x1c0000648000,0x0,0x5f540000000000,0x216600022f1000164a,0x2880000000193,0x0,0x17d60000000,0x220200000008bc96e6,0x0,0x0,0x0,0x0,0x3c4008,0x0,0x5cd564b0000000,0x2251859c000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x67cc0006df8000,0x3c60000551,0x0,0x2aa80002c330000000,0x5526a380000001b7f,0x4620000000,0x0,0x2b440000000b0d0000,0x0,0x0,0x0,0x0,0x3c700000006b759f4,0x4b1,0x0,0x2b93aaa4000,0x943c0009a68000,0x77a0000905,0x845c0000000000,0x1f8c,0x90696a8000000269b,0x8160000000,0x21180000000,0x2028,0x0,0x0,0x0,0x0,0x77b000000097e6510,0x865,0x81ddf8d0000000,0x0]
  | 11 => [0x0,0x1640f7,0x1a456b8c0000000000,0x95865ff0000000,0xf800000000000000,0x504000,0x1b2d0001ae40000000,0x99240009800000,0x5a00000000000000,0x190,0x6df1a460000000,0x26989588000,0x0,0x0,0x0,0x0,0x5603d0000,0x0,0x16995cdc0000000000,0x86d62530000000,0x14000000f5,0x0,0x178400017380000000,0x8a800008950000,0x63c057,0x0,0x5f4d69a0000000,0x22ef86d8000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a426b80000,0x10544b3,0x0,0xabdeb950000000,0x4b40001b2c0001ae1,0x1400000,0x0,0xaf88000ae58000,0x41600000006deda43,0x54f,0x0,0x2c31abe0000,0x0,0x0,0x0,0x0,0x255e97f0000,0x1f24867,0x1fdb81e40000000000,0x0,0x868000264800025fd,0x22d0000,0x20c6000207a0000000,0x0,0x7ca00000009a5e55f,0x903,0x8455fdc0000000,0x0,0x0,0x0,0x0,0x0]
  | 12 => [0x0,0x0,0x0,0x0,0x0,0x45b13e4000,0x3ddd015,0x2963a8040000000000,0x0,0x106400003bd0000548,0x3b64000,0x28c50002a500000000,0x0,0xfc6000000010304aa,0xf28,0xa4529b20000000,0x0,0x0,0x0,0x0,0x11604f60000000,0x0,0x2f2cc69,0x23dd91ec0000000000,0xee80001514000,0xcb800000000000000,0x2cb4000,0x233f00024ca0000000,0x409129c000,0xc1a00000000000000,0xb7c,0x8e3a42c0000000,0x0,0x0,0x0,0x0,0x3dd10120000000,0xaf0534000,0x0,0x2791a0bc0000000000,0x3b580004184000,0x11000019c,0x0,0x26f3000287e0000000,0xf253f0c000,0x1800fe,0x0,0x9d0a7e00000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa5829fe0000000,0x9f12a3c000,0x54355ab,0x0,0xa308000a934000,0x15fa00009530000ade,0x51bc000,0x0,0x2911a6bc000,0x155c00000002688a40,0x14be,0x0]
  | 13 => [0x0,0x45c13e8000,0x3de1016,0x2964a8080000000000,0x0,0x0,0x0,0x0,0x4fb00000000000000,0x405c3b90000000,0x3b54000,0x28c10000000a80c000,0x45d00000000000000,0x3de40001020000,0xf24,0xa440000a594000,0x11644f70000000,0x0,0x2f30c6a,0x23de91f00000000000,0x0,0x0,0x0,0x0,0xee000000004f8,0x31ac0000000000,0x2cb0000,0x233e000000091f4000,0x407000045a,0x2f340000000000,0xb7b,0x8e340008f7c000,0x3dd50130000000,0xb00538000,0x0,0x2792a0c00000000000,0x0,0x0,0x0,0x0,0x14f3b500000001014,0x100000000,0x0,0x26f20000000a0c4000,0xb10000f230000f76,0x17c000,0x0,0x9d040009e4c000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa5869ff0000000,0x9f22a40000,0x54395ac,0x0,0x0,0x0,0x0,0x0,0xa91a3000000002a00,0x56b49520000000,0x51b8000,0x0,0x9f3000290f0002962,0x543c0002684000,0x14bd,0x0]
  | 14 => [0x0,0x106500003be0000549,0x3b68000,0x28c60002a510000000,0x54a00000000000000,0x41984570000000,0x3dcc000,0x295f0000000a948000,0x0,0x0,0x0,0x0,0x3bf00000000000000,0xfc23b6c00000004a6,0x0,0x29aea31c000,0xeec0001518000,0xcb900000000000000,0x2cb8000,0x234000024cb0000000,0x11580000000547,0x32e80000000000,0x2f28000,0x23dc00000009330000,0x0,0x0,0x0,0x0,0x12943bc,0xc192cbc0000000000,0x0,0x242b8d04000,0x3b5c0004188000,0x12000019d,0x0,0x26f4000287f0000000,0x19e3dc80000001063,0xae0000000,0x0,0x27900000000a200000,0x0,0x0,0x0,0x0,0x1300000003f04ed8,0xfd,0x0,0x27df9bd4000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa30c000a938000,0x15fb00009540000adf,0x51c0000,0x0,0xae0a5780000002a4f,0x57f09f00000000,0x5430000,0x0,0x0,0x0,0x0,0x0,0x9550000000a6b68c4,0x155b51c40000000a3f,0x0,0x0]
  | 15 => [0x0,0xfc7000000010344ab,0xf29,0xa4569b30000000,0x4ac00000000000000,0x3f2000013d4000,0x1011,0xa7f4000a6d0000,0x40e00000000000000,0x10603ca80000000544,0x0,0x2a4ca458000,0x0,0x0,0x0,0x0,0x40a12a0000,0xc1b00000000000000,0xb7d,0x8e3e42d0000000,0x4f400004a9,0x30700000000000,0xc68,0x91e800090b8000,0x150c40b,0xcb72df80000000000,0x0,0x24c98e40000,0x0,0x0,0x0,0x0,0xf263f10000,0x1840ff,0x0,0x9d0e7e10000000,0x10000010100000fc5,0x530000,0x0,0xa0b80009f88000,0x620000000417cf27,0x19b,0x0,0x287d9d10000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2912a6c0000,0x155d0000000268ca41,0x14bf,0x0,0xa4200029fc00029b1,0x55780002a38000,0x15aa,0x0,0x9a40000000a92e913,0x15f953000000000add,0x0,0x0,0x0,0x0,0x0,0x0]
  | 16 => [0x0,0x0,0x0,0x0,0x0,0x80f22b4000,0x1ee500000004cad3c9,0x1e47,0x0,0x1418000077100008fc,0x7cd00004a34000,0x1da9,0x0,0x137a00000001f0085e,0x1df87a5800000012dc,0x0,0x0,0x0,0x0,0x0,0x20308aa0000000,0x0,0x195f00000003694e43,0x18c1,0x1db800023e4000,0xe9200000000000000,0x66b8000341c000,0x1823,0x7bd216c000,0xdf400000000000000,0x187264400000000d56,0x0,0x0,0x0,0x0,0x0,0x4ca13c60000000,0x2890c9c000,0x1d1300000000000000,0x1c75,0x4a280005054000,0x1eb0000376,0x75880000000000,0x1bd7,0x12d94ddc000,0x8e82d8,0x1c2673100000000000,0x0,0x0,0x0,0x0,0x0,0x7911ee20000000,0x63d1b6c000,0x45651f7,0x0,0x76980007cc4000,0x1246000059f000072a,0x42ec000,0x0,0x1df57a4c000,0x11a8000000017b868c,0x110a,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 17 => [0x0,0x81022b8000,0x1ee600000004cb13ca,0x1e48,0x0,0x0,0x0,0x0,0x8af00000000000000,0x4f2c76d0000000,0x1ee74a24000,0x1da5,0x81100000000000000,0x4cb40001ef0000,0x1df40001e4900012d8,0x0,0x20348ab0000000,0x0,0x196000000003698e44,0x18c2,0x0,0x0,0x0,0x0,0x1db000000008ac,0x39140000000000,0x19613418000,0x1822,0x7bb000080e,0x369c0000000000,0x187100018c30000d55,0x0,0x4ca53c70000000,0x28a0ca0000,0x1d1400000000000000,0x1c76,0x0,0x0,0x0,0x0,0x3294a2000000013c8,0x1ea0000000,0x1d150000000,0x1bd6,0x28b00012d7000132a,0x8e4000,0x1c250001c770000000,0x0,0x7915ee30000000,0x63e1b70000,0x45691f8,0x0,0x0,0x0,0x0,0x0,0x6dd76900000001ee4,0x47e459e0000000,0x42e8000,0x0,0x63f0001df30001e46,0x456c00017b4000,0x1109,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 18 => [0x0,0x1419000077200008fd,0x7cd40004a38000,0x1daa,0x8fe00000000000000,0x506880b0000000,0x1f364c9c000,0x1e43,0x0,0x0,0x0,0x0,0x77300000000000000,0x13764a3c000000085a,0x7a49dab0000000,0x0,0x1dbc00023e8000,0xe9300000000000000,0x66bc0003420000,0x1824,0x202800000008fb,0x3a500000000000,0x19b03690000,0x18c0,0x0,0x0,0x0,0x0,0x2164770,0xdf334240000000000,0x643d8250000000,0x0,0x4a2c0005058000,0x1ec0000377,0x758c0000000000,0x1bd8,0x3784c980000001417,0x2880000000,0x1d640000000,0x1c74,0x0,0x0,0x0,0x0,0x1ed00000004dd528c,0x2d7,0x730dbd90000000,0x0,0x769c0007cc8000,0x124700005a0000072b,0x42f0000,0x0,0x72c79080000001f33,0x492063c0000000,0x4560000,0x0,0x0,0x0,0x0,0x0,0x5a100000007a45da8,0x11a742f4000000068b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 19 => [0x0,0x137b00000001f0485f,0x1df97a5c00000012dd,0x0,0x86000000000000000,0x4df000022a4000,0x1ee10001e9800013c5,0x0,0x7c200000000000000,0x14144b7800000008f8,0x7cc1dfa0000000,0x0,0x0,0x0,0x0,0x0,0x7be2170000,0xdf500000000000000,0x187364440000000d57,0x0,0x8a8000085d,0x37d80000000000,0x195e00019120000e42,0x0,0x23dc7bf,0xe9135600000000000,0x66b58740000000,0x0,0x0,0x0,0x0,0x0,0x12da4de0000,0x8ec2d9,0x1c2773140000000000,0x0,0x2da00013c40001379,0xc98000,0x1d120001cc60000000,0x0,0x23c0000000504d2db,0x375,0x7585c280000000,0x0,0x0,0x0,0x0,0x0,0x1df67a50000,0x11a9000000017bc68d,0x110b,0x0,0x68e0001ee00001e95,0x46a80001b68000,0x11f6,0x0,0x5f000000007cbddf7,0x124544300000000729,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | _ => []

def tab3 : Nat → List Nat
  | 0 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x55e000000004301aa,0x874244800000004c0,0x0,0x15b00000000000000,0x143c00001b8000,0x7d600008c30000422,0x0,0xbd00000000000000,0x3d311c4000000001f,0x1e1c8250000000,0x0,0x0,0x0,0x0,0x0,0xc283318000,0x107a00000000000000,0x139050b80000000fdc,0x0,0xb8a0000c77,0x40ac0000000000,0x12f200013df0000f3e,0x0,0x2cecbd9,0xeef3e340000000000,0x4a8d3410000000,0x0,0x0,0x0,0x0,0x0,0x17445f88000,0x6be1b96,0x1eac7d280000000000,0x0,0x1b4700016a60001793,0x6968000,0x1e0e0001efb0000000,0x0,0x1aa90000000595d6f5,0x1a0b,0x76fde5d0000000,0x0,0x0,0x0,0x0,0x0,0x22608bf8000,0x2a66000000098526b2,0x29c8,0x0,0x266300021c200022af,0xa85c00095d8000,0x292a,0x0,0x25c5000000085ce211,0x28dba5e40000002527,0x0]
  | 1 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x511000000002fc15d,0x82723140000000473,0x0,0x0,0x0,0x0,0x0,0x5700000000000,0x51001b4000,0x7d500000002310421,0x0,0x2f80000000000,0x3d20000472000001e,0x1e180002098000,0x0,0xbdb31e4000,0x102d00000000000000,0x13434f840000000f8f,0x0,0x0,0x0,0x0,0xc7800000000000000,0xb890000000,0x102c0000000,0x12f100000004f80f3d,0xbda00000000000000,0x2ce8000,0xeee0000f8e0000000,0x4a880004d08000,0x0,0x16f75e54000,0x6aadb49,0x1e5f7bf40000000000,0x0,0x0,0x0,0x0,0x179400000000000000,0x6d216a50000000,0x6964000,0x1e0d00000007bf0000,0x16f600000000000000,0x6aa80005958000,0x1a0a,0x76f80007978000,0x0,0x22138ac4000,0x2a190000000971e665,0x297b,0x0,0x0,0x0,0x0,0x22b000000000000000,0x99921c10000000,0x2a1895d4000,0x2929,0x221200000000000000,0x971800085c8000,0x28da000297a0002526,0x0]
  | 2 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ac00000000000000,0x15800000084000,0x789000091400003d5,0x0,0x6ac0000000000,0x55f042c000,0x8730000000244c4bf,0x0,0x0,0x0,0x0,0x0,0xbc00800000000000,0x11c03d40000000,0x8241e20000,0x0,0xb3d0000cc8,0x41f00000000000,0x12a500014300000ef1,0xcc700000000000000,0xc270000000,0x107b0000000,0x138f000000050bcfdb,0x0,0x0,0x0,0x0,0xb3c00000000000000,0xbd8,0x3e30ef00000000,0x13404a90000,0x0,0x1b98000165900017e4,0x6834000,0x1dc10001f4c0000000,0x17e300000000000000,0x6e5d7430000000,0x6bdc000,0x1eab00000007d2c000,0x0,0x0,0x0,0x0,0x165800000000000000,0x1aa8683000000016f4,0x0,0x1e5c7700000,0x0,0x26b400021750002300,0xa9a000094a4000,0x28dd,0x22ff00000000000000,0x9ace25f0000000,0x2a67984c000,0x29c7,0x0,0x0,0x0,0x0,0x217400000000000000,0x25c494a00000002210,0xa5e28dc0000000,0x0]
  | 3 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10e00000000000000,0x42413080000000070,0x1f608760000000,0x0,0x4340000000000,0x55d00004c100001a9,0x244400021d4000,0x0,0x15a01bc0000000000,0x14384230000000,0x8c21f5c000,0x0,0x0,0x0,0x0,0x0,0x2e30c2a,0xf403f780000000000,0x4bd13920000000,0xc2900000000000000,0x3314000,0x10790000fdd0000000,0x50b40004e44000,0xb8b00000000000000,0xc76,0x40a8f3f0000000,0x13de4bcc000,0x0,0x0,0x0,0x0,0x0,0x1afa00000005aa1746,0x1a5c,0x7841eae0000000,0x174500000000000000,0x6be40005f84000,0x1b95,0x7d240007ab4000,0x16a700000000000000,0x1b46696c0000001792,0x0,0x1efa783c000,0x0,0x0,0x0,0x0,0x0,0x261600000008712262,0x292ca7280000002578,0x0,0x226100000000000000,0x98540008bf4000,0x2a6500029c900026b1,0x0,0x21c300000000000000,0x266295dc00000022ae,0xa85a92b0000000,0x0,0x0,0x0,0x0,0x0]
  | 4 => [0x0,0x0,0x0,0x0,0x0,0x0,0x55a000000004201a6,0x870243800000004bc,0x0,0x15700000000000000,0x142c00001a8000,0x7d200008bf000041e,0x0,0xb900000000000000,0x3cf11b4000000001b,0x1e0c8210000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x30b4ccb0000000,0x0,0xccc00000000000000,0xe083a980000000c2e,0x2e3c00031f0000,0x0,0x31f40000000000,0xd6a0000e570000b90,0xb402f78000,0x0,0xb412f7c0000000000,0x346cdb90000000,0x0,0x0,0x0,0x0,0x5d257e70000000,0x0,0x5d297e8,0x192467080000000000,0x5aac0005e60000,0x179900000000000000,0x5ab0000,0x188600019730000000,0x165c5be8000,0x16fb00000000000000,0x165d,0x60dd8d50000000,0x0,0x0,0x0,0x0,0x89963030000000,0x0,0x24de0000000899a304,0x2440,0x871c0008ad0000,0x22b500000000000000,0x923c0008720000,0x23a2,0x21788858000,0x221700000000000000,0x23538fc40000002179,0x0]
  | 5 => [0x0,0x0,0x50d000000002ec159,0x8232304000000046f,0x0,0x0,0x0,0x0,0x0,0x5600000000000,0x50c01a4000,0x7d10000000230041d,0x0,0x2e80000000000,0x3ce000046e000001a,0x1e080002088000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2f84c7f0000000,0x0,0xc8100000000000000,0xdbd396c0000000be3,0x0,0x0,0x0,0x0,0x2e340000000c7e,0x0,0xc800000000,0xd6800000003968b8e,0xb3e0000be0,0x0,0xb3f0000be20000000,0x346400036f0000,0x5bf579b0000000,0x0,0x5bfd79d,0x18d965dc0000000000,0x0,0x0,0x0,0x0,0x5aa4000000179a,0x5e700000000000,0x5aa8000,0x1884000000065d8000,0x165a00016fc,0x5bf80000000000,0x165b,0x60d40006360000,0x88662b70000000,0x0,0x24930000000886e2b9,0x23f5,0x0,0x0,0x0,0x0,0x871400000022b6,0x8ae00000000000,0x24928718000,0x23a0,0x21760002218,0x88680000000000,0x235100023f40002177,0x0]
  | 6 => [0x0,0x1a800000000000000,0x15700000074000,0x785000091000003d1,0x0,0x69c0000000000,0x55b041c000,0x86f0000000243c4bb,0x0,0x0,0x0,0x0,0x0,0xb800700000000000,0x11b03d00000000,0x8201e10000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2d0c0003338000,0x0,0x33400000000000,0xd1f0000eaa0000b45,0x30ac0000000ccd,0x0,0xccf0000000,0xe0600000003aa4c2c,0x0,0x0,0x0,0x0,0x2f70b42,0x0,0x2f74b440000000,0xdb73478000,0x597c0005fa8000,0x17ec00000000000000,0x5984000,0x183b00019c60000000,0x5d1c00000017e9,0x5fac0000000000,0x5d20000,0x192200000006714000,0x0,0x0,0x0,0x0,0x5be165e,0x16f959800000000000,0x0,0x18d360e8000,0x85ec0008c18000,0x230800000000000000,0x938800085f4000,0x2357,0x898c0000002305,0x8c1c0000000000,0x24e18990000,0x243e,0x0,0x0,0x0,0x0,0x885217a,0x221585f00000000000,0x8fbe3560000000,0x0]
  | 7 => [0x0,0x10a00000000000000,0x42012f8000000006c,0x1f508720000000,0x0,0x4240000000000,0x55900004bd00001a5,0x243400021c4000,0x0,0x15601ac0000000000,0x142841f0000000,0x8be1f4c000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb9230c0000,0x0,0xb9430c80000000000,0x35b8e0c0000000,0xcc90000c2f,0x0,0xcca0000c310000000,0x3a90000382c000,0x31e8b91,0x0,0x31ecb930000000,0xe5535b4000,0x0,0x0,0x0,0x0,0x16ae5d30000,0x174e00000000000000,0x16b0,0x62299280000000,0x17e5000174b,0x5d340000000000,0x17e6,0x6700000649c000,0x5e596ad,0x17975abc0000000000,0x0,0x19716224000,0x0,0x0,0x0,0x0,0x21ca89a0000,0x226a00000000000000,0x23a6911000000021cc,0x0,0x23010002267,0x89a40000000000,0x24dc00024430002302,0x0,0x8aca1c9,0x22b3872c0000000000,0x92363a50000000,0x0,0x0,0x0,0x0,0x0]
  | 8 => [0x0,0x0,0x0,0x0,0x0,0xc243308000,0x107600000000000000,0x138c50a80000000fd8,0x0,0xb860000c73,0x409c0000000000,0x12ee00013db0000f3a,0x0,0x2cdcbd5,0xeeb3e240000000000,0x4a7d33d0000000,0x0,0x0,0x0,0x0,0x4441af0000000,0x0,0x1b000000000000000,0x2ec0e280000000112,0x1cc0000580000,0x0,0x5840000000000,0x24e000033b0000074,0x240308000,0x0,0x25030c0000000000,0x7fc29d0000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6bf5b9b0000000,0x1afe6e70000,0x0,0x1cd875d80000000000,0x697c0006d30000,0x1a600001b4d,0x0,0x1c3a0001d270000000,0x1a106ab8000,0x6845aaf,0x0,0x6fadc890000000,0x0,0x0,0x0,0x0,0x98666b70000000,0x261a9ae0000,0x289200000000000000,0x27f4,0x95ec00099a0000,0x257c0002669,0xa10c0000000000,0x2756,0x252c9728000,0x94b65cb,0x27079e940000000000,0x0]
  | 9 => [0x0,0xbd731d4000,0x102900000000000000,0x133f4f740000000f8b,0x0,0x0,0x0,0x0,0xc7400000000000000,0xb850000000,0x10280000000,0x12ed00000004f70f39,0xbd600000000000000,0x2cd8000,0xeea0000f8a0000000,0x4a780004cf8000,0x3141630000000,0x0,0x16500000000000000,0x2a10cfc00000000c7,0x0,0x0,0x0,0x0,0x1c40000000162,0x0,0x1640000000,0x24c00000000cf8072,0x2200000c4,0x0,0x2300000c60000000,0x7f40000a80000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6ac5b4f0000000,0x1ab36d44000,0x0,0x1c8d74ac0000000000,0x0,0x0,0x0,0x0,0x1b5069740000001b4e,0x1a5e0000000,0x0,0x1c38000000074a8000,0x1ab20001a0e0001ab0,0x683c000,0x0,0x6fa40007230000,0x973666b0000000,0x25cf99b4000,0x284700000000000000,0x27a9,0x0,0x0,0x0,0x0,0x266c95e4000000266a,0x257a0000000,0x28460000000,0x2754,0x25ce000252a00025cc,0x94ac000,0x270500027a80000000,0x0]
  | 10 => [0x0,0xb390000cc4,0x41e00000000000,0x12a1000142c0000eed,0xcc300000000000000,0xc230000000,0x10770000000,0x138b000000050acfd7,0x0,0x0,0x0,0x0,0xb3800000000000000,0xbd4,0x3e20eec0000000,0x133c4a80000,0x9c00006c8000,0x0,0x6d00000000000,0x203000038e0000029,0x43c00000001b1,0x0,0x1b30000000,0x2ea00000000e34110,0x0,0x0,0x0,0x0,0x300026,0x0,0x3040280000000,0x29b0808000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x684c0006e78000,0x1a150001ba0,0x0,0x1bef0001d7a0000000,0x1b9f6bec0000001b9d,0x1afc0000000,0x0,0x1cd6000000075e4000,0x0,0x0,0x0,0x0,0x1a1400000006ab1a12,0x1aad,0x0,0x1c876fb8000,0x94bc0009ae8000,0x253100026bc,0xa2580000000000,0x270b,0x26bb985c00000026b9,0x26180000000,0x28950000000,0x27f2,0x0,0x0,0x0,0x0,0x25300000000972252e,0x25c9,0x9e8e70a0000000,0x0]
  | 11 => [0x0,0x2e20c26,0xf3c3f680000000000,0x4bc138e0000000,0xc2500000000000000,0x3304000,0x10750000fd90000000,0x50a40004e34000,0xb8700000000000000,0xc72,0x4098f3b0000000,0x13da4bbc000,0x0,0x0,0x0,0x0,0x760450000,0x0,0x7804580000000000,0x9482f00000000,0x1ad0000113,0x0,0x1ae00001150000000,0xe200000bbc000,0x578075,0x0,0x57c0770000000,0x3390944000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a626c00000,0x6991b02,0x0,0x70f9cdc0000000,0x1b010001b990001aff,0x6e68000,0x0,0x75d0000736c000,0x1a6300000006d29a61,0x1b4b,0x0,0x1d2570f4000,0x0,0x0,0x0,0x0,0x257e9870000,0x960261e,0x275a9fe00000000000,0x0,0x261d00026b5000261b,0x9ad8000,0x289000027f70000000,0x0,0x257f0000000999a57d,0x2667,0xa1067590000000,0x0,0x0,0x0,0x0,0x0]
  | 12 => [0x0,0x0,0x0,0x0,0x0,0x17405f78000,0x6bd1b92,0x1ea87d180000000000,0x0,0x1b4300016a2000178f,0x6958000,0x1e0a0001ef70000000,0x0,0x1aa50000000594d6f1,0x1a07,0x76ede590000000,0x0,0x0,0x0,0x0,0x13145630000000,0x0,0x1318564,0x6a01cf80000000000,0x109c0001450000,0x51500000000000000,0x10a0000,0x60200006ef0000000,0x3d811d8000,0x47700000000000000,0x3d9,0x16cc6510000000,0x0,0x0,0x0,0x0,0x3f8507f0000000,0xfe24200000,0x0,0x11bc49680000000000,0x3d0c00040c0000,0xf440001031,0x0,0x111e000120b0000000,0xef43e48000,0x3bd4f93,0x0,0x433d16d0000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa736a6b0000000,0x29cea9b0000,0xaea2c46,0x0,0xa4bc000a870000,0x2bf700029300002a1d,0xac28000,0x0,0x28e0a5f8000,0x2b590000000a38697f,0x2abb,0x0]
  | 13 => [0x0,0x16f35e44000,0x6a9db45,0x1e5b7be40000000000,0x0,0x0,0x0,0x0,0x179000000000000000,0x6d116a10000000,0x6954000,0x1e0900000007be0000,0x16f200000000000000,0x6a980005948000,0x1a06,0x76e80007968000,0x11e45170000000,0x0,0x11ec519,0x6551bcc0000000000,0x0,0x0,0x0,0x0,0x10940000000516,0x14600000000000,0x1098000,0x60000000001bc8000,0x3d60000478,0x11e80000000000,0x3d7,0x16c40001950000,0x3e550330000000,0xf9740d4000,0x0,0x1171483c0000000000,0x0,0x0,0x0,0x0,0x10343d040000001032,0xf420000000,0x0,0x111c00000004838000,0xf960000ef20000f94,0x3bcc000,0x0,0x433400045c0000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa606a1f0000000,0x2983a884000,0xad76bfb,0x0,0x0,0x0,0x0,0x0,0x2a20a4b40000002a1e,0xafea92e0000000,0xac20000,0x0,0x298200028de0002980,0xad70000a37c000,0x2ab9,0x0]
  | 14 => [0x0,0x1b94000165500017e0,0x6824000,0x1dbd0001f480000000,0x17df00000000000000,0x6e4d73f0000000,0x6bcc000,0x1ea700000007d1c000,0x0,0x0,0x0,0x0,0x165400000000000000,0x1aa4682000000016f0,0x0,0x1e5876f0000,0xf6c0001598000,0x56800000000000000,0xf74000,0x5b700007420000000,0x130c0000000565,0x159c0000000000,0x1310000,0x69e00000001d04000,0x0,0x0,0x0,0x0,0x11d03da,0x4750f700000000000,0x0,0x64f16d8000,0x3bdc0004208000,0xef90001084,0x0,0x10d3000125e0000000,0x10833f7c0000001081,0xfe00000000,0x0,0x11ba00000004974000,0x0,0x0,0x0,0x0,0xef800000003e40ef6,0xf91,0x0,0x116b4348000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa38c000a9b8000,0x2c4a00028e50002a70,0xaafc000,0x0,0x2a6fa72c0000002a6d,0xb1269cc0000000,0xae98000,0x0,0x0,0x0,0x0,0x0,0x28e40000000a5f28e2,0x2b57aaf8000000297d,0x0,0x0]
  | 15 => [0x0,0x1af600000005a91742,0x1a58,0x7831eaa0000000,0x174100000000000000,0x6bd40005f74000,0x1b91,0x7d140007aa4000,0x16a300000000000000,0x1b42695c000000178e,0x0,0x1ef6782c000,0x0,0x0,0x0,0x0,0x42a1320000,0x4ca00000000000000,0x42c,0x18186a40000000,0x56100004c7,0x13240000000000,0x562,0x1cf00001a8c000,0x1448429,0x51310ac0000000000,0x0,0x6ed1814000,0x0,0x0,0x0,0x0,0xf463f90000,0x3d20fe6,0x0,0x44891c00000000,0xfe5000107d0000fe3,0x41f8000,0x0,0x496000046fc000,0xf47000000040b8f45,0x102f,0x0,0x12094484000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2932a740000,0x2bac0000000a4d29d2,0x2b0e,0x0,0x29d10002a6900029cf,0xaeac000a9a8000,0x2c44,0x0,0x29330000000a86a931,0x2bf5ac340000002a1b,0x0,0x0,0x0,0x0,0x0,0x0]
  | 16 => [0x0,0x0,0x0,0x0,0x0,0x225c8be8000,0x2a62000000098426ae,0x29c4,0x0,0x265f00021be00022ab,0xa84c00095c8000,0x2926,0x0,0x25c1000000085be20d,0x28d7a5d40000002523,0x0,0x0,0x0,0x0,0x0,0x21e49170000000,0x0,0xaf2000000021e8918,0xa54,0x1f6c0002320000,0x8c900000000000000,0x2a8c0001f70000,0x9b6,0x78c20a8000,0x82b00000000000000,0x9672814000000078d,0x0,0x0,0x0,0x0,0x0,0x4e554330000000,0x139650d0000,0x160e00000000000000,0x1570,0x4bdc0004f90000,0x12f800013e5,0x56fc0000000000,0x14d2,0x12a84d18000,0x4aa5347,0x148354840000000000,0x0,0x0,0x0,0x0,0x0,0x7ac5f4f0000000,0x1eb27d40000,0x823212a,0x0,0x784c0007c00000,0x20db0001e140001f01,0x7fb8000,0x0,0x1dc47988000,0x203d00000007715e63,0x1f9f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 17 => [0x0,0x220f8ab4000,0x2a150000000970e661,0x2977,0x0,0x0,0x0,0x0,0x22ac00000000000000,0x99821bd0000000,0x2a1495c4000,0x2925,0x220e00000000000000,0x970800085b8000,0x28d600029760002522,0x0,0x20b48cb0000000,0x0,0xaa7000000020bc8cd,0xa09,0x0,0x0,0x0,0x0,0x1f6400000008ca,0x23300000000000,0xaa61f68000,0x9b4,0x78a000082c,0x20b80000000000,0x9650000a08000078b,0x0,0x4d253e70000000,0x134b4fa4000,0x15c300000000000000,0x1525,0x0,0x0,0x0,0x0,0x13e84bd400000013e6,0x12f60000000,0x15c20000000,0x14d0,0x134a00012a60001348,0x4a9c000,0x148100015240000000,0x0,0x7995f030000000,0x1e677c14000,0x81060df,0x0,0x0,0x0,0x0,0x0,0x1f0478440000001f02,0x8379e120000000,0x7fb0000,0x0,0x1e660001dc20001e64,0x8100000770c000,0x1f9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 18 => [0x0,0x26b0000217100022fc,0xa9900009494000,0x28d9,0x22fb00000000000000,0x9abe25b0000000,0x2a63983c000,0x29c3,0x0,0x0,0x0,0x0,0x217000000000000000,0x25c09490000000220c,0xa5d28d80000000,0x0,0x1e3c0002468000,0x91c00000000000000,0x2bd80001e44000,0x96b,0x21dc0000000919,0x246c0000000000,0xaf521e0000,0xa52,0x0,0x0,0x0,0x0,0x20a078e,0x8291e400000000000,0x280c96a0000000,0x0,0x4aac00050d8000,0x12ad0001438,0x58480000000000,0x1487,0x14374e4c0000001435,0x13940000000,0x16110000000,0x156e,0x0,0x0,0x0,0x0,0x12ac00000004d112aa,0x1345,0x547d4860000000,0x0,0x771c0007d48000,0x212e0001dc90001f54,0x7e8c000,0x0,0x1f537abc0000001f51,0x84b5eb00000000,0x8228000,0x0,0x0,0x0,0x0,0x0,0x1dc800000007981dc6,0x203b7e880000001e61,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 19 => [0x0,0x26120000000870225e,0x2928a7180000002574,0x0,0x225d00000000000000,0x98440008be4000,0x2a6100029c500026ad,0x0,0x21bf00000000000000,0x265e95cc00000022aa,0xa84a9270000000,0x0,0x0,0x0,0x0,0x0,0x7de21f0000,0x87e00000000000000,0x9ba296000000007e0,0x0,0x915000087b,0x21f40000000000,0xaf00000a570000916,0x0,0x23187dd,0x8c71f7c0000000000,0x2a849b90000000,0x0,0x0,0x0,0x0,0x0,0x12fa4e60000,0x4bf139a,0x14d655d00000000000,0x0,0x139900014310001397,0x50c8000,0x160c00015730000000,0x0,0x12fb00000004f892f9,0x13e3,0x56f54d50000000,0x0,0x0,0x0,0x0,0x0,0x1e167ad0000,0x209000000007861eb6,0x1ff2,0x0,0x1eb50001f4d0001eb3,0x823c0007d38000,0x2128,0x0,0x1e1700000007bf9e15,0x20d97fc40000001eff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | _ => []

def tab4 : Nat → List Nat
  | 0 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xca05a0000,0x578000000004981c4,0x88e24b000000004da,0x0,0x175000002c0000168,0x14a40000220000,0x7f000008dd000043c,0x0,0xd7000000000b00ca,0x3ed122c0000000039,0x1e8483f0000000,0x0,0x0,0x0,0x0,0x0,0xd705d4000,0x109400000002f98c84,0x13aa51200000000ff6,0x0,0xc84000003900001c4,0x41140002d20000,0x130c00013f90000f58,0x0,0xbe600000000220126,0xf093e9c0000000b48,0x4af535b0000000,0x0,0x0,0x0,0x0,0x0,0x48b14a4000,0x17a000000003e9d045,0x1ec67d900000001702,0x0,0x109400003ed0000578,0x5e800003c24000,0x1e280001f150001664,0x0,0xff6000000010f04da,0x16645c080000000f58,0x7765e770000000,0x0,0x0,0x0,0x0,0x0,0x83f2374000,0x1f1500000004d6d3f9,0x221e8af00000001e77,0x0,0x144800007a1000092c,0x7d900004af4000,0x218000022bc0001dd9,0x0,0x13aa00000001fc088e,0x1e287b18000000130c,0x860221e0000000]
  | 1 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11806d8000,0x17fb00000003104cdf,0x22798c5c000000175d,0x0,0x0,0x0,0x0,0x1b600000000000000,0x70c1170000000,0x5770708000,0x92a000000024ac576,0x11800000000000000,0x494000045c000,0x4d800004d90000124,0x22300002234000,0x0,0x125070c000,0x1baf000000030d0cd2,0x262d9b2c0000001b11,0x0,0x0,0x0,0x0,0xcdf00000000000000,0x33481240000000,0x109330cc000,0x14460000000511d092,0xc4100000000000000,0x30d00000708000,0xff40000ff50000c33,0x4ea00004ea4000,0x0,0x4d915dc000,0x17ee00000003fd5093,0x29e1a9fc0000001750,0x0,0x0,0x0,0x0,0x17fb00000000000000,0x6ebc4d80000000,0x17ee3fd0000,0x1f6200000007d8d74f,0x175d00000000000000,0x6c4400015d8000,0x174f00017500001092,0x7b100007b14000,0x0,0x88d24ac000,0x1f6300000004ea5447,0x226c8c280000001ec5,0x0,0x0,0x0,0x0,0x231700000000000000,0x9b2c88c0000000,0x2a7f4ea0000,0x226b00000008c29ec4,0x227900000000000000,0x98b400024a8000,0x1f6200029e10001446,0x89ac00089b0000]
  | 2 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc90000007a0000167,0x5eb00002e8c000,0x21db00022c800016bf,0x16700000000000000,0x5d00790000000,0x52805cc000,0x8db00000002370527,0x0,0x0,0x0,0x0,0x7a00000000000000,0x86021c0000000079,0x10e843b0000000,0x7ee1fbc000,0x0,0xc8300000870000174,0x6d800002e58000,0x258f000267c0001a73,0xc9000000000000000,0x320c0860000000,0x10442e54000,0x13f700000004fe1043,0x0,0x0,0x0,0x0,0xba300000000000000,0xb952e580000000173,0x3d58f570000000,0x130a4c2c000,0x0,0x1044000043b0000528,0x5e7c0003d5c000,0x29430002a3000016b2,0x17ac00000000000000,0x6d8043a0000000,0x179f3d58000,0x1f1300000007c516b1,0x0,0x0,0x0,0x0,0x16bf00000000000000,0x104369cc0000000527,0x5ac56b20000000,0x1e26789c000,0x0,0x13f800007ef00008dc,0x7c500004c2c000,0x21ce00022bb0001e27,0x22c800000000000000,0x99f07ee0000000,0x2a304c28000,0x21cd00000008aede26,0x0,0x0,0x0,0x0,0x21db00000000000000,0x13f7963c00000008db,0x7c4e9430000000,0x21cd8738000]
  | 3 => [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbf2000000000ac0c9,0x16705c380000000b54,0x863222a0000000,0xc900000000000000,0x35800000a8000,0x489000048a00000d5,0x20f400020f8000,0x2b00000000000000,0x3700e0000000002a,0xfac3ec0000000,0x79f1e80000,0x0,0x0,0x0,0x0,0x0,0xbe5000000000e00d6,0x1a246b080000000b47,0x95025de0000000,0xbf200000000000000,0x2f9400000dc000,0xfa50000fa60000b46,0x4d640004d68000,0xb5400000000000000,0xb462d1c00000000d5,0x3c1cf080000000,0x12bb4af0000,0x0,0x0,0x0,0x0,0x0,0xfa600000000fb048a,0x16635c040000000f08,0xa3d29920000000,0x170e00000000000000,0x6b080000fac000,0x166200017010000f07,0x79d400079d8000,0x167000000000000000,0xfa568900000000489,0x59896630000000,0x1dd77760000,0x0,0x0,0x0,0x0,0x0,0x135a00000001e8083e,0x1dd879d800000012bc,0x85fe21d0000000,0x222a00000000000000,0x97780001e7c000,0x1dd7000299200012bb,0x85f80008874000,0x218c00000000000000,0x13599500000000083d,0x79d68f40000000,0x217e85fc000,0x0,0x0,0x0,0x0]
  | 4 => [0x0,0x0,0x0,0x0,0x33816c0000000,0x0,0x57d000000004ac1c9,0x89324c400000004df,0xc000005b0000,0x17a00000000000000,0x14b80000234000,0x7f500008e20000441,0x300338000,0xdc00000000000000,0x3f21240000000003e,0x1e988440000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37017a0000000,0x0,0x1cb0000000034016e,0x3070e94000000012d,0xf80000724000,0x16e00000000000000,0x5f000000c8000,0x2690000356000008f,0x8d04ac000,0xd000000000000000,0x4003780000000032,0x8682b80000000,0x0,0x0,0x0,0x0,0x124052e0000000,0x0,0x5220000000037817c,0x6bb1d640000000484,0xfc800015f4000,0x1cb00000000000000,0x14880000100000,0x61d000070a00003e6,0x441137c000,0x12d00000000000000,0x3e61210000000008f,0x173866c0000000,0x0,0x0,0x0,0x0,0x21108e20000000,0x0,0x70a00000000ae0356,0x8382358000000066c,0x1e9800024c4000,0x3a500000000000000,0x1d640000868000,0x79a00008d600005ce,0x7f5224c000,0x30700000000000000,0x61d1aec0000000269,0x1e688380000000]
  | 5 => [0x4701ba0000000,0x0,0x57c000000004a81c8,0x89224c000000004de,0x0,0x0,0x0,0x0,0x46800000001ba,0x71c0000000000,0x57b0714000,0x92d000000024bc579,0x11a000011c,0x4a40000000000,0x4db00004dd0000127,0x223c0002244000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4a41c70000000,0x0,0x57e000000004781bc,0x89424c800000004e0,0x0,0x0,0x0,0x0,0x49c00000001c8,0x6f00000000000,0x1ca046c000,0x3a000000000e901c6,0x1c5000012a,0x4780000000000,0x128000012c000011b,0xc080000c18000,0x137457b0000000,0x0,0x570000000004b01ca,0xa6e2c3000000004d2,0x0,0x0,0x0,0x0,0x136c000000057c,0x15f80000000000,0x57004a0000,0x75400000001d604cf,0x57900004de,0x13800000000000,0x4cf00004d200001c6,0x1ad80001ae8000,0x224492f0000000,0x0,0x75800000000c183a4,0x886249000000006ba,0x0,0x0,0x0,0x0,0x223c0000000930,0x24c80000000000,0xb0c0c08000,0x883000000024906b6,0x92d0000892,0x22500000000000,0x7540000a6e00003a0,0x220c0002218000]
  | 6 => [0x1f800005ac000,0x17900000000000000,0x14b40000230000,0x7f400008e10000440,0x1f0000000016b,0x5e00000000000,0x52c05d8000,0x8de0000000238052a,0x0,0x0,0x0,0x0,0x1f007e,0x89022c0000000000,0x10f443f0000000,0x7f11fcc000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x22c00005e0000,0x16d00000000000000,0x14bc0000200000,0x7f600008e30000442,0x2240000000179,0x5b40000000000,0x17b01f4000,0x35100000000d54177,0x0,0x0,0x0,0x0,0x5d808c,0x7d02000000000000,0x22808e0000000,0x26409a0000,0x10fc00014b0000,0x17b00000000000000,0x14840000238000,0x9d00000abd0000434,0x10f4000000052d,0x14bc0000000000,0x5210228000,0x70500000001c24431,0x0,0x0,0x0,0x0,0x14a8440,0x17711080000000000,0x10c44340000000,0x6181870000,0x1fcc0002380000,0x35500000000000000,0x1c2400009a0000,0x7e800008d5000061c,0x1fc400000008e1,0x238c0000000000,0xabd0990000,0x7e500000002354618,0x0,0x0,0x0,0x0,0x23787f4,0x3511fd80000000000,0x1c149d00000000,0x7e51fa0000]
  | 7 => [0x2f0334000,0xdb00000000000000,0x3f1123c000000003d,0x1e948430000000,0x2d00000cd,0x3680000000000,0x48c000048e00000d8,0x21000002108000,0xb402f,0x3a00f00000000000,0xfb83f00000000,0x7a21e90000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3c0368000,0xcf00000000000000,0x3f312440000000031,0x1e9c8450000000,0x3a00000db,0x33c0000000000,0xd900000dd000002e,0xacc0000adc000,0x36003d,0x2e00c40000000000,0xec03f0000000,0x2150864000,0x0,0x0,0x0,0x0,0x3f01238000,0xdd00000000000000,0x3e5120c000000003f,0x2604a1f0000000,0x3ee000048f,0x12440000000000,0x3e20000483000003b,0x199c00019ac000,0x12303f1,0xd90fcc0000000000,0xf883e50000000,0x5c91734000,0x0,0x0,0x0,0x0,0x7a42108000,0x2b700000000000000,0x5cd19ac0000000219,0x1e648370000000,0x7a20000843,0x21140000000000,0x5c90000a1f0000215,0x1e5800020dc000,0x21007a5,0x2b31e9c0000000000,0x199c9810000000,0x7961e64000,0x0,0x0,0x0,0x0]
  | 8 => [0x0,0x0,0x0,0x0,0x2fa8c880000000,0xc473394000,0x109900000000000000,0x13af51340000000ffb,0x2d300003220000,0xba90000c96,0x41280000000000,0x131100013fe0000f5d,0xb4c2fa8000,0x2d68bf8,0xf0e3eb00000000000,0x4b093600000000,0x0,0x0,0x0,0x0,0x2fe0c960000000,0xbec3228000,0xce700000000000000,0xe233b040000000c49,0x2d680003394000,0xb4e0000c8a,0x32600000000000,0xd850000e720000bab,0xba9311c000,0x2d38bec,0xb5c2fe80000000000,0x34d8dd40000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3eb104a0000000,0xbfa3260000,0x103e00000000000000,0x11d749d40000000fa0,0x3c380004264000,0xb5c0000ce7,0x40f80000000000,0x113900012260000f02,0xf5d3fec000,0x2eacc49,0xf023e800000000000,0x43a91880000000,0x0,0x0,0x0,0x0,0x4d813fe0000000,0xdd439c8000,0x122600000000000000,0x13544fc80000001188,0x4b080005134000,0xd360000ec1,0x49d40000000000,0x12b600013f200010ea,0x13114ebc000,0x3614e23,0x1139475c0000000000,0x4ad93540000000]
  | 9 => [0x30e0cd60000000,0xc463390000,0x109800000000000000,0x13ae51300000000ffa,0x0,0x0,0x0,0x0,0xce330d80000000cd6,0xce10000000,0x10970000000,0x14490000000512d095,0xc450000c360000c38,0x310c000,0xff70000ff90000000,0x4eac0004eb4000,0x3114ce30000000,0xc3a3360000,0x109a00000000000000,0x13b051380000000ffc,0x0,0x0,0x0,0x0,0xcd8310c0000000ce4,0xc370000000,0xce60000000,0xebc00000003b00ce2,0xc3a0000ce10000c46,0x30dc000,0xc440000c480000000,0x38780003888000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3fe50970000000,0xc483398000,0x108c00000000000000,0x158a58a00000000fee,0x0,0x0,0x0,0x0,0x109a3fdc0000001098,0xc440000000,0x108c0000000,0x1270000000049d0feb,0xffc00010950000ffa,0x3388000,0xfeb0000fee0000000,0x47480004758000,0x4eb544b0000000,0xe223b00000,0x127400000000000000,0x13a2510000000011d6,0x0,0x0,0x0,0x0,0x144e4eac000000144c,0xe1e0000000,0x16280000000,0x139f000000051011d2,0x13b0000144900013ae,0x3af0000,0x1270000158a0000000,0x4e7c0004e88000]
  | 10 => [0x2e68000321c000,0xba80000c95,0x41240000000000,0x131000013fd0000f5c,0xc942e600000000c87,0xc920000000,0x10480000000,0x13fa00000004ff1046,0x0,0x0,0x0,0x0,0xba700000002e60b9a,0xba5,0x3d64f5b0000000,0x130d4c3c000,0x2e9c0003250000,0xb9c0000c89,0x412c0000000000,0x131200013ff0000f5e,0xc892e940000000c95,0xb990000000,0xc970000000,0xe6d000000039c4c93,0x0,0x0,0x0,0x0,0xb9c00000003248ba8,0xb99,0x2e98baa0000000,0xd803610000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d6c0004120000,0xbaa0000c97,0x40f40000000000,0x14ec00015d90000f50,0x104b3d640000001049,0xba60000000,0x103d0000000,0x122100000004894f4d,0x0,0x0,0x0,0x0,0xf5e00000004118f5c,0xc93,0x3d34f500000000,0x113444e0000,0x4c3c0004ff0000,0xd840000e71,0x48940000000000,0x130400013f10001138,0x13ff4c3400000013fd,0xd800000000,0x15d90000000,0x130100000004fc5134,0x0,0x0,0x0,0x0,0x131200000004fe9310,0xe6d,0x48854ec0000000,0x13014c10000]
  | 11 => [0xb4b2fa4000,0x2d64bf7,0xf0d3eac0000000000,0x4b0535f0000000,0xbf60000b490000be9,0x2fd0000,0xfa80000faa0000000,0x4d700004d78000,0xb5800000002d24b4b,0xb56,0x3c28f0c0000000,0x12be4b00000,0x0,0x0,0x0,0x0,0xb582fd8000,0x2d34beb,0xf0f3eb40000000000,0x4b0d3610000000,0xbeb0000b560000bf7,0x2d28000,0xbf50000bf90000000,0x373c000374c000,0xb4d00000002fd0b59,0xb4a,0x2d5cb5b0000000,0xd3134d4000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf0c3ea8000,0x2d6cbf9,0xf013e7c0000000000,0x527553b0000000,0xfad0000f0a0000fab,0x2d5c000,0xefe0000f9f0000000,0x460c000461c000,0xf0f00000003ea0f0d,0xbf5,0x3bf8f010000000,0x10e543a4000,0x0,0x0,0x0,0x0,0x12c04d78000,0x34d4dd3,0x10e9461c0000000000,0x4ad53530000000,0x136100012be000135f,0x34c4000,0x10e5000153b0000000,0x4ac80004d4c000,0x12c300000004d712c1,0xdcf,0x460d49d0000000,0x12b24ad4000,0x0,0x0,0x0,0x0]
  | 12 => [0x0,0x0,0x0,0x0,0x5c197a40000000,0x17636004000,0x6c5dbb5,0x1ecb7da40000000000,0x59a00005e90000,0x1b6600016c500017b2,0x69e4000,0x1e2d0001f1a0000000,0x16685c18000,0x1ac8000000059d9714,0x1a2a,0x7779e7c0000000,0x0,0x0,0x0,0x0,0x5c517b20000000,0x17085e98000,0x5d95803,0x193f67740000000000,0x59d80006004000,0x17b4000166a00017a6,0x5b1c000,0x18a1000198e0000000,0x16c55d8c000,0x1716000000059a9708,0x1678,0x61498f00000000,0x0,0x0,0x0,0x0,0x6b21b660000000,0x17165ed0000,0x6af1b5a,0x1cf376440000000000,0x68a80006ed4000,0x1b5a00016780001803,0x6878000,0x1c550001d420000000,0x1a796c5c000,0x1abc00000005b1d765,0x1a1e,0x7019ca40000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x79f1f1a0000000,0x18f06638000,0x7291d42,0x1e707c380000000000,0x77780007da4000,0x1d91000185200019dd,0x7018000,0x1dd20001f0e0000000,0x1e2d7b2c000,0x1cf30000000628593f,0x1c55,0x7749e700000000]
  | 13 => [0x5d517f20000000,0x17626000000,0x6c59bb4,0x1eca7da00000000000,0x0,0x0,0x0,0x0,0x17ff5d4800000017f2,0x6ecd7fd0000000,0x6ec4000,0x1f6500000007d9c000,0x176100017520001754,0x6c540005d7c000,0x1b13,0x7b1c0007b24000,0x5d857ff0000000,0x17565fd0000,0x6c61bb6,0x1ecc7da80000000000,0x0,0x0,0x0,0x0,0x17f45d7c0000001800,0x60097530000000,0x5ff8000,0x19d800000006770000,0x175600017fd0001762,0x5d900005d4c000,0x1760,0x64e800064f8000,0x6c55bb30000000,0x17646008000,0x6c29ba8,0x20a685100000000000,0x0,0x0,0x0,0x0,0x1bb66c4c0000001bb4,0x6ea17600000000,0x6c1c000,0x1d8c00000007640000,0x1b180001bb10001b16,0x6c280005ff8000,0x1b07,0x73b800073c8000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7b25f670000000,0x193e6770000,0x73c9d90,0x1ebe7d700000000000,0x0,0x0,0x0,0x0,0x1f6a7b1c0000001f68,0x851193a0000000,0x73b8000,0x1ebb00000007d70000,0x1ecc0001f650001eca,0x82980006760000,0x1d8c,0x7aec0007af8000]
  | 14 => [0x5ad80005e8c000,0x1b6500016c400017b1,0x69e0000,0x1e2c0001f190000000,0x17b05ad000000017a3,0x6d917ae0000000,0x6d88000,0x1f1600000007c60000,0x0,0x0,0x0,0x0,0x16c300000005ad16b6,0x1a7569dc00000016c1,0x0,0x1e2978ac000,0x5b0c0005ec0000,0x1b6700016b800017a5,0x69e8000,0x1e2e0001f1b0000000,0x17a55b0400000017b1,0x5ecd6b50000000,0x5ebc000,0x198900000006634000,0x0,0x0,0x0,0x0,0x16b800000005eb96c4,0x16c25b1800000016b5,0x0,0x189c6280000,0x69dc0006d90000,0x1b5900016c600017b3,0x69b0000,0x200800020f50000000,0x1b6769d40000001b65,0x6d656c20000000,0x69a4000,0x1d3d00000007504000,0x0,0x0,0x0,0x0,0x1a7a00000006d89a78,0x1a6969b000000017af,0x0,0x1c507150000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x78ac0007c60000,0x1d4100018a0000198d,0x7150000,0x1e200001f0d0000000,0x1f1b78a40000001f19,0x83d589c0000000,0x7140000,0x1e1d00000007c34000,0x0,0x0,0x0,0x0,0x1e2e00000007c59e2c,0x1d3d80200000001989,0x0,0x1e1d7880000]
  | 15 => [0x16675c14000,0x1ac7000000059d5713,0x1a29,0x7775e7b0000000,0x171200016650001705,0x6b180005c40000,0x1ac4,0x79e000079e8000,0x167400000005995667,0x1a2668a00000001672,0x0,0x1dda7770000,0x0,0x0,0x0,0x0,0x16745c48000,0x1ac9000000059a5707,0x1a2b,0x777de7d0000000,0x170700016720001713,0x5c540005998000,0x1711,0x63ac00063bc000,0x166900000005c41675,0x167359dc0000001666,0x0,0x184d6144000,0x0,0x0,0x0,0x0,0x1a286b18000,0x1abb000000059dd715,0x1a1d,0x7ee60570000000,0x1ac90001a260001ac7,0x6aec00059cc000,0x1a1a,0x727c000728c000,0x1a2b00000006b11a29,0x1a1a68740000001711,0x0,0x1c017014000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ddc79e8000,0x1ca3000000061458ef,0x1c05,0x7745e6f0000000,0x1e7d0001dda0001e7b,0x815c0006134000,0x1c01,0x773800079bc000,0x1ddf000000079e1ddd,0x1c9f7ee400000018eb,0x0,0x1dce7744000,0x0,0x0,0x0,0x0]
  | 16 => [0x0,0x0,0x0,0x0,0x888a2c00000000,0x227f8c74000,0x2a85000000098ce6d1,0x29e7,0x86100008b00000,0x268200021e100022ce,0xa8d80009654000,0x2949,0x21848888000,0x25e40000000864a230,0x28faa6600000002546,0x0,0x0,0x0,0x0,0x0,0x88c22ce0000000,0x22248b08000,0x24f900000008a0631f,0x245b,0x86480008c74000,0x22d0000218600022c2,0x92a8000878c000,0x23bd,0x21e189fc000,0x22320000000861a224,0x236e90300000002194,0x0,0x0,0x0,0x0,0x0,0x97926820000000,0x22328b40000,0x28ad00000009762676,0x280f,0x95180009b44000,0x26760002194000231f,0xa17800094e8000,0x2771,0x259598cc000,0x25d80000000878e281,0x27229f00000000253a,0x0,0x0,0x0,0x0,0x0,0xa662a360000000,0x240c92a8000,0x2a2a00000009f0285e,0x298c,0xa3e8000aa14000,0x28ad000236e00024f9,0xa8a80009c88000,0x28ee,0x2949a79c000,0x280f00000008ef645b,0x28eea6300000002771,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 17 => [0x89c230e0000000,0x227e8c70000,0x2a84000000098ca6d0,0x29e6,0x0,0x0,0x0,0x0,0x231b89b8000000230e,0x9b3e3190000000,0x2a839b34000,0x2a81,0x227d000226e0002270,0x98c400089ec000,0x29e300029e5000262f,0x0,0x89f631b0000000,0x22728c40000,0x2a86000000098d26d2,0x29e8,0x0,0x0,0x0,0x0,0x231089ec000000231c,0x8c7a26f0000000,0x24f88c68000,0x24f4,0x22720002319000227e,0x8a0000089bc000,0x2456000245a000227c,0x0,0x98c66cf0000000,0x22808c78000,0x2c600000000989a6c4,0x2bc2,0x0,0x0,0x0,0x0,0x26d298bc00000026d0,0x9b1227c0000000,0x28ac988c000,0x28a8,0x263400026cd0002632,0x98980008c68000,0x280a000280e0002623,0x0,0xa796a830000000,0x245a93e0000,0x2a780000000a03a8ac,0x29da,0x0,0x0,0x0,0x0,0x2a86a78c0000002a84,0xb1824560000000,0x2a78a028000,0x29d7,0x29e80002a8100029e6,0xaf0800093d0000,0x29d700029da00028a8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 18 => [0x87480008afc000,0x268100021e000022cd,0xa8d40009650000,0x2948,0x22cc874000000022bf,0x9a022ca0000000,0x2a3499f8000,0x2a32,0x0,0x0,0x0,0x0,0x21df000000087421d2,0x2591964c00000021dd,0xa5169470000000,0x0,0x877c0008b30000,0x268300021d400022c1,0xa8dc0009658000,0x294a,0x22c1877400000022cd,0x8b3e1d10000000,0x24a98b2c000,0x24a5,0x0,0x0,0x0,0x0,0x21d400000008b2a1e0,0x21de878800000021d1,0x8ee23bc0000000,0x0,0x964c0009a00000,0x267500021e200022cf,0xb0440009620000,0x2b24,0x268396440000002681,0x99d61de0000000,0x285d9614000,0x2859,0x0,0x0,0x0,0x0,0x2596000000099fa594,0x2585962000000022cb,0x9db27700000000,0x0,0xa51c000a8d0000,0x285d00023bc00024a9,0xa8a40009dc0000,0x293c,0x2a37a5140000002a35,0xb0463b80000000,0x2a299db0000,0x2939,0x0,0x0,0x0,0x0,0x294a0000000a8ca948,0x2859ac9000000024a5,0xa4e693c0000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | 19 => [0x21838884000,0x25e30000000864622f,0x28f9a65c0000002545,0x0,0x222e00021810002221,0x978800088b0000,0x2994000299600025e0,0x0,0x219000000008606183,0x25429510000000218e,0xa3da8f80000000,0x0,0x0,0x0,0x0,0x0,0x219088b8000,0x25e500000008616223,0x28fba6640000002547,0x0,0x2223000218e000222f,0x88c40008608000,0x2407000240b000222d,0x0,0x2185000000088b2191,0x218f864c0000002182,0x8da636d0000000,0x0,0x0,0x0,0x0,0x0,0x25449788000,0x25d70000000864e231,0x2ad5adcc0000002539,0x0,0x25e5000254200025e3,0x975c000863c000,0x27bb00027bf0002536,0x0,0x254700000009782545,0x253694e4000000222d,0x9c767210000000,0x0,0x0,0x0,0x0,0x0,0x28f8a658000,0x27bf00000008db640b,0x28eda62c0000002721,0x0,0x299900028f60002997,0xadcc0008da4000,0x28ea000298b000271d,0x0,0x28fb0000000a6528f9,0x27bbab540000002407,0xa3aa8ed0000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
  | _ => []

def tab5 : Nat → List Nat
  | 0 => [0x0,0x0,0x0,0x0,0x2080330000000,0x17e0380000,0x171800000003268bfc,0x22d288d000000017b6,0x48000000cc000,0xb5e00001cd0000042,0x59e800033a4000,0x232100021960001805,0x1200208000,0xbad000000004bc091,0x17675b240000000c4b,0x8a0e1e50000000,0x0,0x0,0x0,0x0,0x2440420000000,0x940114000,0x49d0000000061c0e9,0x8ef2144000000053b,0x4bc0000380000,0x4b00001320000045,0xffc0000758000,0x93e00007b3000058a,0x1cd05f8000,0x9a000000004c8094,0x4ec11380000000138,0x22808020000000,0x0,0x0,0x0,0x0,0x2eb4b5e0000000,0x9a012c000,0xfb900000002ec0b61,0x140b4db40000001057,0x312c0002ff0000,0xb61000013800000e9,0x3c6c0003138000,0x145a00012cf00010a6,0xce93268000,0xbb000000000758187,0x10083da80000000c4e,0x4ef131e0000000,0x0,0x0,0x0,0x0,0x5b2567a0000000,0x44e0ffc000,0x167d00000003da8f1b,0x1f277a2400000016cc,0x5d9c0005c60000,0xfb900004ec000049d,0x59f40004020000,0x1f760001deb000176a,0x18055ed8000,0x10570000000162853b,0x176a5b3000000010a6,0x7b61e3a0000000,0x0,0x0,0x0,0x0,0x87961960000000,0x8021ecc000,0x1deb00000004c792cf,0x21e886640000001e3a,0x8a0c00088d0000,0x136d00008a00000851,0x7a240004ef0000,0x228600021990001ed8,0x23218b48000,0x140b000000024f88ef,0x1f767c9c000000145a,0x8a1a1e80000000]
  | 1 => [0x2080330000000,0x17e0380000,0x171800000003268bfc,0x22d288d000000017b6,0x0,0x0,0x0,0x0,0x4100d00000000033,0x2d7417f0000000,0x1679326c000,0x22d3000000086557b7,0x9000000340000082,0x2eb00000384000,0x171900016c80000bfd,0x88d40008790000,0x2400410000000,0x1800388000,0x172000000003288c04,0x22da88f000000017be,0x0,0x0,0x0,0x0,0xe2038400000000e0,0x3a01330000000,0x49c075c000,0x93f0000000214058b,0x180000017f000017e,0x61800004cc000,0x4ed000053a0000139,0x228400023b8000,0x2eb0b5d0000000,0x18603a0000,0x1ad400000003270bfe,0x268e97c00000001b72,0x0,0x0,0x0,0x0,0xc042ff40000000bfc,0x2ff81390000000,0xfb8313c000,0x145b00000004db10a7,0xca20000c9b0000c9a,0x3270000075c000,0x100900010560000c4f,0x4ef40005028000,0x5b216790000000,0x53a1270000,0x171a00000004158fb8,0x2a42a69000000017b8,0x0,0x0,0x0,0x0,0x17205c640000001718,0x6b504ed0000000,0x171a4024000,0x1f7700000007a2176b,0x17be00017b700017b6,0x6dc8000162c000,0x176b00017b800010a7,0x7b640007c98000,0x87921950000000,0x8ee2140000,0x1e880000000502936c,0x22d488d80000001f26,0x0,0x0,0x0,0x0,0x223c88d40000002234,0x97c08a10000000,0x29a44ef4000,0x2287000000088d9ed9,0x22da00022d300022d2,0x9a3800024fc000,0x1f770002a42000145b,0x8a1c0008b50000]
  | 2 => [0x48000000cc000,0xb5e00001cd0000042,0x59e800033a4000,0x232100021960001805,0x4100d00000000033,0x2d7417f0000000,0x1679326c000,0x22d3000000086557b7,0x0,0x0,0x0,0x0,0x12e000000000d0120,0xb5f31280000000043,0x59ed7660000000,0x21978a08000,0x4b80000104000,0xb6600001cf0000044,0x5a0800033c4000,0x2329000219e000180d,0x44010c0000000042,0x1280950000000,0x3fe0620000,0x8f000000001ec853c,0x0,0x0,0x0,0x0,0x1cf000000005fc1cd,0x9b07540000000095,0x113c5890000000,0x80324f4000,0x31280002d74000,0xb6000001d5000004a,0x68d800033ac000,0x26dd00025520001bc1,0xb662d7c0000000b5e,0x2d8009b0000000,0xf1a2ec4000,0x140c00000004b39058,0x0,0x0,0x0,0x0,0xcf10000000326cce9,0xbb133ac0000000188,0x3dad0a50000000,0x131f5164000,0x5d9800059e4000,0xf1a000058900003fe,0x59f00004294000,0x2a9100029060001807,0x168259ec000000167a,0x68d844f0000000,0x167c3dac000,0x1f28000000077a96cd,0x0,0x0,0x0,0x0,0x180d00000005edd805,0x10586f04000000053c,0x5b358070000000,0x1e3b7dd4000,0x8a080008654000,0x12ce000093d00007b2,0x77a80005164000,0x232300021980001f75,0x219e865c0000002196,0x95488030000000,0x29064c7c000,0x21e900000008661e3b,0x0,0x0,0x0,0x0,0x232900000008b4e321,0x140c9b7400000008f0,0x7ca2a910000000,0x21e98c8c000]
  | 3 => [0x1200208000,0xbad000000004bc091,0x17675b240000000c4b,0x8a0e1e50000000,0x9000000340000082,0x2eb00000384000,0x171900016c80000bfd,0x88d40008790000,0x12e000000000d0120,0xb5f31280000000043,0x59ed7660000000,0x21978a08000,0x0,0x0,0x0,0x0,0x12e0240000,0xbb5000000004c4093,0x176f5b440000000c53,0x8a2e1ed0000000,0x9300000430000091,0x2640000118000,0x49e000044d00000ea,0x21480002004000,0x1310000000038412f,0x4c04dc0000000046,0x10004eb0000000,0x7b4227c000,0x0,0x0,0x0,0x0,0xc4a2eb0000,0xbaf000000004dc099,0x1b236a140000000c4d,0x98fe5a10000000,0xbb50000b5f0000bad,0x2ebc0000130000,0xfba0000f690000b62,0x4db80004c74000,0xc5300000002ff4c4b,0xb62313400000000ea,0x3c710070000000,0x12d04eec000,0x0,0x0,0x0,0x0,0x17665b20000,0xf69000000013ac44d,0x17695b2c0000001007,0xa7ce9550000000,0x16d1000167b00016c9,0x6a140001000000,0x167e00016cb0000f1c,0x7a2800078e4000,0x176f00000005c65767,0xfba6c8c000000049e,0x59f97690000000,0x1dec7b5c000,0x0,0x0,0x0,0x0,0x22828790000,0x131d0000000227c801,0x1ed778e400000013bb,0x8a161e70000000,0x21ed000219700021e5,0x96840001ed0000,0x1dec000295500012d0,0x8668000879c000,0x228b000000088d6283,0x136e98fc0000000852,0x7a2a9f30000000,0x219a8a14000,0x0,0x0,0x0,0x0]
  | 4 => [0x0,0x0,0x0,0x0,0x2400410000000,0x1800388000,0x172000000003288c04,0x22da88f000000017be,0x4b80000104000,0xb6600001cf0000044,0x5a0800033c4000,0x2329000219e000180d,0x12e0240000,0xbb5000000004c4093,0x176f5b440000000c53,0x8a2e1ed0000000,0x0,0x0,0x0,0x0,0x24c0440000000,0x8400d4000,0x49a000000006100e6,0x8ec21380000000538,0x4c40000388000,0x4800001220000035,0xff0000074c000,0x93b00007b00000587,0x1cf0600000,0x9700000000488084,0x4e9112c0000000135,0x22747ff0000000,0x0,0x0,0x0,0x0,0x2ed4b660000000,0x970120000,0xfbb00000002ec8b63,0x140d4dbc0000001059,0x314c0003010000,0xb63000013500000e6,0x3c740003140000,0x145c00012d100010a8,0xcf13288000,0xbb20000000074c184,0x100a3db00000000c50,0x4ef93200000000,0x0,0x0,0x0,0x0,0x5b456820000000,0x44b0ff0000,0x167f00000003db0f1d,0x1f297a2c00000016ce,0x5dbc0005c80000,0xfbb00004e9000049a,0x59fc0004028000,0x1f780001ded000176c,0x180d5ef8000,0x10590000000161c538,0x176c5b3800000010a8,0x7b69e3c0000000,0x0,0x0,0x0,0x0,0x87b619e0000000,0x7ff1ec0000,0x1ded00000004c812d1,0x21ea866c0000001e3c,0x8a2c00088f0000,0x136f000089d000084e,0x7a2c0004ef8000,0x2288000219b0001eda,0x23298b68000,0x140d000000024ec8ec,0x1f787ca4000000145c,0x8a221ea0000000]
  | 5 => [0x2440420000000,0x940114000,0x49d0000000061c0e9,0x8ef2144000000053b,0x0,0x0,0x0,0x0,0x44010c0000000042,0x1280950000000,0x3fe0620000,0x8f000000001ec853c,0x9300000430000091,0x2640000118000,0x49e000044d00000ea,0x21480002004000,0x24c0440000000,0x8400d4000,0x49a000000006100e6,0x8ec21380000000538,0x0,0x0,0x0,0x0,0x3501180000000045,0x11c0360000000,0x3fb0614000,0x8ed00000001ebc539,0x8400000950000094,0x25800000d8000,0x49b000044a00000e7,0x213c0001ff8000,0x26404a0000000,0x96011c000,0x49f00000002eccb64,0x8f1214c000000053d,0x0,0x0,0x0,0x0,0xe603a800000000e9,0x2d900e70000000,0xeb2d94000,0x3b300000000b141d9,0x18400001880000187,0x2ecc0000614000,0x13b00001890000b65,0xc540000d8c000,0x11343fe0000000,0x44a0fec000,0x1680000000006240eb,0xacb28b400000016cf,0x0,0x0,0x0,0x0,0x49a1278000000049d,0x127c49b0000000,0x168004ec000,0x767000000019e5681,0x538000053c000053b,0x14f400014e4000,0x168100016cf00001d9,0x1b240001c5c000,0x20047b20000000,0x7fe1ebc000,0x67900000000d8c2c5,0x21eb86700000000717,0x0,0x0,0x0,0x0,0x84e21480000000851,0x214c84f0000000,0xa2d0c54000,0x219d000000086706c9,0x8ec00008f000008ef,0x23c400023b4000,0x7670000acb00003b3,0x867400087ac000]
  | 6 => [0x4bc0000380000,0x4b00001320000045,0xffc0000758000,0x93e00007b3000058a,0xe2038400000000e0,0x3a01330000000,0x49c075c000,0x93f0000000214058b,0x0,0x0,0x0,0x0,0x1310000000038412f,0x4c04dc0000000046,0x10004eb0000000,0x7b4227c000,0x4c40000388000,0x4800001220000035,0xff0000074c000,0x93b00007b00000587,0x3501180000000045,0x11c0360000000,0x3fb0614000,0x8ed00000001ebc539,0x0,0x0,0x0,0x0,0x122000000004cc132,0x4904d00000000036,0xff44e80000000,0x7b12270000,0x4dc00003a0000,0xc0200001340000047,0x10040003144000,0x94000007b5000058c,0x480130000000004b,0x30080490000000,0x4d300c000,0x3640000000089c18a,0x0,0x0,0x0,0x0,0x1d30000000075c1d6,0xc0331440000000185,0x2741d80000000,0x2770ec8000,0x13ac0001270000,0x4d00004e800003fb,0x5c780000760000,0xb1a000098f000176d,0x3fc100000000003ff,0x10043fd0000000,0x171e0274000,0x7180000000176d71f,0x0,0x0,0x0,0x0,0x5870000000162c58a,0x18a16300000000539,0x5c7d76d0000000,0x62b1d98000,0x227c0002140000,0x227000089c00007af,0x176c0000ec8000,0x2289000223a0000766,0x7b01ed000000007b3,0x1ed47b10000000,0x98f09dc000,0x223b000000088e862b,0x0,0x0,0x0,0x0,0x93b000000024fc93e,0x364250000000008ed,0x1c60b1a0000000,0x223b8a24000]
  | 7 => [0x1cd05f8000,0x9a000000004c8094,0x4ec11380000000138,0x22808020000000,0x180000017f000017e,0x61800004cc000,0x4ed000053a0000139,0x228400023b8000,0x1cf000000005fc1cd,0x9b07540000000095,0x113c5890000000,0x80324f4000,0x0,0x0,0x0,0x0,0x1cf0600000,0x9700000000488084,0x4e9112c0000000135,0x22747ff0000000,0x8400000950000094,0x25800000d8000,0x49b000044a00000e7,0x213c0001ff8000,0x122000000004cc132,0x4904d00000000036,0xff44e80000000,0x7b12270000,0x0,0x0,0x0,0x0,0x1d50618000,0xca0000000004d0096,0x4ee11400000000cef,0x22888040000000,0x97000009b000009a,0x32800000124000,0xec000009c0000ca1,0xb1800009d8000,0x135000000004e4138,0xca133bc00000000e7,0x13813a0000000,0x2280c50000,0x0,0x0,0x0,0x0,0x58914e8000,0x9c000000013a044a,0x180b5ef0000000013a,0x29f09de0000000,0x44b000044f000044e,0x11400000ff4000,0x17bd00017bc000004e,0x19e800018a8000,0x4e9000000013b44ec,0xec13b8000000049b,0x5ef580b0000000,0x5dc1b20000,0x0,0x0,0x0,0x0,0x93d23b8000,0x276000000022707fe,0x6c818a80000000314,0x8c9e2d80000000,0x7ff00008030000802,0x20100001ec4000,0x5dc00009de0000228,0x8b640008b60000,0x89d000000022848a0,0x2c62288000000084f,0x19e8a7c0000000,0x22d98c9c000,0x0,0x0,0x0,0x0]
  | 8 => [0x0,0x0,0x0,0x0,0x2eb0b5d0000000,0x18603a0000,0x1ad400000003270bfe,0x268e97c00000001b72,0x31280002d74000,0xb6000001d5000004a,0x68d800033ac000,0x26dd00025520001bc1,0xc4a2eb0000,0xbaf000000004dc099,0x1b236a140000000c4d,0x98fe5a10000000,0x0,0x0,0x0,0x0,0x26404a0000000,0x96011c000,0x49f00000002eccb64,0x8f1214c000000053d,0x4dc00003a0000,0xc0200001340000047,0x10040003144000,0x94000007b5000058c,0x1d50618000,0xca0000000004d0096,0x4ee11400000000cef,0x22888040000000,0x0,0x0,0x0,0x0,0x2ebcb600000000,0xca03008000,0xfb600000002e80b51,0x14084da80000001054,0x31340002ff8000,0xb510000cef0000b64,0x3c6000030f8000,0x145700012cc00010a3,0xceb3270000,0xba000000003144bb3,0x10053d9c0000000c3e,0x4ee531b0000000,0x0,0x0,0x0,0x0,0x6a15a360000000,0x4501004000,0x1a3300000003d9cf18,0x210381940000001a82,0x6c8c0006b50000,0xfb600004ee000049f,0x68cc0004014000,0x21520001fc70001b20,0x1bc16dc8000,0x10540000000163053d,0x1b206a0800000010a3,0x82d20160000000,0x0,0x0,0x0,0x0,0x96865520000000,0x8041ed4000,0x1fc700000004c6d2cc,0x259e953c0000002016,0x98fc00097c0000,0x136a00008a20000853,0x81940004ee4000,0x263c000254f00020b4,0x26dd9a38000,0x1408000000025008f1,0x2152840c0000001457,0x98f259e0000000]
  | 9 => [0x2eb4b5e0000000,0x9a012c000,0xfb900000002ec0b61,0x140b4db40000001057,0x0,0x0,0x0,0x0,0xb662d7c0000000b5e,0x2d8009b0000000,0xf1a2ec4000,0x140c00000004b39058,0xbb50000b5f0000bad,0x2ebc0000130000,0xfba0000f690000b62,0x4db80004c74000,0x2ed4b660000000,0x970120000,0xfbb00000002ec8b63,0x140d4dbc0000001059,0x0,0x0,0x0,0x0,0x480130000000004b,0x30080490000000,0x4d300c000,0x3640000000089c18a,0x97000009b000009a,0x32800000124000,0xec000009c0000ca1,0xb1800009d8000,0x2ebcb600000000,0xca03008000,0xfb600000002e80b51,0x14084da80000001054,0x0,0x0,0x0,0x0,0xb632d880000000b61,0x2d44ca10000000,0xf172d48000,0x140900000004b2d055,0xbb20000bb10000bb0,0x2e80000300c000,0xfb70000f660000b52,0x4dac0004c68000,0x3da4f1a0000000,0x9c0134000,0x1a3400000003d98f17,0x15e755240000001a83,0x0,0x0,0x0,0x0,0xfbb3ee80000000fb9,0x3ed80ec0000000,0x1a343edc000,0x128300000004655a35,0x105900010580001057,0x41500000628000,0x1a350001a830001055,0x479400048cc000,0x4c752ce0000000,0x276089c000,0x119500000004c692cb,0x259f95400000001233,0x0,0x0,0x0,0x0,0x136f4db8000000136d,0x4da82c60000000,0x15494dac000,0x2551000000095411e5,0x140d000140c000140b,0x50200000d90000,0x128300015e70001409,0x9544000967c000]
  | 10 => [0x312c0002ff0000,0xb61000013800000e9,0x3c6c0003138000,0x145a00012cf00010a6,0xc042ff40000000bfc,0x2ff81390000000,0xfb8313c000,0x145b00000004db10a7,0x0,0x0,0x0,0x0,0xc5300000002ff4c4b,0xb62313400000000ea,0x3c710070000000,0x12d04eec000,0x314c0003010000,0xb63000013500000e6,0x3c740003140000,0x145c00012d100010a8,0xe603a800000000e9,0x2d900e70000000,0xeb2d94000,0x3b300000000b141d9,0x0,0x0,0x0,0x0,0x135000000004e4138,0xca133bc00000000e7,0x13813a0000000,0x2280c50000,0x31340002ff8000,0xb510000cef0000b64,0x3c6000030f8000,0x145700012cc00010a3,0xb632d880000000b61,0x2d44ca10000000,0xf172d48000,0x140900000004b2d055,0x0,0x0,0x0,0x0,0xc500000000313cc4e,0xb5230f80000000b65,0x3c650040000000,0x12cd4ee0000,0x401c0003ee0000,0xf17000013a00000eb,0x6b480004010000,0x163600014ab0001b21,0xf1d3c700000000f1b,0x3c6004e0000000,0x1ad23c64000,0x1234000000043ddad3,0x0,0x0,0x0,0x0,0x10a80000000429d0a6,0x1055428c00000001d9,0x6b4db210000000,0x11474a08000,0x4eec0004db0000,0x12cb000031400002c5,0x43dc0004ee0000,0x263d00025ee0001282,0x12d14b4000000012cf,0x4b302280000000,0x14ab4b34000,0x25ef000000097b9147,0x0,0x0,0x0,0x0,0x145c0000000516d45a,0x1409515c00000003b3,0x48d16360000000,0x25ef98f4000]
  | 11 => [0xce93268000,0xbb000000000758187,0x10083da80000000c4e,0x4ef131e0000000,0xca20000c9b0000c9a,0x3270000075c000,0x100900010560000c4f,0x4ef40005028000,0xcf10000000326cce9,0xbb133ac0000000188,0x3dad0a50000000,0x131f5164000,0x0,0x0,0x0,0x0,0xcf13288000,0xbb20000000074c184,0x100a3db00000000c50,0x4ef93200000000,0x18400001880000187,0x2ecc0000614000,0x13b00001890000b65,0xc540000d8c000,0x1d30000000075c1d6,0xc0331440000000185,0x2741d80000000,0x2770ec8000,0x0,0x0,0x0,0x0,0xceb3270000,0xba000000003144bb3,0x10053d9c0000000c3e,0x4ee531b0000000,0xbb20000bb10000bb0,0x2e80000300c000,0xfb70000f660000b52,0x4dac0004c68000,0xc500000000313cc4e,0xb5230f80000000b65,0x3c650040000000,0x12cd4ee0000,0x0,0x0,0x0,0x0,0x10a54158000,0xf6600000000760189,0x1bbf6dc00000001004,0x56614fa0000000,0xf6c0000f6b0000f6a,0x3d9c0000274000,0x1b710001b700000f19,0x46580004518000,0x100a00000004025008,0xfb74014000000013b,0x6dc5bbf0000000,0x10f84790000,0x0,0x0,0x0,0x0,0x14595028000,0x131a00000000ec8363,0x11e4451800000013b8,0x9b6e68c0000000,0x1320000131f000131e,0x4c6c00009dc000,0x10f800014fa00012cd,0x9a340009a30000,0x13be00000004ef53bc,0x136b4ee40000000315,0x46595980000000,0x268d9b6c000,0x0,0x0,0x0,0x0]
  | 12 => [0x0,0x0,0x0,0x0,0x5b216790000000,0x53a1270000,0x171a00000004158fb8,0x2a42a69000000017b8,0x5d9800059e4000,0xf1a000058900003fe,0x59f00004294000,0x2a9100029060001807,0x17665b20000,0xf69000000013ac44d,0x17695b2c0000001007,0xa7ce9550000000,0x0,0x0,0x0,0x0,0x11343fe0000000,0x44a0fec000,0x1680000000006240eb,0xacb28b400000016cf,0x13ac0001270000,0x4d00004e800003fb,0x5c780000760000,0xb1a000098f000176d,0x58914e8000,0x9c000000013a044a,0x180b5ef0000000013a,0x29f09de0000000,0x0,0x0,0x0,0x0,0x3da4f1a0000000,0x9c0134000,0x1a3400000003d98f17,0x15e755240000001a83,0x401c0003ee0000,0xf17000013a00000eb,0x6b480004010000,0x163600014ab0001b21,0x10a54158000,0xf6600000000760189,0x1bbf6dc00000001004,0x56614fa0000000,0x0,0x0,0x0,0x0,0x5b2d67c0000000,0x17bc5c78000,0x166d00000006dc1ad2,0x1f247a1800000016bc,0x5da40005c68000,0x1a34000180b0001680,0x59b40006efc000,0x1f730001de8000175a,0x18075ee0000,0x1a8300000005db56cf,0x175a5af00000001b21,0x7b55e370000000,0x0,0x0,0x0,0x0,0xa5569060000000,0x9de263c000,0x1de8000000053e94ab,0x2952a40c0000001e37,0xa7cc000a690000,0x15490000a7c0000a2d,0x7a180005660000,0x29f000029030001ed5,0x2a91a908000,0x15e700000002c68acb,0x1f737c900000001636,0xa7c29520000000]
  | 13 => [0x5b2567a0000000,0x44e0ffc000,0x167d00000003da8f1b,0x1f277a2400000016cc,0x0,0x0,0x0,0x0,0x168259ec000000167a,0x68d844f0000000,0x167c3dac000,0x1f28000000077a96cd,0x16d1000167b00016c9,0x6a140001000000,0x167e00016cb0000f1c,0x7a2800078e4000,0x5b456820000000,0x44b0ff0000,0x167f00000003db0f1d,0x1f297a2c00000016ce,0x0,0x0,0x0,0x0,0x3fc100000000003ff,0x10043fd0000000,0x171e0274000,0x7180000000176d71f,0x44b000044f000044e,0x11400000ff4000,0x17bd00017bc000004e,0x19e800018a8000,0x6a15a360000000,0x4501004000,0x1a3300000003d9cf18,0x210381940000001a82,0x0,0x0,0x0,0x0,0xf1d3c700000000f1b,0x3c6004e0000000,0x1ad23c64000,0x1234000000043ddad3,0xf6c0000f6b0000f6a,0x3d9c0000274000,0x1b710001b700000f19,0x46580004518000,0x5b2d67c0000000,0x17bc5c78000,0x166d00000006dc1ad2,0x1f247a1800000016bc,0x0,0x0,0x0,0x0,0x167f59f8000000167d,0x68cd7bd0000000,0x166d6dc4000,0x1f250000000779d66e,0x16ce00016cd00016cc,0x6a080005c7c000,0x166e00016bc0001ad3,0x7a1c00078d8000,0x78e5dea0000000,0x62a176c000,0x1de7000000045190f7,0x2953a4100000001e36,0x0,0x0,0x0,0x0,0x1e8b7a280000001e89,0x819467a0000000,0x1e864658000,0x29050000000a411e87,0x1f290001f280001f27,0x840c0001c60000,0x1f250001f240001234,0xa414000a54c000]
  | 14 => [0x5d9c0005c60000,0xfb900004ec000049d,0x59f40004020000,0x1f760001deb000176a,0x17205c640000001718,0x6b504ed0000000,0x171a4024000,0x1f7700000007a2176b,0x0,0x0,0x0,0x0,0x176f00000005c65767,0xfba6c8c000000049e,0x59f97690000000,0x1dec7b5c000,0x5dbc0005c80000,0xfbb00004e9000049a,0x59fc0004028000,0x1f780001ded000176c,0x49a1278000000049d,0x127c49b0000000,0x168004ec000,0x767000000019e5681,0x0,0x0,0x0,0x0,0x4e9000000013b44ec,0xec13b8000000049b,0x5ef580b0000000,0x5dc1b20000,0x6c8c0006b50000,0xfb600004ee000049f,0x68cc0004014000,0x21520001fc70001b20,0xfbb3ee80000000fb9,0x3ed80ec0000000,0x1a343edc000,0x128300000004655a35,0x0,0x0,0x0,0x0,0x100a00000004025008,0xfb74014000000013b,0x6dc5bbf0000000,0x10f84790000,0x5da40005c68000,0x1a34000180b0001680,0x59b40006efc000,0x1f730001de8000175a,0x167f59f8000000167d,0x68cd7bd0000000,0x166d6dc4000,0x1f250000000779d66e,0x0,0x0,0x0,0x0,0x176c00000005dad76a,0x1a356c800000001681,0x59b975a0000000,0x1de97b50000,0x7b5c0007a20000,0x119500006c80000679,0x779c0004790000,0x29f100029a20001ed4,0x1ded77b00000001deb,0x7f1c5dc0000000,0x1de843e0000,0x29a30000000a689de9,0x0,0x0,0x0,0x0,0x1f7800000007dddf76,0x128385480000000767,0x7c95f730000000,0x29a3a7c4000]
  | 15 => [0x18055ed8000,0x10570000000162853b,0x176a5b3000000010a6,0x7b61e3a0000000,0x17be00017b700017b6,0x6dc8000162c000,0x176b00017b800010a7,0x7b640007c98000,0x180d00000005edd805,0x10586f04000000053c,0x5b358070000000,0x1e3b7dd4000,0x0,0x0,0x0,0x0,0x180d5ef8000,0x10590000000161c538,0x176c5b3800000010a8,0x7b69e3c0000000,0x538000053c000053b,0x14f400014e4000,0x168100016cf00001d9,0x1b240001c5c000,0x5870000000162c58a,0x18a16300000000539,0x5c7d76d0000000,0x62b1d98000,0x0,0x0,0x0,0x0,0x1bc16dc8000,0x10540000000163053d,0x1b206a0800000010a3,0x82d20160000000,0x105900010580001057,0x41500000628000,0x1a350001a830001055,0x479400048cc000,0x10a80000000429d0a6,0x1055428c00000001d9,0x6b4db210000000,0x11474a08000,0x0,0x0,0x0,0x0,0x18075ee0000,0x1a8300000005db56cf,0x175a5af00000001b21,0x7b55e370000000,0x16ce00016cd00016cc,0x6a080005c7c000,0x166e00016bc0001ad3,0x7a1c00078d8000,0x176c00000005dad76a,0x1a356c800000001681,0x59b975a0000000,0x1de97b50000,0x0,0x0,0x0,0x0,0x1f757c98000,0x123300000001d98717,0x1ed478d80000001282,0xaa3ea400000000,0x1e3c0001e3b0001e3a,0x805800018ac000,0x1de90001e370001147,0xa904000a900000,0x1eda00000007b65ed8,0x11e582d000000006c9,0x7a1ded50000000,0x2a41aa3c000,0x0,0x0,0x0,0x0]
  | 16 => [0x0,0x0,0x0,0x0,0x87921950000000,0x8ee2140000,0x1e880000000502936c,0x22d488d80000001f26,0x8a080008654000,0x12ce000093d00007b2,0x77a80005164000,0x232300021980001f75,0x22828790000,0x131d0000000227c801,0x1ed778e400000013bb,0x8a161e70000000,0x0,0x0,0x0,0x0,0x20047b20000000,0x7fe1ebc000,0x67900000000d8c2c5,0x21eb86700000000717,0x227c0002140000,0x227000089c00007af,0x176c0000ec8000,0x2289000223a0000766,0x93d23b8000,0x276000000022707fe,0x6c818a80000000314,0x8c9e2d80000000,0x0,0x0,0x0,0x0,0x4c752ce0000000,0x276089c000,0x119500000004c692cb,0x259f95400000001233,0x4eec0004db0000,0x12cb000031400002c5,0x43dc0004ee0000,0x263d00025ee0001282,0x14595028000,0x131a00000000ec8363,0x11e4451800000013b8,0x9b6e68c0000000,0x0,0x0,0x0,0x0,0x78e5dea0000000,0x62a176c000,0x1de7000000045190f7,0x2953a4100000001e36,0x7b5c0007a20000,0x119500006c80000679,0x779c0004790000,0x29f100029a20001ed4,0x1f757c98000,0x123300000001d98717,0x1ed478d80000001282,0xaa3ea400000000,0x0,0x0,0x0,0x0,0x879e1980000000,0x22d888e8000,0x29a200000009a325ee,0x21d886240000002a40,0x8a1400088d8000,0x25500002327000219c,0xa4100009b6c000,0x227600021890002a8f,0x23238b50000,0x259f00000008a261eb,0x29f1a54c000000263d,0x89da1d80000000]
  | 17 => [0x87961960000000,0x8021ecc000,0x1deb00000004c792cf,0x21e886640000001e3a,0x0,0x0,0x0,0x0,0x219e865c0000002196,0x95488030000000,0x29064c7c000,0x21e900000008661e3b,0x21ed000219700021e5,0x96840001ed0000,0x1dec000295500012d0,0x8668000879c000,0x87b619e0000000,0x7ff1ec0000,0x1ded00000004c812d1,0x21ea866c0000001e3c,0x0,0x0,0x0,0x0,0x7b01ed000000007b3,0x1ed47b10000000,0x98f09dc000,0x223b000000088e862b,0x7ff00008030000802,0x20100001ec4000,0x5dc00009de0000228,0x8b640008b60000,0x96865520000000,0x8041ed4000,0x1fc700000004c6d2cc,0x259e953c0000002016,0x0,0x0,0x0,0x0,0x12d14b4000000012cf,0x4b302280000000,0x14ab4b34000,0x25ef000000097b9147,0x1320000131f000131e,0x4c6c00009dc000,0x10f800014fa00012cd,0x9a340009a30000,0xa5569060000000,0x9de263c000,0x1de8000000053e94ab,0x2952a40c0000001e37,0x0,0x0,0x0,0x0,0x1ded77b00000001deb,0x7f1c5dc0000000,0x1de843e0000,0x29a30000000a689de9,0x1e3c0001e3b0001e3a,0x805800018ac000,0x1de90001e370001147,0xa904000a900000,0x879e1980000000,0x22d888e8000,0x29a200000009a325ee,0x21d886240000002a40,0x0,0x0,0x0,0x0,0x219b86680000002199,0x953e2d90000000,0x29039a34000,0x218a00000008626a41,0x21ea00021e900021e8,0x967800088ec000,0x29a3000295200025ef,0x86280008760000]
  | 18 => [0x8a0c00088d0000,0x136d00008a00000851,0x7a240004ef0000,0x228600021990001ed8,0x223c88d40000002234,0x97c08a10000000,0x29a44ef4000,0x2287000000088d9ed9,0x0,0x0,0x0,0x0,0x228b000000088d6283,0x136e98fc0000000852,0x7a2a9f30000000,0x219a8a14000,0x8a2c00088f0000,0x136f000089d000084e,0x7a2c0004ef8000,0x2288000219b0001eda,0x84e21480000000851,0x214c84f0000000,0xa2d0c54000,0x219d000000086706c9,0x0,0x0,0x0,0x0,0x89d000000022848a0,0x2c62288000000084f,0x19e8a7c0000000,0x22d98c9c000,0x98fc00097c0000,0x136a00008a20000853,0x81940004ee4000,0x263c000254f00020b4,0x136f4db8000000136d,0x4da82c60000000,0x15494dac000,0x2551000000095411e5,0x0,0x0,0x0,0x0,0x13be00000004ef53bc,0x136b4ee40000000315,0x46595980000000,0x268d9b6c000,0xa7cc000a690000,0x15490000a7c0000a2d,0x7a180005660000,0x29f000029030001ed5,0x1e8b7a280000001e89,0x819467a0000000,0x1e864658000,0x29050000000a411e87,0x0,0x0,0x0,0x0,0x1eda00000007b65ed8,0x11e582d000000006c9,0x7a1ded50000000,0x2a41aa3c000,0x8a1400088d8000,0x25500002327000219c,0xa4100009b6c000,0x227600021890002a8f,0x219b86680000002199,0x953e2d90000000,0x29039a34000,0x218a00000008626a41,0x0,0x0,0x0,0x0,0x228800000008a1e286,0x255198f0000000219d,0xa4169f00000000,0x218a89d8000]
  | 19 => [0x23218b48000,0x140b000000024f88ef,0x1f767c9c000000145a,0x8a1a1e80000000,0x22da00022d300022d2,0x9a3800024fc000,0x1f770002a42000145b,0x8a1c0008b50000,0x232900000008b4e321,0x140c9b7400000008f0,0x7ca2a910000000,0x21e98c8c000,0x0,0x0,0x0,0x0,0x23298b68000,0x140d000000024ec8ec,0x1f787ca4000000145c,0x8a221ea0000000,0x8ec00008f000008ef,0x23c400023b4000,0x7670000acb00003b3,0x867400087ac000,0x93b000000024fc93e,0x364250000000008ed,0x1c60b1a0000000,0x223b8a24000,0x0,0x0,0x0,0x0,0x26dd9a38000,0x1408000000025008f1,0x2152840c0000001457,0x98f259e0000000,0x140d000140c000140b,0x50200000d90000,0x128300015e70001409,0x9544000967c000,0x145c0000000516d45a,0x1409515c00000003b3,0x48d16360000000,0x25ef98f4000,0x0,0x0,0x0,0x0,0x2a91a908000,0x15e700000002c68acb,0x1f737c900000001636,0xa7c29520000000,0x1f290001f280001f27,0x840c0001c60000,0x1f250001f240001234,0xa414000a54c000,0x1f7800000007dddf76,0x128385480000000767,0x7c95f730000000,0x29a3a7c4000,0x0,0x0,0x0,0x0,0x23238b50000,0x259f00000008a261eb,0x29f1a54c000000263d,0x89da1d80000000,0x21ea00021e900021e8,0x967800088ec000,0x29a3000295200025ef,0x86280008760000,0x228800000008a1e286,0x255198f0000000219d,0xa4169f00000000,0x218a89d8000,0x0,0x0,0x0,0x0]
  | _ => []

def table : Nat → Nat → List Nat
  | 0 => tab0
  | 1 => tab1
  | 2 => tab2
  | 3 => tab3
  | 4 => tab4
  | 5 => tab5
  | _ => fun _ => []

def token (k : Nat) (x y z : V) : Nat :=
  let v := idV y*20 + idV x
  (((table k (idV z)).getD (v/5) 0) >>> (14*(v%5))) &&& 16383
def accepted (k : Nat) (x y z : V) : Bool :=
  let w := token k x y z
  !valid k x y z || (rep (w%79)).all (fun l => need k x y z (move w l))

set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem c0x0 : ∀ y z : V,accepted 0 (0,0) y z=true := by decide +kernel
theorem c0x1 : ∀ y z : V,accepted 0 (0,1) y z=true := by decide +kernel
theorem c0x2 : ∀ y z : V,accepted 0 (0,2) y z=true := by decide +kernel
theorem c0x3 : ∀ y z : V,accepted 0 (0,3) y z=true := by decide +kernel
theorem c0x4 : ∀ y z : V,accepted 0 (1,0) y z=true := by decide +kernel
theorem c0x5 : ∀ y z : V,accepted 0 (1,1) y z=true := by decide +kernel
theorem c0x6 : ∀ y z : V,accepted 0 (1,2) y z=true := by decide +kernel
theorem c0x7 : ∀ y z : V,accepted 0 (1,3) y z=true := by decide +kernel
theorem c0x8 : ∀ y z : V,accepted 0 (2,0) y z=true := by decide +kernel
theorem c0x9 : ∀ y z : V,accepted 0 (2,1) y z=true := by decide +kernel
theorem c0x10 : ∀ y z : V,accepted 0 (2,2) y z=true := by decide +kernel
theorem c0x11 : ∀ y z : V,accepted 0 (2,3) y z=true := by decide +kernel
theorem c0x12 : ∀ y z : V,accepted 0 (3,0) y z=true := by decide +kernel
theorem c0x13 : ∀ y z : V,accepted 0 (3,1) y z=true := by decide +kernel
theorem c0x14 : ∀ y z : V,accepted 0 (3,2) y z=true := by decide +kernel
theorem c0x15 : ∀ y z : V,accepted 0 (3,3) y z=true := by decide +kernel
theorem c0x16 : ∀ y z : V,accepted 0 (4,0) y z=true := by decide +kernel
theorem c0x17 : ∀ y z : V,accepted 0 (4,1) y z=true := by decide +kernel
theorem c0x18 : ∀ y z : V,accepted 0 (4,2) y z=true := by decide +kernel
theorem c0x19 : ∀ y z : V,accepted 0 (4,3) y z=true := by decide +kernel
theorem K0 : ∀ x y z : V,accepted 0 x y z=true := by
  intro x
  obtain ⟨p,h⟩ := x
  fin_cases p <;> fin_cases h
  · exact c0x0
  · exact c0x1
  · exact c0x2
  · exact c0x3
  · exact c0x4
  · exact c0x5
  · exact c0x6
  · exact c0x7
  · exact c0x8
  · exact c0x9
  · exact c0x10
  · exact c0x11
  · exact c0x12
  · exact c0x13
  · exact c0x14
  · exact c0x15
  · exact c0x16
  · exact c0x17
  · exact c0x18
  · exact c0x19
theorem c1x0 : ∀ y z : V,accepted 1 (0,0) y z=true := by decide +kernel
theorem c1x1 : ∀ y z : V,accepted 1 (0,1) y z=true := by decide +kernel
theorem c1x2 : ∀ y z : V,accepted 1 (0,2) y z=true := by decide +kernel
theorem c1x3 : ∀ y z : V,accepted 1 (0,3) y z=true := by decide +kernel
theorem c1x4 : ∀ y z : V,accepted 1 (1,0) y z=true := by decide +kernel
theorem c1x5 : ∀ y z : V,accepted 1 (1,1) y z=true := by decide +kernel
theorem c1x6 : ∀ y z : V,accepted 1 (1,2) y z=true := by decide +kernel
theorem c1x7 : ∀ y z : V,accepted 1 (1,3) y z=true := by decide +kernel
theorem c1x8 : ∀ y z : V,accepted 1 (2,0) y z=true := by decide +kernel
theorem c1x9 : ∀ y z : V,accepted 1 (2,1) y z=true := by decide +kernel
theorem c1x10 : ∀ y z : V,accepted 1 (2,2) y z=true := by decide +kernel
theorem c1x11 : ∀ y z : V,accepted 1 (2,3) y z=true := by decide +kernel
theorem c1x12 : ∀ y z : V,accepted 1 (3,0) y z=true := by decide +kernel
theorem c1x13 : ∀ y z : V,accepted 1 (3,1) y z=true := by decide +kernel
theorem c1x14 : ∀ y z : V,accepted 1 (3,2) y z=true := by decide +kernel
theorem c1x15 : ∀ y z : V,accepted 1 (3,3) y z=true := by decide +kernel
theorem c1x16 : ∀ y z : V,accepted 1 (4,0) y z=true := by decide +kernel
theorem c1x17 : ∀ y z : V,accepted 1 (4,1) y z=true := by decide +kernel
theorem c1x18 : ∀ y z : V,accepted 1 (4,2) y z=true := by decide +kernel
theorem c1x19 : ∀ y z : V,accepted 1 (4,3) y z=true := by decide +kernel
theorem K1 : ∀ x y z : V,accepted 1 x y z=true := by
  intro x
  obtain ⟨p,h⟩ := x
  fin_cases p <;> fin_cases h
  · exact c1x0
  · exact c1x1
  · exact c1x2
  · exact c1x3
  · exact c1x4
  · exact c1x5
  · exact c1x6
  · exact c1x7
  · exact c1x8
  · exact c1x9
  · exact c1x10
  · exact c1x11
  · exact c1x12
  · exact c1x13
  · exact c1x14
  · exact c1x15
  · exact c1x16
  · exact c1x17
  · exact c1x18
  · exact c1x19
theorem c2x0 : ∀ y z : V,accepted 2 (0,0) y z=true := by decide +kernel
theorem c2x1 : ∀ y z : V,accepted 2 (0,1) y z=true := by decide +kernel
theorem c2x2 : ∀ y z : V,accepted 2 (0,2) y z=true := by decide +kernel
theorem c2x3 : ∀ y z : V,accepted 2 (0,3) y z=true := by decide +kernel
theorem c2x4 : ∀ y z : V,accepted 2 (1,0) y z=true := by decide +kernel
theorem c2x5 : ∀ y z : V,accepted 2 (1,1) y z=true := by decide +kernel
theorem c2x6 : ∀ y z : V,accepted 2 (1,2) y z=true := by decide +kernel
theorem c2x7 : ∀ y z : V,accepted 2 (1,3) y z=true := by decide +kernel
theorem c2x8 : ∀ y z : V,accepted 2 (2,0) y z=true := by decide +kernel
theorem c2x9 : ∀ y z : V,accepted 2 (2,1) y z=true := by decide +kernel
theorem c2x10 : ∀ y z : V,accepted 2 (2,2) y z=true := by decide +kernel
theorem c2x11 : ∀ y z : V,accepted 2 (2,3) y z=true := by decide +kernel
theorem c2x12 : ∀ y z : V,accepted 2 (3,0) y z=true := by decide +kernel
theorem c2x13 : ∀ y z : V,accepted 2 (3,1) y z=true := by decide +kernel
theorem c2x14 : ∀ y z : V,accepted 2 (3,2) y z=true := by decide +kernel
theorem c2x15 : ∀ y z : V,accepted 2 (3,3) y z=true := by decide +kernel
theorem c2x16 : ∀ y z : V,accepted 2 (4,0) y z=true := by decide +kernel
theorem c2x17 : ∀ y z : V,accepted 2 (4,1) y z=true := by decide +kernel
theorem c2x18 : ∀ y z : V,accepted 2 (4,2) y z=true := by decide +kernel
theorem c2x19 : ∀ y z : V,accepted 2 (4,3) y z=true := by decide +kernel
theorem K2 : ∀ x y z : V,accepted 2 x y z=true := by
  intro x
  obtain ⟨p,h⟩ := x
  fin_cases p <;> fin_cases h
  · exact c2x0
  · exact c2x1
  · exact c2x2
  · exact c2x3
  · exact c2x4
  · exact c2x5
  · exact c2x6
  · exact c2x7
  · exact c2x8
  · exact c2x9
  · exact c2x10
  · exact c2x11
  · exact c2x12
  · exact c2x13
  · exact c2x14
  · exact c2x15
  · exact c2x16
  · exact c2x17
  · exact c2x18
  · exact c2x19
theorem c3x0 : ∀ y z : V,accepted 3 (0,0) y z=true := by decide +kernel
theorem c3x1 : ∀ y z : V,accepted 3 (0,1) y z=true := by decide +kernel
theorem c3x2 : ∀ y z : V,accepted 3 (0,2) y z=true := by decide +kernel
theorem c3x3 : ∀ y z : V,accepted 3 (0,3) y z=true := by decide +kernel
theorem c3x4 : ∀ y z : V,accepted 3 (1,0) y z=true := by decide +kernel
theorem c3x5 : ∀ y z : V,accepted 3 (1,1) y z=true := by decide +kernel
theorem c3x6 : ∀ y z : V,accepted 3 (1,2) y z=true := by decide +kernel
theorem c3x7 : ∀ y z : V,accepted 3 (1,3) y z=true := by decide +kernel
theorem c3x8 : ∀ y z : V,accepted 3 (2,0) y z=true := by decide +kernel
theorem c3x9 : ∀ y z : V,accepted 3 (2,1) y z=true := by decide +kernel
theorem c3x10 : ∀ y z : V,accepted 3 (2,2) y z=true := by decide +kernel
theorem c3x11 : ∀ y z : V,accepted 3 (2,3) y z=true := by decide +kernel
theorem c3x12 : ∀ y z : V,accepted 3 (3,0) y z=true := by decide +kernel
theorem c3x13 : ∀ y z : V,accepted 3 (3,1) y z=true := by decide +kernel
theorem c3x14 : ∀ y z : V,accepted 3 (3,2) y z=true := by decide +kernel
theorem c3x15 : ∀ y z : V,accepted 3 (3,3) y z=true := by decide +kernel
theorem c3x16 : ∀ y z : V,accepted 3 (4,0) y z=true := by decide +kernel
theorem c3x17 : ∀ y z : V,accepted 3 (4,1) y z=true := by decide +kernel
theorem c3x18 : ∀ y z : V,accepted 3 (4,2) y z=true := by decide +kernel
theorem c3x19 : ∀ y z : V,accepted 3 (4,3) y z=true := by decide +kernel
theorem K3 : ∀ x y z : V,accepted 3 x y z=true := by
  intro x
  obtain ⟨p,h⟩ := x
  fin_cases p <;> fin_cases h
  · exact c3x0
  · exact c3x1
  · exact c3x2
  · exact c3x3
  · exact c3x4
  · exact c3x5
  · exact c3x6
  · exact c3x7
  · exact c3x8
  · exact c3x9
  · exact c3x10
  · exact c3x11
  · exact c3x12
  · exact c3x13
  · exact c3x14
  · exact c3x15
  · exact c3x16
  · exact c3x17
  · exact c3x18
  · exact c3x19
theorem c4x0 : ∀ y z : V,accepted 4 (0,0) y z=true := by decide +kernel
theorem c4x1 : ∀ y z : V,accepted 4 (0,1) y z=true := by decide +kernel
theorem c4x2 : ∀ y z : V,accepted 4 (0,2) y z=true := by decide +kernel
theorem c4x3 : ∀ y z : V,accepted 4 (0,3) y z=true := by decide +kernel
theorem c4x4 : ∀ y z : V,accepted 4 (1,0) y z=true := by decide +kernel
theorem c4x5 : ∀ y z : V,accepted 4 (1,1) y z=true := by decide +kernel
theorem c4x6 : ∀ y z : V,accepted 4 (1,2) y z=true := by decide +kernel
theorem c4x7 : ∀ y z : V,accepted 4 (1,3) y z=true := by decide +kernel
theorem c4x8 : ∀ y z : V,accepted 4 (2,0) y z=true := by decide +kernel
theorem c4x9 : ∀ y z : V,accepted 4 (2,1) y z=true := by decide +kernel
theorem c4x10 : ∀ y z : V,accepted 4 (2,2) y z=true := by decide +kernel
theorem c4x11 : ∀ y z : V,accepted 4 (2,3) y z=true := by decide +kernel
theorem c4x12 : ∀ y z : V,accepted 4 (3,0) y z=true := by decide +kernel
theorem c4x13 : ∀ y z : V,accepted 4 (3,1) y z=true := by decide +kernel
theorem c4x14 : ∀ y z : V,accepted 4 (3,2) y z=true := by decide +kernel
theorem c4x15 : ∀ y z : V,accepted 4 (3,3) y z=true := by decide +kernel
theorem c4x16 : ∀ y z : V,accepted 4 (4,0) y z=true := by decide +kernel
theorem c4x17 : ∀ y z : V,accepted 4 (4,1) y z=true := by decide +kernel
theorem c4x18 : ∀ y z : V,accepted 4 (4,2) y z=true := by decide +kernel
theorem c4x19 : ∀ y z : V,accepted 4 (4,3) y z=true := by decide +kernel
theorem K4 : ∀ x y z : V,accepted 4 x y z=true := by
  intro x
  obtain ⟨p,h⟩ := x
  fin_cases p <;> fin_cases h
  · exact c4x0
  · exact c4x1
  · exact c4x2
  · exact c4x3
  · exact c4x4
  · exact c4x5
  · exact c4x6
  · exact c4x7
  · exact c4x8
  · exact c4x9
  · exact c4x10
  · exact c4x11
  · exact c4x12
  · exact c4x13
  · exact c4x14
  · exact c4x15
  · exact c4x16
  · exact c4x17
  · exact c4x18
  · exact c4x19
theorem c5x0 : ∀ y z : V,accepted 5 (0,0) y z=true := by decide +kernel
theorem c5x1 : ∀ y z : V,accepted 5 (0,1) y z=true := by decide +kernel
theorem c5x2 : ∀ y z : V,accepted 5 (0,2) y z=true := by decide +kernel
theorem c5x3 : ∀ y z : V,accepted 5 (0,3) y z=true := by decide +kernel
theorem c5x4 : ∀ y z : V,accepted 5 (1,0) y z=true := by decide +kernel
theorem c5x5 : ∀ y z : V,accepted 5 (1,1) y z=true := by decide +kernel
theorem c5x6 : ∀ y z : V,accepted 5 (1,2) y z=true := by decide +kernel
theorem c5x7 : ∀ y z : V,accepted 5 (1,3) y z=true := by decide +kernel
theorem c5x8 : ∀ y z : V,accepted 5 (2,0) y z=true := by decide +kernel
theorem c5x9 : ∀ y z : V,accepted 5 (2,1) y z=true := by decide +kernel
theorem c5x10 : ∀ y z : V,accepted 5 (2,2) y z=true := by decide +kernel
theorem c5x11 : ∀ y z : V,accepted 5 (2,3) y z=true := by decide +kernel
theorem c5x12 : ∀ y z : V,accepted 5 (3,0) y z=true := by decide +kernel
theorem c5x13 : ∀ y z : V,accepted 5 (3,1) y z=true := by decide +kernel
theorem c5x14 : ∀ y z : V,accepted 5 (3,2) y z=true := by decide +kernel
theorem c5x15 : ∀ y z : V,accepted 5 (3,3) y z=true := by decide +kernel
theorem c5x16 : ∀ y z : V,accepted 5 (4,0) y z=true := by decide +kernel
theorem c5x17 : ∀ y z : V,accepted 5 (4,1) y z=true := by decide +kernel
theorem c5x18 : ∀ y z : V,accepted 5 (4,2) y z=true := by decide +kernel
theorem c5x19 : ∀ y z : V,accepted 5 (4,3) y z=true := by decide +kernel
theorem K5 : ∀ x y z : V,accepted 5 x y z=true := by
  intro x
  obtain ⟨p,h⟩ := x
  fin_cases p <;> fin_cases h
  · exact c5x0
  · exact c5x1
  · exact c5x2
  · exact c5x3
  · exact c5x4
  · exact c5x5
  · exact c5x6
  · exact c5x7
  · exact c5x8
  · exact c5x9
  · exact c5x10
  · exact c5x11
  · exact c5x12
  · exact c5x13
  · exact c5x14
  · exact c5x15
  · exact c5x16
  · exact c5x17
  · exact c5x18
  · exact c5x19
theorem allOK (k : Fin 6) : ∀ x y z : V,accepted k.val x y z=true := by
  fin_cases k
  · exact K0
  · exact K1
  · exact K2
  · exact K3
  · exact K4
  · exact K5

def InCatalog (c : C) : Prop := ∃ i : Fin 79, ∃ r : P ≃ P,∃ h : H ≃ H, r 0=0 ∧ h 0=0 ∧
  ∀ l∈rep i.val, ((r l.1.1,h l.1.2),l.2)∈c
theorem belongs {c : C} (k : Fin 6) (x y z : V) (good : valid k.val x y z=true)
    (has : ∀ l : L,need k.val x y z l=true → l∈c) : InCatalog c := by
  let w := token k.val x y z
  have H := allOK k x y z
  simp only [accepted,good,Bool.not_true,Bool.false_or,List.all_eq_true] at H
  let r := Equiv.ofBijective (rowMap (rix w)) (rowOK (rix w)).2
  let h := Equiv.ofBijective (holeMap (hix w)) (holeOK (hix w)).2
  refine ⟨⟨w%79,Nat.mod_lt _ (by decide)⟩,r,h,(rowOK _).1,(holeOK _).1,?_⟩
  intro l hl
  exact has _ (H l hl)
end PEqualNP.Outside.L_meta_9248.Pivot
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
namespace Link
open PEqualNP.Outside.L_meta_9248.Pivot (need needStep needEnd valid)

theorem stepSupport {c s b x l} (m : Mark c s b x) (q : needStep s b x l=true) : l∈c := by
  cases b with
  | true =>
    have eq : l=(x,false) := by simpa [needStep] using q
    exact eq ▸ m.2
  | false =>
    obtain ⟨⟨p,j⟩,sign⟩ := l
    cases sign with
    | false => simp [needStep] at q
    | true =>
      have fact : p=x.1 ∧ j∉s.map Prod.snd ∧ j≠x.2 := by simpa [needStep,and_assoc] using q
      obtain ⟨rfl,away,ne⟩ := fact
      apply m.2.2 j _ ne
      rintro ⟨q,hq⟩
      exact away (List.mem_map.mpr ⟨(q,j),hq,rfl⟩)

theorem endSupport {c s p l} (m : Blocked c s p) (q : needEnd s p l=true) : l∈c := by
  obtain ⟨⟨r,h⟩,b⟩ := l
  cases b with
  | false => simp [needEnd] at q
  | true =>
    have fact : r=p ∧ h∉s.map Prod.snd := by simpa [needEnd] using q
    obtain ⟨rfl,away⟩ := fact
    apply m.2 h
    rintro ⟨j,hj⟩
    exact away (List.mem_map.mpr ⟨(j,h),hj,rfl⟩)

theorem otherHole {c s b x w} (m : Mark c s b x) (hw : w∈s) : w.2≠x.2 := by
  intro eq
  apply m.1
  exact ⟨w.1,by simpa only [←eq] using hw⟩
theorem otherRow {c s x w} (m : Mark c s false x) (hw : w∈s) : w.1≠x.1 := by
  intro eq
  apply m.2.1
  exact ⟨w.2,by simpa only [←eq] using hw⟩

def Imp (c : C) (k : Fin 6) := ∃ x y z,valid k.val x y z=true ∧ ∀ l,need k.val x y z l=true → l∈c

theorem pairImp {c} {k : Fin 6} (small : k.val<2) (m : PairEnd c (decide (k.val=1))) : Imp c k := by
  obtain ⟨x,first,r,last⟩ := m
  have ne : x.1 ≠ r := by
    intro eq
    exact last.1 ⟨x.2,by simp [←eq]⟩
  refine ⟨x,(r,0),(0,0),by simp [valid,small,ne],?_⟩
  intro l q
  simp only [need,if_pos small,Bool.or_eq_true] at q
  exact q.elim (stepSupport first) (endSupport last)

theorem tripleImp {c n} {k : Fin 6} (big : 2≤k.val)
    (m : Three c (decide (3≤k.val)) (decide (4≤k.val)) (decide (5≤k.val)) n) : Imp c k := by
  obtain ⟨x,y,z,mx,my,mz,_⟩ := m
  have rowY : 4≤k.val ∨ x.1≠y.1 := by
    by_cases h : 4≤k.val
    · exact Or.inl h
    · exact Or.inr (otherRow (show Mark c [x] false y by simpa [h] using my) (by simp))
  have rowZ : 5≤k.val ∨ (x.1≠z.1 ∧ y.1≠z.1) := by
    by_cases h : 5≤k.val
    · exact Or.inl h
    · have zero : Mark c [y,x] false z := by simpa [h] using mz
      exact Or.inr ⟨otherRow zero (by simp),otherRow zero (by simp)⟩
  have ns : ¬k.val<2 := by omega
  have ok : valid k.val x y z=true := by
    simp only [valid,if_neg ns,decide_eq_true_eq]
    exact ⟨otherHole my (by simp),otherHole mz (by simp),otherHole mz (by simp),rowY,rowZ⟩
  refine ⟨x,y,z,ok,?_⟩
  intro l q
  simp only [need,if_neg ns,Bool.or_eq_true] at q
  exact q.elim (fun h => h.elim (stepSupport mx) (stepSupport my)) (stepSupport mz)

theorem data {c} (p : HasPattern c) : ∃ k : Fin 6, Imp c k := by
  cases p with
  | doubleThree p => exact ⟨0,pairImp (by decide) p⟩
  | stair321 p => exact ⟨2,tripleImp (by decide) p⟩
  | reservedThree p => exact ⟨1,pairImp (by decide) p⟩
  | reservedStair21 p => exact ⟨3,tripleImp (by decide) p⟩
  | doubleReserveSame p | doubleReserveDifferent p => exact ⟨4,tripleImp (by decide) p⟩
  | tripleReserveSame p | tripleReservePair p | tripleReserveDifferent p => exact ⟨5,tripleImp (by decide) p⟩
end Link
end PEqualNP.Outside.L_meta_9248.First

namespace PEqualNP.Outside.L_meta_9248.Pivot
open PEqualNP.ProofComplexity PEqualNP.Search
variable {Var : Type} [DecidableEq Var]

def replay (db : List (List (Literal Var))) (fs : List (Literal Var)) : List Nat → Bool
  | [] => false
  | i :: trail =>
    match db[i]? with
    | none => false
    | some d =>
      match d.filter (fun l => !fs.contains l) with
      | [] => true
      | [l] => replay db (negLit l :: fs) trail
      | _ => false

theorem replay_sound (db : List (List (Literal Var))) (Γ : Set (Clause Var))
    (A : Set (Literal Var)) (hd : ∀ d ∈ db, d.toFinset ∈ Γ)
    (trail : List Nat) (fs : List (Literal Var))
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


def trail : Nat → List Nat
  | 0 => [0,1,35]
  | 1 => [0,1,5]
  | 2 => [1,2,35,39]
  | 3 => [1,2,5,9]
  | 4 => [0,35,1,29,30,31,36,2,22,23,37,3,14,4,38]
  | 5 => [1,35,0,26,27,28,39,2,22,23,40,3,14,4,41]
  | 6 => [0,35,1,29,30,31,36,2,12,13,37,3,24,4,38]
  | 7 => [0,35,1,9,10,11,36,2,32,33,37,3,24,4,38]
  | 8 => [0,5,1,6,7,8,39,2,32,33,40,3,24,4,41]
  | 9 => [1,35,0,26,27,28,39,2,12,13,40,3,24,4,41]
  | 10 => [1,35,0,6,7,8,39,2,32,33,40,3,24,4,41]
  | 11 => [1,5,0,9,10,11,36,2,32,33,37,3,24,4,38]
  | 12 => [1,35,39,2,26,0,17,18,32,33,40,3,14,4,41]
  | 13 => [1,35,39,2,26,0,7,8,32,33,40,3,24,4,41]
  | 14 => [1,35,39,2,6,0,12,13,27,28,40,3,24,4,41]
  | 15 => [1,5,9,2,10,11,36,0,27,28,42,3,24,4,43]
  | 16 => [1,35,39,2,26,32,33,40,3,17,0,8,24,4,41]
  | 17 => [1,35,39,2,26,32,33,40,3,7,0,14,18,4,41]
  | 18 => [1,35,39,2,6,12,13,40,3,27,0,18,34,4,41]
  | 19 => [1,5,9,2,10,11,36,42,3,27,0,18,34,4,43]
  | 20 => [0,35]
  | 21 => [0,5]
  | 22 => [1,35]
  | 23 => [1,35,39]
  | 24 => [1,5]
  | 25 => [1,5,9]
  | 26 => [26,0,29,32,33,35,1,19,20,21,36,37,3,12,14,4,38]
  | 27 => [26,0,29,32,33,35,1,9,10,11,36,37,3,22,24,4,38]
  | 28 => [6,0,9,12,13,35,1,29,30,31,36,37,3,22,24,4,38]
  | 29 => [36,0,5,6,7,8,39,1,29,30,31,42,3,22,24,4,43]
  | 30 => [26,29,1,32,33,35,0,16,17,18,39,40,3,12,14,4,41]
  | 31 => [26,29,1,32,33,35,0,6,7,8,39,40,3,22,24,4,41]
  | 32 => [6,9,1,12,13,35,0,26,27,28,39,40,3,22,24,4,41]
  | 33 => [36,39,1,5,0,9,10,11,26,27,28,42,3,22,24,4,43]
  | 34 => [25,1,26,27,28,35,39,2,16,22,23,40,3,7,14,4,41]
  | 35 => [27,30,1,32,34,35,39,2,16,0,7,8,22,23,4,40,41]
  | 36 => [25,1,26,27,28,35,39,2,6,12,13,40,3,17,24,4,41]
  | 37 => [27,30,1,32,34,35,39,2,6,0,12,13,17,18,4,40,41]
  | 38 => [5,1,6,7,8,35,39,2,26,32,33,40,3,17,24,4,41]
  | 39 => [35,1,5,9,10,11,36,2,26,32,33,37,3,17,24,4,38]
  | 40 => [7,10,1,12,14,35,39,2,26,0,17,18,32,33,4,40,41]
  | 41 => [37,40,1,5,9,10,11,42,2,26,0,17,18,32,33,4,44]
  | 42 => [15,19,20,21,25,0,29,30,31,35,36,2,9,12,3,13,4,37]
  | 43 => [5,9,10,11,25,0,29,30,31,35,36,2,19,22,3,23,4,37]
  | 44 => [25,29,30,31,35,0,5,6,7,8,39,2,19,22,3,23,4,40]
  | 45 => [15,16,17,18,25,1,26,27,28,35,39,2,6,12,3,13,4,40]
  | 46 => [16,19,22,23,26,29,1,32,33,35,0,6,7,3,8,4,39,40]
  | 47 => [5,6,7,8,25,1,26,27,28,35,39,2,16,22,3,23,4,40]
  | 48 => [25,26,27,28,35,1,5,9,10,11,36,2,16,22,3,23,4,37]
  | 49 => [6,9,12,13,26,29,1,32,33,35,0,16,17,3,18,4,39,40]
  | 50 => [26,29,32,33,36,39,1,5,0,9,10,11,16,17,3,18,4,42]
  | 51 => [5,6,7,8,15,16,17,18,25,1,26,2,27,3,28,4,35,39]
  | 52 => [15,16,17,18,25,26,27,28,35,1,5,9,2,10,3,11,4,36]
  | 53 => [5,9,10,11,15,19,20,21,25,0,29,2,30,3,31,4,35,36]
  | 54 => [15,19,20,21,25,29,30,31,35,0,5,6,2,7,3,8,4,39]
  | 55 => [16,19,22,23,25,0,29,30,31,35,36,37,3,10,12,14,4,38]
  | 56 => [6,9,12,13,25,0,29,30,31,35,36,37,3,20,22,24,4,38]
  | 57 => [26,29,32,33,35,0,5,6,7,8,39,40,3,20,22,24,4,41]
  | 58 => [16,19,22,23,25,1,26,27,28,35,39,40,3,7,12,14,4,41]
  | 59 => [17,20,22,24,26,29,1,32,33,35,0,6,7,8,4,39,40,41]
  | 60 => [6,9,12,13,25,1,26,27,28,35,39,40,3,17,22,24,4,41]
  | 61 => [5,6,7,8,26,29,1,32,33,35,39,40,3,17,22,24,4,41]
  | 62 => [26,29,32,33,35,1,5,9,10,11,36,37,3,17,22,24,4,38]
  | 63 => [7,10,12,14,26,29,1,32,33,35,0,16,17,18,4,39,40,41]
  | 64 => [27,30,32,34,36,39,1,5,0,9,10,11,16,17,18,4,42,43]
  | 65 => [5,9,10,11,15,16,17,18,25,26,2,27,3,28,4,36,39,42]
  | 66 => [5,6,7,8,15,19,20,21,25,26,2,27,3,28,4,36,39,42]
  | 67 => [15,19,20,21,25,26,27,28,35,36,2,6,9,12,3,13,4,37]
  | 68 => [5,9,10,11,15,19,20,21,25,26,2,27,3,28,4,36,39,42]
  | 69 => [5,6,7,8,15,19,20,21,25,29,2,30,3,31,4,36,39,42]
  | 70 => [15,19,20,21,25,29,30,31,35,36,2,6,9,12,3,13,4,37]
  | 71 => [6,9,12,13,15,19,20,21,25,0,29,30,3,31,4,35,36,37]
  | 72 => [5,9,10,11,16,19,22,23,25,0,29,30,3,31,4,35,36,37]
  | 73 => [16,19,22,23,25,29,30,31,35,0,5,6,7,3,8,4,39,40]
  | 74 => [6,9,12,13,15,19,20,21,25,26,27,3,28,4,37,40,42,44]
  | 75 => [5,6,7,8,16,19,22,23,25,29,30,3,31,4,37,40,42,44]
  | 76 => [16,19,22,23,25,29,30,31,35,36,37,3,7,10,12,14,4,38]
  | 77 => [7,10,12,14,16,19,22,23,25,0,29,30,31,4,35,36,37,38]
  | 78 => [17,20,22,24,26,29,32,33,35,0,5,6,7,8,4,39,40,41]
  | _ => []
theorem allReplays : ∀ i : Fin 79,replay input (rep i.val) (trail i.val)=true := by decide +kernel
theorem bought (i : Fin 79) : IsRUP (PHP 5 4) (rep i.val).toFinset := by
  apply replay_sound input (PHP 5 4) _ input_sound (trail i.val) (rep i.val)
  · intro l hl
    exact .hyp ⟨l,List.mem_toFinset.mpr hl,rfl⟩
  · exact allReplays i

def ren (r : P ≃ P) (h : H ≃ H) (l : L) : L := ((r l.1.1,h l.1.2),l.2)
def renC (r : P ≃ P) (h : H ≃ H) (c : C) := c.image (ren r h)
theorem renNeg (r : P ≃ P) (h : H ≃ H) (l : L) : ren r h (negLit l)=negLit (ren r h l) := rfl
theorem rawRen (r : P ≃ P) (h : H ≃ H) {d : C} (m : d ∈ PHP 5 4) : renC r h d ∈ PHP 5 4 := by
  rcases m with ⟨p,rfl⟩|⟨p,q,j,ne,rfl⟩
  · left
    refine ⟨r p,?_⟩
    ext l
    constructor
    · intro v
      obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp v
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ma
      exact Finset.mem_image.mpr ⟨h j,by simp,rfl⟩
    · intro v
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp v
      refine Finset.mem_image.mpr ⟨((p,h.symm j),true),Finset.mem_image.mpr ⟨_,by simp,rfl⟩,?_⟩
      simp [ren]
  · right
    exact ⟨r p,r q,h j,fun eq => ne (r.injective eq),by simp [renC,ren]⟩

theorem renForce (r : P ≃ P) (h : H ≃ H) {c : C} {l : L}
    (old : UPForces (PHP 5 4) (negLit '' (↑c : Set L)) l) :
    UPForces (PHP 5 4) (negLit '' (↑(renC r h c) : Set L)) (ren r h l) := by
  induction old with
  | hyp mem =>
    obtain ⟨a,ha,rfl⟩ := mem
    exact .hyp ⟨ren r h a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩
  | @unit d j hd hj others ih =>
    apply UPForces.unit (rawRen r h hd) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    intro w mw ne
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp mw
    exact ih a ma (fun eq => ne (eq ▸ rfl))

theorem renRup (r : P ≃ P) (h : H ≃ H) {c : C} (ok : IsRUP (PHP 5 4) c) :
    IsRUP (PHP 5 4) (renC r h c) := by
  obtain ⟨d,hd,dead⟩ := ok
  refine ⟨renC r h d,rawRen r h hd,?_⟩
  intro l ml
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp ml
  exact renForce r h (dead a ma)

def Exactly (c : C) : Prop := ∃ i : Fin 79,∃ r : P ≃ P,∃ h : H ≃ H,
  r 0=0 ∧ h 0=0 ∧ c=renC r h (rep i.val).toFinset

theorem exact_of_prime {c : C} (hc : InCatalog c)
    (prime : ∀ b : C,b⊂c → ¬ IsRUP (PHP 5 4) b) : Exactly c := by
  obtain ⟨i,r,h,r0,h0,all⟩ := hc
  refine ⟨i,r,h,r0,h0,?_⟩
  have sub : renC r h (rep i.val).toFinset ⊆ c := by
    intro w hw
    obtain ⟨l,ml,rfl⟩ := Finset.mem_image.mp hw
    exact all l (List.mem_toFinset.mp ml)
  by_contra diff
  exact prime _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm diff⟩) (renRup r h (bought i))
end PEqualNP.Outside.L_meta_9248.Pivot

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.Stable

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

end
end PEqualNP.Outside.L_meta_9246.Stable
open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.PrimeColumn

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

theorem transform {G : Set (Clause V)} (f : Clause V → Clause V)
    (sub : ∀ c, f c⊆c)
    (reconstruct : ∀ H : Set (Clause V), G⊆H → ∀ c, ∀ l∈c,
      UPForces H (assumptions (f c)) (negLit l))
    {cs} (run : IsRUPRun G cs) : IsRUPRun G (cs.map f) := by
  induction run with
  | nil => exact IsRUPRun.nil
  | @learn cs c prev step ih =>
    apply IsRUPRun.learn ih (shortenClause ?_ (reconstruct _ (fun _ hg => Or.inl hg) c) step)
    rintro d (base|learned)
    · exact ⟨d,Or.inl base,fun _ m => m⟩
    · exact ⟨f d,Or.inr (List.mem_map.mpr ⟨d,learned,rfl⟩),sub d⟩

end PEqualNP.Outside.L_meta_9246.PrimeColumn
namespace PEqualNP.Outside.L_meta_9246.PrimeColumn
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type} [DecidableEq V]
abbrev pool (G : Set (Clause V)) (cs : List (Clause V)) := G ∪ {d | d∈cs}
abbrev prime (G : Set (Clause V)) (c : Clause V) := ∀ d, d⊂c → ¬ IsRUP G d

theorem minSub (G : Set (Clause V)) (c : Clause V) (valid : IsRUP G c) :
    ∃ b, b⊆c ∧ IsRUP G b ∧ prime G b := by
  classical
  let P (n : Nat) : Prop := ∃ b : Clause V, b⊆c ∧ IsRUP G b ∧ b.card=n
  have nonempty : ∃ n, P n := ⟨c.card,c,Finset.Subset.rfl,valid,rfl⟩
  obtain ⟨b,sub,good,num⟩ := Nat.find_spec nonempty
  refine ⟨b,sub,good,?_⟩
  intro d proper small
  have atLeast : Nat.find nonempty ≤ d.card :=
    Nat.find_min' nonempty ⟨d,Finset.Subset.trans (Finset.ssubset_iff_subset_ne.mp proper).1 sub,small,rfl⟩
  have lt := Finset.card_lt_card proper
  omega

inductive PrimeRun (G : Set (Clause V)) : List (Clause V) → Prop
  | nil : PrimeRun G []
  | learn {cs c} (prior : PrimeRun G cs) (step : IsRUP (pool G cs) c)
      (tight : prime (pool G cs) c) (fresh : ∀ b ∈ pool G cs, ¬ b⊆c) : PrimeRun G (c::cs)

theorem PrimeRun.run {G : Set (Clause V)} {cs} (pr : PrimeRun G cs) : IsRUPRun G cs := by
  induction pr with
  | nil => exact .nil
  | learn _ s _ _ ih => exact .learn ih s

end PEqualNP.Outside.L_meta_9246.PrimeColumn
namespace PEqualNP.Outside.L_meta_9248.Trim
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
open PEqualNP.ProofComplexity PEqualNP.Search
abbrev C := Clause (Fin 5 × Fin 4)
theorem properSub {a b : C} (ha : Stable.Proper a) (sub : b⊆a) : Stable.Proper b := by
  intro l m n
  exact ha l (sub m) (sub n)

theorem restoreProper {cs : List C} (old : IsRUPRun (PHP 5 4) cs)
    (clean : ∀ c∈cs,Stable.Proper c) :
    ∃ ds, PrimeRun (PHP 5 4) ds ∧ ds.length ≤ cs.length ∧ (∀ c∈ds,Stable.Proper c) ∧
      ∀ d ∈ pool (PHP 5 4) cs, ∃ b ∈ pool (PHP 5 4) ds, b⊆d := by
  classical
  induction old with
  | nil => exact ⟨[],.nil,by simp,by simp,fun d m => ⟨d,m,Finset.Subset.rfl⟩⟩
  | @learn cs c prev step ih =>
    obtain ⟨ds,pr,len,proper,shrink⟩ := ih (fun q mq => clean q (List.mem_cons_of_mem _ mq))
    by_cases seen : ∃ b∈pool (PHP 5 4) ds, b⊆c
    · refine ⟨ds,pr,by simp; omega,proper,?_⟩
      rintro d (hg|hl)
      · exact shrink d (Or.inl hg)
      · rcases List.mem_cons.mp hl with rfl|hm
        · exact seen
        · exact shrink d (Or.inr hm)
    · have feasible : IsRUP (pool (PHP 5 4) ds) c :=
        shortenClause shrink (fun l m => UPForces.hyp ⟨l,m,rfl⟩) step
      obtain ⟨b,bc,valid,tight⟩ := minSub _ c feasible
      have fresh : ∀ q∈pool (PHP 5 4) ds, ¬q⊆b := by
        intro q hq qs
        exact seen ⟨q,hq,Finset.Subset.trans qs bc⟩
      refine ⟨b::ds,.learn pr valid tight fresh,by simpa using len,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact properSub (clean _ List.mem_cons_self) bc
        · exact proper _ hw
      · rintro d (hg|hl)
        · exact ⟨d,Or.inl hg,Finset.Subset.rfl⟩
        · rcases List.mem_cons.mp hl with rfl|hm
          · exact ⟨b,Or.inr (by simp),bc⟩
          · obtain ⟨e,he,ed⟩ := shrink d (Or.inr hm)
            refine ⟨e,?_,ed⟩
            rcases he with h|h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)

theorem baseNonempty : (∅ : C)∉PHP 5 4 := by
  rintro (⟨p,e⟩|⟨p,q,h,ne,e⟩)
  · have m : ((p,(0 : Fin 4)),true) ∈ (∅ : C) := e ▸ Finset.mem_image.mpr ⟨0,by simp,rfl⟩
    exact Finset.notMem_empty _ m
  · have m : ((p,h),false) ∈ (∅ : C) := by rw [e]; simp
    exact Finset.notMem_empty _ m

theorem oldest {G : Set C} {cs : List C} (r : PrimeRun G cs) (ne : cs≠[]) :
    ∃ rest c, cs=rest++[c] ∧ IsRUP G c ∧ prime G c ∧ ∀ b∈G,¬ b⊆c := by
  induction r with
  | nil => contradiction
  | @learn cs c prev step tight fresh ih =>
    by_cases n : cs=[]
    · subst cs
      have eq : pool G []=G := by ext d; simp [pool]
      rw [eq] at step tight fresh
      exact ⟨[],c,rfl,step,tight,fresh⟩
    · obtain ⟨s,w,e,r,p,f⟩ := ih n
      exact ⟨c::s,w,by simp [e],r,p,f⟩

theorem firstProperPrime {cs : List C} (old : IsRUPRun (PHP 5 4) cs) (empty : (∅ : C)∈cs) :
    ∃ rest c, IsRUPRun (PHP 5 4) (rest++[c]) ∧ (∅ : C)∈rest++[c] ∧
      (rest++[c]).length≤cs.length ∧ Stable.Proper c ∧ IsRUP (PHP 5 4) c ∧
      prime (PHP 5 4) c ∧ ∀ b∈PHP 5 4,¬b⊆c := by
  classical
  let ss := Stable.scrub cs
  have good : ∀ c∈ss,Stable.Proper c := fun c h => (((Stable.scrubbed cs).1 c).1 h).2
  have live : IsRUPRun (PHP 5 4) ss := Stable.reconstruct _ _ good
    (fun s base => Stable.removeTaut s cs (Stable.simulate old s base))
  have emp : (∅ : C)∈ss := ((Stable.scrubbed cs).1 _).2 ⟨empty,by simp [Stable.Proper]⟩
  obtain ⟨ds,ready,len,pr,sub⟩ := restoreProper live good
  obtain ⟨b,db,bc⟩ := sub ∅ (Or.inr emp)
  have eb : b=∅ := Finset.Subset.antisymm bc (Finset.empty_subset _)
  subst b
  have em := db.resolve_left baseNonempty
  have non : ds≠[] := by rintro rfl; exact List.not_mem_nil em
  obtain ⟨rs,c,e,r,pm,f⟩ := oldest ready non
  have clean := pr c (by simp [e])
  rw [e] at em len
  exact ⟨rs,c,e ▸ ready.run,em,len.trans (Stable.scrubbed cs).2,clean,r,pm,f⟩

end PEqualNP.Outside.L_meta_9248.Trim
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

theorem exactFirst {c : C} (rup : IsRUP (PHP 5 4) c) (proper : Proper c)
    (tight : ∀ b : C,b⊂c → ¬ IsRUP (PHP 5 4) b)
    (fresh : ∀ b∈PHP 5 4,¬b⊆c) : Pivot.Exactly c := by
  obtain ⟨k,x,y,z,ok,has⟩ := Link.data (nonrawStart rup proper fresh)
  exact Pivot.exact_of_prime (Pivot.belongs k x y z ok has) tight

theorem twelve_first79 :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (rest : List C) (c : C), IsRUPRun (PHP 5 4) (rest++[c]) ∧ (∅ : C)∈rest++[c] ∧
      (rest++[c]).length≤12 ∧ Pivot.Exactly c := by
  constructor
  · rintro ⟨cs,ok,empty,sz⟩
    obtain ⟨rest,c,run,emp,small,proper,rup,tight,fresh⟩ := Trim.firstProperPrime ok empty
    exact ⟨rest,c,run,emp,small.trans sz,exactFirst rup proper tight fresh⟩
  · rintro ⟨rest,c,run,emp,sz,_⟩
    exact ⟨rest++[c],run,emp,sz⟩
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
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
  · rintro d (⟨⟩|added)
    · rename_i old
      rcases old with hd|hd
      · exact fillSafe raw d hd
      · exact preserveNegative (allNegative d hd) (base d (Or.inr hd))
    · exact safeThree raw (same d added)

end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.Pivot
open PEqualNP.ProofComplexity PEqualNP.Search
variable {Var : Type} [DecidableEq Var]
theorem negTwice (k : Literal Var) : negLit (negLit k)=k := by
  rcases k with ⟨v,b⟩
  cases b <;> rfl
def derive (db : List (List (Literal Var))) (fs : List (Literal Var)) (k : Literal Var) : List Nat → Bool
  | [] => fs.contains (negLit k)
  | i::is => match db[i]? with
    | none => false
    | some d => match d.filter (fun l => !fs.contains l) with
      | [l] => derive db (negLit l ::fs) k is
      | _ => false

theorem derive_sound (db : List (List (Literal Var))) (G : Set (Clause Var)) (A : Set (Literal Var))
    (raw : ∀d∈db,d.toFinset∈G) (trail : List Nat) (fs : List (Literal Var)) (k : Literal Var)
    (init : ∀l∈fs, UPForces G A (negLit l)) (test : derive db fs k trail=true) : UPForces G A k := by
  induction trail generalizing fs with
  | nil =>
    have h : negLit k∈fs := by simpa [derive] using test
    simpa only [negTwice] using init _ h
  | cons i is ih =>
    simp only [derive] at test
    split at test
    · contradiction
    next d get =>
      have hm := raw d (List.mem_of_getElem? get)
      split at test
      next l single =>
        have mem : l∈d.filter (fun v=> !fs.contains v) := by rw [single]; exact List.mem_cons_self
        have force : UPForces G A l := by
          apply UPForces.unit hm (List.mem_toFinset.mpr (List.mem_filter.mp mem).1) 
          intro v hv ne
          apply init
          by_contra hn
          have live : v∈d.filter (fun z => !fs.contains z) := by simp [List.mem_toFinset.mp hv,hn]
          rw [single] at live
          exact ne (List.mem_singleton.mp live)
        apply ih (negLit l::fs) _ test
        intro v hv
        rcases List.mem_cons.mp hv with rfl|old
        · simpa only [negTwice] using force
        · exact init v old
      next => contradiction


def tickets : Nat → Nat → List Nat
  | 0,0 => [1, 35, 0]
  | 0,2 => [1, 35, 0]
  | 0,4 => [1, 35, 0]
  | 0,8 => [0, 35, 1]
  | 0,10 => [0, 35, 1]
  | 0,12 => [0, 35, 1]
  | 1,2 => [1, 5, 0]
  | 1,4 => [1, 5, 0]
  | 1,6 => [1, 5, 0]
  | 1,10 => [0, 5, 1]
  | 1,12 => [0, 5, 1]
  | 1,14 => [0, 5, 1]
  | 2,8 => [2, 36, 39, 1]
  | 2,10 => [2, 36, 39, 1]
  | 2,12 => [2, 36, 39, 1]
  | 2,16 => [1, 35, 39, 2]
  | 2,18 => [1, 35, 39, 2]
  | 2,20 => [1, 35, 39, 2]
  | 3,10 => [2, 6, 9, 1]
  | 3,12 => [2, 6, 9, 1]
  | 3,14 => [2, 6, 9, 1]
  | 3,18 => [1, 5, 9, 2]
  | 3,20 => [1, 5, 9, 2]
  | 3,22 => [1, 5, 9, 2]
  | 20,0 => [35, 0]
  | 20,2 => [35, 0]
  | 20,4 => [35, 0]
  | 20,15 => [0, 35]
  | 21,2 => [5, 0]
  | 21,4 => [5, 0]
  | 21,6 => [5, 0]
  | 21,9 => [0, 5]
  | 22,7 => [1, 35]
  | 22,8 => [35, 1]
  | 22,10 => [35, 1]
  | 22,12 => [35, 1]
  | 23,8 => [36, 39, 1]
  | 23,10 => [36, 39, 1]
  | 23,12 => [36, 39, 1]
  | 23,23 => [1, 35, 39]
  | 24,1 => [1, 5]
  | 24,10 => [5, 1]
  | 24,12 => [5, 1]
  | 24,14 => [5, 1]
  | 25,10 => [6, 9, 1]
  | 25,12 => [6, 9, 1]
  | 25,14 => [6, 9, 1]
  | 25,17 => [1, 5, 9]
  | _,_ => []
def static (i : Nat) : Bool := decide (i < 4 ∨ (20 ≤ i ∧ i < 26))
def pure3 (i : Nat) : Bool := decide (51 ≤ i ∧ i < 55)
def tracesValid (i : Nat) := (rep i).all fun l =>
  derive input ((rep i).filter (fun z => z != l)) l (tickets i (2*idV l.1+(if l.2 then 0 else 1)))
theorem checkedTickets : ∀ i : Fin 79, static i.val=true → tracesValid i.val=true := by decide +kernel

theorem feeForces {i : Fin 79} (key : static i.val=true) {k : L} (m : k∈rep i.val) :
    UPForces (PHP 5 4) (negLit '' (↑((rep i.val).toFinset.erase k) : Set L)) k := by
  apply derive_sound input _ _ input_sound (tickets _ _) ((rep i.val).filter (fun z => z != k)) k
  · intro l hl
    have mem := List.mem_filter.mp hl
    exact .hyp ⟨l,Finset.mem_erase.mpr ⟨by simpa using mem.2,List.mem_toFinset.mpr mem.1⟩,rfl⟩
  · exact List.all_eq_true.mp (checkedTickets i key) k m

theorem ren_inj (r : P ≃ P) (h : H ≃ H) : Function.Injective (ren r h) := by
  rintro ⟨⟨a,b⟩,s⟩ ⟨⟨u,v⟩,t⟩ eq
  have ra : a = u := r.injective (congrArg (fun l : L => l.1.1) eq)
  have hb : b = v := h.injective (congrArg (fun l : L => l.1.2) eq)
  have sb := congrArg (fun l : L => l.2) eq
  simp only [ren] at sb
  subst u; subst v; subst t
  rfl

theorem stableFee {i : Fin 79} (key : static i.val=true) (r : P ≃ P) (h : H ≃ H)
    (v : First.Val) (raw : First.BaseSafe v) : First.Safe v (renC r h (rep i.val).toFinset) := by
  by_contra ng
  have nd := First.rup_not_dead raw (renRup r h (bought i))
  obtain ⟨l,ml,uk,others⟩ := First.single_of_not_safe ng nd
  obtain ⟨k,mk,rfl⟩ := Finset.mem_image.mp ml
  have force := renForce r h (feeForces key (List.mem_toFinset.mp mk))
  have ok := First.safe_forces raw (A:=negLit '' (↑(renC r h ((rep i.val).toFinset.erase k)) : Set L)) (by
    rintro z ⟨a,ma,rfl⟩
    obtain ⟨b,mb,rfl⟩ := Finset.mem_image.mp ma
    have t := Finset.mem_erase.mp mb
    exact others (ren r h b) (Finset.mem_image.mpr ⟨b,t.2,rfl⟩) (fun eq => t.1 (ren_inj r h eq))) force
  simp [First.Holds,uk] at ok

theorem tripleIds : ∀ i : Fin 79, pure3 i.val=true → ∃ p : P, ∃ a b d : H,
   a≠b ∧ a≠d ∧ b≠d ∧ (rep i.val).toFinset={((p,a),false),((p,b),false),((p,d),false)} := by decide +kernel

theorem tripleRen {i : Fin 79} (small : pure3 i.val=true) (r : P ≃ P) (h : H ≃ H) :
    renC r h (rep i.val).toFinset ∈ First.threeNeg := by
  obtain ⟨p,a,b,d,ab,ad,bd,e⟩ := tripleIds i small
  refine ⟨r p,h a,h b,h d,fun t => ab (h.injective t),fun t => ad (h.injective t),fun t => bd (h.injective t),?_⟩
  simp [e,renC,ren]

end PEqualNP.Outside.L_meta_9248.Pivot
namespace PEqualNP.Outside.L_meta_9248.Trim
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
def extendRup {G D : Set C} (inc : G⊆D) {a : C} (old : IsRUP G a) : IsRUP D a :=
  shortenClause (fun q mq => ⟨q,inc mq,Finset.Subset.rfl⟩) (fun l ml => .hyp ⟨l,ml,rfl⟩) old

theorem append_prior {G : Set C} {xs ys} (later : IsRUPRun G xs) (early : IsRUPRun G ys) :
    IsRUPRun G (xs++ys) := by
  induction later with
  | nil => exact early
  | @learn cs c prev step ih =>
    apply IsRUPRun.learn ih (extendRup _ step)
    rintro d (given|m)
    · exact Or.inl given
    · exact Or.inr (List.mem_append.mpr (Or.inl m))

def rawAt (S : Set C) : Prop := ∀ (cs : List C) (c : C),
  (∀ a∈cs,a∈S) → Stable.Proper c → IsRUP (pool (PHP 5 4) cs) c → IsRUP (PHP 5 4) c

theorem putLast (a : C) (xs : List C) : List.Perm (a::xs) (xs++[a]) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b ys ih =>
    have step : List.Perm (a::b::ys) (b::a::ys) := List.Perm.swap _ _ _
    exact step.trans (ih.cons b)

theorem move_front {S : Set C} (raw : rawAt S) {cs} (p : PrimeRun (PHP 5 4) cs)
    (clean : ∀ a∈cs,Stable.Proper a) :
    (∀ a∈cs,a∈S) ∨ ∃ rest c, c∉S ∧ IsRUPRun (PHP 5 4) (rest++[c]) ∧
       List.Perm cs (rest++[c]) ∧ Stable.Proper c ∧ IsRUP (PHP 5 4) c ∧ prime (PHP 5 4) c ∧
       ∀ b∈PHP 5 4,¬b⊆c := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @learn qs a pp step minA fresh ih =>
    have cl : Stable.Proper a := clean a List.mem_cons_self
    rcases ih (fun q mq => clean q (List.mem_cons_of_mem _ mq)) with all|⟨rs,c,no,run,perm,pr,base,tight,fr⟩
    · by_cases trivial : a∈S
      · exact Or.inl (by intro w mw; rcases List.mem_cons.mp mw with rfl|hw; exact trivial; exact all _ hw)
      · have early := raw qs a all cl step
        have pure : IsRUPRun (PHP 5 4) [a] := .learn .nil (by simpa [pool] using early)
        have lower : prime (PHP 5 4) a := by
          intro d de le
          exact minA d de (extendRup (fun q h => Or.inl h) le)
        exact Or.inr ⟨qs,a,trivial,append_prior pp.run pure,
          putLast a qs,cl,early,lower,fun b hb => fresh b (Or.inl hb)⟩
    · refine Or.inr ⟨a::rs,c,no,.learn run (extendRup ?_ step),perm.cons a,pr,base,tight,fr⟩
      rintro d (hd|hd)
      · exact Or.inl hd
      · exact Or.inr (perm.mem_iff.mp hd)

theorem rotated {S : Set C} (raw : rawAt S) (ne : (∅ : C)∉S) {cs : List C}
    (old : IsRUPRun (PHP 5 4) cs) (empty : (∅ : C)∈cs) :
    ∃ rest c, c∉S ∧ IsRUPRun (PHP 5 4) (rest++[c]) ∧ (∅ : C)∈rest++[c] ∧
      (rest++[c]).length≤cs.length ∧ Stable.Proper c ∧ IsRUP (PHP 5 4) c ∧
      prime (PHP 5 4) c ∧ ∀ b∈PHP 5 4,¬b⊆c := by
  classical
  let ss := Stable.scrub cs
  have good : ∀ c∈ss,Stable.Proper c := fun c h => (((Stable.scrubbed cs).1 c).1 h).2
  have live : IsRUPRun (PHP 5 4) ss := Stable.reconstruct _ _ good
    (fun s base => Stable.removeTaut s cs (Stable.simulate old s base))
  have emp : (∅ : C)∈ss := ((Stable.scrubbed cs).1 _).2 ⟨empty,by simp [Stable.Proper]⟩
  obtain ⟨ds,ready,len,pr,sub⟩ := restoreProper live good
  obtain ⟨b,db,bc⟩ := sub ∅ (Or.inr emp)
  have eb : b=∅ := Finset.Subset.antisymm bc (Finset.empty_subset _)
  subst b
  have em := db.resolve_left baseNonempty
  rcases move_front raw ready pr with all|⟨rs,c,no,run,perm,cl,rup,t,fr⟩
  · exact (ne (all _ em)).elim
  · exact ⟨rs,c,no,run,perm.mem_iff.mp em,perm.length_eq ▸ len.trans (Stable.scrubbed cs).2,cl,rup,t,fr⟩
end PEqualNP.Outside.L_meta_9248.Trim
namespace PEqualNP.Outside.L_meta_9248.Pivot
open PEqualNP.ProofComplexity PEqualNP.Search

theorem renForceAny (r : P ≃ P) (h : H ≃ H) {G D : Set C}
    (inc : ∀ b∈G,renC r h b∈D) {c : C} {l : L}
    (old : UPForces G (negLit '' (↑c : Set L)) l) :
    UPForces D (negLit '' (↑(renC r h c) : Set L)) (ren r h l) := by
  induction old with
  | hyp mem =>
    obtain ⟨a,ha,rfl⟩ := mem
    exact .hyp ⟨ren r h a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩
  | @unit d j hd hj others ih =>
    apply UPForces.unit (inc d hd) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    intro w mw ne
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp mw
    exact ih a ma (fun eq => ne (eq ▸ rfl))

theorem renAny (r : P ≃ P) (h : H ≃ H) {G D : Set C} (inc : ∀ b∈G,renC r h b∈D)
    {c : C} (ok : IsRUP G c) : IsRUP D (renC r h c) := by
  obtain ⟨d,hd,dead⟩ := ok
  refine ⟨renC r h d,inc d hd,?_⟩
  intro l ml
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp ml
  exact renForceAny r h inc (dead a ma)

theorem renRun (r : P ≃ P) (h : H ≃ H) {cs : List C} (ok : IsRUPRun (PHP 5 4) cs) :
    IsRUPRun (PHP 5 4) (cs.map (renC r h)) := by
  induction ok with
  | nil => exact .nil
  | @learn qs a prev step ih =>
    apply IsRUPRun.learn ih (renAny r h _ step)
    rintro d (given|old)
    · exact Or.inl (rawRen r h given)
    · exact Or.inr (List.mem_map.mpr ⟨d,old,rfl⟩)

theorem undoC (r : P ≃ P) (h : H ≃ H) (c : C) : renC r.symm h.symm (renC r h c)=c := by
  have back (l : L) : ren r.symm h.symm (ren r h l)=l := by
    rcases l with ⟨⟨p,j⟩,b⟩
    simp [ren]
  ext l
  constructor
  · intro ml
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ml
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    simpa only [back] using hb
  · intro ml
    exact Finset.mem_image.mpr ⟨ren r h l,Finset.mem_image.mpr ⟨l,ml,rfl⟩,back l⟩

def eligible (i : Fin 79) : Bool := !static i.val && !pure3 i.val
theorem eligibleCount : ((List.finRange 79).filter eligible).length=65 := by decide +kernel
end PEqualNP.Outside.L_meta_9248.Pivot

namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search

def skip : Set C := {d | (∀ v, BaseSafe v → Safe v d) ∨ d∈threeNeg}

theorem skipRaw : Trim.rawAt skip := by
  intro ds c good proper paid
  by_contra absent
  obtain ⟨v,base,dead⟩ := capture proper absent
  apply rup_not_dead (s:=fill v) _ paid
  · exact fun l ml => preserves (dead l ml)
  · rintro d (hd|hd)
    · exact fillSafe base d hd
    · rcases good d hd with a|b
      · exact a _ (fillSafe base)
      · exact safeThree base b

theorem skipEmpty : (∅ : C)∉skip := by
  rintro (free|⟨p,a,b,d,ab,ad,bd,e⟩)
  · have st : BaseSafe (value (∅ : C) []) := by
      apply rawSafe (by simp [Separate])
      intro p hp
      exact ⟨0,1,by decide,by simp [Free,UsedH],by simp [Free,UsedH]⟩
    simpa [Safe] using free _ st
  · have mem : ((p,a),false)∈(∅ : C) := by rw [e]; simp
    simpa using mem

theorem twelve_literal65 :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (i : Fin 79) (rest : List C),Pivot.eligible i=true ∧
      IsRUPRun (PHP 5 4) (rest++[(Pivot.rep i.val).toFinset]) ∧ (∅ : C)∈rest++[(Pivot.rep i.val).toFinset] ∧
      (rest++[(Pivot.rep i.val).toFinset]).length≤12 := by
  constructor
  · rintro ⟨cs,ok,em,short⟩
    obtain ⟨rs,c,no,run,emp,sz,proper,rup,tight,fresh⟩ := Trim.rotated skipRaw skipEmpty ok em
    obtain ⟨i,r,h,_,_,eq⟩ := exactFirst rup proper tight fresh
    have nf : Pivot.static i.val=false := by
      cases k : Pivot.static i.val with
      | false => rfl
      | true => exfalso; apply no; rw [eq]; exact Or.inl (fun v raw => Pivot.stableFee k r h v raw)
    have nt : Pivot.pure3 i.val=false := by
      cases k : Pivot.pure3 i.val with
      | false => rfl
      | true => exfalso; apply no; rw [eq]; exact Or.inr (Pivot.tripleRen k r h)
    have old : Pivot.renC r.symm h.symm c=(Pivot.rep i.val).toFinset := by rw [eq,Pivot.undoC]
    have transport := Pivot.renRun r.symm h.symm run
    have emp' : (∅ : C)∈(rs++[c]).map (Pivot.renC r.symm h.symm) :=
      List.mem_map.mpr ⟨∅,emp,by simp [Pivot.renC]⟩
    refine ⟨i,rs.map (Pivot.renC r.symm h.symm),by simp [Pivot.eligible,nf,nt],?_,?_,?_⟩
    · simpa only [List.map_append,List.map_cons,List.map_nil,old] using transport
    · simpa only [List.map_append,List.map_cons,List.map_nil,old] using emp'
    · simpa using sz.trans short
  · rintro ⟨i,rest,_,run,emp,sz⟩
    exact ⟨_,run,emp,sz⟩
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.Pivot
open PEqualNP.ProofComplexity PEqualNP.Search
def genR (i : Fin 79) (p : P) : P := Fin.ofNat 5 ((([18056,18056,18056,18056,18056,18049,18056,18056,18056,18049,18049,18049,17986,17986,17986,17986,17475,17475,17475,17475,18056,18056,18056,18056,18056,18056,18056,18056,18056,18056,18049,18049,18049,18049,17986,17475,17986,17475,17986,17986,17475,17475,18056,18056,18056,18049,17986,18049,18049,17986,17986,18056,18056,18056,18056,18056,18056,18056,18049,17475,18049,18049,18049,17475,17475,18056,18056,18056,18049,18049,18049,17986,17986,17986,18056,18056,18056,17475,17475] : List Nat).getD i.val 0 >>> (3*p.val)) &&& 7)
theorem bijR : ∀ i : Fin 79, (∀ a b,genR i a=genR i b → a=b) ∧ (∀ b,∃ a,genR i a=b) := by decide +kernel
noncomputable def eqvR (i : Fin 79) := Equiv.ofBijective (genR i) (bijR i)
def genH (i : Fin 79) (p : H) : H := Fin.ofNat 4 ((([1672,1672,1672,1672,1672,1672,1665,1602,1091,1665,1602,1091,1672,1665,1602,1091,1672,1665,1602,1091,1672,1672,1672,1672,1672,1672,1672,1665,1602,1091,1672,1665,1602,1091,1672,1672,1665,1665,1602,1091,1602,1091,1672,1665,1091,1672,1672,1665,1091,1665,1091,1672,1672,1672,1672,1672,1665,1091,1672,1672,1665,1602,1091,1665,1091,1672,1665,1091,1553,1672,139,1672,1665,1091,1672,1602,1091,1672,1091] : List Nat).getD i.val 0 >>> (3*p.val)) &&& 7)
theorem bijH : ∀ i : Fin 79, (∀ a b,genH i a=genH i b → a=b) ∧ (∀ b,∃ a,genH i a=b) := by decide +kernel
noncomputable def eqvH (i : Fin 79) := Equiv.ofBijective (genH i) (bijH i)
def slot (i : Fin 79) : Fin 6 := Fin.ofNat 6 (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,0,0,0,0,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,5,5,5,5,5] : List Nat).getD i.val 0)
def basic (k : Fin 6) : Fin 79 := Fin.ofNat 79 (([4,26,42,55,65,74] : List Nat).getD k.val 0)

theorem maps : ∀ i : Fin 79, eligible i=true →
  ((rep i.val).toFinset.image (fun l : L => ((genR i l.1.1,genH i l.1.2),l.2))) =
    (rep (basic (slot i)).val).toFinset := by decide +kernel

theorem down (i : Fin 79) (ok : eligible i=true) :
    renC (eqvR i) (eqvH i) (rep i.val).toFinset = (rep (basic (slot i)).val).toFinset := maps i ok
end PEqualNP.Outside.L_meta_9248.Pivot
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
theorem twelve_six_starts :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (j : Fin 6) (rest : List C),
      IsRUPRun (PHP 5 4) (rest++[(Pivot.rep (Pivot.basic j).val).toFinset]) ∧
      (∅ : C)∈rest++[(Pivot.rep (Pivot.basic j).val).toFinset] ∧
      (rest++[(Pivot.rep (Pivot.basic j).val).toFinset]).length≤12 := by
  constructor
  · intro refute
    obtain ⟨i,rs,key,run,emp,sz⟩ := twelve_literal65.mp refute
    let f := Pivot.renC (Pivot.eqvR i) (Pivot.eqvH i)
    have old : f (Pivot.rep i.val).toFinset=(Pivot.rep (Pivot.basic (Pivot.slot i)).val).toFinset := Pivot.down i key
    have rr : IsRUPRun (PHP 5 4) ((rs++[(Pivot.rep i.val).toFinset]).map f) :=
      Pivot.renRun (Pivot.eqvR i) (Pivot.eqvH i) run
    have em : (∅ : C)∈(rs++[(Pivot.rep i.val).toFinset]).map f :=
      List.mem_map.mpr ⟨∅,emp,by simp [f,Pivot.renC]⟩
    refine ⟨Pivot.slot i,rs.map f,?_,?_,?_⟩
    · simpa only [List.map_append,List.map_cons,List.map_nil,old] using rr
    · simpa only [List.map_append,List.map_cons,List.map_nil,old] using em
    · simpa using sz
  · rintro ⟨j,rs,run,emp,sz⟩
    exact ⟨_,run,emp,sz⟩
end PEqualNP.Outside.L_meta_9248.First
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
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
def root (b : Bool) : C := {(((0,0) : V),b)}

theorem posNotRaw : ¬IsRUP (PHP 5 4) (root true) := by
  intro ok
  have raw : BaseSafe (value (root true) []) := by
    apply rawSafe (by simp [Separate])
    intro p hp
    refine ⟨1,2,by decide,?_,?_⟩ <;> simp [root,Free,UsedH]
  apply rup_not_dead raw ok
  intro l m
  obtain rfl := Finset.mem_singleton.mp m
  change value (root true) [] (0,0)=some false
  exact off (by simp) (Or.inr (Or.inr m))

theorem oneProper (b : Bool) : Stable.Proper (root b) := by
  intro z hz hn
  obtain rfl := Finset.mem_singleton.mp hz
  have bad := Finset.mem_singleton.mp hn
  cases b <;> contradiction

theorem unitScrub {cs : List C} {c : C} (pr : Stable.Proper c)
    (ok : IsRUP (pool (PHP 5 4) cs) c) : IsRUP (pool (PHP 5 4) (Stable.scrub cs)) c := by
  by_contra ng
  obtain ⟨v,safe,dead⟩ := Stable.capture pr ng
  apply Stable.rup_not_dead (s:=v) _ ok dead
  rintro d (given|old)
  · exact safe d (Or.inl given)
  · by_cases prop : Stable.Proper d
    · exact safe d (Or.inr (((Stable.scrubbed cs).1 d).2 ⟨old,prop⟩))
    · exact Stable.taut_safe v d prop

theorem rotateUnits {cs : List C} (orig : IsRUPRun (PHP 5 4) cs)
    (units : ∀ b,IsRUP (pool (PHP 5 4) cs) (root b)) :
    ∃ (rs : List C) (c : C), c∉skip ∧ IsRUPRun (PHP 5 4) (rs++[c]) ∧ (rs++[c]).length≤cs.length ∧
      (∀ b,IsRUP (pool (PHP 5 4) (rs++[c])) (root b)) ∧ Proper c ∧ IsRUP (PHP 5 4) c ∧
      prime (PHP 5 4) c ∧ ∀ d∈PHP 5 4,¬d⊆c := by
  classical
  let ss := Stable.scrub cs
  have clean : ∀ c∈ss,Stable.Proper c := fun c h => (((Stable.scrubbed cs).1 c).1 h).2
  have ready : IsRUPRun (PHP 5 4) ss := Stable.reconstruct _ _ clean
    (fun s base => Stable.removeTaut s cs (Stable.simulate orig s base))
  obtain ⟨ds,primeRun,sz,proper,sub⟩ := Trim.restoreProper ready clean
  have keep (b : Bool) : IsRUP (pool (PHP 5 4) ds) (root b) :=
    shortenClause sub (fun l ml => .hyp ⟨l,ml,rfl⟩) (unitScrub (oneProper b) (units b))
  rcases Trim.move_front skipRaw primeRun proper with all|⟨rs,c,no,rr,perm,pr,paid,ti,fr⟩
  · exact (posNotRaw (skipRaw ds _ all (oneProper true) (keep true))).elim
  · refine ⟨rs,c,no,rr,perm.length_eq ▸ sz.trans (Stable.scrubbed cs).2,?_,pr,paid,ti,fr⟩
    intro b
    apply Trim.extendRup _ (keep b)
    rintro d (given|old)
    · exact Or.inl given
    · exact Or.inr (perm.mem_iff.mp old)

theorem renPool (r : P ≃ P) (h : H ≃ H) (cs : List C) {c : C}
    (ok : IsRUP (pool (PHP 5 4) cs) c) :
    IsRUP (pool (PHP 5 4) (cs.map (Pivot.renC r h))) (Pivot.renC r h c) := by
  apply Pivot.renAny r h _ ok
  rintro d (given|old)
  · exact Or.inl (Pivot.rawRen r h given)
  · exact Or.inr (List.mem_map.mpr ⟨d,old,rfl⟩)

theorem normalizedUnits
    (has : ∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) :
    ∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ cs.length≤10 ∧ ∀ b,IsRUP (pool (PHP 5 4) cs) (root b) := by
  classical
  obtain ⟨ps,run,sz,⟨⟨p,j⟩,s⟩,a,z⟩ := RUP54.exact54.mp has
  let r := Equiv.swap p 0
  let h := Equiv.swap j 0
  refine ⟨ps.map (Pivot.renC r h),Pivot.renRun r h run,by simpa using sz,?_⟩
  intro b
  have orig : IsRUP (pool (PHP 5 4) ps) {(((p,j) : V),b)} := by
    cases b <;> cases s
    · exact a
    · exact z
    · exact z
    · exact a
  simpa [root,Pivot.renC,Pivot.ren,r,h] using renPool r h ps orig

theorem terminal_first65 :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (i : Fin 79) (rs : List C),Pivot.eligible i=true ∧
      IsRUPRun (PHP 5 4) (rs++[(Pivot.rep i.val).toFinset]) ∧
      (rs++[(Pivot.rep i.val).toFinset]).length≤10 ∧
      ∀ b,IsRUP (pool (PHP 5 4) (rs++[(Pivot.rep i.val).toFinset])) (root b) := by
  constructor
  · intro refute
    obtain ⟨cs,ok,small,units⟩ := normalizedUnits refute
    obtain ⟨rs,c,no,run,sz,ut,proper,rup,tight,fresh⟩ := rotateUnits ok units
    obtain ⟨i,r,h,r0,h0,eq⟩ := exactFirst rup proper tight fresh
    have nf : Pivot.static i.val=false := by
      cases k : Pivot.static i.val with
      | false => rfl
      | true => exfalso; apply no; rw [eq]; exact Or.inl (fun v raw => Pivot.stableFee k r h v raw)
    have nt : Pivot.pure3 i.val=false := by
      cases k : Pivot.pure3 i.val with
      | false => rfl
      | true => exfalso; apply no; rw [eq]; exact Or.inr (Pivot.tripleRen k r h)
    have old : Pivot.renC r.symm h.symm c=(Pivot.rep i.val).toFinset := by rw [eq,Pivot.undoC]
    have ur : r.symm 0=0 := r.injective (by simpa using r0.symm)
    have uh : h.symm 0=0 := h.injective (by simpa using h0.symm)
    refine ⟨i,rs.map (Pivot.renC r.symm h.symm),by simp [Pivot.eligible,nf,nt],?_,?_,?_⟩
    · simpa only [List.map_append,List.map_cons,List.map_nil,old] using Pivot.renRun r.symm h.symm run
    · simpa using sz.trans small
    · intro b
      have pay := renPool r.symm h.symm _ (ut b)
      have same : Pivot.renC r.symm h.symm (root b)=root b := by simp [Pivot.renC,Pivot.ren,root,ur,uh]
      simpa only [List.map_append,List.map_cons,List.map_nil,old,same] using pay
  · rintro ⟨i,rs,_,run,sz,both⟩
    exact RUP54.exact54.mpr ⟨_,run,sz,(((0,0) : V),true),both true,both false⟩
end PEqualNP.Outside.L_meta_9248.First

open PEqualNP.ProofComplexity PEqualNP.Search

namespace PEqualNP.Outside.L_meta_9246.Shared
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

theorem splitClause {G : Set (Clause V)} {c : Clause V} {A B : Set (Literal V)}
    (lift : ∀ z∈A, UPForces G B z)
    (extra : ∀ k ∈ c, (∀ m ∈ c, m ≠ k → UPForces G B (negLit m)) → UPForces G B k)
    {l} (force : UPForces (G ∪ {c}) A l) : UPForces G B l := by
  induction force with
  | hyp h => exact lift _ h
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hd
    · exact .unit hd hk ih
    · have e : d = c := hd
      subst d
      exact extra k hk ih

theorem terminalPair {G : Set (Clause V)} {c : Clause V} {A : Set (Literal V)}
    (base : ¬ conflict G A) (learn : IsRUP G c) (finish : conflict (G ∪ {c}) A) :
    ∃ l ∈ c, (∀ m∈c, m≠l → UPForces G A (negLit m)) ∧ conflict G (A ∪ {negLit l}) ∧ conflict G (A ∪ {l}) := by
  classical
  have unitExists : ∃ l ∈ c, ∀ m ∈ c, m ≠ l → UPForces G A (negLit m) := by
    by_contra missing
    have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G A z :=
      splitClause (fun _ hm => .hyp hm) (fun k hk other => False.elim (missing ⟨k,hk,other⟩)) h
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact base ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact base (substitute learn (fun k hk => pass (dead k hk)))
  obtain ⟨l,ml,other⟩ := unitExists
  refine ⟨l,ml,other,?_,?_⟩
  · show conflict G (A ∪ {negLit l})

    apply substitute learn
    intro m hm
    by_cases eq : m = l
    · subst m
      exact .hyp (Or.inr rfl)
    · exact carry (fun _ h => h) (fun _ ha => .hyp (Or.inl ha)) (other m hm eq)

  · show conflict G (A ∪ {l})
    by_contra clean
    have notOpp (h : UPForces G (A ∪ {l}) (negLit l)) : False := by
      generalize e : negLit l = z at h
      cases h with
      | hyp hz =>
        rcases hz with ha|eq
        · apply base
          apply substitute learn
          intro m hm
          by_cases same : m=l
          · subst m
            exact .hyp (e.symm ▸ ha)
          · exact other m hm same
        · exact not_inv l (e.trans eq)
      | @unit d k hd hk rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m = negLit l
        · subst m
          rw [inv]
          exact .hyp (Or.inr rfl)
        · exact rest m hm (fun hk => eq (hk.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G (A ∪ {l}) z := by
      apply splitClause (c:=c) (B:=A ∪ {l}) (fun _ ha => .hyp (Or.inl ha)) _ h
      intro k hk other'
      by_cases eq : k = l
      · subst k
        exact .hyp (Or.inr rfl)
      · exact False.elim (notOpp (other' l ml (Ne.symm eq)))
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact clean ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact notOpp (pass (dead l ml))



variable {I : Type} [Fintype V]
noncomputable def maximal (G : Set (Clause V)) (A : I → Set (Literal V))
    (p : I → Literal V) : Clause V := by
  classical
  exact Finset.univ.filter (fun z => ∀ i, z=p i ∨ UPForces G (A i) (negLit z))
theorem member (G : Set (Clause V)) (A : I → Set (Literal V)) (p : I → Literal V) (z : Literal V) :
    z∈maximal G A p ↔ ∀ i, z=p i ∨ UPForces G (A i) (negLit z) := by
  classical
  simp [maximal]
theorem weaken {G : Set (Clause V)} {c d : Clause V} (sub : c⊆d) (ok : IsRUP G c) : IsRUP G d := by
  obtain ⟨q,hq,all⟩ := ok
  refine ⟨q,hq,fun k hk => carry (fun _ h => h) ?_ (all k hk)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact .hyp ⟨z,sub hz,rfl⟩

theorem common_helper (G : Set (Clause V)) (A : I → Set (Literal V))
    (openGoals : ∀ i, ¬conflict G (A i)) :
    (∃ c : Clause V, IsRUP G c ∧ ∀ i, conflict (G ∪ {c}) (A i)) ↔
    ∃ p : I → Literal V,
      IsRUP G (maximal G A p) ∧
      (∀ i, p i ∈ maximal G A p) ∧
      (∀ i, conflict G (A i ∪ {p i})) := by
  classical
  constructor
  · rintro ⟨c,learn,done⟩
    have pivots (i : I) := terminalPair (openGoals i) learn (done i)
    choose p mem forced _ split using pivots
    have sub : c ⊆ maximal G A p := by
      intro z hz
      apply (member G A p z).mpr
      intro i
      by_cases eq : z=p i
      · exact Or.inl eq
      · exact Or.inr (forced i z hz eq)
    exact ⟨p,weaken sub learn,fun i => sub (mem i),split⟩
  · rintro ⟨p,learn,mem,split⟩
    let c := maximal G A p
    refine ⟨c,learn,?_⟩
    intro i
    have got : UPForces (G ∪ {c}) (A i) (p i) := by
      apply UPForces.unit (Or.inr (rfl : c=c)) (mem i)
      intro m hm ne
      have v := ((member G A p m).mp hm i).resolve_left ne
      exact carry (fun _ h => Or.inl h) (fun _ h => .hyp h) v
    obtain ⟨d,hd,hf⟩ := split i
    refine ⟨d,Or.inl hd,fun m hm => carry (fun _ h => Or.inl h) ?_ (hf m hm)⟩
    rintro z (hz|hz)
    · exact .hyp hz
    · have eq : z=p i := hz
      exact eq.symm ▸ got
variable {I : Type} [Fintype V]
noncomputable def commonClause (H : I → Set (Clause V)) (A : I → Set (Literal V))
    (p : I → Literal V) : Clause V := by
  classical
  exact Finset.univ.filter (fun z => ∀ i, z=p i ∨ UPForces (H i) (A i) (negLit z))
theorem eligible (H : I → Set (Clause V)) (A : I → Set (Literal V)) (p : I → Literal V) (z : Literal V) :
    z∈commonClause H A p ↔ ∀ i, z=p i ∨ UPForces (H i) (A i) (negLit z) := by
  classical
  simp [commonClause]
theorem scheduled_helper (G : Set (Clause V)) (H : I → Set (Clause V))
    (base : ∀ i, G ⊆ H i) (A : I → Set (Literal V))
    (openGoals : ∀ i, ¬conflict (H i) (A i)) :
    (∃ c : Clause V, IsRUP G c ∧ ∀ i, conflict (H i ∪ {c}) (A i)) ↔
    ∃ p : I → Literal V,
      IsRUP G (commonClause H A p) ∧
      (∀ i, p i ∈ commonClause H A p) ∧
      (∀ i, conflict (H i) (A i ∪ {p i})) := by
  classical
  constructor
  · rintro ⟨c,learn,done⟩
    have localLearn (i : I) : IsRUP (H i) c := by
      obtain ⟨d,hd,rest⟩ := learn
      exact ⟨d,base i hd,fun m hm => carry (base i) (fun _ h => .hyp h) (rest m hm)⟩
    have pivots (i : I) := terminalPair (openGoals i) (localLearn i) (done i)
    choose p mem forced _ split using pivots
    have sub : c ⊆ commonClause H A p := by
      intro z hz
      apply (eligible H A p z).mpr
      intro i
      by_cases eq : z=p i
      · exact Or.inl eq
      · exact Or.inr (forced i z hz eq)
    exact ⟨p,weaken sub learn,fun i => sub (mem i),split⟩
  · rintro ⟨p,learn,mem,split⟩
    let c := commonClause H A p
    refine ⟨c,learn,?_⟩
    intro i
    have got : UPForces (H i ∪ {c}) (A i) (p i) := by
      apply UPForces.unit (Or.inr (rfl : c=c)) (mem i)
      intro m hm ne
      have v := ((eligible H A p m).mp hm i).resolve_left ne
      exact carry (fun _ h => Or.inl h) (fun _ h => .hyp h) v
    obtain ⟨d,hd,hf⟩ := split i
    refine ⟨d,Or.inl hd,fun m hm => carry (fun _ h => Or.inl h) ?_ (hf m hm)⟩
    rintro z (hz|hz)
    · exact .hyp hz
    · have eq : z=p i := hz
      exact eq.symm ▸ got
end PEqualNP.Outside.L_meta_9246.Shared

namespace PEqualNP.Outside.L_meta_9246.Shared
variable {V : Type} [Fintype V] [DecidableEq V]
def extendBoard (A : Set (Literal V)) : Option (Literal V) → Set (Literal V)
  | none => A
  | some l => A ∪ {l}

-- Before conflict, adding a single learned clause to a saturated board is
-- equivalent to making either zero or one additional literal assumption.
theorem virtual (G : Set (Clause V)) (A : Set (Literal V)) {c : Clause V}
    (learn : IsRUP G c) (clean : ¬ conflict (G ∪ {c}) A) :
    ∃ o : Option (Literal V), ∀ k, UPForces (G ∪ {c}) A k ↔ UPForces G (extendBoard A o) k := by
  classical
  let G' := G ∪ {c}
  have inc {z} (h : UPForces G A z) : UPForces G' A z :=
    carry (fun _ hd => Or.inl hd) (fun _ ha => .hyp ha) h
  by_cases readyUnit : ∃ l∈c,∀ m∈c,m≠l → UPForces G A (negLit m)
  · obtain ⟨l,hl,all⟩ := readyUnit
    have got : UPForces G' A l :=
      UPForces.unit (Or.inr (rfl : c=c)) hl (fun m hm ne => inc (all m hm ne))
    have back {k} (h : UPForces G (A ∪ {l}) k) : UPForces G' A k := by
      apply carry (fun _ hd => Or.inl hd) _ h
      rintro z (ha|eq)
      · exact .hyp ha
      · have e : z=l := eq
        exact e.symm ▸ got
    have no : ¬ UPForces G (A ∪ {l}) (negLit l) := by
      intro opp
      apply clean
      refine ⟨c,Or.inr rfl,?_⟩
      intro m hm
      by_cases same : m=l
      · subst m
        exact back opp
      · exact inc (all m hm same)
    refine ⟨some l,fun k => ⟨?_,fun h => back h⟩⟩
    intro h
    apply splitClause (c:=c) (B:=A ∪ {l}) (fun _ ha => .hyp (Or.inl ha)) _ h
    intro z hz other
    by_cases e : z=l
    · subst z
      exact .hyp (Or.inr rfl)
    · exact (no (other l hl (Ne.symm e))).elim
  · refine ⟨none,fun k => ⟨?_,inc⟩⟩
    intro h
    exact splitClause (fun _ ha => .hyp ha)
      (fun l hl other => False.elim (readyUnit ⟨l,hl,other⟩)) h

variable {I : Type}
def candidates (G : Set (Clause V)) (A : I → Set (Literal V)) (q : Clause V) : Prop :=
  ∃ used : Set I, ∃ first : used → Option (Literal V), ∃ second : used → Literal V,
    q=maximal G (fun i => extendBoard (A i.val) (first i)) second

theorem two_canonical (G : Set (Clause V)) (A : I → Set (Literal V)) :
    (∃ c q : Clause V, IsRUP G c ∧ IsRUP (G ∪ {c}) q ∧
      ∀ i, conflict ((G ∪ {c}) ∪ {q}) (A i)) ↔
    ∃ q : Clause V, candidates G A q ∧ ∃ c : Clause V, IsRUP G c ∧
      IsRUP (G ∪ {c}) q ∧ ∀ i, conflict ((G ∪ {c}) ∪ {q}) (A i) := by
  classical
  constructor
  · rintro ⟨c,q,hc,hq,go⟩
    let H := G ∪ {c}
    let used : Set I := {i | ¬conflict H (A i)}
    have v (i : used) := virtual G (A i.val) hc i.property
    choose first eqv using v
    have goals (i : used) : ¬conflict H (A i.val) := i.property
    obtain ⟨second,learn,mem,yes⟩ :=
      (common_helper H (fun i : used => A i.val) goals).mp ⟨q,hq,fun i => go i.val⟩
    let Q := maximal H (fun i : used => A i.val) second
    have same : Q=maximal G (fun i => extendBoard (A i.val) (first i)) second := by
      ext z
      rw [show Q=maximal H (fun i : used => A i.val) second from rfl,member,member]
      exact forall_congr' (fun i => or_congr_right (eqv i (negLit z)))
    refine ⟨Q,⟨used,first,second,same⟩,c,hc,learn,?_⟩
    intro i
    by_cases already : conflict H (A i)
    · obtain ⟨d,hd,all⟩ := already
      exact ⟨d,Or.inl hd,fun m hm => carry (fun _ h => Or.inl h) (fun _ h => .hyp h) (all m hm)⟩
    · let j : used := ⟨i,already⟩
      have derive : UPForces (H ∪ {Q}) (A i) (second j) := by
        apply UPForces.unit (Or.inr (rfl : Q=Q)) (mem j)
        intro z hz ne
        have h := ((member H (fun i : used => A i.val) second z).mp hz j).resolve_left ne
        exact carry (fun _ hd => Or.inl hd) (fun _ ha => .hyp ha) h
      obtain ⟨d,hd,all⟩ := yes j
      refine ⟨d,Or.inl hd,fun m hm => carry (fun _ hd => Or.inl hd) ?_ (all m hm)⟩
      rintro z (ha|eq)
      · exact .hyp ha
      · have e : z=second j := eq
        exact e.symm ▸ derive
  · rintro ⟨q,_,c,hc,hq,go⟩
    exact ⟨c,q,hc,hq,go⟩
end PEqualNP.Outside.L_meta_9246.Shared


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

namespace PEqualNP.Outside.L_meta_9246.Shared
variable {V : Type} [Fintype V] [DecidableEq V]
def goalClause (l : Literal V) (b : Bool) : Clause V :=
  if b then {l} else {negLit l}
abbrev opened (G : Set (Clause V)) (l : Literal V) := {b : Bool // ¬IsRUP G (goalClause l b)}
def boardOf (G : Set (Clause V)) (l : Literal V) (i : opened G l) : Set (Literal V) :=
  negLit '' (↑(goalClause l i.val) : Set (Literal V))

def ready (G : Set (Clause V)) (l : Literal V) : Prop :=
  (∀ b, IsRUP G (goalClause l b)) ∨
  ∃ p : opened G l → Literal V, IsRUP G (maximal G (boardOf G l) p) ∧
    (∀ i, p i ∈ maximal G (boardOf G l) p) ∧
    (∀ i, conflict G (boardOf G l i ∪ {p i}))

theorem ready_iff (G : Set (Clause V)) (l : Literal V) :
    ready G l ↔ (∀ b, IsRUP G (goalClause l b)) ∨
      ∃ q : Clause V, IsRUP G q ∧ ∀ b, IsRUP (G ∪ {q}) (goalClause l b) := by
  classical
  have criterion := common_helper G (boardOf G l) (fun i => i.property)
  constructor
  · rintro (short|cand)
    · exact Or.inl short
    · obtain ⟨q,good,all⟩ := criterion.mpr cand
      refine Or.inr ⟨q,good,?_⟩
      intro b
      by_cases done : IsRUP G (goalClause l b)
      · obtain ⟨c,hc,hf⟩ := done
        exact ⟨c,Or.inl hc,fun m hm => carry (fun _ h => Or.inl h) (fun _ h => .hyp h) (hf m hm)⟩
      · exact all ⟨b,done⟩
  · rintro (short|⟨q,good,all⟩)
    · exact Or.inl short
    · exact Or.inr (criterion.mp ⟨q,good,fun i => all i.val⟩)

abbrev V54 := Fin 5 × Fin 4
theorem ninePrefix :
    (∃ cs : List (Clause V54), IsRUPRun (PHP 5 4) cs ∧ (∅ : Clause V54) ∈ cs ∧ cs.length ≤ 12) ↔
    ∃ ps : List (Clause V54), IsRUPRun (PHP 5 4) ps ∧ ps.length ≤ 9 ∧
      ∃ l : Literal V54, ready (RUP9248.db (PHP 5 4) ps) l := by
  classical
  rw [RUP9248.exact54]
  constructor
  · rintro ⟨ps,rv,lim,l,pos,neg⟩
    have both (b : Bool) : IsRUP (RUP9248.db (PHP 5 4) ps) (goalClause l b) := by
      cases b <;> simp_all [goalClause]
    cases rv with
    | nil => exact ⟨[],.nil,by simp,l,Or.inl both⟩
    | @learn ts c run good =>
      have last : IsRUP (RUP9248.db (PHP 5 4) ts) c := good
      refine ⟨ts,run,by simp only [List.length_cons] at lim; omega,l,(ready_iff _ _).mpr (Or.inr ⟨c,last,?_⟩)⟩
      intro b
      rw [←RUP9248.dbCons]
      exact both b
  · rintro ⟨ts,run,lim,l,ok⟩
    rcases (ready_iff _ _).mp ok with both|⟨c,good,both⟩
    · exact ⟨ts,run,by omega,l,by simpa [goalClause] using both true,by simpa [goalClause] using both false⟩
    · refine ⟨c::ts,IsRUPRun.learn run good,by simp only [List.length_cons]; omega,l,?_,?_⟩
      · rw [RUP9248.dbCons]
        simpa [goalClause] using both true
      · rw [RUP9248.dbCons]
        simpa [goalClause] using both false
end PEqualNP.Outside.L_meta_9246.Shared

namespace PEqualNP.Outside.L_meta_9246.Shared
variable {I V : Type} [Fintype V] [DecidableEq V]
def firstDB (G : Set (Clause V)) (q : Clause V) : Option I → Set (Clause V)
  | none => G
  | some _ => G ∪ {q}
def firstA (A : I → Set (Literal V)) (q : Clause V) : Option I → Set (Literal V)
  | none => negLit '' (↑q : Set (Literal V))
  | some i => A i
abbrev firstOpen (G : Set (Clause V)) (A : I → Set (Literal V)) (q : Clause V) :=
  {i : Option I // ¬conflict (firstDB G q i) (firstA A q i)}
def firstCheck (G : Set (Clause V)) (A : I → Set (Literal V)) (q : Clause V) : Prop :=
  ∃ p : firstOpen G A q → Literal V,
    let H := fun i : firstOpen G A q => firstDB G q i.val
    let B := fun i : firstOpen G A q => firstA A q i.val
    IsRUP G (commonClause H B p) ∧ (∀ i,p i∈commonClause H B p) ∧
      (∀ i,conflict (H i) (B i ∪ {p i}))
theorem firstCheck_iff (G : Set (Clause V)) (A : I → Set (Literal V)) (q : Clause V) :
    firstCheck G A q ↔ ∃ c : Clause V, IsRUP G c ∧ IsRUP (G ∪ {c}) q ∧
        ∀ i,conflict ((G ∪ {c}) ∪ {q}) (A i) := by
  classical
  let H := fun i : firstOpen G A q => firstDB G q i.val
  let B := fun i : firstOpen G A q => firstA A q i.val
  have sub (i : firstOpen G A q) : G ⊆ H i := by
    intro x hx
    dsimp [H]
    cases i.val with
    | none => exact hx
    | some t => exact Or.inl hx
  have check := scheduled_helper G H sub B (fun i => i.property)
  have comm (c : Clause V) : (G ∪ {c}) ∪ {q} = (G ∪ {q}) ∪ {c} := by
    ext x
    simp [or_comm,or_left_comm,or_assoc]
  constructor
  · intro hit
    obtain ⟨c,learn,yes⟩ := check.mpr hit
    have all (i : Option I) : conflict (firstDB G q i ∪ {c}) (firstA A q i) := by
      by_cases ok : conflict (firstDB G q i) (firstA A q i)
      · obtain ⟨d,hd,rest⟩ := ok
        exact ⟨d,Or.inl hd,fun m hm => carry (fun _ h => Or.inl h) (fun _ h => .hyp h) (rest m hm)⟩
      · exact yes ⟨i,ok⟩
    refine ⟨c,learn,all none,?_⟩
    intro i
    rw [comm]
    exact all (some i)
  · rintro ⟨c,learn,qok,done⟩
    apply check.mp
    refine ⟨c,learn,?_⟩
    rintro ⟨i,_⟩
    cases i with
    | none => exact qok
    | some i =>
      rw [comm] at done
      exact done i

def twoCheck (G : Set (Clause V)) (A : I → Set (Literal V)) : Prop :=
  ∃ used : Set I, ∃ first : used → Option (Literal V), ∃ second : used → Literal V,
    firstCheck G A (maximal G (fun i => extendBoard (A i.val) (first i)) second)
theorem twoCheck_iff (G : Set (Clause V)) (A : I → Set (Literal V)) :
    twoCheck G A ↔ ∃ c q : Clause V, IsRUP G c ∧ IsRUP (G ∪ {c}) q ∧
      ∀ i, conflict ((G ∪ {c}) ∪ {q}) (A i) := by
  rw [two_canonical]
  constructor
  · rintro ⟨used,o,p,h⟩
    exact ⟨_,⟨used,o,p,rfl⟩,(firstCheck_iff _ _ _).mp h⟩
  · rintro ⟨q,⟨used,o,p,rfl⟩,h⟩
    exact ⟨used,o,p,(firstCheck_iff _ _ _).mpr h⟩
def aims (l : Literal V) (b : Bool) : Set (Literal V) :=
  negLit '' (↑(goalClause l b) : Set (Literal V))

theorem eightPrefix :
    (∃ cs : List (Clause V54), IsRUPRun (PHP 5 4) cs ∧ (∅ : Clause V54)∈cs ∧ cs.length≤12) ↔
    ∃ ts : List (Clause V54), IsRUPRun (PHP 5 4) ts ∧ ts.length≤8 ∧ ∃ l : Literal V54,
      ready (RUP9248.db (PHP 5 4) ts) l ∨ twoCheck (RUP9248.db (PHP 5 4) ts) (aims l) := by
  classical
  rw [RUP9248.exact54]
  constructor
  · rintro ⟨ps,run,len,l,pos,neg⟩
    have both (b : Bool) : IsRUP (RUP9248.db (PHP 5 4) ps) (goalClause l b) := by
      cases b <;> simp_all [goalClause]
    by_cases sh : ps.length≤8
    · exact ⟨ps,run,sh,l,Or.inl (Or.inl both)⟩
    cases run with
    | nil => simp at sh
    | @learn rs q mid qok =>
      cases mid with
      | nil => simp at sh
      | @learn ts c start cok =>
        refine ⟨ts,start,by simp only [List.length_cons] at len; omega,l,Or.inr ((twoCheck_iff _ _).mpr ?_)⟩
        refine ⟨c,q,cok,?_,?_⟩
        · rw [←RUP9248.dbCons]
          exact qok
        · intro b
          rw [←RUP9248.dbCons,←RUP9248.dbCons]
          exact both b
  · rintro ⟨ts,run,len,l,ok|ok⟩
    · rcases (ready_iff _ _).mp ok with both|⟨c,good,both⟩
      · exact ⟨ts,run,by omega,l,by simpa [goalClause] using both true,by simpa [goalClause] using both false⟩
      · refine ⟨c::ts,IsRUPRun.learn run good,by simp only [List.length_cons]; omega,l,?_,?_⟩
        · rw [RUP9248.dbCons]
          simpa [goalClause] using both true
        · rw [RUP9248.dbCons]
          simpa [goalClause] using both false
    · obtain ⟨c,q,good,learn,both⟩ := (twoCheck_iff _ _).mp ok
      have learn' : IsRUP (RUP9248.db (PHP 5 4) (c::ts)) q := by rwa [RUP9248.dbCons]
      refine ⟨q::c::ts,IsRUPRun.learn (IsRUPRun.learn run good) learn',by simp only [List.length_cons]; omega,l,?_,?_⟩
      · rw [RUP9248.dbCons,RUP9248.dbCons]
        simpa [aims,goalClause,conflict,IsRUP] using both true
      · rw [RUP9248.dbCons,RUP9248.dbCons]
        simpa [aims,goalClause,conflict,IsRUP] using both false
end PEqualNP.Outside.L_meta_9246.Shared

namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
def rootLit : L := (((0,0) : V),true)
theorem goalRoot (b : Bool) : Shared.goalClause rootLit b=root b := by cases b <;> rfl
abbrev Bank (cs : List C) := pool (PHP 5 4) cs

theorem seven_interiors :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (i : Fin 79) (mid : List C),Pivot.eligible i=true ∧ mid.length≤7 ∧
      IsRUPRun (PHP 5 4) (mid++[(Pivot.rep i.val).toFinset]) ∧
      (Shared.ready (Bank (mid++[(Pivot.rep i.val).toFinset])) rootLit ∨
       Shared.twoCheck (Bank (mid++[(Pivot.rep i.val).toFinset])) (Shared.aims rootLit)) := by
  constructor
  · intro refute
    obtain ⟨i,rs,key,run,sz,units⟩ := terminal_first65.mp refute
    let a := (Pivot.rep i.val).toFinset
    by_cases small : (rs++[a]).length≤8
    · refine ⟨i,rs,key,by simp only [List.length_append,List.length_cons,List.length_nil] at small; omega,run,Or.inl (Or.inl ?_)⟩
      intro b
      rw [goalRoot]
      exact units b
    cases rs with
    | nil => simp at small
    | cons q qs =>
      cases qs with
      | nil => simp at small
      | cons c mid =>
        change IsRUPRun (PHP 5 4) (q::c::(mid++[a])) at run
        cases run with
        | learn prev qok =>
          cases prev with
          | learn start cok =>
            refine ⟨i,mid,key,by simp only [List.length_append,List.length_cons,List.length_nil] at sz; omega,start,Or.inr ((Shared.twoCheck_iff _ _).mpr ?_)⟩
            refine ⟨c,q,cok,?_,?_⟩
            · change IsRUP (RUP54.db (PHP 5 4) (mid++[a]) ∪ {c}) q
              rw [← RUP54.dbCons]
              exact qok
            · intro b
              change IsRUP ((RUP54.db (PHP 5 4) (mid++[a]) ∪ {c}) ∪ {q}) (Shared.goalClause rootLit b)
              rw [← RUP54.dbCons,← RUP54.dbCons,goalRoot]
              exact units b
  · rintro ⟨i,mid,key,sz,run,tail⟩
    apply Shared.eightPrefix.mpr
    exact ⟨_,run,by simp only [List.length_append,List.length_cons,List.length_nil]; omega,rootLit,tail⟩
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
namespace PEqualNP.Outside.L_meta_9248.Trim
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
def rawOutside (S : Set C) : Prop := ∀ (cs : List C) (c : C),
  (∀ a∈cs,a∈S) → c∉S → Stable.Proper c → IsRUP (pool (PHP 5 4) cs) c → IsRUP (PHP 5 4) c
theorem move_outside {S : Set C} (raw : rawOutside S) {cs} (p : PrimeRun (PHP 5 4) cs)
    (clean : ∀ a∈cs,Stable.Proper a) :
    (∀ a∈cs,a∈S) ∨ ∃ rest c, c∉S ∧ IsRUPRun (PHP 5 4) (rest++[c]) ∧
       List.Perm cs (rest++[c]) ∧ Stable.Proper c ∧ IsRUP (PHP 5 4) c ∧ prime (PHP 5 4) c ∧
       ∀ b∈PHP 5 4,¬b⊆c := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @learn qs a pp step minA fresh ih =>
    have cl : Stable.Proper a := clean a List.mem_cons_self
    rcases ih (fun q mq => clean q (List.mem_cons_of_mem _ mq)) with all|⟨rs,c,no,run,perm,pr,base,tight,fr⟩
    · by_cases trivial : a∈S
      · exact Or.inl (by intro w mw; rcases List.mem_cons.mp mw with rfl|hw; exact trivial; exact all _ hw)
      · have early := raw qs a all trivial cl step
        have pure : IsRUPRun (PHP 5 4) [a] := .learn .nil (by simpa [pool] using early)
        have lower : prime (PHP 5 4) a := by
          intro d de le
          exact minA d de (extendRup (fun q h => Or.inl h) le)
        exact Or.inr ⟨qs,a,trivial,append_prior pp.run pure,
          putLast a qs,cl,early,lower,fun b hb => fresh b (Or.inl hb)⟩
    · refine Or.inr ⟨a::rs,c,no,.learn run (extendRup ?_ step),perm.cons a,pr,base,tight,fr⟩
      rintro d (hd|hd)
      · exact Or.inl hd
      · exact Or.inr (perm.mem_iff.mp hd)

end PEqualNP.Outside.L_meta_9248.Trim
namespace PEqualNP.Outside.L_meta_9248.Pivot
open PEqualNP.ProofComplexity PEqualNP.Search
def repeated (i : Nat) : Bool := decide ((42 ≤ i ∧ i < 55) ∨ (65 ≤ i ∧ i < 74))
def good47 (i : Fin 79) : Bool := !static i.val && !repeated i.val
theorem count47 : ((List.finRange 79).filter good47).length=47 := by decide +kernel
theorem badCases : ∀ i : Fin 79,repeated i.val=true → ∃ p : P,∃ a b : H,a≠b ∧
  ((p,a),false)∈rep i.val ∧ ((p,b),false)∈rep i.val := by decide +kernel
theorem badImage {i : Fin 79} (repd : repeated i.val=true) (r : P ≃ P) (h : H ≃ H) :
    First.rowBad (renC r h (rep i.val).toFinset) := by
  obtain ⟨p,a,b,ne,x,y⟩ := badCases i repd
  exact ⟨r p,h a,h b,fun e => ne (h.injective e),
    Finset.mem_image.mpr ⟨((p,a),false),List.mem_toFinset.mpr x,rfl⟩,
    Finset.mem_image.mpr ⟨((p,b),false),List.mem_toFinset.mpr y,rfl⟩⟩
theorem fourShapes : ∀ i : Fin 79,good47 i=true → (slot i).val∈([0,1,3,5] : List Nat) := by decide +kernel
end PEqualNP.Outside.L_meta_9248.Pivot

namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
theorem rowOutside : Trim.rawOutside rowSkip := by
  intro cs q members no prop step
  exact onlyRowBad (fun d hd => members d hd) prop (fun bad => no (Or.inr bad)) step
theorem rotateOutside {cs : List C} (orig : IsRUPRun (PHP 5 4) cs)
    (units : ∀ b,IsRUP (pool (PHP 5 4) cs) (root b)) :
    ∃ (rs : List C) (c : C), c∉rowSkip ∧ IsRUPRun (PHP 5 4) (rs++[c]) ∧ (rs++[c]).length≤cs.length ∧
      (∀ b,IsRUP (pool (PHP 5 4) (rs++[c])) (root b)) ∧ Proper c ∧ IsRUP (PHP 5 4) c ∧
      prime (PHP 5 4) c ∧ ∀ d∈PHP 5 4,¬d⊆c := by
  classical
  let ss := Stable.scrub cs
  have clean : ∀ c∈ss,Stable.Proper c := fun c h => (((Stable.scrubbed cs).1 c).1 h).2
  have ready : IsRUPRun (PHP 5 4) ss := Stable.reconstruct _ _ clean
    (fun s base => Stable.removeTaut s cs (Stable.simulate orig s base))
  obtain ⟨ds,primeRun,sz,proper,sub⟩ := Trim.restoreProper ready clean
  have keep (b : Bool) : IsRUP (pool (PHP 5 4) ds) (root b) :=
    shortenClause sub (fun l ml => .hyp ⟨l,ml,rfl⟩) (unitScrub (oneProper b) (units b))
  rcases Trim.move_outside rowOutside primeRun proper with all|⟨rs,c,no,rr,perm,pr,paid,ti,fr⟩
  · exact (posNotRaw (onlyRowBad (fun q hq => all q hq) (oneProper true) (by simp [rowBad,root]) (keep true))).elim
  · refine ⟨rs,c,no,rr,perm.length_eq ▸ sz.trans (Stable.scrubbed cs).2,?_,pr,paid,ti,fr⟩
    intro b
    apply Trim.extendRup _ (keep b)
    rintro d (given|old)
    · exact Or.inl given
    · exact Or.inr (perm.mem_iff.mp old)

theorem terminal_first47 :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (i : Fin 79) (rs : List C),Pivot.good47 i=true ∧
      IsRUPRun (PHP 5 4) (rs++[(Pivot.rep i.val).toFinset]) ∧
      (rs++[(Pivot.rep i.val).toFinset]).length≤10 ∧
      ∀ b,IsRUP (pool (PHP 5 4) (rs++[(Pivot.rep i.val).toFinset])) (root b) := by
  constructor
  · intro refute
    obtain ⟨cs,ok,small,units⟩ := normalizedUnits refute
    obtain ⟨rs,c,no,run,sz,ut,proper,rup,tight,fresh⟩ := rotateOutside ok units
    obtain ⟨i,r,h,r0,h0,eq⟩ := exactFirst rup proper tight fresh
    have nf : Pivot.static i.val=false := by
      cases k : Pivot.static i.val with
      | false => rfl
      | true => exfalso; apply no; rw [eq]; exact Or.inl (fun v raw => Pivot.stableFee k r h v raw)
    have nt : Pivot.repeated i.val=false := by
      cases k : Pivot.repeated i.val with
      | false => rfl
      | true => exfalso; apply no; rw [eq]; exact Or.inr (Pivot.badImage k r h)
    have old : Pivot.renC r.symm h.symm c=(Pivot.rep i.val).toFinset := by rw [eq,Pivot.undoC]
    have ur : r.symm 0=0 := r.injective (by simpa using r0.symm)
    have uh : h.symm 0=0 := h.injective (by simpa using h0.symm)
    refine ⟨i,rs.map (Pivot.renC r.symm h.symm),by simp [Pivot.good47,nf,nt],?_,?_,?_⟩
    · simpa only [List.map_append,List.map_cons,List.map_nil,old] using Pivot.renRun r.symm h.symm run
    · simpa using sz.trans small
    · intro b
      have pay := renPool r.symm h.symm _ (ut b)
      have same : Pivot.renC r.symm h.symm (root b)=root b := by simp [Pivot.renC,Pivot.ren,root,ur,uh]
      simpa only [List.map_append,List.map_cons,List.map_nil,old,same] using pay
  · rintro ⟨i,rs,_,run,sz,both⟩
    exact RUP54.exact54.mpr ⟨_,run,sz,(((0,0) : V),true),both true,both false⟩
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
theorem seven47 :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (i : Fin 79) (mid : List C),Pivot.good47 i=true ∧ mid.length≤7 ∧
      IsRUPRun (PHP 5 4) (mid++[(Pivot.rep i.val).toFinset]) ∧
      (Shared.ready (Bank (mid++[(Pivot.rep i.val).toFinset])) rootLit ∨
       Shared.twoCheck (Bank (mid++[(Pivot.rep i.val).toFinset])) (Shared.aims rootLit)) := by
  constructor
  · intro refute
    obtain ⟨i,rs,key,run,sz,units⟩ := terminal_first47.mp refute
    let a := (Pivot.rep i.val).toFinset
    by_cases small : (rs++[a]).length≤8
    · refine ⟨i,rs,key,by simp only [List.length_append,List.length_cons,List.length_nil] at small; omega,run,Or.inl (Or.inl ?_)⟩
      intro b
      rw [goalRoot]
      exact units b
    cases rs with
    | nil => simp at small
    | cons q qs =>
      cases qs with
      | nil => simp at small
      | cons c mid =>
        change IsRUPRun (PHP 5 4) (q::c::(mid++[a])) at run
        cases run with
        | learn prev qok =>
          cases prev with
          | learn start cok =>
            refine ⟨i,mid,key,by simp only [List.length_append,List.length_cons,List.length_nil] at sz; omega,start,Or.inr ((Shared.twoCheck_iff _ _).mpr ?_)⟩
            refine ⟨c,q,cok,?_,?_⟩
            · change IsRUP (RUP54.db (PHP 5 4) (mid++[a]) ∪ {c}) q
              rw [← RUP54.dbCons]
              exact qok
            · intro b
              change IsRUP ((RUP54.db (PHP 5 4) (mid++[a]) ∪ {c}) ∪ {q}) (Shared.goalClause rootLit b)
              rw [← RUP54.dbCons,← RUP54.dbCons,goalRoot]
              exact units b
  · rintro ⟨i,mid,key,sz,run,tail⟩
    apply Shared.eightPrefix.mpr
    exact ⟨_,run,by simp only [List.length_append,List.length_cons,List.length_nil]; omega,rootLit,tail⟩
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.PruneAbs
open PEqualNP.Outside.L_meta_9246.RUP54
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type} [DecidableEq V]

def minus (d : Clause V) (k : Literal V) : Set (Literal V) :=
  {z | ∃ m∈d, m≠k ∧ z=negLit m}
def falses (d : Clause V) : Set (Literal V) := negLit '' (↑d : Set (Literal V))

def Absorbs (H : Set (Clause V)) (B : Set (Literal V)) (d : Clause V) : Prop :=
  conflict H (B ∪ falses d) ∧ ∀ k∈d,
    conflict H (B ∪ minus d k) ∨ UPForces H (B ∪ minus d k) k

theorem reuseConflict {H : Set (Clause V)} {A B : Set (Literal V)}
    (seed : ∀ l∈A, UPForces H B l) (fail : conflict H A) : conflict H B := by
  obtain ⟨d,hd,dead⟩ := fail
  exact ⟨d,hd,fun l hl => carry (fun _ h => h) seed (dead l hl)⟩

theorem absorbForce {G H : Set (Clause V)} {A B : Set (Literal V)}
    (bank : ∀ d∈G, Absorbs H B d) (hyp : ∀ k∈A,UPForces H B k)
    (safe : ¬ conflict H B) {l} (h : UPForces G A l) : UPForces H B l := by
  induction h with
  | hyp m => exact hyp _ m
  | @unit d k hd hk rest ih =>
    have seed : ∀ z∈B ∪ minus d k, UPForces H B z := by
      rintro z (h|⟨m,hm,ne,rfl⟩)
      · exact .hyp h
      · exact ih m hm ne
    rcases (bank d hd).2 k hk with clash|found
    · exact False.elim (safe (reuseConflict seed clash))
    · exact carry (fun _ m => m) seed found

theorem absorbConflict {G H : Set (Clause V)} {A B : Set (Literal V)}
    (bank : ∀ d∈G, Absorbs H B d) (hyp : ∀ k∈A,UPForces H B k)
    (fail : conflict G A) : conflict H B := by
  by_contra safe
  obtain ⟨d,hd,dead⟩ := fail
  apply safe
  apply reuseConflict (A := B ∪ falses d) _ (bank d hd).1
  rintro k (m|⟨l,hl,rfl⟩)
  · exact .hyp m
  · exact absorbForce bank hyp safe (dead l hl)

theorem existing {H : Set (Clause V)} (B : Set (Literal V)) {d : Clause V} (hd : d∈H) :
    Absorbs H B d := by
  constructor
  · exact ⟨d,hd,fun k hk => .hyp (Or.inr ⟨k,hk,rfl⟩)⟩
  · intro k hk
    exact Or.inr (.unit hd hk (fun m hm ne => .hyp (Or.inr ⟨m,hm,ne,rfl⟩)))


theorem raiseConflict {G H : Set (Clause V)} {A B : Set (Literal V)} (base : G⊆H) (given : A⊆B)
    (bad : conflict G A) : conflict H B := by
  obtain ⟨d,m,die⟩ := bad
  exact ⟨d,base m,fun l hl => carry base (fun _ h => .hyp (given h)) (die l hl)⟩

theorem raiseAbs {G H : Set (Clause V)} {d : Clause V} (base : G⊆H)
    (old : Absorbs G ∅ d) (B : Set (Literal V)) : Absorbs H B d := by
  have inc (S : Set (Literal V)) : (∅ : Set (Literal V))∪S ⊆ B∪S := by
    rintro z (empty|mem)
    · exact False.elim empty
    · exact Or.inr mem
  constructor
  · exact raiseConflict base (inc _) old.1
  · intro k hk
    rcases old.2 k hk with h|h
    · exact Or.inl (raiseConflict base (inc _) h)
    · exact Or.inr (carry base (fun _ h => .hyp ((inc (minus d k)) h)) h)

end PEqualNP.Outside.L_meta_9248.PruneAbs
namespace PEqualNP.Outside.L_meta_9248.PruneAbs
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246.RUP54
open PEqualNP.Outside.L_meta_9246.PrimeColumn
variable {V : Type} [DecidableEq V]
theorem replacePay {G : Set (Clause V)} {a b d} {xs : List (Clause V)}
    (abs : Absorbs (G ∪ {a}) ∅ b) (old : IsRUP (pool G (xs++[b])) d) :
    IsRUP (pool G (xs++[a])) d := by
  apply absorbConflict (A:=falses d) (B:=falses d) _ (fun _ m => .hyp m) old
  rintro q (given|marked)
  · exact existing _ (Or.inl given)
  · rcases List.mem_append.mp marked with prev|last
    · exact existing _ (Or.inr (List.mem_append.mpr (Or.inl prev)))
    · obtain rfl := List.mem_singleton.mp last
      apply raiseAbs _ abs
      rintro q (given|last)
      · exact Or.inl given
      · obtain rfl : q=a := last
        exact Or.inr (by simp)

theorem replaceRun {G : Set (Clause V)} {a b : Clause V} {xs : List (Clause V)}
    (abs : Absorbs (G ∪ {a}) ∅ b) (pay : IsRUP G a) (old : IsRUPRun G (xs++[b])) :
    IsRUPRun G (xs++[a]) := by
  induction xs with
  | nil => exact .learn .nil (by simpa [pool] using pay)
  | cons c xs ih =>
    change IsRUPRun G (c::(xs++[b])) at old
    cases old with
    | learn prev step => exact .learn (ih prev) (replacePay abs step)
end PEqualNP.Outside.L_meta_9248.PruneAbs
namespace PEqualNP.Outside.L_meta_9248.Pivot
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9248.PruneAbs
def ri (i : Fin 79) : Fin 24 := Fin.ofNat 24 (([0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6, 12, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0] : List Nat).getD i.val 0)
def hi (i : Fin 79) : Fin 6 := Fin.ofNat 6 (([0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD i.val 0)
def dest (i : Fin 79) : Fin 79 := Fin.ofNat 79 (([26, 26, 26, 26, 34, 26, 36, 39, 38, 27, 29, 28, 30, 31, 33, 32, 35, 37, 41, 40, 26, 26, 26, 26, 26, 26, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 26, 26, 26, 26, 26, 26, 26, 26, 26, 58, 59, 62, 55, 57] : List Nat).getD i.val 0)
noncomputable def rr (i : Fin 79) := Equiv.ofBijective (rowMap (ri i)) (rowOK (ri i)).2
noncomputable def hh (i : Fin 79) := Equiv.ofBijective (holeMap (hi i)) (holeOK (hi i)).2
def moved (i : Fin 79) := (rep i.val).map (fun l : L => ((rowMap (ri i) l.1.1,holeMap (hi i) l.1.2),l.2))
def feeCode : Nat → Nat → List Nat
  | 4,0 => [45, 0]
  | 4,2 => [45, 0]
  | 4,6 => [45, 0]
  | 4,8 => [0, 25, 26, 27, 28, 45]
  | 4,10 => [0, 25, 26, 27, 28, 45]
  | 4,16 => [0, 25, 1, 26, 27, 28, 39, 40, 41, 45]
  | 5,0 => [2, 26, 29, 32, 33, 45]
  | 5,2 => [2, 26, 29, 32, 33, 45]
  | 5,8 => [2, 26, 0, 29, 32, 33, 35, 37, 38, 45]
  | 5,16 => [45, 2]
  | 5,18 => [45, 2]
  | 5,22 => [45, 2]
  | 6,0 => [45, 0]
  | 6,2 => [45, 0]
  | 6,6 => [45, 0]
  | 6,8 => [0, 25, 26, 27, 28, 45]
  | 6,10 => [0, 25, 26, 27, 28, 45]
  | 6,18 => [0, 25, 1, 26, 27, 28, 39, 40, 41, 45]
  | 7,0 => [45, 0]
  | 7,2 => [45, 0]
  | 7,4 => [45, 0]
  | 7,10 => [0, 35, 36, 37, 38, 45]
  | 7,12 => [0, 35, 36, 37, 38, 45]
  | 7,18 => [0, 35, 1, 9, 10, 11, 36, 37, 38, 45]
  | 8,2 => [45, 0]
  | 8,4 => [45, 0]
  | 8,6 => [45, 0]
  | 8,10 => [0, 5, 6, 7, 8, 45]
  | 8,12 => [0, 5, 6, 7, 8, 45]
  | 8,18 => [0, 5, 1, 6, 7, 8, 39, 40, 41, 45]
  | 9,0 => [2, 26, 29, 32, 33, 45]
  | 9,2 => [2, 26, 29, 32, 33, 45]
  | 9,10 => [2, 26, 0, 29, 32, 33, 35, 37, 38, 45]
  | 9,16 => [45, 2]
  | 9,18 => [45, 2]
  | 9,22 => [45, 2]
  | 10,2 => [2, 36, 39, 42, 43, 45]
  | 10,4 => [2, 36, 39, 42, 43, 45]
  | 10,10 => [2, 36, 0, 5, 7, 8, 39, 42, 43, 45]
  | 10,16 => [45, 2]
  | 10,18 => [45, 2]
  | 10,20 => [45, 2]
  | 11,2 => [2, 6, 9, 12, 13, 45]
  | 11,4 => [2, 6, 9, 12, 13, 45]
  | 11,10 => [2, 6, 0, 9, 12, 13, 35, 37, 38, 45]
  | 11,18 => [45, 2]
  | 11,20 => [45, 2]
  | 11,22 => [45, 2]
  | 12,0 => [2, 26, 29, 1, 32, 33, 35, 40, 41, 45]
  | 12,8 => [2, 26, 29, 32, 33, 45]
  | 12,10 => [2, 26, 29, 32, 33, 45]
  | 12,16 => [45, 2]
  | 12,18 => [45, 2]
  | 12,22 => [45, 2]
  | 13,2 => [2, 26, 29, 1, 32, 33, 35, 40, 41, 45]
  | 13,8 => [2, 26, 29, 32, 33, 45]
  | 13,10 => [2, 26, 29, 32, 33, 45]
  | 13,16 => [45, 2]
  | 13,18 => [45, 2]
  | 13,22 => [45, 2]
  | 14,2 => [2, 36, 39, 1, 5, 10, 11, 42, 43, 45]
  | 14,10 => [2, 36, 39, 42, 43, 45]
  | 14,12 => [2, 36, 39, 42, 43, 45]
  | 14,16 => [45, 2]
  | 14,18 => [45, 2]
  | 14,20 => [45, 2]
  | 15,2 => [2, 6, 9, 1, 12, 13, 35, 40, 41, 45]
  | 15,10 => [2, 6, 9, 12, 13, 45]
  | 15,12 => [2, 6, 9, 12, 13, 45]
  | 15,18 => [45, 2]
  | 15,20 => [45, 2]
  | 15,22 => [45, 2]
  | 16,8 => [3, 27, 30, 32, 34, 45]
  | 16,10 => [3, 27, 30, 32, 34, 45]
  | 16,16 => [3, 27, 30, 1, 32, 34, 35, 39, 41, 45]
  | 16,24 => [45, 3]
  | 16,26 => [45, 3]
  | 16,30 => [45, 3]
  | 17,8 => [3, 27, 30, 32, 34, 45]
  | 17,10 => [3, 27, 30, 32, 34, 45]
  | 17,18 => [3, 27, 30, 1, 32, 34, 35, 39, 41, 45]
  | 17,24 => [45, 3]
  | 17,26 => [45, 3]
  | 17,30 => [45, 3]
  | 18,10 => [3, 37, 40, 42, 44, 45]
  | 18,12 => [3, 37, 40, 42, 44, 45]
  | 18,18 => [3, 37, 40, 1, 5, 9, 11, 42, 44, 45]
  | 18,24 => [45, 3]
  | 18,26 => [45, 3]
  | 18,28 => [45, 3]
  | 19,10 => [3, 7, 10, 12, 14, 45]
  | 19,12 => [3, 7, 10, 12, 14, 45]
  | 19,18 => [3, 7, 10, 1, 12, 14, 35, 39, 41, 45]
  | 19,26 => [45, 3]
  | 19,28 => [45, 3]
  | 19,30 => [45, 3]
  | 26,0 => [26, 29, 32, 33, 45]
  | 26,2 => [26, 29, 32, 33, 45]
  | 26,8 => [26, 0, 29, 32, 33, 35, 36, 37, 38, 45]
  | 26,21 => [45]
  | 27,0 => [26, 29, 32, 33, 45]
  | 27,2 => [26, 29, 32, 33, 45]
  | 27,10 => [26, 0, 29, 32, 33, 35, 36, 37, 38, 45]
  | 27,21 => [45]
  | 28,2 => [6, 9, 12, 13, 45]
  | 28,4 => [6, 9, 12, 13, 45]
  | 28,10 => [6, 0, 9, 12, 13, 35, 36, 37, 38, 45]
  | 28,17 => [45]
  | 29,2 => [36, 39, 42, 43, 45]
  | 29,4 => [36, 39, 42, 43, 45]
  | 29,10 => [36, 0, 5, 6, 7, 8, 39, 42, 43, 45]
  | 29,23 => [45]
  | 30,0 => [26, 29, 1, 32, 33, 35, 39, 40, 41, 45]
  | 30,8 => [26, 29, 32, 33, 45]
  | 30,10 => [26, 29, 32, 33, 45]
  | 30,21 => [45]
  | 31,2 => [26, 29, 1, 32, 33, 35, 39, 40, 41, 45]
  | 31,8 => [26, 29, 32, 33, 45]
  | 31,10 => [26, 29, 32, 33, 45]
  | 31,21 => [45]
  | 32,2 => [6, 9, 1, 12, 13, 35, 39, 40, 41, 45]
  | 32,10 => [6, 9, 12, 13, 45]
  | 32,12 => [6, 9, 12, 13, 45]
  | 32,17 => [45]
  | 33,2 => [36, 39, 1, 5, 9, 10, 11, 42, 43, 45]
  | 33,10 => [36, 39, 42, 43, 45]
  | 33,12 => [36, 39, 42, 43, 45]
  | 33,23 => [45]
  | 34,5 => [45]
  | 34,8 => [25, 26, 27, 28, 45]
  | 34,10 => [25, 26, 27, 28, 45]
  | 34,16 => [25, 1, 26, 27, 28, 35, 39, 40, 41, 45]
  | 35,8 => [27, 30, 32, 34, 45]
  | 35,10 => [27, 30, 32, 34, 45]
  | 35,16 => [27, 30, 1, 32, 34, 35, 39, 40, 41, 45]
  | 35,29 => [45]
  | 36,5 => [45]
  | 36,8 => [25, 26, 27, 28, 45]
  | 36,10 => [25, 26, 27, 28, 45]
  | 36,18 => [25, 1, 26, 27, 28, 35, 39, 40, 41, 45]
  | 37,8 => [27, 30, 32, 34, 45]
  | 37,10 => [27, 30, 32, 34, 45]
  | 37,18 => [27, 30, 1, 32, 34, 35, 39, 40, 41, 45]
  | 37,29 => [45]
  | 38,1 => [45]
  | 38,10 => [5, 6, 7, 8, 45]
  | 38,12 => [5, 6, 7, 8, 45]
  | 38,18 => [5, 1, 6, 7, 8, 35, 39, 40, 41, 45]
  | 39,7 => [45]
  | 39,10 => [35, 36, 37, 38, 45]
  | 39,12 => [35, 36, 37, 38, 45]
  | 39,18 => [35, 1, 5, 9, 10, 11, 36, 37, 38, 45]
  | 40,10 => [7, 10, 12, 14, 45]
  | 40,12 => [7, 10, 12, 14, 45]
  | 40,18 => [7, 10, 1, 12, 14, 35, 39, 40, 41, 45]
  | 40,25 => [45]
  | 41,10 => [37, 40, 42, 44, 45]
  | 41,12 => [37, 40, 42, 44, 45]
  | 41,18 => [37, 40, 1, 5, 9, 10, 11, 42, 44, 45]
  | 41,31 => [45]
  | 55,0 => [16, 19, 22, 23, 25, 29, 30, 31, 45]
  | 55,13 => [16, 19, 22, 23, 45]
  | 55,19 => [25, 29, 30, 31, 45]
  | 56,2 => [6, 9, 12, 13, 25, 29, 30, 31, 45]
  | 56,13 => [6, 9, 12, 13, 45]
  | 56,17 => [25, 29, 30, 31, 45]
  | 57,2 => [26, 29, 32, 33, 35, 39, 40, 41, 45]
  | 57,15 => [26, 29, 32, 33, 45]
  | 57,21 => [35, 39, 40, 41, 45]
  | 58,5 => [16, 19, 22, 23, 45]
  | 58,8 => [16, 19, 22, 23, 25, 26, 27, 28, 45]
  | 58,19 => [25, 26, 27, 28, 45]
  | 59,8 => [17, 20, 22, 24, 26, 29, 32, 33, 45]
  | 59,21 => [17, 20, 22, 24, 45]
  | 59,27 => [26, 29, 32, 33, 45]
  | 60,5 => [6, 9, 12, 13, 45]
  | 60,10 => [6, 9, 12, 13, 25, 26, 27, 28, 45]
  | 60,17 => [25, 26, 27, 28, 45]
  | 61,1 => [26, 29, 32, 33, 45]
  | 61,10 => [5, 6, 7, 8, 26, 29, 32, 33, 45]
  | 61,21 => [5, 6, 7, 8, 45]
  | 62,7 => [26, 29, 32, 33, 45]
  | 62,10 => [26, 29, 32, 33, 35, 36, 37, 38, 45]
  | 62,21 => [35, 36, 37, 38, 45]
  | 63,10 => [7, 10, 12, 14, 26, 29, 32, 33, 45]
  | 63,21 => [7, 10, 12, 14, 45]
  | 63,25 => [26, 29, 32, 33, 45]
  | 64,10 => [27, 30, 32, 34, 36, 39, 42, 43, 45]
  | 64,23 => [27, 30, 32, 34, 45]
  | 64,29 => [36, 39, 42, 43, 45]
  | 74,5 => [7, 10, 12, 14, 16, 19, 22, 23, 45]
  | 74,19 => [7, 10, 12, 14, 25, 26, 27, 28, 45]
  | 74,25 => [16, 19, 22, 23, 25, 26, 27, 28, 45, 5, 9, 10]
  | 75,1 => [17, 20, 22, 24, 26, 29, 32, 33, 45, 5]
  | 75,21 => [5, 6, 7, 8, 17, 20, 22, 24, 45]
  | 75,27 => [5, 6, 7, 8, 26, 29, 32, 33, 45]
  | 76,7 => [17, 20, 22, 24, 26, 29, 32, 33, 45]
  | 76,21 => [17, 20, 22, 24, 35, 36, 37, 38, 45]
  | 76,27 => [26, 29, 32, 33, 35, 36, 37, 38, 45, 15, 19, 20]
  | 77,13 => [7, 10, 12, 14, 16, 19, 22, 23, 45]
  | 77,19 => [7, 10, 12, 14, 25, 29, 30, 31, 45]
  | 77,25 => [16, 19, 22, 23, 25, 29, 30, 31, 45, 5, 6, 7]
  | 78,15 => [17, 20, 22, 24, 26, 29, 32, 33, 45]
  | 78,21 => [17, 20, 22, 24, 35, 39, 40, 41, 45]
  | 78,27 => [26, 29, 32, 33, 35, 39, 40, 41, 45, 15, 16, 17]
  | _,_ => []
def twoStart (i : Fin 79) : Bool := decide ((26 ≤ i.val ∧ i.val < 42) ∨ (55 ≤ i.val ∧ i.val < 65))
theorem countTwo : ((List.finRange 79).filter twoStart).length=26 := by decide +kernel
theorem destValid : ∀ i : Fin 79,good47 i=true → twoStart (dest i)=true := by decide +kernel
theorem two47 : ∀ i : Fin 79,twoStart i=true → good47 i=true := by decide +kernel
def expanded (i : Fin 79) := input++[rep (dest i).val]
def paidTickets (i : Fin 79) := (moved i).all fun l =>
  let t := feeCode i.val (2*idV l.1+(if l.2 then 0 else 1))
  let fs := (moved i).filter (fun k => k != l)
  derive (expanded i) fs l t || replay (expanded i) fs t
theorem paidAll : ∀ i : Fin 79,good47 i=true → paidTickets i=true := by decide +kernel

theorem imageMoved (i : Fin 79) : renC (rr i) (hh i) (rep i.val).toFinset = (moved i).toFinset := by
  ext l
  simp only [renC,Finset.mem_image,List.mem_toFinset,List.mem_map,moved]
  rfl

theorem feeAbs {i : Fin 79} (ok : good47 i=true) :
    Absorbs (PHP 5 4 ∪ {(rep (dest i).val).toFinset}) ∅ (moved i).toFinset := by
  let G := PHP 5 4 ∪ {(rep (dest i).val).toFinset}
  have db : ∀ d∈expanded i,d.toFinset∈G := by
    intro d mem
    rcases List.mem_append.mp mem with given|single
    · exact Or.inl (input_sound d given)
    · obtain rfl := List.mem_singleton.mp single
      exact Or.inr rfl
  constructor
  · have old := renRup (rr i) (hh i) (bought i)
    rw [imageMoved] at old
    have pay : IsRUP G (moved i).toFinset := Trim.extendRup (fun q h => Or.inl h) old
    simpa only [Set.empty_union] using pay
  · intro l ml
    let A := (∅ : Set L) ∪ minus (moved i).toFinset l
    have init : ∀ k∈(moved i).filter (fun k => k != l),UPForces G A (negLit k) := by
      intro k mk
      have m := List.mem_filter.mp mk
      exact .hyp (Or.inr ⟨k,List.mem_toFinset.mpr m.1,by simpa using m.2,rfl⟩)
    have tr := List.all_eq_true.mp (paidAll i ok) l (List.mem_toFinset.mp ml)
    rcases Bool.or_eq_true_iff.mp tr with u|c
    · exact Or.inr (derive_sound _ _ _ db _ _ _ init u)
    · exact Or.inl (replay_sound _ _ _ db _ _ init c)
end PEqualNP.Outside.L_meta_9248.Pivot
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
theorem terminal_first26 :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (i : Fin 79) (rs : List C),Pivot.twoStart i=true ∧
      IsRUPRun (PHP 5 4) (rs++[(Pivot.rep i.val).toFinset]) ∧ (rs++[(Pivot.rep i.val).toFinset]).length≤10 ∧
      ∀ b,IsRUP (Bank (rs++[(Pivot.rep i.val).toFinset])) (root b) := by
  constructor
  · intro refute
    obtain ⟨i,rs,key,run,sz,units⟩ := terminal_first47.mp refute
    let r := Pivot.rr i
    let h := Pivot.hh i
    let f := Pivot.renC r h
    let new := (Pivot.rep (Pivot.dest i).val).toFinset
    let old := (Pivot.moved i).toFinset
    have oldEq : f (Pivot.rep i.val).toFinset=old := Pivot.imageMoved i
    have movedRun : IsRUPRun (PHP 5 4) (rs.map f++[old]) := by
      simpa only [List.map_append,List.map_cons,List.map_nil,oldEq] using
        (show IsRUPRun (PHP 5 4) ((rs++[(Pivot.rep i.val).toFinset]).map f) from Pivot.renRun r h run)
    have r0 : r 0=0 := (Pivot.rowOK _).1
    have h0 : h 0=0 := (Pivot.holeOK _).1
    have rootEq (b : Bool) : f (root b)=root b := by simp [f,Pivot.renC,Pivot.ren,root,r0,h0]
    have abs : PruneAbs.Absorbs (PHP 5 4 ∪ {new}) ∅ old := Pivot.feeAbs key
    refine ⟨Pivot.dest i,rs.map f,Pivot.destValid i key,PruneAbs.replaceRun abs (Pivot.bought _) movedRun,?_,?_⟩
    · simpa using sz
    · intro b
      apply PruneAbs.replacePay abs
      have m : IsRUP (Bank ((rs++[(Pivot.rep i.val).toFinset]).map f)) (f (root b)) :=
        renPool r h _ (units b)
      simpa only [List.map_append,List.map_cons,List.map_nil,oldEq,rootEq] using m
  · rintro ⟨i,rs,key,run,sz,units⟩
    exact terminal_first47.mpr ⟨i,rs,Pivot.two47 i key,run,sz,units⟩
end PEqualNP.Outside.L_meta_9248.First
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
theorem seven26 :
    (∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅ : C)∈cs ∧ cs.length≤12) ↔
    ∃ (i : Fin 79) (mid : List C),Pivot.twoStart i=true ∧ mid.length≤7 ∧
      IsRUPRun (PHP 5 4) (mid++[(Pivot.rep i.val).toFinset]) ∧
      (Shared.ready (Bank (mid++[(Pivot.rep i.val).toFinset])) rootLit ∨
       Shared.twoCheck (Bank (mid++[(Pivot.rep i.val).toFinset])) (Shared.aims rootLit)) := by
  constructor
  · intro refute
    obtain ⟨i,rs,key,run,sz,units⟩ := terminal_first26.mp refute
    let a := (Pivot.rep i.val).toFinset
    by_cases small : (rs++[a]).length≤8
    · refine ⟨i,rs,key,by simp only [List.length_append,List.length_cons,List.length_nil] at small; omega,run,Or.inl (Or.inl ?_)⟩
      intro b
      rw [goalRoot]
      exact units b
    cases rs with
    | nil => simp at small
    | cons q qs =>
      cases qs with
      | nil => simp at small
      | cons c mid =>
        change IsRUPRun (PHP 5 4) (q::c::(mid++[a])) at run
        cases run with
        | learn prev qok =>
          cases prev with
          | learn start cok =>
            refine ⟨i,mid,key,by simp only [List.length_append,List.length_cons,List.length_nil] at sz; omega,start,Or.inr ((Shared.twoCheck_iff _ _).mpr ?_)⟩
            refine ⟨c,q,cok,?_,?_⟩
            · change IsRUP (RUP54.db (PHP 5 4) (mid++[a]) ∪ {c}) q
              rw [← RUP54.dbCons]
              exact qok
            · intro b
              change IsRUP ((RUP54.db (PHP 5 4) (mid++[a]) ∪ {c}) ∪ {q}) (Shared.goalClause rootLit b)
              rw [← RUP54.dbCons,← RUP54.dbCons,goalRoot]
              exact units b
  · rintro ⟨i,mid,key,sz,run,tail⟩
    apply Shared.eightPrefix.mpr
    exact ⟨_,run,by simp only [List.length_append,List.length_cons,List.length_nil]; omega,rootLit,tail⟩
end PEqualNP.Outside.L_meta_9248.First
