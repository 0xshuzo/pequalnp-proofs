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

abbrev P := Fin 5
abbrev H := Fin 4
def UsedR (s : List V) (p : P) := ∃ h,(p,h)∈s
def UsedH (s : List V) (h : H) := ∃ p,(p,h)∈s
def Free (c : C) (s : List V) (p : P) (h : H) := ¬UsedH s h ∧ ((p,h),true)∉c
def Separate (s : List V) := ∀ p q h, (p,h)∈s → (q,h)∈s → p=q
def Clean (c : C) (s : List V) := ∀ v∈s,(v,true)∉c
def Paid (c : C) (s : List V) := ∀ p h,((p,h),false)∈c → (p,h)∈s

inductive Peel (c : C) : List V → Prop
  | three {s} : 3≤s.length → Peel c s
  | blocked {s} (p) : ¬UsedR s p → (∀ h, ¬UsedH s h → ((p,h),true)∈c) → Peel c s
  | next {s} (p h) : ¬UsedR s p → ¬UsedH s h →
      (∀ j, ¬UsedH s j → j≠h → ((p,j),true)∈c) → Peel c ((p,h)::s) → Peel c s
inductive Start (c : C) : List V → Prop
  | finish {s} : Peel c s → Start c s
  | reserve {s} (p h) : ¬UsedH s h → ((p,h),false)∈c → Start c ((p,h)::s) → Start c s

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
