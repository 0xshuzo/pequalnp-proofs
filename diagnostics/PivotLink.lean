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

end PEqualNP.Outside.L_meta_9248.First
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
