import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.Generators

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

theorem enlarge {s : Val} {a b : C} (inc : a ⊆ b) (h : Safe s a) : Safe s b := by
  rcases h with ⟨l,hl,e⟩|⟨u,hu,v,hv,ne,eu,ev⟩
  · exact Or.inl ⟨l,inc hl,e⟩
  · exact Or.inr ⟨u,inc hu,v,inc hv,ne,eu,ev⟩

def EqDead (F : Set C) (a b : C) := ∀ s : Val, (∀ v ∈ F, Safe s v) → (Dead s a ↔ Dead s b)

def Minimal (F : Set C) (c : C) := ∀ d : C, d ⊂ c → ¬ EqDead F d c

theorem pick (F : Set C) (n : Nat) (c : C) (eq : c.card=n) :
    ∃ d : C, d⊆c ∧ EqDead F d c ∧ Minimal F d := by
  classical
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases small : Minimal F c
    · exact ⟨c,Finset.Subset.rfl,fun _ _ => Iff.rfl,small⟩
    · unfold Minimal at small
      push Not at small
      obtain ⟨d,lt,de⟩ := small
      have less := Finset.card_lt_card lt
      obtain ⟨b,bd,be,bm⟩ := ih d.card (by omega) d rfl
      exact ⟨b,bd.trans (Finset.ssubset_iff_subset_ne.mp lt).1,
        fun s hs => (be s hs).trans (de s hs),bm⟩

theorem replace {F : Set C} {xs : List C} (run : IsRUPRun F xs) (proper : ∀ c ∈ xs, Proper c) :
    ∃ ys : List C, IsRUPRun F ys ∧ ys.length=xs.length ∧
      (∀ u ∈ ys, Proper u ∧ Minimal F u ∧ ∃ c ∈ xs, u⊆c) ∧
      (∀ s : Val, (∀ c ∈ F, Safe s c) → (∀ d ∈ ys, Safe s d) → ∀ v ∈ xs, Safe s v) ∧
      ((∅ : C)∈xs → (∅ : C)∈ys) := by
  classical
  induction run with
  | nil => exact ⟨[],.nil,rfl,by simp,by simp,id⟩
  | @learn prev c old pay ih =>
    obtain ⟨ys,ready,len,legal,shadow,ends⟩ := ih (fun q h => proper q (List.mem_cons_of_mem _ h))
    obtain ⟨d,inc,equiv,minimal⟩ := pick F c.card c rfl
    have cp := proper c (by simp)
    have dp : Proper d := fun v hv hn => cp v (inc hv) (inc hn)
    have paid : IsRUP (F ∪ {v | v∈ys}) d := by
      by_contra bad
      obtain ⟨s,st,dd⟩ := capture dp bad
      have base : ∀ v∈F, Safe s v := fun v hv => st v (Or.inl hv)
      have good : ∀ v∈ys, Safe s v := fun v hv => st v (Or.inr hv)
      exact rup_not_dead (G:=F ∪ {v | v∈prev})
        (fun v hv => hv.elim (base v) (shadow s base good v)) pay ((equiv s base).1 dd)
    refine ⟨d::ys,.learn ready paid,by simpa using len,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|earlier
      · exact ⟨dp,minimal,c,by simp,inc⟩
      · obtain ⟨up,um,v,vp,uv⟩ := legal _ earlier
        exact ⟨up,um,v,List.mem_cons_of_mem _ vp,uv⟩
    · intro s base h v hv
      rcases List.mem_cons.mp hv with rfl|m
      · exact enlarge inc (h d (by simp))
      · exact shadow s base (fun q hq => h q (List.mem_cons_of_mem _ hq)) v m
    · intro e
      rcases List.mem_cons.mp e with e|e
      · have small : d=∅ := Finset.eq_empty_iff_forall_notMem.mpr
          (fun v hv => by have h := inc hv; simpa [←e] using h)
        exact List.mem_cons.mpr (Or.inl small.symm)
      · exact List.mem_cons_of_mem _ (ends e)
end PEqualNP.Outside.L_meta_9246.Generators
