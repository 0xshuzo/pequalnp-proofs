import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.Switched
namespace Dst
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


/-- A clause whose addition cannot change propagation on any stable board. -/
def Absorbed (H : Set C) (c : C) := ∀ s : Val, (∀ d ∈ H, Safe s d) → Safe s c

def LocalForces (H : Set C) (c : C) := ∀ l ∈ c,
  let A := negLit '' (↑(c.erase l) : Set L)
  (∃ d ∈ H, ∀ a ∈ d, UPForces H A (negLit a)) ∨ UPForces H A l

theorem locally_absorbed {H : Set C} {c : C} (non : c.Nonempty)
    (test : LocalForces H c) : Absorbed H c := by
  classical
  intro s stable
  have local_rule (l : L) (hl : l ∈ c)
      (rest : ∀ a ∈ c, a ≠ l → Holds s (negLit a)) : Holds s l := by
    let A := negLit '' (↑(c.erase l) : Set L)
    have prem : ∀ a ∈ A, Holds s a := by
      rintro a ⟨z,hz,rfl⟩
      exact rest z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1
    rcases test l hl with ⟨d,hd,conf⟩|forced
    · rcases stable d hd with ⟨v,hv,yes⟩|⟨v,hv,w,hw,ne,u,_⟩
      · exact (clash_holds yes (safe_forces stable prem (conf v hv))).elim
      · have nope := safe_forces stable prem (conf v hv)
        simp [Holds,negLit,u] at nope
    · exact safe_forces stable prem forced
  by_contra ns
  by_cases dead : Dead s c
  · obtain ⟨l,hl⟩ := non
    exact ns (Or.inl ⟨l,hl,local_rule l hl (fun a ha _ => dead a ha)⟩)
  · obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns dead
    exact ns (Or.inl ⟨l,hl,local_rule l hl rest⟩)

theorem stableTransfer {G H : Set C}
    (cover : ∀ s : Val, (∀ d ∈ H, Safe s d) → ∀ d ∈ G, Safe s d)
    {c : C} (good : Proper c) (ok : IsRUP G c) : IsRUP H c := by
  by_contra no
  obtain ⟨s,hs,dead⟩ := capture good no
  exact rup_not_dead (cover s hs) ok dead

theorem absorbedDelete {G : Set C} {A : Set C} (free : ∀ d ∈ A, Absorbed G d)
    {cs : List C} (proper : ∀ c ∈ cs, Proper c) (ok : IsRUPRun (G ∪ A) cs) :
    IsRUPRun G cs := by
  induction ok with
  | nil => exact .nil
  | @learn old c prior add ih =>
    refine IsRUPRun.learn (ih (fun d hd => proper d (List.mem_cons_of_mem _ hd))) ?_
    apply stableTransfer (G := (G ∪ A) ∪ {d | d ∈ old})
      (H := G ∪ {d | d ∈ old}) ?_ (proper c List.mem_cons_self) add
    intro s safe d hd
    rcases hd with (base|f)|q
    · exact safe d (Or.inl base)
    · exact free d f s (fun z hz => safe z (Or.inl hz))
    · exact safe d (Or.inr q)
end Dst
end PEqualNP.Outside.L_meta_9471.Switched
