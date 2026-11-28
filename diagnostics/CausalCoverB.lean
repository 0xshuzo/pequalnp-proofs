import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.BoundedFamilies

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

/-- A physical antecedent bank works precisely when it hits every raw-safe
board on which all target literals are false. -/
theorem causalCover {G : Set C} {bank : Finset C} {c : C} (ok : Proper c) :
    IsRUP (G ∪ (bank : Set C)) c ↔
      ∀ s : Val, (∀ d ∈ G, Safe s d) → Dead s c → ∃ d ∈ bank, ¬ Safe s d := by
  classical
  constructor
  · intro step s raw blocked
    by_contra missed
    have good : ∀ d ∈ bank, Safe s d := by
      intro d hd
      by_contra no
      exact missed ⟨d,hd,no⟩
    exact rup_not_dead (G := G ∪ (bank : Set C)) (s := s) (fun d h => h.elim (raw d) (good d)) step blocked
  · intro covers
    by_contra no
    obtain ⟨s,good,blocked⟩ := capture ok no
    obtain ⟨d,hd,notSafe⟩ := covers s (fun l h => good l (Or.inl h)) blocked
    exact notSafe (good _ (Or.inr hd))

/-- Every indispensable paid parent has a private obstruction, even if other
parents share literals and the original database is infinite. -/
theorem privateObstruction {G : Set C} {bank : Finset C} {c p : C}
    (ok : Proper c) (step : IsRUP (G ∪ (bank : Set C)) c)
    (needed : ¬IsRUP (G ∪ ((bank.erase p : Finset C) : Set C)) c) :
    ∃ s : Val, (∀ d ∈ G, Safe s d) ∧ Dead s c ∧ ¬Safe s p ∧
      ∀ d ∈ bank, d ≠ p → Safe s d := by
  classical
  obtain ⟨s,safe,dead⟩ := capture ok needed
  have raw : ∀ d ∈ G, Safe s d := fun d h => safe d (Or.inl h)
  have others : ∀ d ∈ bank, d ≠ p → Safe s d := by
    intro d hd ne
    exact safe d (Or.inr (Finset.mem_erase.mpr ⟨ne,hd⟩))
  obtain ⟨d,hd,fail⟩ := (causalCover ok).mp step s raw dead
  have eq : d = p := by by_contra ne; exact fail (others d hd ne)
  exact ⟨s,raw,dead,eq ▸ fail,others⟩

/-- Distinct indispensable parents get distinct private obstruction boards. -/
theorem independentParents {G : Set C} {bank : Finset C} {c : C}
    (ok : Proper c) (step : IsRUP (G ∪ (bank : Set C)) c)
    (irred : ∀ p ∈ bank, ¬IsRUP (G ∪ ((bank.erase p : Finset C) : Set C)) c) :
    ∃ f : (p : {p // p ∈ bank}) → Val, Function.Injective f ∧
      ∀ p, (∀ d ∈ G, Safe (f p) d) ∧ Dead (f p) c ∧ ¬Safe (f p) p.val := by
  classical
  have w (p : {p // p ∈ bank}) := privateObstruction ok step (irred p.val p.property)
  let f := fun p : {p // p ∈ bank} => Classical.choose (w p)
  have hs (p : {p // p ∈ bank}) := Classical.choose_spec (w p)
  refine ⟨f,?_,?_⟩
  · intro a b eq
    apply Subtype.ext
    by_contra ne
    have sa : Safe (f b) a.val := (hs b).2.2.2 a.val a.property ne
    rw [← eq] at sa
    exact (hs a).2.2.1 sa
  · intro p
    exact ⟨(hs p).1,(hs p).2.1,(hs p).2.2.1⟩

end PEqualNP.Outside.L_meta_9246.BoundedFamilies
