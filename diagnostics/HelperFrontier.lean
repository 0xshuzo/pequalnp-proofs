import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.Locality

abbrev V := Fin 6 × Fin 5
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
def BaseSafe (s : Val) := ∀ c ∈ PHP 6 5, Safe s c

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

end PEqualNP.Outside.L_meta_9471.Locality
namespace PEqualNP.Outside.L_meta_9471.Subsumed

variable {V : Type}

abbrev C (V : Type) := Clause V
def Extends (H G : Set (C V)) : Prop := ∀ c ∈ G, ∃ d ∈ H, d ⊆ c
def Conflict (H : Set (C V)) (A : Set (Literal V)) : Prop :=
  ∃ d ∈ H, ∀ l ∈ d, UPForces H A (negLit l)

theorem forces_of_cover {H G : Set (C V)} {A : Set (Literal V)} {u : Literal V}
    (cov : Extends H G) (clean : ¬ Conflict H A) (p : UPForces G A u) :
    UPForces H A u := by
  induction p with
  | hyp ha => exact .hyp ha
  | @unit c v hc hv others ih =>
    obtain ⟨d,hd,sub⟩ := cov c hc
    by_cases keep : v∈d
    · exact .unit hd keep (fun l hl ne => ih l (sub hl) ne)
    · exact (clean ⟨d,hd,fun l hl => ih l (sub hl) (fun eq => keep (eq ▸ hl))⟩).elim

theorem rup_of_cover {H G : Set (C V)} {c : C V}
    (cov : Extends H G) (r : IsRUP G c) : IsRUP H c := by
  classical
  by_contra bad
  obtain ⟨d,hd,v⟩ := r
  obtain ⟨e,he,sub⟩ := cov d hd
  exact bad ⟨e,he,fun l hl => forces_of_cover cov bad (v l (sub hl))⟩

end PEqualNP.Outside.L_meta_9471.Subsumed

namespace PEqualNP.Outside.L_meta_9471.Frontier
open Locality
theorem replace {G : Set C} {q r g : C} (small : r ⊆ q)
    (good : IsRUP (G ∪ {q}) g) : IsRUP (G ∪ {r}) g := by
  apply Subsumed.rup_of_cover _ good
  rintro x (xg|xq)
  · exact ⟨x,Or.inl xg,fun _ hx => hx⟩
  · have e : x=q := xq
    subst x
    exact ⟨r,Or.inr rfl,small⟩

theorem firstUse {G : Set C} {q g : C} {s : Val}
    (safe : ∀ d ∈ G, Safe s d) (before : IsRUP G q)
    (enabled : IsRUP (G ∪ {q}) g) (blocked : ∀ l ∈ g, Holds s (negLit l)) :
    ∃ u ∈ q, s u.1 = none ∧ (∀ l ∈ q, l ≠ u → Holds s (negLit l)) ∧
      IsRUP (G ∪ {({u} : C)}) g := by
  classical
  have cannot : ¬Safe s q := by
    intro ok
    apply rup_not_dead (G:=G∪{q}) (s:=s) _ enabled blocked
    rintro d (raw|eq)
    · exact safe d raw
    · exact (show d=q from eq).symm ▸ ok
  obtain ⟨u,hq,un,others⟩ := single_of_not_safe cannot (rup_not_dead safe before)
  exact ⟨u,hq,un,others,replace (Finset.singleton_subset_iff.mpr hq) enabled⟩

theorem refineCeiling {G : Set C} {q M g : C} {s : Val}
    (safe : ∀ d ∈ G, Safe s d) (before : IsRUP G q) (bound : q ⊆ M)
    (enabled : IsRUP (G ∪ {q}) g) (blocked : ∀ l ∈ g, Holds s (negLit l)) :
    ∃ u ∈ M, s u.1 = none ∧ IsRUP (G ∪ {({u} : C)}) g ∧
      ∀ l ∈ q, l ∈ M ∧ (l = u ∨ Holds s (negLit l)) := by
  obtain ⟨u,hu,unknown,others,unit⟩ := firstUse safe before enabled blocked
  refine ⟨u,bound hu,unknown,unit,?_⟩
  intro l hl
  exact ⟨bound hl,or_iff_not_imp_left.mpr (others l hl)⟩
end PEqualNP.Outside.L_meta_9471.Frontier
