import PEqualNP.Defs

namespace MixedShield
variable {V : Type} [DecidableEq V]
abbrev Terms (V : Type) [DecidableEq V] := Finset (Finset V)
def on (H : Terms V) (x : Finset V) := ∃ t ∈ H, t ⊆ x
theorem atom (H : Terms V) (t : Finset V) (ht : t ∈ H) : on H t := ⟨t,ht,Finset.Subset.rfl⟩
theorem more {H : Terms V} {x y : Finset V} (h : on H x) (xy : x⊆y) : on H y := by
  obtain ⟨t,ht,tx⟩ := h
  exact ⟨t,ht,tx.trans xy⟩
def pos (A B : Terms V) (x : Finset V) := on A x ∧ on B x
theorem grown {A B : Terms V} {x y : Finset V} (h : pos A B x) (xy : x ⊆ y) : pos A B y :=
  ⟨more h.1 xy,more h.2 xy⟩

theorem exactTest (E A B Q D : Terms V) :
    (∀ x, on E x ↔ pos A B x ∨ (on Q x ∧ ¬ on D x)) ↔
    (∀ a ∈ A, ∀ b ∈ B, on E (a∪b)) ∧
    (∀ q ∈ Q, ¬ on E q → on D q) ∧
    (∀ e ∈ E, ¬ pos A B e → on Q e) ∧
    (∀ e ∈ E, ¬ pos A B e → ∀ d ∈ D, pos A B (e∪d)) := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha b hb
      apply (h _).mpr
      exact Or.inl ⟨more (atom _ _ ha) Finset.subset_union_left,more (atom _ _ hb) Finset.subset_union_right⟩
    · intro q hq bad
      by_contra miss
      exact bad ((h _).mpr (Or.inr ⟨atom _ _ hq,miss⟩))
    · intro e he gap
      exact (((h e).mp (atom _ _ he)).resolve_left gap).1
    · intro e he _ d hd
      have keep : on E (e∪d) := more (atom _ _ he) Finset.subset_union_left
      rcases (h _).mp keep with done | nope
      · exact done
      · exact False.elim (nope.2 (more (atom _ _ hd) Finset.subset_union_right))
  · rintro ⟨safe,veto,cover,stay⟩ x
    constructor
    · rintro ⟨e,he,ex⟩
      by_cases p : pos A B e
      · exact Or.inl (grown p ex)
      · by_cases dx : on D x
        · obtain ⟨d,hd,ds⟩ := dx
          exact Or.inl (grown (stay e he p d hd) (Finset.union_subset ex ds))
        · exact Or.inr ⟨more (cover e he p) ex,dx⟩
    · rintro (good | other)
      · obtain ⟨⟨a,ha,ax⟩,⟨b,hb,bx⟩⟩ := good
        exact more (safe a ha b hb) (Finset.union_subset ax bx)
      · obtain ⟨⟨q,hq,qx⟩,dx⟩ := other
        by_contra bad
        exact dx (more (veto q hq (fun e => bad (more e qx))) qx)
end MixedShield
