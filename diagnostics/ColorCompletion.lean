import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9341.ColorCompletion

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def uncovered (zero : R → C → Prop) (fixed : List (Finset R × Finset C)) (p : R × C) :=
  zero p.1 p.2 ∧ ¬∃ b ∈ fixed, p.1 ∈ b.1 ∧ p.2 ∈ b.2

theorem exactCompletion (zero : R → C → Prop) (fixed : List (Finset R × Finset C)) (k : Nat) :
    (∃ b : Fin k → Finset R × Finset C,
      (∀ t, ∀ i ∈ (b t).1, ∀ j ∈ (b t).2, zero i j) ∧
      ∀ p : {q : R × C // uncovered zero fixed q}, ∃ t, p.val.1 ∈ (b t).1 ∧ p.val.2 ∈ (b t).2) ↔
    (∃ color : {q : R × C // uncovered zero fixed q} → Fin k,
      ∀ p q, color p = color q → zero p.val.1 q.val.2) := by
  classical
  constructor
  · rintro ⟨b, lawful, coverage⟩
    refine ⟨fun p => Classical.choose (coverage p), ?_⟩
    intro p q same
    have left := (Classical.choose_spec (coverage p)).1
    have right := (Classical.choose_spec (coverage q)).2
    change Classical.choose (coverage p) = Classical.choose (coverage q) at same
    rw [same] at left
    exact lawful _ _ left _ right
  · rintro ⟨color, compatible⟩
    let b : Fin k → Finset R × Finset C := fun t =>
      (Finset.univ.filter (fun i => ∃ p, color p=t ∧ p.val.1=i),
       Finset.univ.filter (fun j => ∃ p, color p=t ∧ p.val.2=j))
    refine ⟨b, ?_, ?_⟩
    · intro t i hi j hj
      obtain ⟨p,cp,rfl⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨q,cq,rfl⟩ := (Finset.mem_filter.mp hj).2
      exact compatible p q (cp.trans cq.symm)
    · intro p
      exact ⟨color p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p,rfl,rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p,rfl,rfl⟩⟩

end PEqualNP.Outside.L_meta_9341.ColorCompletion
