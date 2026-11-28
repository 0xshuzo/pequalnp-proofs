import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9809.SingletonProbes

variable {R C I : Type}
def hits (A : C → Prop) (s : Set C) := ∃ j∈s, A j
def port (on_ : R → I → Prop) (shore : I → C → Prop) (r : R) (s : Set C) (i : I) :=
  on_ r i ∧ hits (shore i) s

/-- A column subset that distinguishes two row assignments without any
selected rectangle noticing the difference always has a singleton witness. -/
theorem witnesses (edge : R → C → Prop) (on_ : R → I → Prop) (shore : I → C → Prop)
    (r q : R) :
    (∃ s : Set C, hits (edge r) s ∧ ¬hits (edge q) s ∧
      ∀ i, port on_ shore r s i ↔ port on_ shore q s i) ↔
    (∃ j : C, edge r j ∧ ¬edge q j ∧
      ∀ i, shore i j → (on_ r i ↔ on_ q i)) := by
  classical
  constructor
  · rintro ⟨s,⟨j,hj,rj⟩,qn,ports⟩
    refine ⟨j,rj,fun qj => qn ⟨j,hj,qj⟩,?_⟩
    intro i col
    have witness : hits (shore i) s := ⟨j,hj,col⟩
    exact ⟨fun h => ((ports i).1 ⟨h,witness⟩).1,fun h => ((ports i).2 ⟨h,witness⟩).1⟩
  · rintro ⟨j,rj,qj,ports⟩
    have one (A : C → Prop) : hits A {j} ↔ A j := by
      constructor
      · rintro ⟨x,hx,h⟩
        exact (Set.mem_singleton_iff.mp hx) ▸ h
      · exact fun h => ⟨j,Set.mem_singleton j,h⟩
    refine ⟨{j},(one _).2 rj,fun h => qj ((one _).1 h),?_⟩
    intro i
    unfold port
    rw [one]
    exact ⟨fun h => ⟨(ports i h.2).1 h.1,h.2⟩,fun h => ⟨(ports i h.2).2 h.1,h.2⟩⟩

/-- Any downstream decoder, including one with arbitrary negations, must
receive distinct row codes on such a pair. -/
theorem distinguish {Code Y : Type} (edge : R → C → Prop) (bank : R → Code)
    (column : Set C → Y) (on_ : R → I → Prop) (shore : I → C → Prop)
    (f : Code → Y → (I → Prop) → Prop)
    (ok : ∀ r s, hits (edge r) s ↔ f (bank r) (column s) (port on_ shore r s))
    (r q : R) (j : C) (yes : edge r j) (no : ¬edge q j)
    (same : ∀ i, shore i j → (on_ r i ↔ on_ q i)) : bank r ≠ bank q := by
  obtain ⟨s,rp,qn,eqs⟩ := (witnesses edge on_ shore r q).2 ⟨j,yes,no,same⟩
  intro e
  have hr := (ok r s).1 rp
  have ports : port on_ shore r s = port on_ shore q s := funext (fun i => propext (eqs i))
  rw [e,ports] at hr
  exact qn ((ok q s).2 hr)

end PEqualNP.Outside.L_meta_9809.SingletonProbes
