import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.BoxChronology
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Val (V : Type) := V → Bool
abbrev C (V : Type) := Clause V
def Sat (x : Val V) (c : C V) : Prop := ∃ l ∈ c, x l.1 = l.2
def ceiling (A : Finset (Val V)) : C V := by
  classical
  exact Finset.univ.filter fun l => ∀ x ∈ A, x l.1 ≠ l.2

theorem subCeiling {A : Finset (Val V)} {c : C V} (miss : ∀ x ∈ A, ¬ Sat x c) :
    c ⊆ ceiling A := by
  classical
  intro l hl
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,fun x hx eq => miss x hx ⟨l,hl,eq⟩⟩

theorem forceMono {G : Set (C V)} {A B : Set (Literal V)} (sub : A ⊆ B) {l}
    (h : UPForces G A l) : UPForces G B l := by
  induction h with
  | hyp ha => exact .hyp (sub ha)
  | unit hd hl _ ih => exact .unit hd hl ih

theorem physicalFirstCut {G : Set (C V)} {c : C V} {A : Finset (Val V)}
    (step : IsRUP G c) (miss : ∀ x ∈ A, ¬ Sat x c) : IsRUP G (ceiling A) := by
  obtain ⟨d,hd,dead⟩ := step
  refine ⟨d,hd,fun l hl => forceMono ?_ (dead l hl)⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,subCeiling miss ha,rfl⟩

theorem physicalOrderCut {c : C V} {A : Finset (Val V)} {y : Val V}
    (miss : ∀ x ∈ A, ¬ Sat x c) (earlier : Sat y c) : Sat y (ceiling A) := by
  obtain ⟨l,hl,yes⟩ := earlier
  exact ⟨l,subCeiling miss hl,yes⟩
end PEqualNP.Outside.L_meta_9246.BoxChronology
