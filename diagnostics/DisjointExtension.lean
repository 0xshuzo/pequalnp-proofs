import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9348_disjoint
noncomputable section
open Classical
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
abbrev Rect (R C : Type) := Finset R × Finset C
variable (M : R → C → Bool) (A : List (Rect R C))
def missing (i : R) (j : C) : Prop :=
  M i j=false ∧ ¬ ∃ a∈A, i∈a.1 ∧ j∈a.2
def needed (i : R) : Prop := ∃ j,missing M A i j
abbrev Demand := {p : R // needed M A p}
def extension (k : Nat) : Prop :=
  ∃ U : Fin k → Rect R C,
    (∀ t i, i∈(U t).1 → ∀ j∈(U t).2,M i j=false) ∧
    (∀ t u, t≠u → Disjoint (U t).1 (U u).1) ∧
    ∀ i j, missing M A i j → ∃ t, i∈(U t).1 ∧ j∈(U t).2
def colorable (k : Nat) : Prop :=
  ∃ f : Demand M A → Fin k, ∀ x y, f x=f y → ∀ j, missing M A x.val j → M y.val j=false

theorem disjoint_iff_color (k : Nat) : extension M A k ↔ colorable M A k := by
  classical
  constructor
  · rintro ⟨U,good,apart,fill⟩
    have find (x : Demand M A) : ∃ t, x.val∈(U t).1 := by
      obtain ⟨j,hj⟩ := x.property
      obtain ⟨t,mt,_⟩ := fill _ _ hj
      exact ⟨t,mt⟩
    choose f chosen using find
    refine ⟨f,?_⟩
    intro x y he j need
    obtain ⟨t,mt,mj⟩ := fill _ _ need
    have same : t=f x := by
      by_contra diff
      exact (Finset.disjoint_left.mp (apart _ _ diff)) mt (chosen x)
    have ey : t=f y := same.trans he
    exact good t _ (ey.symm ▸ chosen y) j mj
  · rintro ⟨f,ok⟩
    let row (t : Fin k) := Finset.univ.filter (fun i : R => ∃ h : needed M A i, f ⟨i,h⟩=t)
    let col (t : Fin k) := Finset.univ.filter (fun j : C => ∃ x : Demand M A, f x=t ∧ missing M A x.val j)
    refine ⟨fun t => (row t,col t),?_,?_,?_⟩
    · intro t i hi j hj
      obtain ⟨h,ex⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨y,ey,my⟩ := (Finset.mem_filter.mp hj).2
      exact ok y ⟨i,h⟩ (ey.trans ex.symm) j my
    · intro t u different
      apply Finset.disjoint_left.mpr
      intro i ht hu
      obtain ⟨h,et⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨_,eu⟩ := (Finset.mem_filter.mp hu).2
      exact different (et.symm.trans eu)
    · intro i j need
      let x : Demand M A := ⟨i,⟨j,need⟩⟩
      refine ⟨f x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property,rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl,need⟩⟩

end
end PEqualNP.Outside.L_meta_9348_disjoint
