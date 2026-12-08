import Mathlib

namespace AndreevFloor

variable {D I G : Type*} [Fintype D] [DecidableEq D] [DecidableEq I] [AddCommGroup G]

def fiber (block : D → I) (i : I) : Finset D :=
  Finset.univ.filter (fun d => block d = i)

def address (block : D → I) (x : D → G) (i : I) : G :=
  ∑ d ∈ fiber block i, x d

/-- Only the chosen free coordinate of its own block receives an adjustment. -/
def sectionInput (block : D → I) (pick : I → D) (base : D → G) (target : I → G) (d : D) : G :=
  base d + if d = pick (block d) then target (block d) - address block base (block d) else 0

theorem address_section (block : D → I) (pick : I → D) (hp : ∀ i, block (pick i) = i)
    (base : D → G) (target : I → G) (i : I) :
    address block (sectionInput block pick base target) i = target i := by
  unfold address
  simp only [sectionInput, Finset.sum_add_distrib]
  have delta :
      (∑ d ∈ fiber block i, if d = pick (block d) then
          target (block d) - address block base (block d) else 0) =
        target i - address block base i := by
    calc
      _ = ∑ d ∈ fiber block i, if d = pick i then target i - address block base i else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = _ := by simp [fiber, hp]
  rw [delta]
  change address block base i + (target i - address block base i) = target i
  abel

theorem section_preserves_fixed (block : D → I) (pick : I → D)
    (live : D → Prop) (h : ∀ i, live (pick i)) (base : D → G) (target : I → G)
    {d : D} (fixed : ¬live d) :
    sectionInput block pick base target d = base d := by
  have ne : d ≠ pick (block d) := fun eq => fixed (eq.symm ▸ h (block d))
  simp [sectionInput, ne]

end AndreevFloor
