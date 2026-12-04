import PEqualNP.Defs
namespace Holes18862
variable {X Y : Type}
def cell (a : Set X) (b : Set Y) (x : X) (y : Y) := x∈a ∧ y∈b

theorem hull_iff (a c : Set X) (b d : Set Y) :
    (∀ x y, cell (a∪c) (b∪d) x y → cell a b x y ∨ cell c d x y) ↔
      (a⊆c ∨ d⊆b) ∧ (c⊆a ∨ b⊆d) := by
  classical
  constructor
  · intro h
    constructor
    · by_cases ac : a⊆c
      · exact Or.inl ac
      right
      intro y yd
      obtain ⟨x,xa,xc⟩ := Set.not_subset.mp ac
      exact (h x y ⟨Or.inl xa,Or.inr yd⟩).elim (fun z=>z.2) (fun z=>False.elim (xc z.1))
    · by_cases ca : c⊆a
      · exact Or.inl ca
      right
      intro y yb
      obtain ⟨x,xc,xa⟩ := Set.not_subset.mp ca
      exact (h x y ⟨Or.inr xc,Or.inl yb⟩).elim (fun z=>False.elim (xa z.1)) (fun z=>z.2)
  · rintro ⟨h,g⟩ x y ⟨hx,hy⟩
    rcases hx with xa|xc <;> rcases hy with yb|yd
    · exact Or.inl ⟨xa,yb⟩
    · exact h.elim (fun f=>Or.inr ⟨f xa,yd⟩) (fun f=>Or.inl ⟨xa,f yd⟩)
    · exact g.elim (fun f=>Or.inl ⟨f xc,yb⟩) (fun f=>Or.inr ⟨xc,f yb⟩)
    · exact Or.inr ⟨xc,yd⟩

theorem oneAxis {a c : Set X} {b d : Set Y}
    (h : ∀ x y, cell (a∪c) (b∪d) x y → cell a b x y ∨ cell c d x y) :
    (a⊆c ∧ b⊆d) ∨ (c⊆a ∧ d⊆b) ∨ a=c ∨ b=d := by
  obtain ⟨s,t⟩ := (hull_iff a c b d).mp h
  rcases s with s|s <;> rcases t with t|t
  · exact Or.inr (Or.inr (Or.inl (Set.Subset.antisymm s t)))
  · exact Or.inl ⟨s,t⟩
  · exact Or.inr (Or.inl ⟨t,s⟩)
  · exact Or.inr (Or.inr (Or.inr (Set.Subset.antisymm t s)))

end Holes18862
