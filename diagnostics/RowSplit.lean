import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9471.RowSplit
variable {P H : Type} [DecidableEq P]
def box (r : P → Set H) (x : P → H) : Prop := ∀p,x p∈r p
theorem twoBoxes (r a b : P → Set H) (base : ∃x,box r x)
    (cover : ∀x,box r x → box a x ∨ box b x) :
    (∀p,r p⊆a p) ∨ (∀p,r p⊆b p) ∨ ∃ p, (∀q,q≠p → r q⊆a q ∧ r q⊆b q) ∧
      ∀h∈r p,h∈a p ∨ h∈b p := by
  classical
  by_cases first : ∀p,r p⊆a p
  · exact Or.inl first
  by_cases second : ∀p,r p⊆b p
  · exact Or.inr (Or.inl second)
  obtain ⟨x,hx⟩ := base
  have v : ∃p,∃h∈r p,h∉a p := by
    by_contra! none
    exact first (fun p h hh => none p h hh)
  have w : ∃p,∃h∈r p,h∉b p := by
    by_contra! none
    exact second (fun p h hh => none p h hh)
  have only (p q:P) (u v:H) (hu:u∈r p) (hv:v∈r q) (au:u∉a p) (bv:v∉b q) : p=q := by
    by_contra ne
    let y := Function.update (Function.update x q v) p u
    have ok : box r y := by
      intro z
      by_cases zp:z=p
      · subst z; simpa [y] using hu
      by_cases zq:z=q
      · subst z; simpa [y,Ne.symm ne] using hv
      · simpa [y,zp,zq] using hx z
    rcases cover y ok with aa|bb
    · exact au (by simpa [y] using aa p)
    · exact bv (by simpa [y,Ne.symm ne] using bb q)
  obtain ⟨p,u,ur,ua⟩ := v
  obtain ⟨q,v,vr,vb⟩ := w
  obtain rfl := only p q u v ur vr ua vb
  refine Or.inr (Or.inr ⟨p,?_,?_⟩)
  · intro q ne
    constructor
    · intro t tr
      by_contra bad
      exact ne (only q p t v tr vr bad vb)
    · intro t tr
      by_contra bad
      exact ne (only p q u t ur tr ua bad).symm
  · intro t tr
    let y := Function.update x p t
    have ok : box r y := by
      intro q
      by_cases e:q=p
      · subst q; simpa [y] using tr
      · simpa [y,e] using hx q
    exact (cover y ok).imp (fun h=>by simpa [y] using h p) (fun h=>by simpa [y] using h p)

end PEqualNP.Outside.L_meta_9471.RowSplit
