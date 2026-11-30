import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
abbrev V := Fin 6 × Fin 5
abbrev Xt := V → Bool
def Eligible (b : Bool) (v : V) (x : Xt) : Prop :=
  if b then x v=true else ∀ j,x (v.1,j)=true → j=v.2

theorem fiveOnRow (heads : Bool → V → Prop)
    (cover : ∀ x : Xt,∃ b v,heads b v ∧ Eligible b v x) :
    ∃ p h,heads false (p,h) ∧ ∀ j,j≠h → heads true (p,j) := by
  classical
  let x : Xt := fun v => decide (¬heads true v)
  obtain ⟨b,⟨p,h⟩,hit,on⟩ := cover x
  cases b with
  | true =>
    have k : x (p,h)=true := on
    simp [x,hit] at k
  | false =>
    refine ⟨p,h,hit,?_⟩
    intro j ne
    by_contra no
    have one : x (p,j)=true := by simp [x,no]
    exact ne ((show ∀ k,x (p,k)=true → k=h from on) j one)


end PEqualNP.Outside.L_meta_9471.BoundedFamilies
