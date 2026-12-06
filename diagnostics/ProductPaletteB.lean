import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_465_aux.ProductPalette

/-- Colour one independent family of mutually disjoint blocks in each coordinate. -/
theorem colour {V I : Type*} {p c k : ℕ} (nonempty : 0<c)
    (E : V→V→Prop) (inside : I→V→Prop) (cls : I→Fin p)
    (apart : ∀i j, cls i=cls j → ∀a,inside i a → inside j a → i=j)
    (covered : ∀a b,E a b → ∃i,inside i a ∧ inside i b)
    (localPaint : ∀i,∃f : V→Fin c,∀a b,inside i a → inside i b → E a b → f a≠f b)
    (budget : c^p≤k) : ∃g : V→Fin k,∀a b,E a b → g a≠g b := by
  classical
  choose f good using localPaint
  let rail (a : V) (t : Fin p) : Fin c :=
    if h:∃i,cls i=t ∧ inside i a then f h.choose a else ⟨0,nonempty⟩
  have rail_hit (i : I) (a : V) (ia : inside i a) : rail a (cls i)=f i a := by
    have ex : ∃j,cls j=cls i ∧ inside j a:=⟨i,rfl,ia⟩
    simp only [rail, dif_pos ex]
    rw [apart ex.choose i ex.choose_spec.1 a ex.choose_spec.2 ia]
  let enc : (Fin p→Fin c) ≃ Fin (c^p) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun a=>(enc (rail a)).castLE budget,?_⟩
  intro a b e same
  obtain ⟨i,ia,ib⟩:=covered a b e
  have eq : enc (rail a)=enc (rail b) := Fin.ext (congrArg (fun z : Fin k => z.val) same)
  have co := congrFun (enc.injective eq) (cls i)
  rw [rail_hit i a ia,rail_hit i b ib] at co
  exact good i a b ia ib e co

/-- Replacing the edges of an active block preserves all the individual colour promises
provided each other block meets it in at most one vertex. -/
theorem preserve {V I : Type*} {c : ℕ} (B : I→V→Prop) (t : I)
    (apart : ∀i,i≠t → ∀a b,B i a → B i b → B t a → B t b → a=b)
    (old new : V→V→Prop) (loopless : ∀a,¬new a a)
    (change : ∀a b,new a b → old a b ∨ B t a ∧ B t b)
    (oldPaint : ∀i,∃f : V→Fin c,∀a b,B i a → B i b → old a b → f a≠f b)
    (fresh : ∃f : V→Fin c,∀a b,B t a → B t b → new a b → f a≠f b) :
    ∀i,∃f : V→Fin c,∀a b,B i a → B i b → new a b → f a≠f b := by
  intro i
  by_cases eq : i=t
  · exact eq ▸ fresh
  obtain ⟨f,good⟩:=oldPaint i
  refine ⟨f,?_⟩
  intro a b ia ib edge
  rcases change a b edge with was|⟨ta,tb⟩
  · exact good a b ia ib was
  · have same:=apart i eq a b ia ib ta tb
    subst b
    exact False.elim (loopless a edge)

end PEqualNP.Outside.L_clb_465_aux.ProductPalette
