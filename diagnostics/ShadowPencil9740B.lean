import PEqualNP.Defs

namespace PEqualNP.Outside.Pencil9740

abbrev I := Fin 5
abbrev Row := I → Prop
def noneOn : Row := fun _ => False
def allOn : Row := fun _ => True
def spider (p : Prop) (z l : Row) : Prop := ∃ i, l i ∧ (p ∨ z i)

theorem exception (D : Prop → Row → Row → Prop)
    (contains : ∀ p z l, spider p z l → D p z l)
    (someExact : ∀ p z l, (∃ i, z i) → D p z l → spider p z l)
    (more : ∀ p z t l, (∀ i, z i → t i) → D p z l → D p t l) :
    ∀ p z l, D p z l ↔ spider p z l ∨ ((∀ i,l i) ∧ D False noneOn allOn) := by
  classical
  intro p z l
  by_cases hz : ∃ i, z i
  · constructor
    · intro h; exact Or.inl (someExact _ _ _ hz h)
    · rintro (s|⟨hl,_⟩)
      · exact contains _ _ _ s
      · obtain ⟨i,hi⟩ := hz
        exact contains _ _ _ ⟨i,hl i,Or.inr hi⟩
  have ze : z=noneOn := by
    funext i
    apply propext
    exact ⟨fun h => hz ⟨i,h⟩,False.elim⟩
  subst z
  by_cases hl : ∀ i,l i
  · have le : l=allOn := by funext i; apply propext; exact ⟨fun _ => True.intro,fun _ => hl i⟩
    subst l
    by_cases h : p
    · have s : spider p noneOn allOn := ⟨0,True.intro,Or.inl h⟩
      exact ⟨fun _ => Or.inl s, fun _ => contains _ _ _ s⟩
    · have pe : p=False := propext ⟨h,False.elim⟩
      subst p
      exact ⟨fun h => Or.inr ⟨fun _ => True.intro,h⟩,fun h => h.elim (contains _ _ _) (fun a => a.2)⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hl
  constructor
  · intro hd
    let one : Row := fun i => i=j
    have h' : D p one l := more _ _ _ _ (fun i (h:noneOn i) => False.elim h) hd
    obtain ⟨i,li,pi|si⟩ := someExact p one l ⟨j,rfl⟩ h'
    · exact Or.inl ⟨i,li,Or.inl pi⟩
    · have e : i=j := si
      exact (hj (e ▸ li)).elim
  · rintro (s|⟨bad,_⟩)
    · exact contains _ _ _ s
    · exact (hl bad).elim

theorem exceptionSlice (D : Prop → Row → Row → Prop)
    (h : ∀ p z l, D p z l ↔ spider p z l ∨ ((∀ i,l i) ∧ D False noneOn allOn))
    (he : D False noneOn allOn) (p : Prop) (l : Row) :
    D p noneOn l ↔ (∀ i,l i) ∨ (p ∧ ∃ i,l i) := by
  rw [h]
  constructor
  · rintro (⟨i,li,pi|no⟩|⟨hl,_⟩)
    · exact Or.inr ⟨pi,i,li⟩
    · exact False.elim no
    · exact Or.inl hl
  · rintro (hl|⟨hp,i,hi⟩)
    · exact Or.inr ⟨hl,he⟩
    · exact Or.inl ⟨i,hi,Or.inl hp⟩

end PEqualNP.Outside.Pencil9740

namespace PEqualNP.Outside.Shadow9740

variable {P L J : Type}
def shadow (f : (P → Prop) → Prop) (x : P → Prop) : Prop :=
  ∃ p, x p ∧ f (fun i => i=p)

theorem shadowBelow (f : (P → Prop) → Prop)
    (mono : ∀ x y : P → Prop, (∀ i, x i → y i) → f x → f y) (x : P → Prop) :
    shadow f x → f x := by
  rintro ⟨p,hp,h⟩
  refine mono (fun j => j=p) x ?_ h
  rintro j rfl
  exact hp

theorem replace (R : P → L → Prop) (F : J → (P → Prop) → Prop)
    (D : (J → Prop) → (L → Prop) → Prop)
    (frontMono : ∀ j (x y : P → Prop), (∀ i, x i → y i) → F j x → F j y)
    (decoder : ∀ (b c : J → Prop) l, (∀ j,b j → c j) → D b l → D c l)
    (h : ∀ x l, D (fun j => F j x) l ↔ ∃ p k, R p k ∧ x p ∧ l k)
    (x : P → Prop) (l : L → Prop) :
    D (fun j => shadow (F j) x) l ↔ ∃ p k, R p k ∧ x p ∧ l k := by
  constructor
  · intro hd
    apply (h _ _).mp
    exact decoder _ _ _ (fun j => shadowBelow (F j) (frontMono j) x) hd
  · rintro ⟨p,k,edge,hp,hk⟩
    let one : P → Prop := fun i => i=p
    have single : D (fun j => F j one) l :=
      (h one l).mpr ⟨p,k,edge,rfl,hk⟩
    exact decoder (fun j => F j one) (fun j => shadow (F j) x) l
      (fun j hj => ⟨p,hp,hj⟩) single

end PEqualNP.Outside.Shadow9740
