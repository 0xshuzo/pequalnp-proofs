import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.PanelSelect

variable {R C I : Type}
def Safe (G : R → C → Prop) (A : I → R → Prop) (B : I → C → Prop) : Prop :=
  ∀ (X : R → Prop) (Y : C → Prop),
    (∀ i, (∃ r, X r ∧ A i r) ∨ (∃ c, Y c ∧ B i c)) →
    ∃ r c, X r ∧ Y c ∧ G r c

def Reads (K : R → C → Prop) (A : I → R → Prop) (B : I → C → Prop) : Prop :=
  ∀ r c, K r c → ∀ i, A i r ∨ B i c

theorem rowClause {G K : R → C → Prop} {A : I → R → Prop} {B : I → C → Prop}
    (safe : Safe G A B) (reads : Reads K A B) (r : R) :
    ∃ i, (¬ A i r) ∧ (∀ c, B i c → G r c) ∧ (∀ c, K r c → B i c) := by
  classical
  have neg : ¬ ∀ i, A i r ∨ ∃ c, (¬ G r c) ∧ B i c := by
    intro all
    obtain ⟨u,c,hr,hc,hit⟩ := safe (fun u => u = r) (fun c => ¬ G r c) (by
      intro i
      rcases all i with h|h
      · exact Or.inl ⟨r,rfl,h⟩
      · exact Or.inr h)
    subst u
    exact hc hit
  obtain ⟨i,hi⟩ := not_forall.mp neg
  have left : ¬ A i r := fun h => hi (Or.inl h)
  refine ⟨i,left,?_,fun c hc => (reads r c hc i).resolve_left left⟩
  intro c hc
  by_contra no
  exact hi (Or.inr ⟨c,no,hc⟩)

theorem pureRow {G K : R → C → Prop} {A : I → R → Prop} {B : I → C → Prop}
    (safe : Safe G A B) (reads : Reads K A B) :
    ∃ i, (∀ c, ¬ B i c) ∧ (∀ r c, K r c → A i r) := by
  classical
  have neg : ¬ ∀ i, ∃ c, B i c := by
    intro all
    obtain ⟨_,_,h,_,_⟩ := safe (fun _ => False) (fun _ => True) (by
      intro i
      obtain ⟨c,hc⟩ := all i
      exact Or.inr ⟨c,True.intro,hc⟩)
    exact h
  obtain ⟨i,hi⟩ := not_forall.mp neg
  have empty (c) : ¬ B i c := fun hc => hi ⟨c,hc⟩
  exact ⟨i,empty,fun r c h => (reads r c h i).resolve_right (empty c)⟩

theorem matching [Fintype I] {G K : R → C → Prop} {A : I → R → Prop}
    {B : I → C → Prop} (safe : Safe G A B) (reads : Reads K A B)
    (square : ∀ {r s c d}, r ≠ s → c ≠ d → G r c → G r d → G s c → G s d → False)
    {t : ℕ} (u : Fin t → R) (v : Fin t → C)
    (hu : Function.Injective u) (hv : Function.Injective v) (hits : ∀ j, K (u j) (v j)) :
    t+1 ≤ Fintype.card I := by
  classical
  choose pick _ inside contains using fun j => rowClause safe reads (u j)
  obtain ⟨extra,empty,_⟩ := pureRow safe reads
  have fresh (j) : extra ≠ pick j := by
    intro h
    exact empty (v j) (h ▸ contains j (v j) (hits j))
  have unique : Function.Injective pick := by
    intro j k eq
    by_contra h
    have jv := contains j _ (hits j)
    have kv := contains k _ (hits k)
    exact square (fun e => h (hu e)) (fun e => h (hv e)) (inside j _ jv)
      (inside j _ (eq.symm ▸ kv)) (inside k _ (eq ▸ jv)) (inside k _ kv)
  let f : Option (Fin t) → I := fun z => z.elim extra pick
  have inj : Function.Injective f := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some k => exact False.elim (fresh k he)
    | some j =>
      cases y with
      | none => exact False.elim (fresh j he.symm)
      | some k => exact congrArg some (unique he)
  simpa using Fintype.card_le_of_injective f inj

end PEqualNP.Outside.L_meta_9838.PanelSelect
