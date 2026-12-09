import Mathlib

namespace PEqualNP.Outside.L_clb_694_aux.BlockGap

/-- The neutral low/high words differ on every coordinate which labels a constrained cell. -/
theorem separates {A B O Z : Type} [DecidableEq Z] (r : A → Finset Z) (c : B → Finset Z)
    (low high : Finset Z) (p : O → Z)
    (zero : ∀ j,low⊆c j) (one : ∀ i,r i⊆high)
    (used : ∀ o,∃ i j,p o∈r i ∧ p o∉c j) :
    ∀ o,p o∈high \ low := by
  intro o
  obtain ⟨i,j,hi,hj⟩ := used o
  exact Finset.mem_sdiff.mpr ⟨one i hi,fun hl => hj (zero j hl)⟩

/-- Each outer surplus block contributes a disjoint copy of all active labels. -/
theorem price {I O Z : Type} [DecidableEq I] [DecidableEq Z] [Fintype O] [DecidableEq O]
    (x y : Finset (I × Z)) (surplus : Finset I) (label : I → O → Z)
    (inj : ∀ i,Function.Injective (label i))
    (ports : ∀ i∈surplus,∀ o, (i,label i o)∈y \ x) :
    surplus.card * Fintype.card O ≤ (y \ x).card := by
  let D := surplus ×ˢ (Finset.univ : Finset O)
  let emb := fun a : I × O => (a.1,label a.1 a.2)
  have incl : ∀ u∈D,emb u∈y \ x := fun u hu => ports u.1 (Finset.mem_product.mp hu).1 u.2
  have one : Function.Injective emb := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have ij : i=j := congrArg Prod.fst eq
    subst j
    have ab : a=b := inj i (congrArg Prod.snd eq)
    cases ab; rfl
  simpa [D] using Finset.card_le_card_of_injOn emb incl one.injOn

/-- A promised input with a single missing coordinate gains at least this much gap under
a rectangular substitution with disjoint banks of local output labels. -/
theorem composeGap {I A B O Z : Type} [DecidableEq I] [DecidableEq Z] [Fintype O] [DecidableEq O]
    (x y : Finset (I × Z)) (surplus : Finset I) (label : I → O → Z)
    (r : I → A → Finset Z) (c : I → B → Finset Z) (low high : I → Finset Z)
    (injective : ∀ i,Function.Injective (label i))
    (zero : ∀ i j,low i⊆c i j) (one : ∀ i a,r i a⊆high i)
    (demanded : ∀ i∈surplus,∀ o,∃ a b,label i o∈r i a ∧ label i o∉c i b)
    (lowReads : ∀ i∈surplus,∀ z,(i,z)∈x ↔ z∈low i)
    (highReads : ∀ i∈surplus,∀ z,(i,z)∈y ↔ z∈high i)
    {g h : Nat} (outer : surplus.card=g+1) (inner : y.card=x.card+h)
    (closest : (x \ y).card=1) : (g+1)*Fintype.card O ≤ h+1 := by
  have bound := price x y surplus label injective (by
    intro i hi o
    have hsep := separates (r i) (c i) (low i) (high i) (label i) (zero i) (one i) (demanded i hi) o
    obtain ⟨hy,hx⟩ := Finset.mem_sdiff.mp hsep
    exact Finset.mem_sdiff.mpr ⟨(highReads i hi _).2 hy,fun mem => hx ((lowReads i hi _).1 mem)⟩)
  rw [outer] at bound
  have l := Finset.card_sdiff_add_card_inter x y
  have t := Finset.card_sdiff_add_card_inter y x
  rw [Finset.inter_comm y x] at t
  omega

end PEqualNP.Outside.L_clb_694_aux.BlockGap
