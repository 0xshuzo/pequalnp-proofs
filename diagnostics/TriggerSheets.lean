import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9809.TriggerSheets

variable {V W : Type} [DecidableEq V] [Preorder W]
abbrev X (V : Type) := Finset V
def rising (h : X V → Prop) := ∀ ⦃x y⦄, x⊆y → h x → h y
def graded (bank : X V → W) (h : X V → Prop) :=
  ∀ ⦃x y⦄, x⊆y → (h x ↔ h y) → bank x ≤ bank y
def upperDeck (E T : Set (X V)) (x : X V) := x∈E ∨ ∃ e∈E, ∃ t∈T, x=e∪t
def lowerDeck (N K : Set (X V)) (x : X V) := x∈N ∨ ∃ n∈N, ∃ k∈K, x=n∩k

theorem coversPositive (f h : X V → Prop) (b : X V → W) (E T : Set (X V))
    (mf : rising f) (mh : rising h) (mb : graded b h)
    (pos : ∀ x, f x → ∃ e∈E, e⊆x ∧ f e)
    (on_ : ∀ x, h x → ∃ t∈T, t⊆x ∧ h t)
    (x : X V) (yes : f x) : ∃ y, upperDeck E T y ∧ f y ∧ b y ≤ b x := by
  classical
  obtain ⟨e,he,ex,fe⟩ := pos x yes
  by_cases eq : h e ↔ h x
  · exact ⟨e,Or.inl he,fe,mb ex eq⟩
  · have hx : h x := by by_contra no; exact eq ⟨mh ex,fun v => (no v).elim⟩
    obtain ⟨t,ht,tx,hit⟩ := on_ x hx
    have u := Finset.union_subset ex tx
    refine ⟨e∪t,Or.inr ⟨e,he,t,ht,rfl⟩,mf Finset.subset_union_left fe,mb u ?_⟩
    exact ⟨fun _ => hx,fun _ => mh Finset.subset_union_right hit⟩

theorem coversNegative (f h : X V → Prop) (b : X V → W) (N K : Set (X V))
    (mf : rising f) (mh : rising h) (mb : graded b h)
    (neg : ∀ x, ¬f x → ∃ n∈N, x⊆n ∧ ¬f n)
    (off_ : ∀ x, ¬h x → ∃ k∈K, x⊆k ∧ ¬h k)
    (x : X V) (no : ¬f x) : ∃ y, lowerDeck N K y ∧ ¬f y ∧ b x ≤ b y := by
  classical
  obtain ⟨n,hn,xn,fn⟩ := neg x no
  by_cases eq : h x ↔ h n
  · exact ⟨n,Or.inl hn,fn,mb xn eq⟩
  · have hx : ¬h x := fun yes => eq ⟨mh xn,fun _ => yes⟩
    obtain ⟨k,hk,xk,clear⟩ := off_ x hx
    refine ⟨n∩k,Or.inr ⟨n,hn,k,hk,rfl⟩,fun v => fn (mf Finset.inter_subset_left v),
      mb (Finset.subset_inter xn xk) ?_⟩
    exact ⟨fun v => (hx v).elim,fun v => (clear (mh Finset.inter_subset_right v)).elim⟩

end PEqualNP.Outside.L_meta_9809.TriggerSheets
