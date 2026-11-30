import PEqualNP.Defs
namespace GateBankObservation
open Finset
variable {A W Z : Type} [DecidableEq A] [SemilatticeSup W] [OrderBot W]
/-- A local collision test suffices globally when joining input sets joins their observations. -/
theorem chain (v : Finset A → W) (f : Finset A → Z)
    (joins : ∀ a b, v (a∪b) = v a ⊔ v b)
    (one : ∀ s i, v (insert i s) = v s → f (insert i s) = f s) :
    ∀ a d : Finset A, v (a∪d)=v a → f (a∪d)=f a := by
  have mono : Monotone v := by
    intro s t sub
    have eq : s∪t=t := Finset.union_eq_right.mpr sub
    have h := joins s t
    rw [eq] at h
    calc
      v s ≤ v s ⊔ v t := le_sup_left
      _ = v t := h.symm
  intro a d
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d fresh ih =>
    intro e
    have shape : a∪insert i d=insert i (a∪d) := by
      ext j
      simp only [Finset.mem_union,Finset.mem_insert]
      tauto
    rw [shape] at e ⊢
    have lo : v a ≤ v (a∪d) := mono (Finset.subset_union_left)
    have hi : v (a∪d) ≤ v (insert i (a∪d)) := mono (Finset.subset_insert _ _)
    have m : v (a∪d)=v a := le_antisymm (e ▸ hi) lo
    exact (one _ _ (e.trans m.symm)).trans (ih m)
theorem local_exact (v : Finset A → W) (f : Finset A → Z)
    (joins : ∀ a b, v (a∪b) = v a ⊔ v b) :
    (∀ s t, v s=v t → f s=f t) ↔
      (∀ s i, v (insert i s) = v s → f (insert i s)=f s) := by
  constructor
  · intro h s i eq
    exact h _ _ eq
  · intro one s t e
    have es : v (s∪t)=v s := by rw [joins,e,sup_idem]
    have et : v (t∪s)=v t := by rw [joins,e,sup_idem]
    have hs := chain v f joins one s t es
    have ht := chain v f joins one t s et
    rw [Finset.union_comm t s] at ht
    exact hs.symm.trans ht
def bank (keep : Finset A) (pairs : Finset (A × A)) (s : Finset A) :=
  (s ∩ keep, pairs.filter fun p => p.1∈s ∨ p.2∈s)
theorem bank_joins (k : Finset A) (b : Finset (A×A)) (s t : Finset A) :
    bank k b (s∪t) = bank k b s ⊔ bank k b t := by
  apply Prod.ext
  · change (s∪t)∩k=(s∩k)∪(t∩k)
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    tauto
  · change (b.filter _) = (b.filter _) ∪ (b.filter _)
    ext p
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
theorem saturated (k : Finset A) (b : Finset (A×A)) (s : Finset A) (v : A)
    (out : v∉k) (sat : ∀ e∈b, v=e.1 ∨ v=e.2 → e.1∈s ∨ e.2∈s) :
    bank k b (insert v s) = bank k b s := by
  apply Prod.ext
  · change (insert v s)∩k=s∩k
    ext i
    simp only [Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨hv,hk⟩
      rcases hv with rfl|hs
      · exact (out hk).elim
      · exact ⟨hs,hk⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  · change b.filter _ = b.filter _
    ext e
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨he,h⟩
      refine ⟨he,?_⟩
      rcases h with (h|h)|(h|h)
      · exact sat e he (Or.inl h.symm)
      · exact Or.inl h
      · exact sat e he (Or.inr h.symm)
      · exact Or.inr h
    · rintro ⟨he,h|h⟩
      · exact ⟨he,Or.inl (Or.inr h)⟩
      · exact ⟨he,Or.inr (Or.inr h)⟩
theorem necessary (k : Finset A) (b : Finset (A×A)) (decode : Finset A × Finset (A×A) → Z)
    (s : Finset A) (v : A) (diff : decode (bank k b (insert v s)) ≠ decode (bank k b s))
    (sat : ∀ e∈b, v=e.1 ∨ v=e.2 → e.1∈s ∨ e.2∈s) : v∈k := by
  by_contra out
  exact diff (congrArg decode (saturated k b s v out sat))
end GateBankObservation
