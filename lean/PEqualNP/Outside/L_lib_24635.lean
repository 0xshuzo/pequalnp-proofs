import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Tauto

theorem PEqualNP.Outside.L_lib_24635 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  ∃ adj' : Fin n → Fin n → Bool,
    (∀ u v, adj' u v = adj' v u) ∧ (∀ u v, adj' u v = true → adj u v = true) ∧
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj' u v = true → c u ≠ c v) ∧
    (∀ a b, adj' a b = true → ∃ c : Fin n → Fin 3,
       ∀ u v, adj' u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v)) := by
  classical
  intro n adj hsym _ hnocolor
  let edges (f : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => f p.1 p.2 = true
  let admissible (f : Fin n → Fin n → Bool) : Prop :=
    (∀ u v, f u v = f v u) ∧ (∀ u v, f u v = true → adj u v = true) ∧
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, f u v = true → c u ≠ c v)
  let attainable (k : ℕ) : Prop :=
    ∃ f, admissible f ∧ (edges f).card = k
  have hexists : ∃ k, attainable k :=
    ⟨(edges adj).card, adj, ⟨hsym, fun _ _ h => h, hnocolor⟩, rfl⟩
  obtain ⟨minimal, ⟨hminSym, hminSub, hminNo⟩, hminCard⟩ := Nat.find_spec hexists
  refine ⟨minimal, hminSym, hminSub, hminNo, ?_⟩
  intro a b hab
  let deleted : Fin n → Fin n → Bool := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then false else minimal u v
  have hdeletedEdge (u v : Fin n) (hf : ¬ (u = a ∧ v = b))
      (hr : ¬ (u = b ∧ v = a)) : deleted u v = minimal u v := by
    have hkeep : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := fun h => h.elim hf hr
    simp only [deleted, ite_eq_right hkeep]
  have hdeletedColor : ∃ c : Fin n → Fin 3,
      ∀ u v, deleted u v = true → c u ≠ c v := by
    by_contra hnocolorDeleted
    have hdeletedSym (u v : Fin n) : deleted u v = deleted v u := by
      have hswap : ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) ↔
          ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by tauto
      simp only [deleted, hswap, hminSym u v]
    have hdeletedSub (u v : Fin n) (h : deleted u v = true) : minimal u v = true := by
      by_cases hremoved : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · simp only [deleted, ite_eq_left hremoved, Bool.false_eq_true] at h
      · simpa only [deleted, ite_eq_right hremoved] using h
    have hsubset : edges deleted ⊆ edges minimal := by
      intro p hp
      have he : deleted p.1 p.2 = true := by simpa [edges] using hp
      simpa [edges] using hdeletedSub p.1 p.2 he
    have hproper : edges deleted ⊂ edges minimal := by
      apply (Finset.ssubset_iff_of_subset hsubset).mpr
      refine ⟨(a, b), ?_, ?_⟩
      · simpa [edges] using hab
      · simp [edges, deleted]
    have hlt : (edges deleted).card < Nat.find hexists := by
      simpa only [hminCard] using Finset.card_lt_card hproper
    exact Nat.find_min hexists hlt
      ⟨deleted, ⟨hdeletedSym, fun u v h => hminSub u v (hdeletedSub u v h),
        hnocolorDeleted⟩, rfl⟩
  obtain ⟨c, hc⟩ := hdeletedColor
  exact ⟨c, fun u v he hf hr => hc u v ((hdeletedEdge u v hf hr).trans he)⟩
