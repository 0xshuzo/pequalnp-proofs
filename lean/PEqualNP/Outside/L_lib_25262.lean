import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25262 :
    (∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n), a ≠ b →
  (Finset.univ.filter fun c : Fin n → Fin k =>
      ∀ x y, (∃ u v : Fin n, (if u = b then a else u) = x ∧ (if v = b then a else v) = y ∧ adj u v = true) → c x ≠ c y).card =
  k * (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = c b).card) := by
  intro n k adj a b hab
  have hfb : ∀ u : Fin n, (if u = b then a else u) ≠ b := by
    intro u; split_ifs with h
    · exact hab
    · exact h
  have hM : ∀ c : Fin n → Fin k,
      (∀ x y, (∃ u v : Fin n, (if u = b then a else u) = x ∧ (if v = b then a else v) = y ∧
        adj u v = true) → c x ≠ c y) ↔
      (∀ u v, adj u v = true → c (if u = b then a else u) ≠ c (if v = b then a else v)) := by
    intro c
    constructor
    · intro h u v huv; exact h _ _ ⟨u, v, rfl, rfl, huv⟩
    · rintro h x y ⟨u, v, rfl, rfl, huv⟩; exact h u v huv
  have hd : ∀ d : Fin n → Fin k, d a = d b → ∀ u, d (if u = b then a else u) = d u := by
    intro d hdab u
    split_ifs with h
    · rw [h, hdab]
    · rfl
  rw [show k * (Finset.univ.filter fun c : Fin n → Fin k =>
        (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = c b).card =
      ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.filter fun c : Fin n → Fin k =>
        (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = c b)).card by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_nbij' (fun c => (c b, fun u => c (if u = b then a else u)))
    (fun p => Function.update p.2 b p.1) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
      Finset.coe_univ, Set.mem_prod, Set.mem_univ] at hc ⊢
    refine ⟨(hM c).1 hc, ?_⟩
    simp [hab]
  · rintro ⟨x, d⟩ hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
      Finset.coe_univ, Set.mem_prod, Set.mem_univ] at hp ⊢
    obtain ⟨hprop, hdab⟩ := hp
    refine (hM _).2 fun u v huv => ?_
    rw [Function.update_of_ne (hfb u), Function.update_of_ne (hfb v), hd d hdab u, hd d hdab v]
    exact hprop u v huv
  · intro c _
    funext u
    by_cases h : u = b
    · subst h; simp
    · simp only [Function.update_of_ne h, h, ite_false]
  · rintro ⟨x, d⟩ hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
      Finset.coe_univ, Set.mem_prod, Set.mem_univ] at hp
    obtain ⟨-, hdab⟩ := hp
    refine Prod.ext ?_ ?_
    · simp
    · funext u
      show Function.update d b x (if u = b then a else u) = d u
      rw [Function.update_of_ne (hfb u), hd d hdab u]
