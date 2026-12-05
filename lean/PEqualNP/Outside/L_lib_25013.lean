import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25013

def sw (A j x : Fin 3) : Fin 3 := if x = A then j else if x = j then A else x

theorem sw_inj : ∀ A j x y : Fin 3, sw A j x = sw A j y → x = y := by decide

theorem sw_fix : ∀ A j x y : Fin 3, y ≠ A → y ≠ j → sw A j x = y → x = y := by decide

theorem sw_A : ∀ A j : Fin 3, sw A j A = j := by decide

theorem key (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c : Fin n → Fin 3) (j : Fin 3)
    (hs : ∀ u v, adj u v = adj v u)
    (hno : ¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v)
    (hc : ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v)
    (hj : j ≠ c a) (S : Fin n → Prop) (hSa : S a)
    (hstep : ∀ u v, S u → adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) →
      (c v = c a ∨ c v = j) → S v) : S b := by
  have hcab : c a = c b := by
    by_contra hne
    apply hno
    refine ⟨c, ?_⟩
    intro u v huv
    by_cases h1 : u = a ∧ v = b
    · rw [h1.1, h1.2]
      exact hne
    · by_cases h2 : u = b ∧ v = a
      · rw [h2.1, h2.2]
        exact fun e => hne e.symm
      · exact hc u v huv h1 h2
  by_contra hSb
  apply hno
  classical
  refine ⟨fun u => if S u then sw (c a) j (c u) else c u, ?_⟩
  intro u v huv
  dsimp only
  by_cases h1 : u = a ∧ v = b
  · rw [h1.1, h1.2, if_pos hSa, if_neg hSb, sw_A, ← hcab]
    exact hj
  · by_cases h2 : u = b ∧ v = a
    · rw [h2.1, h2.2, if_pos hSa, if_neg hSb, sw_A, ← hcab]
      exact fun e => hj e.symm
    · have hne := hc u v huv h1 h2
      by_cases hu : S u
      · by_cases hv : S v
        · rw [if_pos hu, if_pos hv]
          exact fun e => hne (sw_inj _ _ _ _ e)
        · rw [if_pos hu, if_neg hv]
          have hv1 : c v ≠ c a := fun e => hv (hstep u v hu huv h1 h2 (Or.inl e))
          have hv2 : c v ≠ j := fun e => hv (hstep u v hu huv h1 h2 (Or.inr e))
          exact fun e => hne (sw_fix _ _ _ _ hv1 hv2 e)
      · by_cases hv : S v
        · rw [if_neg hu, if_pos hv]
          have hvu : adj v u = true := by
            rw [hs v u]
            exact huv
          have g1 : ¬ (v = a ∧ u = b) := fun h => h2 ⟨h.2, h.1⟩
          have g2 : ¬ (v = b ∧ u = a) := fun h => h1 ⟨h.2, h.1⟩
          have hu1 : c u ≠ c a := fun e => hu (hstep v u hv hvu g1 g2 (Or.inl e))
          have hu2 : c u ≠ j := fun e => hu (hstep v u hv hvu g1 g2 (Or.inr e))
          exact fun e => hne (sw_fix _ _ _ _ hu1 hu2 e.symm).symm
        · rw [if_neg hu, if_neg hv]
          exact hne

end PEqualNP.Outside.L_lib_25013

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25013 in
theorem PEqualNP.Outside.L_lib_25013 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c : Fin n → Fin 3) (j : Fin 3),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  adj a b = true →
  (∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
  j ≠ c a →
  Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ ¬ (p = a ∧ q = b) ∧ ¬ (p = b ∧ q = a) ∧
      (c q = c a ∨ c q = j)) a b) := by
  intro n adj a b c j hs hl hno hab hc hj
  refine key n adj a b c j hs hno hc hj (Relation.ReflTransGen _ a) ?_ ?_
  · exact Relation.ReflTransGen.refl
  · intro u v hu h1 h2 h3 h4
    exact Relation.ReflTransGen.tail hu ⟨h1, h2, h3, h4⟩
