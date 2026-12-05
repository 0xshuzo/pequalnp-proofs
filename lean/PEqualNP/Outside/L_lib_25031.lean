import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25031

def sw (A B k : Fin 3) : Fin 3 := if k = A then B else if k = B then A else k

lemma sw_inj : ∀ A B k l : Fin 3, A ≠ B → sw A B k = sw A B l → k = l := by
  unfold sw; decide

lemma sw_ne : ∀ A B k l : Fin 3, (k = A ∨ k = B) → ¬ (l = A ∨ l = B) → sw A B k ≠ l := by
  unfold sw; decide

lemma sw_A : ∀ A B : Fin 3, sw A B A = B := by
  unfold sw; decide

theorem main : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (a b : Fin n),
    (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → c u ≠ c v) → c a ≠ c b →
    ¬ Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a b →
    ∃ c' : Fin n → Fin 3, (∀ u v, adj u v = true → c' u ≠ c' v) ∧ c' a = c' b ∧ c' b = c b ∧
      ∀ x, c x ≠ c a → c x ≠ c b → c' x = c x
  ) := by
  classical
  intro n adj c a b hsym hprop hab hnot
  have hcol : ∀ x, Relation.ReflTransGen
      (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a x →
      c x = c a ∨ c x = c b := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ hst _ => exact hst.2
  refine ⟨fun x => if Relation.ReflTransGen
      (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a x
    then sw (c a) (c b) (c x) else c x, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    beta_reduce
    by_cases hu : Relation.ReflTransGen
        (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a u <;>
      by_cases hv : Relation.ReflTransGen
        (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a v
    · rw [if_pos hu, if_pos hv]
      exact fun h => hprop u v huv (sw_inj _ _ _ _ hab h)
    · rw [if_pos hu, if_neg hv]
      have hv' : ¬ (c v = c a ∨ c v = c b) := fun h => hv (Relation.ReflTransGen.tail hu ⟨huv, h⟩)
      exact sw_ne _ _ _ _ (hcol u hu) hv'
    · rw [if_neg hu, if_pos hv]
      have hu' : ¬ (c u = c a ∨ c u = c b) := fun h =>
        hu (Relation.ReflTransGen.tail hv ⟨by rw [hsym]; exact huv, h⟩)
      exact fun h => sw_ne _ _ _ _ (hcol v hv) hu' h.symm
    · rw [if_neg hu, if_neg hv]
      exact hprop u v huv
  · beta_reduce
    rw [if_pos Relation.ReflTransGen.refl, if_neg hnot, sw_A]
  · beta_reduce
    rw [if_neg hnot]
  · intro x h1 h2
    beta_reduce
    by_cases hx : Relation.ReflTransGen
        (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a x
    · exfalso
      rcases hcol x hx with h | h
      · exact h1 h
      · exact h2 h
    · rw [if_neg hx]

end PEqualNP.Outside.L_lib_25031

theorem PEqualNP.Outside.L_lib_25031 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (a b : Fin n),
    (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → c u ≠ c v) → c a ≠ c b →
    ¬ Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a b →
    ∃ c' : Fin n → Fin 3, (∀ u v, adj u v = true → c' u ≠ c' v) ∧ c' a = c' b ∧ c' b = c b ∧
      ∀ x, c x ≠ c a → c x ≠ c b → c' x = c x
  ) :=
  PEqualNP.Outside.L_lib_25031.main
