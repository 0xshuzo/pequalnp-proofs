import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_24571 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    adj u v = true → c u = c v →
    Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ c p ≠ c q) u v →
    ¬ ∃ b : Fin n → Bool, ∀ x y, adj x y = true → b x ≠ b y
  ) := by
  intro n adj c u v _ _ huv hc hpath ⟨b, hb⟩
  have hstep : ∀ {p q : Fin n}, adj p q = true → c p ≠ c q → ((b p = c p) ↔ (b q = c q)) := by
    intro p q hpq hcpq
    have hbpq : b p ≠ b q := hb p q hpq
    cases hbp : b p <;> cases hbq : b q <;> cases hcp : c p <;> cases hcq : c q <;> simp_all
  have hind : ∀ {w : Fin n},
      Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ c p ≠ c q) u w →
      ((b u = c u) ↔ (b w = c w)) := by
    intro w hw
    induction hw with
    | refl => exact Iff.rfl
    | tail _ hstep' ih => exact ih.trans (hstep hstep'.1 hstep'.2)
  have hiff := hind hpath
  have hbuv : b u ≠ b v := hb u v huv
  cases hbu : b u <;> cases hbv : b v <;> cases hcu : c u <;> cases hcv : c v <;> simp_all
