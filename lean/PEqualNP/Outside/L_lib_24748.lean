import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24748 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (b b' : Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = true → b x ≠ b y) →
    (∀ x y, adj x y = true → b' x ≠ b' y) →
    Relation.ReflTransGen (fun x y : Fin n => adj x y = true) u v →
    (b u = b' u ↔ b v = b' v)
  ) := by
  intro n adj b b' u v hb hb' h
  induction h with
  | refl => exact Iff.rfl
  | @tail x w hrest hstep ih =>
    refine ih.trans ?_
    have h1 : b x ≠ b w := hb x w hstep
    have h2 : b' x ≠ b' w := hb' x w hstep
    revert h1 h2
    cases hx : b x <;> cases hx' : b' x <;> cases hw : b w <;> cases hw' : b' w <;> simp_all
