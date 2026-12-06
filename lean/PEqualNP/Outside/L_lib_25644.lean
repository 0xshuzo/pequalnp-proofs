import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25644_aux

private def g (a b : ℕ) : Bool :=
  ([(0,1),(0,2),(0,5),(0,7),(0,9),(1,2),(1,3),(1,6),(1,7),(2,5),(3,6),
    (3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(5,8),(5,9),(6,7),(8,9)] : List (ℕ × ℕ)).contains (a,b)

private def z (a b : ℕ) : Bool :=
  ([(2,5),(3,9),(5,8),(6,7)] : List (ℕ × ℕ)).contains (a,b)

private def ok (a b c d : ℕ) : Prop :=
  a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
  g (min a b) (max a b) = true → g (min b c) (max b c) = true →
  g (min c d) (max c d) = true → g (min d a) (max d a) = true →
  ((if z (min a b) (max a b) = true then 1 else 0) + (if z (min b c) (max b c) = true then 1 else 0) +
   (if z (min c d) (max c d) = true then 1 else 0) + (if z (min d a) (max d a) = true then 1 else 0) +
   (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) +
   (if d < a then 1 else 0)) % 2 = 0

private instance okDec (a b c d : ℕ) : Decidable (ok a b c d) := by unfold ok; infer_instance

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem parity : ∀ a b c d : Fin 10, ok a.val b.val c.val d.val := by
  intro a
  fin_cases a <;> decide +kernel

end PEqualNP.Outside.L_lib_25644_aux

theorem PEqualNP.Outside.L_lib_25644 :
    ∃ (n : ℕ) (g : ℕ → ℕ → Bool), n ≤ 10 ∧
  (∃ z : ℕ → ℕ → Bool, ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
    g (min a b) (max a b) = true → g (min b c) (max b c) = true → g (min c d) (max c d) = true → g (min d a) (max d a) = true →
    ((if z (min a b) (max a b) = true then 1 else 0) + (if z (min b c) (max b c) = true then 1 else 0) +
     (if z (min c d) (max c d) = true then 1 else 0) + (if z (min d a) (max d a) = true then 1 else 0) +
     (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) + (if d < a then 1 else 0)) % 2 = 0) ∧
  ¬ (∃ y : ℕ → ℕ → ℤ, ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
    g (min a b) (max a b) = true → g (min b c) (max b c) = true → g (min c d) (max c d) = true → g (min d a) (max d a) = true →
    (if a < b then 2 * y a b + 1 else -(2 * y b a + 1)) + (if b < c then 2 * y b c + 1 else -(2 * y c b + 1)) +
    (if c < d then 2 * y c d + 1 else -(2 * y d c + 1)) + (if d < a then 2 * y d a + 1 else -(2 * y a d + 1)) = 0) := by
  refine ⟨10,L_lib_25644_aux.g,le_rfl,⟨L_lib_25644_aux.z,?_⟩,?_⟩
  · intro a b c d ha hb hc hd
    exact L_lib_25644_aux.parity ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
  · rintro ⟨y,hy⟩
    have q0 := hy 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q1 := hy 0 2 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q2 := hy 0 1 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q3 := hy 0 1 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q4 := hy 0 2 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q5 := hy 0 5 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q6 := hy 0 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q7 := hy 1 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q8 := hy 1 6 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q9 := hy 3 6 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q10 := hy 3 8 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q11 := hy 4 5 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
    -- This cycle combination leaves a multiple of eight plus four.
    have h : 8 * (y 0 1+y 0 2-y 0 7-y 0 9+y 1 3+y 1 6-y 1 7+y 2 5+y 3 6-y 4 6+y 4 7+y 5 9+y 6 7)+20 = 0 := by
      linear_combination 2*q0+2*q1+q2+q3+2*q4+q5+q6+3*q7+3*q8+q9+q10+q11
    omega
