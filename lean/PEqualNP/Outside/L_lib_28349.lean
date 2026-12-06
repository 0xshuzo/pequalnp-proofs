import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28349

def graph : List (List ℕ) :=
  [[5, 6, 7, 8], [2, 9], [3, 10], [11, 12, 13], [14, 15, 16],
   [1, 2, 6, 7, 8], [1, 2, 7, 8], [1, 2, 8], [1, 2], [2, 3], [3, 4],
   [0, 4, 12, 13], [0, 4, 13], [0, 4], [0, 1, 15, 16], [0, 1, 16], [0, 1]]

def mask (a b c d e : Bool) : ℕ → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ + 5 => true

theorem mask_of (f : ℕ → Bool) (v : ℕ) (h : f v = true) :
    mask (f 0) (f 1) (f 2) (f 3) (f 4) v = true := by
  match v with
  | 0 | 1 | 2 | 3 | 4 => exact h
  | _ + 5 => rfl

def survives (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => ok v
  | n + 1, v => ok v && (graph.getD v []).any (survives ok n)

theorem walk_survives (ok : ℕ → Bool) (w : ℕ → ℕ)
    (valid : ∀ i, ok (w i) = true)
    (step : ∀ i, w (i+1) ∈ graph.getD (w i) []) (n i : ℕ) :
    survives ok n (w i) = true := by
  induction n generalizing i with
  | zero => exact valid i
  | succ n ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨valid i, List.any_eq_true.mpr ⟨_, step i, ih (i+1)⟩⟩

theorem obstruction : ∀ a b c d e : Bool,
    ¬ (survives (mask a b c d e) 17 11 = true ∧
       survives (mask (!a) (!b) (!c) (!d) (!e)) 17 15 = true) := by
  decide +kernel

end PEqualNP.Outside.L_lib_28349

open PEqualNP.Outside.L_lib_28349

theorem PEqualNP.Outside.L_lib_28349 : (let N : List (List ℕ) := [[5, 6, 7, 8], [2, 9], [3, 10], [11, 12, 13], [14, 15, 16], [1, 2, 6, 7, 8], [1, 2, 7, 8], [1, 2, 8], [1, 2], [2, 3], [3, 4], [0, 4, 12, 13], [0, 4, 13], [0, 4], [0, 1, 15, 16], [0, 1, 16], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp, hq, step, disj⟩
  classical
  let f := fun v => decide (∃ i, p i = v)
  have left := walk_survives _ p
    (fun i => mask_of f (p i) (decide_eq_true ⟨i, rfl⟩))
    (fun i => (step i).1) 17 0
  have absent (j : ℕ) : ¬ ∃ i, p i = q j := fun ⟨i, h⟩ => disj i j h
  have right := walk_survives _ q
    (fun j => mask_of (fun v => !f v) (q j) (by simp [f, absent j]))
    (fun i => (step i).2) 17 0
  rw [hp] at left
  rw [hq] at right
  exact obstruction _ _ _ _ _ ⟨left, right⟩
