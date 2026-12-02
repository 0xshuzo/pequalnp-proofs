import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_pcx_619

namespace PEqualNP.Outside.L_pcx_620.GapWalk

private def integrate (step : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => integrate step n + step n

theorem realize {W r : ℕ} (q : Fin (r+1) → Fin (W+1)) (hq : StrictMono q)
    (p : Fin r → ℕ) (hp : ∀ i, p i ≤ (q i.succ).val - (q i.castSucc).val) (z : ℤ) :
    ∃ H : ℕ → ℕ → ℤ, H (q 0).val 0 = z ∧
      (∀ i : Fin r, H (q i.succ).val 0 - H (q i.castSucc).val 0 =
        2 * (p i : ℤ) - ((q i.succ).val - (q i.castSucc).val : ℕ)) ∧
      ∀ a b c d : ℕ, Nat.dist a c + Nat.dist b d = 1 →
        |H a b - H c d| = 1 := by
  classical
  let left := fun i : Fin r => (q i.castSucc).val
  let right := fun i : Fin r => (q i.succ).val
  have ordered (i : Fin r) : left i < right i := by
    apply hq
    change i.val < i.val + 1
    omega
  have cap (i : Fin r) : left i + p i ≤ right i := by
    have h := hp i
    change p i ≤ right i - left i at h
    have ho := ordered i
    omega
  have separated (i j : Fin r) (h : i < j) : right i ≤ left j := by
    apply hq.monotone
    change i.val + 1 ≤ j.val
    exact h
  let marked := fun n : ℕ => ∃ i : Fin r, left i ≤ n ∧ n < left i + p i
  let step := fun n : ℕ => if marked n then (1 : ℤ) else -1
  have localMark (i : Fin r) (k : ℕ) (hk : left i + k < right i) :
      marked (left i + k) ↔ k < p i := by
    constructor
    · rintro ⟨j, hlo, hhi⟩
      rcases lt_trichotomy j i with h | h | h
      · have hs := separated j i h
        have hc := cap j
        omega
      · subst j
        omega
      · have hs := separated i j h
        omega
    · intro h
      exact ⟨i, by omega, by omega⟩
  have partialSum (i : Fin r) (k : ℕ) (hk : k ≤ right i - left i) :
      integrate step (left i + k) = integrate step (left i) +
        (2 * (min k (p i) : ℕ) - (k : ℤ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ho := ordered i
      have hprev := ih (by omega)
      have hin := localMark i k (by omega)
      rw [show left i + (k+1) = (left i + k) + 1 by omega, integrate, hprev]
      by_cases hkp : k < p i
      · have hstep : step (left i + k) = 1 := if_pos (hin.mpr hkp)
        rw [hstep, min_eq_left (by omega : k+1 ≤ p i),
          min_eq_left (Nat.le_of_lt hkp)]
        push_cast
        ring
      · have hstep : step (left i + k) = -1 := if_neg (fun hm => hkp (hin.mp hm))
        rw [hstep, min_eq_right (by omega : p i ≤ k+1),
          min_eq_right (by omega : p i ≤ k)]
        push_cast
        ring
  let H := fun x y : ℕ => z + integrate step x - integrate step (q 0).val + (y : ℤ)
  refine ⟨H, by simp [H], ?_, ?_⟩
  · intro i
    have h := partialSum i (right i - left i) (le_refl _)
    have ho := ordered i
    have hcap := hp i
    change p i ≤ right i - left i at hcap
    rw [show left i + (right i - left i) = right i by omega, min_eq_right hcap] at h
    change z + integrate step (right i) - integrate step (q 0).val + 0 -
      (z + integrate step (left i) - integrate step (q 0).val + 0) = _
    rw [h]
    change _ = 2 * (p i : ℤ) - (↑(right i - left i) : ℤ)
    ring
  · intro a b c d hd
    simp only [Nat.dist] at hd
    have cases : (c = a+1 ∧ d = b) ∨ (a = c+1 ∧ d = b) ∨
        (c = a ∧ d = b+1) ∨ (c = a ∧ b = d+1) := by omega
    have unit (n : ℕ) : step n = 1 ∨ step n = -1 := by
      by_cases hm : marked n
      · exact Or.inl (if_pos hm)
      · exact Or.inr (if_neg hm)
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases unit a with h | h <;> simp [H, integrate, h] <;> omega
    · rcases unit c with h | h <;> simp [H, integrate, h] <;> omega
    · simp [H] <;> omega
    · simp [H] <;> omega

end PEqualNP.Outside.L_pcx_620.GapWalk
