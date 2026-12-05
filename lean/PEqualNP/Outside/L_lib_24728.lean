import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24728_aux

def G (j s : ℕ) : Fin (2 * j + 4) → Fin (2 * j + 4) → Bool := fun u v =>
  if u.val ≠ v.val ∧ (u.val = 2 * j + 3 ∨ v.val = 2 * j + 3 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = 2 * j + 3) ∨ (v.val = 0 ∧ u.val + 1 = 2 * j + 3) ∨
      (u.val = 0 ∧ v.val % 2 = 1 ∧ 3 ≤ v.val ∧ v.val ≤ 2 * s + 1) ∨
      (v.val = 0 ∧ u.val % 2 = 1 ∧ 3 ≤ u.val ∧ u.val ≤ 2 * s + 1)) then true else false

def P (j s : ℕ) : Fin (2 * j + 4) → Fin (2 * j + 4) → Bool := fun u v =>
  if G j s u v = true ∨ (u.val = 2 * s + 3 ∧ v.val = 2 * s + 1) ∨ (u.val = 2 * s + 1 ∧ v.val = 2 * s + 3)
  then true else false

def D (j : ℕ) (i : ℕ) : Fin (2 * j + 4) → Fin (2 * j + 4) → Bool :=
  if i % 2 = 0 then G j (j - i / 2) else P j (j - (i + 1) / 2)

theorem G_iff (j s : ℕ) (u v : Fin (2 * j + 4)) : G j s u v = true ↔
    (u.val ≠ v.val ∧ (u.val = 2 * j + 3 ∨ v.val = 2 * j + 3 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = 2 * j + 3) ∨ (v.val = 0 ∧ u.val + 1 = 2 * j + 3) ∨
      (u.val = 0 ∧ v.val % 2 = 1 ∧ 3 ≤ v.val ∧ v.val ≤ 2 * s + 1) ∨
      (v.val = 0 ∧ u.val % 2 = 1 ∧ 3 ≤ u.val ∧ u.val ≤ 2 * s + 1))) := by
  unfold G
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨(fun h1 => absurd h1 (by simp)), fun h1 => absurd h1 h⟩

theorem P_iff (j s : ℕ) (u v : Fin (2 * j + 4)) : P j s u v = true ↔
    (G j s u v = true ∨ (u.val = 2 * s + 3 ∧ v.val = 2 * s + 1) ∨ (u.val = 2 * s + 1 ∧ v.val = 2 * s + 3)) := by
  unfold P
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨(fun h1 => absurd h1 (by simp)), fun h1 => absurd h1 h⟩

theorem G_zero (j : ℕ) : G j 0 = fun u v =>
    if u ≠ v ∧ (u.val = 2 * j + 3 ∨ v.val = 2 * j + 3 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = 2 * j + 3) ∨ (v.val = 0 ∧ u.val + 1 = 2 * j + 3)) then true else false := by
  funext u v
  rw [Bool.eq_iff_iff, G_iff]
  split_ifs with h
  · simp only [ne_eq, Fin.ext_iff] at h
    simp only [iff_true]
    omega
  · simp only [ne_eq, Fin.ext_iff] at h
    simp only [iff_false, Bool.false_eq_true]
    omega

theorem G_succ (j s : ℕ) (hs : 2 * s + 3 < 2 * j + 4) : G j (s + 1) = fun u v =>
    if (u = ⟨0, by omega⟩ ∧ v = ⟨2 * s + 3, hs⟩) ∨ (u = ⟨2 * s + 3, hs⟩ ∧ v = ⟨0, by omega⟩) then true
    else G j s u v := by
  funext u v
  rw [Bool.eq_iff_iff, G_iff]
  split_ifs with h
  · simp only [Fin.ext_iff] at h
    simp only [iff_true]
    omega
  · simp only [Fin.ext_iff] at h
    rw [G_iff]
    omega

theorem P_eq (j s : ℕ) (hs : 2 * s + 3 < 2 * j + 4) : P j s = fun u v =>
    if (u = ⟨2 * s + 3, hs⟩ ∧ v = ⟨2 * s + 1, by omega⟩) ∨ (u = ⟨2 * s + 1, by omega⟩ ∧ v = ⟨2 * s + 3, hs⟩)
    then true else G j s u v := by
  funext u v
  rw [Bool.eq_iff_iff, P_iff]
  split_ifs with h
  · simp only [Fin.ext_iff] at h
    simp only [iff_true]
    omega
  · simp only [Fin.ext_iff] at h
    constructor
    · rintro (h1 | h1 | h1)
      · exact h1
      · exact absurd (Or.inl h1) h
      · exact absurd (Or.inr h1) h
    · intro h1
      exact Or.inl h1

theorem k4_of (j : ℕ) (g : Fin (2 * j + 4) → Fin (2 * j + 4) → Bool) (a b c d : Fin (2 * j + 4))
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val) (hbc : b.val ≠ c.val)
    (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val)
    (gab : g a b = true) (gac : g a c = true) (gad : g a d = true) (gbc : g b c = true)
    (gbd : g b d = true) (gcd : g c d = true)
    (gba : g b a = true) (gca : g c a = true) (gda : g d a = true) (gcb : g c b = true)
    (gdb : g d b = true) (gdc : g d c = true) :
    ∃ f : Fin 4 → Fin (2 * j + 4), Function.Injective f ∧ ∀ x y, x ≠ y → g (f x) (f y) = true := by
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff]
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_24728_aux

open PEqualNP.Outside.L_lib_24728_aux in
theorem PEqualNP.Outside.L_lib_24728 :
∀ j : ℕ,
  let W : Fin (2 * j + 4) → Fin (2 * j + 4) → Bool := fun u v =>
    if u ≠ v ∧ (u.val = 2 * j + 3 ∨ v.val = 2 * j + 3 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = 2 * j + 3) ∨ (v.val = 0 ∧ u.val + 1 = 2 * j + 3)) then true else false
  ∃ D : ℕ → Fin (2 * j + 4) → Fin (2 * j + 4) → Bool,
    D (2 * j) = W ∧
    ∀ i, i < 2 * j + 1 →
      ((∃ f : Fin 4 → Fin (2 * j + 4), Function.Injective f ∧ ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
      (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin (2 * j + 4), D i a b = false ∧ D i b c = false ∧ D i a c = true ∧
        D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
        D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v))) := by
  intro j W
  refine ⟨D j, ?_, ?_⟩
  · have h1 : D j (2 * j) = G j 0 := by
      unfold D
      rw [if_pos (by omega)]
      congr 1
      omega
    rw [h1, G_zero]
  · intro i hi
    rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · left
        have h0 : D j (2 * 0) = G j j := by
          unfold D
          rw [if_pos (by omega)]
          congr 1
          try omega
        rw [h0]
        apply k4_of j (G j j) ⟨0, by omega⟩ ⟨2 * j + 1, by omega⟩ ⟨2 * j + 2, by omega⟩ ⟨2 * j + 3, by omega⟩
          <;> first | omega | (dsimp only; omega) | (rw [G_iff]; dsimp only; omega)
      · right
        obtain ⟨s, hsd⟩ : ∃ s, j - t = s := ⟨_, rfl⟩
        have hs : 2 * s + 3 < 2 * j + 4 := by omega
        have hst : s + t = j := by omega
        have e0 : D j (2 * t) = G j s := by
          unfold D
          rw [if_pos (by omega)]
          congr 1
          omega
        have e1 : D j (2 * t - 2) = G j (s + 1) := by
          unfold D
          rw [if_pos (by omega)]
          congr 1
          omega
        have e2 : D j (2 * t - 1) = P j s := by
          unfold D
          rw [if_neg (by omega)]
          congr 1
          omega
        refine ⟨2 * t - 2, 2 * t - 1, by omega, by omega, ⟨0, by omega⟩, ⟨2 * s + 3, hs⟩,
          ⟨2 * s + 1, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
        · rw [e0, ← Bool.not_eq_true, G_iff]
          dsimp only
          omega
        · rw [e0, ← Bool.not_eq_true, G_iff]
          dsimp only
          omega
        · rw [e0, G_iff]
          dsimp only
          omega
        · rw [e1, e0, G_succ j s hs]
        · rw [e2, e0, P_eq j s hs]
    · left
      have hs : 2 * (j - (t + 1)) + 3 < 2 * j + 4 := by omega
      have e : D j (2 * t + 1) = P j (j - (t + 1)) := by
        unfold D
        rw [if_neg (by omega)]
        congr 1
        omega
      rw [e]
      have hj : (j - (t + 1)) + t + 1 = j := by omega
      generalize j - (t + 1) = s at hs hj
      apply k4_of j (P j s) ⟨2 * s + 1, by omega⟩ ⟨2 * s + 2, by omega⟩ ⟨2 * s + 3, hs⟩ ⟨2 * j + 3, by omega⟩
        <;> first | omega | (dsimp only; omega) | (rw [P_iff, G_iff]; omega) | (rw [P_iff, G_iff]; dsimp only; omega) | (rw [P_iff, G_iff]; simp only [Fin.val_mk]; omega)
