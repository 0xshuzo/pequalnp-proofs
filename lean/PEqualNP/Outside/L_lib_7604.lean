import Mathlib

namespace PEqualNP.Outside.L_lib_7604

def recolor (z a b : ZMod 3) : ZMod 3 := if a = z then b else a

theorem recolor_ne (z a b u v : ZMod 3)
    (hab : a ≠ b) (hav : a ≠ v) (hub : u ≠ b) :
    recolor z a u ≠ recolor z b v := by
  by_cases ha : a = z
  · have hb : b ≠ z := fun h => hab (ha.trans h.symm)
    simpa [recolor, ha, hb] using hub
  · by_cases hb : b = z
    · simpa [recolor, ha, hb] using hav
    · simpa [recolor, ha, hb] using hab

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem no_cycle (z a b c d e : ZMod 3)
    (ha : a ≠ z) (hb : b ≠ z) (hc : c ≠ z) (hd : d ≠ z) (he : e ≠ z)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hde : d ≠ e) (hea : e ≠ a) : False := by
  have same : ∀ z b x y : Fin 3,
      (b ≠ z ∧ x ≠ z ∧ x ≠ b ∧ y ≠ z ∧ y ≠ b) → x = y := by decide
  have hac : a = c := same z b a c ⟨hb, ha, hab, hc, hbc.symm⟩
  have hce : c = e := same z d c e ⟨hd, hc, hcd, he, hde.symm⟩
  exact hea (hac.trans hce).symm

end PEqualNP.Outside.L_lib_7604

open PEqualNP.Outside.L_lib_7604

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7604 :
let gAdj : Fin 11 → Fin 11 → Bool := fun i j =>
  let a : ℕ := min i.val j.val;
  let b : ℕ := max i.val j.val;
  if a = b then false
  else if a < 5 ∧ b < 5 then decide ((b - a) % 5 = 1 ∨ (b - a) % 5 = 4)
  else if a < 5 ∧ 5 ≤ b ∧ b < 10 then
    let j0 : ℕ := b - 5;
    decide ((a + 5 - j0) % 5 = 1 ∨ (a + 5 - j0) % 5 = 4)
  else if 5 ≤ a ∧ a < 10 ∧ b = 10 then true
  else false;
let V : Fin 11 → Fin 9 → ℤ := fun i k =>
  if i.val < 5 then
    if k.val = i.val then (2 : ℤ)
    else if k.val = (i.val + 1) % 5 then -2
    else 0
  else if i.val < 10 then
    let j : ℕ := i.val - 5;
    if k.val = (j + 4) % 5 ∨ k.val = (j + 1) % 5 ∨ k.val = 5 ∨ k.val = 6 then -1
    else if k.val = j ∨ k.val = (j + 2) % 5 ∨ k.val = 7 ∨ k.val = 8 then 1
    else 0
  else if k.val = 5 ∨ k.val = 6 then 2
  else 0;
(∀ i j : Fin 11, gAdj i j = gAdj j i) ∧
(∀ i : Fin 11, gAdj i i = false) ∧
(∀ i j k : Fin 11, gAdj i j = true → gAdj j k = true → gAdj i k = false) ∧
(∀ c : Fin 11 → ZMod 3, ∃ i j : Fin 11, gAdj i j = true ∧ c i = c j) ∧
(∀ i : Fin 11, (Finset.univ : Finset (Fin 9)).sum (fun k => V i k * V i k) = 8) ∧
(∀ i j : Fin 11, gAdj i j = true →
  (Finset.univ : Finset (Fin 9)).sum (fun k => V i k * V j k) = -4) := by
  intro gAdj V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gAdj]
    decide
  · dsimp only [gAdj]
    decide
  · dsimp only [gAdj]
    decide
  · intro c
    by_contra h
    have proper (i j : Fin 11) (hij : gAdj i j = true) : c i ≠ c j :=
      fun he => h ⟨i, j, hij, he⟩
    let r (i u : Fin 11) := recolor (c 10) (c i) (c u)
    have r_ne (i u : Fin 11) (hu : gAdj u 10 = true) : r i u ≠ c 10 := by
      by_cases hi : c i = c 10
      · simpa [r, recolor, hi] using proper u 10 hu
      · simpa [r, recolor, hi] using hi
    have edge (i j u v : Fin 11) (hij : gAdj i j = true)
        (hiv : gAdj i v = true) (huj : gAdj u j = true) : r i u ≠ r j v :=
      recolor_ne _ _ _ _ _ (proper i j hij) (proper i v hiv) (proper u j huj)
    exact no_cycle (c 10) (r 0 5) (r 1 6) (r 2 7) (r 3 8) (r 4 9)
      (r_ne 0 5 (by decide)) (r_ne 1 6 (by decide)) (r_ne 2 7 (by decide))
      (r_ne 3 8 (by decide)) (r_ne 4 9 (by decide))
      (edge 0 1 5 6 (by decide) (by decide) (by decide))
      (edge 1 2 6 7 (by decide) (by decide) (by decide))
      (edge 2 3 7 8 (by decide) (by decide) (by decide))
      (edge 3 4 8 9 (by decide) (by decide) (by decide))
      (edge 4 0 9 5 (by decide) (by decide) (by decide))
  · dsimp only [V]
    decide
  · dsimp only [gAdj, V]
    decide
