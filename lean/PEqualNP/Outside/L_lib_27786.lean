import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27786_aux

private def step (a b : Fin 3) : ℤ :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

private theorem reverseStep (a b : Fin 3) : step a b + step b a = 0 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem step_sign (a b : Fin 3) (hne : a ≠ b) : step a b = 1 ∨ step a b = -1 := by
  unfold step
  simp only [ite_eq_right hne]
  split_ifs <;> simp

set_option maxHeartbeats 600000 in
private theorem square_zero (a b c d : Fin 3) :
    a ≠ b → b ≠ c → c ≠ d → d ≠ a → step a b + step b c + step c d + step d a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private def wind {ι : Type} [Fintype ι] (cyclic : Equiv.Perm ι) (a b : ι → Fin 3) : ℤ :=
  ∑ i, step (a i) (b (cyclic i))

private theorem transfer {ι : Type} [Fintype ι] (cyclic : Equiv.Perm ι)
    (a b c : ι → Fin 3)
    (ab : ∀ i, a i ≠ b (cyclic i)) (ba : ∀ i, b i ≠ a (cyclic i))
    (bc : ∀ i, b i ≠ c (cyclic i)) (cb : ∀ i, c i ≠ b (cyclic i)) :
    wind cyclic a b + wind cyclic b a = wind cyclic b c + wind cyclic c b := by
  have face (i : ι) :
      step (b i) (a (cyclic i)) + step (a (cyclic i)) (b (cyclic (cyclic i))) =
        step (b i) (c (cyclic i)) + step (c (cyclic i)) (b (cyclic (cyclic i))) := by
    have closed := square_zero (b i) (a (cyclic i)) (b (cyclic (cyclic i))) (c (cyclic i))
      (ba i) (ab (cyclic i)) (Ne.symm (cb (cyclic i))) (Ne.symm (bc i))
    have top := reverseStep (b (cyclic (cyclic i))) (c (cyclic i))
    have bottom := reverseStep (c (cyclic i)) (b i)
    omega
  have sumFaces :
      (∑ i, (step (b i) (a (cyclic i)) + step (a (cyclic i)) (b (cyclic (cyclic i))))) =
        ∑ i, (step (b i) (c (cyclic i)) + step (c (cyclic i)) (b (cyclic (cyclic i)))) :=
    Finset.sum_congr rfl fun i _ => face i
  have shift (x y : ι → Fin 3) :
      (∑ i, step (x (cyclic i)) (y (cyclic (cyclic i)))) =
        ∑ i, step (x i) (y (cyclic i)) :=
    Equiv.sum_comp cyclic (fun i => step (x i) (y (cyclic i)))
  simp only [Finset.sum_add_distrib] at sumFaces
  rw [shift a b, shift c b] at sumFaces
  unfold wind
  omega

private theorem odd_wind {ι : Type} [Fintype ι] (cyclic : Equiv.Perm ι) (a : ι → Fin 3)
    (oddLength : Odd (Fintype.card ι)) (edges : ∀ i, a i ≠ a (cyclic i)) :
    wind cyclic a a ≠ 0 := by
  let halfStep (i : ι) : ℤ := if step (a i) (a (cyclic i)) = 1 then 0 else -1
  have twice (i : ι) : step (a i) (a (cyclic i)) = 2 * halfStep i + 1 := by
    rcases step_sign (a i) (a (cyclic i)) (edges i) with h | h <;> simp [halfStep, h]
  have sumForm : wind cyclic a a = 2 * (∑ i, halfStep i) + (Fintype.card ι : ℤ) := by
    unfold wind
    calc
      _ = ∑ i, (2 * halfStep i + 1) := Finset.sum_congr rfl fun i _ => twice i
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨k, hk⟩ := oddLength
  have hcard : (Fintype.card ι : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  omega

private theorem apex_zero {ι : Type} [Fintype ι] (cyclic : Equiv.Perm ι)
    (a : ι → Fin 3) (apex : Fin 3) :
    wind cyclic a (fun _ => apex) + wind cyclic (fun _ => apex) a = 0 := by
  unfold wind
  rw [Equiv.sum_comp cyclic (fun i => step apex (a i)), ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => reverseStep (a i) apex

private theorem noLayerColour {ι : Type} [Fintype ι] (cyclic : Equiv.Perm ι)
    (oddLength : Odd (Fintype.card ι)) (a b c : ι → Fin 3) (apex : Fin 3)
    (aa : ∀ i, a i ≠ a (cyclic i))
    (ab : ∀ i, a i ≠ b (cyclic i)) (ba : ∀ i, b i ≠ a (cyclic i))
    (bc : ∀ i, b i ≠ c (cyclic i)) (cb : ∀ i, c i ≠ b (cyclic i))
    (ca : ∀ i, c i ≠ apex) : False := by
  have first := transfer cyclic a a b aa aa ab ba
  have next := transfer cyclic a b c ab ba bc cb
  have last := transfer cyclic b c (fun _ => apex) bc cb ca (fun i => Ne.symm (ca (cyclic i)))
  have top := apex_zero cyclic c apex
  have bottom := odd_wind cyclic a oddLength aa
  omega

private theorem extendProper {E : List (ℕ × ℕ)} {colour : ℕ → Fin 3} {u v : ℕ}
    (proper : ∀ e ∈ E, colour e.1 ≠ colour e.2) (extra : colour u ≠ colour v) :
    ∀ e ∈ (u, v) :: E, colour e.1 ≠ colour e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hin
  · exact extra
  · exact proper e hin

private theorem adjacent_ne {E : List (ℕ × ℕ)} {colour : ℕ → Fin 3} {u v : ℕ}
    (proper : ∀ e ∈ E, colour e.1 ≠ colour e.2) (adjacent : (u, v) ∈ E ∨ (v, u) ∈ E) :
    colour u ≠ colour v := by
  rcases adjacent with forward | backward
  · exact proper _ forward
  · exact Ne.symm (proper _ backward)

end PEqualNP.Outside.L_lib_27786_aux

open PEqualNP.Outside.L_lib_27786_aux in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_27786 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 4), (0, 23), (0, 43), (1, 9), (1, 12), (1, 26), (1, 32), (2, 10),
        (2, 17), (2, 34), (2, 41), (3, 15), (3, 40), (4, 21), (4, 24), (4, 40), (5, 15),
        (5, 40), (5, 47), (6, 14), (6, 16), (6, 44), (7, 13), (7, 14), (7, 16), (7, 25),
        (8, 18), (8, 27), (8, 38), (8, 46), (9, 22), (9, 31), (9, 33), (10, 16), (10, 44),
        (11, 19), (11, 33), (11, 44), (11, 48), (12, 15), (12, 39), (13, 27), (13, 35), (13, 37),
        (14, 27), (14, 46), (15, 18), (15, 20), (15, 26), (15, 42), (15, 43), (15, 48), (16, 34),
        (17, 27), (17, 37), (17, 38), (18, 30), (19, 23), (19, 32), (19, 45), (20, 28), (20, 31),
        (21, 23), (21, 28), (21, 45), (22, 24), (22, 40), (22, 47), (23, 39), (24, 28), (24, 31),
        (25, 30), (25, 34), (25, 35), (26, 31), (28, 42), (29, 35), (29, 37), (29, 44), (30, 36),
        (30, 38), (32, 33), (32, 39), (33, 47), (34, 38), (35, 36), (36, 44), (37, 41), (39, 43),
        (41, 44), (42, 45), (44, 46), (44, 47), (45, 48)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨colour, proper⟩
  have same7 : colour 44 = colour 18 := by
    by_contra different
    have repaired := extendProper (u := 44) (v := 18) proper different
    let bottom : Fin 7 → ℕ := ![17, 27, 13, 7, 25, 34, 38]
    let middle : Fin 7 → ℕ := ![8, 37, 14, 35, 16, 30, 2]
    let top : Fin 7 → ℕ := ![41, 46, 29, 6, 36, 10, 18]
    have oddLength : Odd (Fintype.card (Fin 7)) := by
      exact ⟨3, by simp⟩
    refine noLayerColour (Equiv.addRight (1 : Fin 7)) oddLength
      (colour ∘ bottom) (colour ∘ middle) (colour ∘ top) (colour 44) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      intro i
      exact adjacent_ne repaired (by fin_cases i <;> decide +kernel)
  have same9 : colour 44 = colour 15 := by
    by_contra different
    have repaired := extendProper (u := 44) (v := 15) proper different
    let bottom : Fin 9 → ℕ := ![4, 21, 23, 19, 32, 33, 9, 22, 24]
    let middle : Fin 9 → ℕ := ![28, 0, 45, 39, 11, 1, 47, 31, 40]
    let top : Fin 9 → ℕ := ![3, 42, 43, 48, 12, 44, 26, 5, 20]
    have oddLength : Odd (Fintype.card (Fin 9)) := by
      exact ⟨4, by simp⟩
    refine noLayerColour (Equiv.addRight (1 : Fin 9)) oddLength
      (colour ∘ bottom) (colour ∘ middle) (colour ∘ top) (colour 15) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      intro i
      exact adjacent_ne repaired (by fin_cases i <;> decide +kernel)
  have joined : colour 15 ≠ colour 18 := proper (15, 18) (by decide)
  exact joined (same9.symm.trans same7)
