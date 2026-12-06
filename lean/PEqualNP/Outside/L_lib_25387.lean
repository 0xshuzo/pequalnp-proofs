import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25387

private def tog (p e : ℕ) : ℕ :=
  if e / p % 2 = 0 then e + p else e - p

private def flLit (j0 x : ℕ) : ℕ :=
  if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x

private def flExtra (b0 b1 : Bool) (e : ℕ) : ℕ :=
  let e1 := if b1 then tog 2 e else e
  if b0 then tog 1 e1 else e1

private theorem tog1_props (e : ℕ) :
    tog 1 e / 8 = e / 8 ∧
    tog 1 e / 4 % 2 = e / 4 % 2 ∧
    tog 1 e / 2 % 2 = e / 2 % 2 ∧
    tog 1 e % 2 = 1 - e % 2 ∧
    tog 1 (tog 1 e) = e := by
  unfold tog
  split_ifs <;> omega

private theorem tog2_props (e : ℕ) :
    tog 2 e / 8 = e / 8 ∧
    tog 2 e / 4 % 2 = e / 4 % 2 ∧
    tog 2 e / 2 % 2 = 1 - e / 2 % 2 ∧
    tog 2 e % 2 = e % 2 ∧
    tog 2 (tog 2 e) = e := by
  unfold tog
  split_ifs <;> omega

private theorem tog1_tog2_comm (e : ℕ) : tog 1 (tog 2 e) = tog 2 (tog 1 e) := by
  unfold tog
  split_ifs <;> omega

private theorem flLit_props (ne j0 x : ℕ) :
    flLit j0 x / 2 = x / 2 ∧
    flLit j0 (flLit j0 x) = x ∧
    (x < 2 * ne → flLit j0 x < 2 * ne) ∧
    flLit j0 x % 2 = (if x / 2 = j0 then 1 - x % 2 else x % 2) := by
  unfold flLit
  split_ifs <;> omega

private theorem flExtra_props (b0 b1 : Bool) (e : ℕ) :
    flExtra b0 b1 e / 8 = e / 8 ∧
    flExtra b0 b1 e / 4 % 2 = e / 4 % 2 ∧
    flExtra b0 b1 e / 2 % 2 = (if b1 then 1 - e / 2 % 2 else e / 2 % 2) ∧
    flExtra b0 b1 e % 2 = (if b0 then 1 - e % 2 else e % 2) ∧
    flExtra b0 b1 (flExtra b0 b1 e) = e := by
  cases b0 <;> cases b1
  · simp [flExtra]
  · simp only [flExtra, Bool.false_eq_true, ↓reduceIte]
    exact tog2_props e
  · simp only [flExtra, Bool.false_eq_true, ↓reduceIte]
    exact tog1_props e
  · simp only [flExtra, ↓reduceIte]
    have h2 := tog2_props e
    have h1 := tog1_props (tog 2 e)
    refine ⟨by rw [h1.1, h2.1], by rw [h1.2.1, h2.2.1], by rw [h1.2.2.1, h2.2.2.1],
      by rw [h1.2.2.2.1, h2.2.2.2.1], ?_⟩
    rw [← tog1_tog2_comm, h2.2.2.2.2, (tog1_props e).2.2.2.2]

private def flFn (ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (x : ℕ) : ℕ :=
  let L := 2 * ne
  if x < L then flLit j0 x
  else L + flExtra
    (decide (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = j0))
    (decide (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0))
    (x - L)

private theorem flFn_eq (ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (x : ℕ) :
    flFn ne j0 inc x =
      if x < 2 * ne then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
      else 2 * ne + (if inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2) + 1) = j0
        then tog 1 (if inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2)) = j0
          then tog 2 (x - 2 * ne) else x - 2 * ne)
        else (if inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2)) = j0
          then tog 2 (x - 2 * ne) else x - 2 * ne)) := by
  unfold flFn flLit flExtra
  by_cases hlt : x < 2 * ne
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases h0 : inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2) + 1) = j0 <;>
      by_cases h1 : inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2)) = j0 <;>
      simp [h0, h1]

private theorem part2_core (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (x : ℕ) (hx : x < 2 * ne + 8 * nb) :
    flFn ne j0 inc x < 2 * ne + 8 * nb ∧
    flFn ne j0 inc (flFn ne j0 inc x) = x ∧
    (flFn ne j0 inc x < 2 * ne ↔ x < 2 * ne) ∧
    (2 * ne ≤ x → (flFn ne j0 inc x - 2 * ne) / 8 = (x - 2 * ne) / 8) := by
  by_cases hlt : x < 2 * ne
  · have hfl := flLit_props ne j0 x
    have hlt' : flLit j0 x < 2 * ne := hfl.2.2.1 hlt
    have hfx : flFn ne j0 inc x = flLit j0 x := by simp [flFn, hlt]
    rw [hfx]
    refine ⟨by omega, ?_, iff_of_true hlt' hlt, fun h => by omega⟩
    have hfx2 : flFn ne j0 inc (flLit j0 x) = flLit j0 (flLit j0 x) := by simp [flFn, hlt']
    rw [hfx2, hfl.2.1]
  · let b0 := decide (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2) + 1) = j0)
    let b1 := decide (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2)) = j0)
    have hfe := flExtra_props b0 b1 (x - 2 * ne)
    have hfx : flFn ne j0 inc x = 2 * ne + flExtra b0 b1 (x - 2 * ne) := by
      simp [flFn, hlt, b0, b1]
    have hnotlt : ¬ flFn ne j0 inc x < 2 * ne := by omega
    have hsub : flFn ne j0 inc x - 2 * ne = flExtra b0 b1 (x - 2 * ne) := by omega
    refine ⟨?_, ?_, iff_of_false hnotlt hlt, ?_⟩
    · have hdiv : flExtra b0 b1 (x - 2 * ne) / 8 < nb := by rw [hfe.1]; omega
      omega
    · rw [flFn]
      simp only [hnotlt, ↓reduceIte, hsub, hfe.1, hfe.2.1]
      change 2 * ne + flExtra b0 b1 (flExtra b0 b1 (x - 2 * ne)) = x
      rw [hfe.2.2.2.2]
      omega
    · intro _
      rw [hsub, hfe.1]

private def adjA (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
  let L := 2 * ne
  (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
  (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧
    ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨
     (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
  (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧
    ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨
     (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
  (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
    (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
     ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))

private theorem lit_extra_iff (ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (x y : ℕ)
    (hx : x < 2 * ne) (hy : 2 * ne ≤ y) :
    ((inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2)) = x / 2 ∧ x % 2 = (y - 2 * ne) / 2 % 2) ∨
     (inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - 2 * ne) % 2)) ↔
    ((inc ((flFn ne j0 inc y - 2 * ne) / 8) (2 * ((flFn ne j0 inc y - 2 * ne) / 4 % 2)) =
        flFn ne j0 inc x / 2 ∧ flFn ne j0 inc x % 2 = (flFn ne j0 inc y - 2 * ne) / 2 % 2) ∨
     (inc ((flFn ne j0 inc y - 2 * ne) / 8) (2 * ((flFn ne j0 inc y - 2 * ne) / 4 % 2) + 1) =
        flFn ne j0 inc x / 2 ∧ flFn ne j0 inc x % 2 = (flFn ne j0 inc y - 2 * ne) % 2)) := by
  have hfl := flLit_props ne j0 x
  let b0 := decide (inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2) + 1) = j0)
  let b1 := decide (inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2)) = j0)
  have hfe := flExtra_props b0 b1 (y - 2 * ne)
  have hx'_eq : flFn ne j0 inc x = flLit j0 x := by simp [flFn, hx]
  have hy'_sub : flFn ne j0 inc y - 2 * ne = flExtra b0 b1 (y - 2 * ne) := by
    have hny : ¬ y < 2 * ne := by omega
    have hy'_eq : flFn ne j0 inc y = 2 * ne + flExtra b0 b1 (y - 2 * ne) := by simp [flFn, hny, b0, b1]
    omega
  rw [hx'_eq, hy'_sub, hfl.1, hfl.2.2.2, hfe.1, hfe.2.1, hfe.2.2.1, hfe.2.2.2.1]
  by_cases hxj : x / 2 = j0 <;>
    by_cases h1 : inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2)) = j0 <;>
    by_cases h0 : inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2) + 1) = j0 <;>
    simp only [b0, b1, hxj, h1, h0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  all_goals first
    | (left; exact ⟨ha, by omega⟩)
    | (right; exact ⟨ha, by omega⟩)
    | (exfalso; omega)

private theorem same_bit_flip_iff (a b : ℕ) (f : Bool) :
    (a % 2 = b % 2) ↔ ((if f then 1 - a % 2 else a % 2) = (if f then 1 - b % 2 else b % 2)) := by
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]; omega

private theorem mod2_toggle_cancel (a0 a1 b0 b1 c : ℕ) (f0 f1 f2 f3 : Bool) :
    ((if f0 then 1 - a0 % 2 else a0 % 2) + (if f1 then 1 - a1 % 2 else a1 % 2) +
     (if f2 then 1 - b0 % 2 else b0 % 2) + (if f3 then 1 - b1 % 2 else b1 % 2) +
     (c + (if f0 then 1 else 0) + (if f1 then 1 else 0) + (if f2 then 1 else 0) + (if f3 then 1 else 0))) % 2 =
    (a0 % 2 + a1 % 2 + b0 % 2 + b1 % 2 + c) % 2 := by
  cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem mod2_toggle_cancel_swap (a0 a1 b0 b1 c : ℕ) (f0 f1 f2 f3 : Bool) :
    ((if f2 then 1 - a0 % 2 else a0 % 2) + (if f3 then 1 - a1 % 2 else a1 % 2) +
     (if f0 then 1 - b0 % 2 else b0 % 2) + (if f1 then 1 - b1 % 2 else b1 % 2) +
     (c + (if f0 then 1 else 0) + (if f1 then 1 else 0) + (if f2 then 1 else 0) + (if f3 then 1 else 0))) % 2 =
    (a0 % 2 + a1 % 2 + b0 % 2 + b1 % 2 + c) % 2 := by
  cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem part1_core (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (x y : ℕ) (hx : x < 2 * ne + 8 * nb) (hy : y < 2 * ne + 8 * nb) :
    adjA nb ne inc c x y ↔
      adjA nb ne inc
        (fun v => c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
          (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0))
        (flFn ne j0 inc x) (flFn ne j0 inc y) := by
  have hpx := part2_core nb ne j0 inc x hx
  have hpy := part2_core nb ne j0 inc y hy
  by_cases hxl : x < 2 * ne <;> by_cases hyl : y < 2 * ne
  · have hxl' : flFn ne j0 inc x < 2 * ne := hpx.2.2.1.mpr hxl
    have hyl' : flFn ne j0 inc y < 2 * ne := hpy.2.2.1.mpr hyl
    have hfx := flLit_props ne j0 x
    have hfy := flLit_props ne j0 y
    have hxx : flFn ne j0 inc x = flLit j0 x := by simp [flFn, hxl]
    have hyy : flFn ne j0 inc y = flLit j0 y := by simp [flFn, hyl]
    unfold adjA
    have hne_iff : x ≠ y ↔ flFn ne j0 inc x ≠ flFn ne j0 inc y := by
      constructor
      · intro h heq
        have := congrArg (flFn ne j0 inc) heq
        rw [hpx.2.1, hpy.2.1] at this
        exact h this
      · intro h heq
        exact h (congrArg (flFn ne j0 inc) heq)
    simp only [hxl, hyl, hxl', hyl', not_le.mpr hxl, not_le.mpr hyl,
      not_le.mpr hxl', not_le.mpr hyl', false_and, and_false, or_false, true_and]
    rw [hxx, hyy, hfx.1, hfy.1, ← hxx, ← hyy, hne_iff]
  · have hxl' : flFn ne j0 inc x < 2 * ne := hpx.2.2.1.mpr hxl
    have hyl' : ¬ flFn ne j0 inc y < 2 * ne := fun h => hyl (hpy.2.2.1.mp h)
    have hge_y : 2 * ne ≤ y := by omega
    have hge_y' : 2 * ne ≤ flFn ne j0 inc y := by omega
    have hdiv_y := hpy.2.2.2 hge_y
    have hle_iff := lit_extra_iff ne j0 inc x y hxl hge_y
    unfold adjA
    simp only [hxl, hyl, hxl', hyl', hge_y, hge_y', not_le.mpr hxl, not_le.mpr hxl',
      false_and, and_false, or_false, false_or, true_and]
    refine and_congr (by rw [hdiv_y]) hle_iff
  · have hxl' : ¬ flFn ne j0 inc x < 2 * ne := fun h => hxl (hpx.2.2.1.mp h)
    have hyl' : flFn ne j0 inc y < 2 * ne := hpy.2.2.1.mpr hyl
    have hge_x : 2 * ne ≤ x := by omega
    have hge_x' : 2 * ne ≤ flFn ne j0 inc x := by omega
    have hdiv_x := hpx.2.2.2 hge_x
    have hle_iff := lit_extra_iff ne j0 inc y x hyl hge_x
    unfold adjA
    simp only [hxl, hyl, hxl', hyl', hge_x, hge_x', not_le.mpr hyl, not_le.mpr hyl',
      false_and, and_false, or_false, false_or, true_and]
    refine and_congr (by rw [hdiv_x]) hle_iff
  · have hxl' : ¬ flFn ne j0 inc x < 2 * ne := fun h => hxl (hpx.2.2.1.mp h)
    have hyl' : ¬ flFn ne j0 inc y < 2 * ne := fun h => hyl (hpy.2.2.1.mp h)
    have hge_x : 2 * ne ≤ x := by omega
    have hge_y : 2 * ne ≤ y := by omega
    have hge_x' : 2 * ne ≤ flFn ne j0 inc x := by omega
    have hge_y' : 2 * ne ≤ flFn ne j0 inc y := by omega
    let bx0 := decide (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2) + 1) = j0)
    let bx1 := decide (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2)) = j0)
    let by0 := decide (inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2) + 1) = j0)
    let by1 := decide (inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2)) = j0)
    have hfex := flExtra_props bx0 bx1 (x - 2 * ne)
    have hfey := flExtra_props by0 by1 (y - 2 * ne)
    have hsubx : flFn ne j0 inc x - 2 * ne = flExtra bx0 bx1 (x - 2 * ne) := by
      have : flFn ne j0 inc x = 2 * ne + flExtra bx0 bx1 (x - 2 * ne) := by simp [flFn, hxl, bx0, bx1]
      omega
    have hsuby : flFn ne j0 inc y - 2 * ne = flExtra by0 by1 (y - 2 * ne) := by
      have : flFn ne j0 inc y = 2 * ne + flExtra by0 by1 (y - 2 * ne) := by simp [flFn, hyl, by0, by1]
      omega
    unfold adjA
    simp only [hxl, hyl, hxl', hyl', hge_x, hge_y, hge_x', hge_y',
      false_and, and_false, false_or, true_and]
    rw [hsubx, hsuby, hfex.1, hfey.1, hfex.2.1, hfey.2.1,
      hfex.2.2.1, hfey.2.2.1, hfex.2.2.2.1, hfey.2.2.2.1]
    refine and_congr_right fun hv_eq => and_congr_right fun _ => ?_
    by_cases hbx_eq : (x - 2 * ne) / 4 % 2 = (y - 2 * ne) / 4 % 2
    · have hbx0_eq : bx0 = by0 := by simp [bx0, by0, hv_eq, hbx_eq]
      have hbx1_eq : bx1 = by1 := by simp [bx1, by1, hv_eq, hbx_eq]
      simp only [hbx_eq, hbx0_eq, hbx1_eq, true_and, ne_self_iff_false, false_and, or_false]
      exact and_congr (same_bit_flip_iff (x - 2 * ne) (y - 2 * ne) by0)
        (not_congr (same_bit_flip_iff ((x - 2 * ne) / 2) ((y - 2 * ne) / 2) by1))
    · simp only [hbx_eq, false_and, false_or]
      refine and_congr_right fun _ => ?_
      have hcase : ((x - 2 * ne) / 4 % 2 = 0 ∧ (y - 2 * ne) / 4 % 2 = 1) ∨
                   ((x - 2 * ne) / 4 % 2 = 1 ∧ (y - 2 * ne) / 4 % 2 = 0) := by omega
      let v := (x - 2 * ne) / 8
      have hvy : (y - 2 * ne) / 8 = v := hv_eq.symm
      let f0 := decide (inc v 0 = j0)
      let f1 := decide (inc v 1 = j0)
      let f2 := decide (inc v 2 = j0)
      let f3 := decide (inc v 3 = j0)
      have hif0 : (if inc v 0 = j0 then 1 else 0) = (if f0 = true then 1 else 0) := by simp [f0]
      have hif1 : (if inc v 1 = j0 then 1 else 0) = (if f1 = true then 1 else 0) := by simp [f1]
      have hif2 : (if inc v 2 = j0 then 1 else 0) = (if f2 = true then 1 else 0) := by simp [f2]
      have hif3 : (if inc v 3 = j0 then 1 else 0) = (if f3 = true then 1 else 0) := by simp [f3]
      rcases hcase with ⟨hx4, hy4⟩ | ⟨hx4, hy4⟩
      · have hbx0 : bx0 = f1 := by simp [bx0, f1, v, hx4]
        have hbx1 : bx1 = f0 := by simp [bx1, f0, v, hx4]
        have hby0 : by0 = f3 := by simp [by0, f3, hvy, hy4]
        have hby1 : by1 = f2 := by simp [by1, f2, hvy, hy4]
        rw [hbx0, hbx1, hby0, hby1]
        change ((x - 2 * ne) / 2 % 2 + (x - 2 * ne) % 2 + (y - 2 * ne) / 2 % 2 + (y - 2 * ne) % 2 + c v) % 2 = 1 ↔
          ((if f0 = true then 1 - (x - 2 * ne) / 2 % 2 else (x - 2 * ne) / 2 % 2) +
           (if f1 = true then 1 - (x - 2 * ne) % 2 else (x - 2 * ne) % 2) +
           (if f2 = true then 1 - (y - 2 * ne) / 2 % 2 else (y - 2 * ne) / 2 % 2) +
           (if f3 = true then 1 - (y - 2 * ne) % 2 else (y - 2 * ne) % 2) +
           (c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
             (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0))) % 2 = 1
        rw [hif0, hif1, hif2, hif3, mod2_toggle_cancel]
      · have hbx0 : bx0 = f3 := by simp [bx0, f3, v, hx4]
        have hbx1 : bx1 = f2 := by simp [bx1, f2, v, hx4]
        have hby0 : by0 = f1 := by simp [by0, f1, hvy, hy4]
        have hby1 : by1 = f0 := by simp [by1, f0, hvy, hy4]
        rw [hbx0, hbx1, hby0, hby1]
        change ((x - 2 * ne) / 2 % 2 + (x - 2 * ne) % 2 + (y - 2 * ne) / 2 % 2 + (y - 2 * ne) % 2 + c v) % 2 = 1 ↔
          ((if f2 = true then 1 - (x - 2 * ne) / 2 % 2 else (x - 2 * ne) / 2 % 2) +
           (if f3 = true then 1 - (x - 2 * ne) % 2 else (x - 2 * ne) % 2) +
           (if f0 = true then 1 - (y - 2 * ne) / 2 % 2 else (y - 2 * ne) / 2 % 2) +
           (if f1 = true then 1 - (y - 2 * ne) % 2 else (y - 2 * ne) % 2) +
           (c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
             (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0))) % 2 = 1
        rw [hif0, hif1, hif2, hif3, mod2_toggle_cancel_swap]

private theorem part3_core (nb ne w : ℕ) (inc : ℕ → ℕ → ℕ) (c c' : ℕ → ℕ)
    (hc : ∀ v : ℕ, v ≠ w → c v % 2 = c' v % 2)
    (x y : ℕ) (hnot : ¬ (2 * ne ≤ x ∧ 2 * ne ≤ y ∧ (x - 2 * ne) / 8 = w ∧ (y - 2 * ne) / 8 = w)) :
    adjA nb ne inc c x y ↔ adjA nb ne inc c' x y := by
  unfold adjA
  refine or_congr_right (or_congr_right (or_congr_right ?_))
  refine and_congr_right fun hx => and_congr_right fun hy =>
    and_congr_right fun hdiv => and_congr_right fun _ => or_congr_right (and_congr_right fun _ => ?_)
  have hne : (x - 2 * ne) / 8 ≠ w := fun heq =>
    hnot ⟨hx, hy, heq, hdiv.symm.trans heq⟩
  have hmod := hc ((x - 2 * ne) / 8) hne
  omega

end PEqualNP.Outside.L_lib_25387

theorem PEqualNP.Outside.L_lib_25387 :
  (∀ (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) → j0 < ne →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  let tog : ℕ → ℕ → ℕ := fun p e => if e / p % 2 = 0 then e + p else e - p
  let fl : ℕ → ℕ := fun x =>
    if x < L then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
    else L + (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = j0 then tog 1 (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L) else (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L))
  ∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb →
    (A c x y ↔ A (fun v => c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) + (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0)) (fl x) (fl y))) ∧ (∀ (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ),
  let L := 2 * ne
  let tog : ℕ → ℕ → ℕ := fun p e => if e / p % 2 = 0 then e + p else e - p
  let fl : ℕ → ℕ := fun x =>
    if x < L then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
    else L + (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = j0 then tog 1 (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L) else (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L))
  ∀ x : ℕ, x < L + 8 * nb →
    fl x < L + 8 * nb ∧ fl (fl x) = x ∧ (fl x < L ↔ x < L) ∧ (L ≤ x → (fl x - L) / 8 = (x - L) / 8)) ∧ (∀ (nb ne w : ℕ) (inc : ℕ → ℕ → ℕ) (c c' : ℕ → ℕ),
  (∀ v : ℕ, v ≠ w → c v % 2 = c' v % 2) →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  ∀ x y : ℕ, ¬ (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = w ∧ (y - L) / 8 = w) → (A c x y ↔ A c' x y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nb ne j0 inc c _ _ L A tog fl x y hx hy
    have hfl_eq : ∀ z, fl z = PEqualNP.Outside.L_lib_25387.flFn ne j0 inc z := fun z =>
      (PEqualNP.Outside.L_lib_25387.flFn_eq ne j0 inc z).symm
    rw [hfl_eq x, hfl_eq y]
    exact PEqualNP.Outside.L_lib_25387.part1_core nb ne j0 inc c x y hx hy
  · intro nb ne j0 inc L tog fl x hx
    have hfl_eq : ∀ z, fl z = PEqualNP.Outside.L_lib_25387.flFn ne j0 inc z := fun z =>
      (PEqualNP.Outside.L_lib_25387.flFn_eq ne j0 inc z).symm
    rw [hfl_eq (fl x), hfl_eq x]
    exact PEqualNP.Outside.L_lib_25387.part2_core nb ne j0 inc x hx
  · intro nb ne w inc c c' hc L A x y hnot
    exact PEqualNP.Outside.L_lib_25387.part3_core nb ne w inc c c' hc x y hnot
