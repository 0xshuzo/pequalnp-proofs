import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27548

private def liftColor (a x t : Fin 3) := if x = a then t else x

private theorem adjacent : ∀ a x y t u : Fin 3,
    x ≠ y → t ≠ y → x ≠ u → liftColor a x t ≠ liftColor a y u := by decide

private theorem avoids : ∀ a x t : Fin 3, t ≠ a → liftColor a x t ≠ a := by decide

set_option synthInstance.maxSize 100000 in
private theorem twoStep : ∀ a x y z : Fin 3,
    x ≠ a → y ≠ a → z ≠ a → x ≠ y → y ≠ z → x = z := by decide

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem small :
    ∀ x40 : Fin 3, ∀ x2 : Fin 3, x2 ≠ x40 →
    ∀ x12 : Fin 3, x2 ≠ x12 →
    ∀ x35 : Fin 3, x12 ≠ x35 → x35 ≠ x40 →
    ∀ x29 : Fin 3, x12 ≠ x29 →
    ∀ x42 : Fin 3, x29 ≠ x42 → x35 ≠ x42 →
    ∀ x16 : Fin 3, x16 ≠ x40 → x16 ≠ x42 →
    ∀ x17 : Fin 3, x17 ≠ x42 →
    ∀ x28 : Fin 3, x17 ≠ x28 → x28 ≠ x29 →
    ∀ x34 : Fin 3, x16 ≠ x34 → x17 ≠ x34 →
    ∀ x20 : Fin 3, x20 ≠ x29 → x20 ≠ x34 →
    ∀ x45 : Fin 3, x12 ≠ x45 → x17 ≠ x45 → x20 ≠ x45 →
    ∀ x39 : Fin 3, x2 ≠ x39 → x28 ≠ x39 → x39 ≠ x45 →
    ∀ x26 : Fin 3, x20 ≠ x26 → x26 ≠ x28 →
    ∀ x21 : Fin 3, x21 ≠ x26 → x21 ≠ x39 → x21 ≠ x40 →
    ∀ x36 : Fin 3, x26 ≠ x36 → x34 ≠ x36 → x36 ≠ x40 → False := by decide +kernel

end PEqualNP.Outside.L_lib_27548

open PEqualNP.Outside.L_lib_27548 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27548 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 14), (0, 32), (1, 4), (1, 8), (1, 14), (2, 12), (2, 39), (2, 40), (3, 4), (3, 14), (3, 21), (3, 44), (4, 9), (4, 27), (5, 14), (5, 21), (5, 32), (5, 41), (6, 8), (6, 18), (6, 43), (7, 8), (7, 11), (7, 18), (8, 9), (8, 15), (8, 19), (8, 23), (8, 24), (8, 30), (8, 33), (8, 38), (8, 40), (8, 41), (8, 44), (9, 10), (10, 25), (10, 27), (10, 38), (11, 22), (11, 30), (11, 37), (12, 29), (12, 35), (12, 45), (13, 18), (13, 19), (13, 23), (13, 43), (15, 22), (15, 32), (16, 34), (16, 40), (16, 42), (17, 28), (17, 34), (17, 42), (17, 45), (18, 37), (19, 37), (20, 26), (20, 29), (20, 34), (20, 45), (21, 26), (21, 39), (22, 31), (22, 33), (23, 25), (24, 25), (24, 27), (25, 43), (26, 28), (26, 36), (27, 44), (28, 29), (28, 39), (29, 42), (30, 31), (31, 32), (31, 41), (33, 37), (34, 36), (35, 40), (35, 42), (36, 40), (38, 43), (39, 45)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  by_cases join : col 8 = col 21
  · have join : col 21 ≠ col 40 := join ▸ h (8, 40) (by decide)
    exact small
      (col 40) (col 2) (h (2, 40) (by decide)) (col 12) (h (2, 12) (by decide))
      (col 35) (h (12, 35) (by decide)) (h (35, 40) (by decide)) (col 29) (h (12, 29) (by decide))
      (col 42) (h (29, 42) (by decide)) (h (35, 42) (by decide)) (col 16) (h (16, 40) (by decide))
      (h (16, 42) (by decide)) (col 17) (h (17, 42) (by decide)) (col 28) (h (17, 28) (by decide))
      (h (28, 29) (by decide)) (col 34) (h (16, 34) (by decide)) (h (17, 34) (by decide)) (col 20)
      (h (20, 29) (by decide)) (h (20, 34) (by decide)) (col 45) (h (12, 45) (by decide)) (h (17, 45) (by decide))
      (h (20, 45) (by decide)) (col 39) (h (2, 39) (by decide)) (h (28, 39) (by decide)) (h (39, 45) (by decide))
      (col 26) (h (20, 26) (by decide)) (h (26, 28) (by decide)) (col 21) (h (21, 26) (by decide))
      (h (21, 39) (by decide)) (join) (col 36) (h (26, 36) (by decide)) (h (34, 36) (by decide))
      (h (36, 40) (by decide))
  · let c0 := liftColor (col 8) (col 3) (col 1)
    have a0 : c0 ≠ col 8 := avoids _ _ _ (h (1, 8) (by decide))
    let c1 := liftColor (col 8) (col 4) (col 44)
    have a1 : c1 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 44) (by decide)))
    let c2 := liftColor (col 8) (col 27) (col 9)
    have a2 : c2 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 9) (by decide)))
    let c3 := liftColor (col 8) (col 10) (col 24)
    have a3 : c3 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 24) (by decide)))
    let c4 := liftColor (col 8) (col 25) (col 38)
    have a4 : c4 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 38) (by decide)))
    let c5 := liftColor (col 8) (col 43) (col 23)
    have a5 : c5 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 23) (by decide)))
    let c6 := liftColor (col 8) (col 13) (col 6)
    have a6 : c6 ≠ col 8 := avoids _ _ _ (h (6, 8) (by decide))
    let c7 := liftColor (col 8) (col 18) (col 19)
    have a7 : c7 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 19) (by decide)))
    let c8 := liftColor (col 8) (col 37) (col 7)
    have a8 : c8 ≠ col 8 := avoids _ _ _ (h (7, 8) (by decide))
    let c9 := liftColor (col 8) (col 11) (col 33)
    have a9 : c9 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 33) (by decide)))
    let c10 := liftColor (col 8) (col 22) (col 30)
    have a10 : c10 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 30) (by decide)))
    let c11 := liftColor (col 8) (col 31) (col 15)
    have a11 : c11 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 15) (by decide)))
    let c12 := liftColor (col 8) (col 32) (col 41)
    have a12 : c12 ≠ col 8 := avoids _ _ _ (Ne.symm (h (8, 41) (by decide)))
    let c13 := liftColor (col 8) (col 5) (col 0)
    have a13 : c13 ≠ col 8 := avoids _ _ _ (h (0, 8) (by decide))
    let c14 := liftColor (col 8) (col 14) (col 21)
    have a14 : c14 ≠ col 8 := avoids _ _ _ (Ne.symm (join))
    have e0 : c0 ≠ c1 := adjacent _ _ _ _ _ (h (3, 4) (by decide)) (h (1, 4) (by decide)) (h (3, 44) (by decide))
    have e1 : c1 ≠ c2 := adjacent _ _ _ _ _ (h (4, 27) (by decide)) (Ne.symm (h (27, 44) (by decide))) (h (4, 9) (by decide))
    have e2 : c2 ≠ c3 := adjacent _ _ _ _ _ (Ne.symm (h (10, 27) (by decide))) (h (9, 10) (by decide)) (Ne.symm (h (24, 27) (by decide)))
    have e3 : c3 ≠ c4 := adjacent _ _ _ _ _ (h (10, 25) (by decide)) (h (24, 25) (by decide)) (h (10, 38) (by decide))
    have e4 : c4 ≠ c5 := adjacent _ _ _ _ _ (h (25, 43) (by decide)) (h (38, 43) (by decide)) (Ne.symm (h (23, 25) (by decide)))
    have e5 : c5 ≠ c6 := adjacent _ _ _ _ _ (Ne.symm (h (13, 43) (by decide))) (Ne.symm (h (13, 23) (by decide))) (Ne.symm (h (6, 43) (by decide)))
    have e6 : c6 ≠ c7 := adjacent _ _ _ _ _ (h (13, 18) (by decide)) (h (6, 18) (by decide)) (h (13, 19) (by decide))
    have e7 : c7 ≠ c8 := adjacent _ _ _ _ _ (h (18, 37) (by decide)) (h (19, 37) (by decide)) (Ne.symm (h (7, 18) (by decide)))
    have e8 : c8 ≠ c9 := adjacent _ _ _ _ _ (Ne.symm (h (11, 37) (by decide))) (h (7, 11) (by decide)) (Ne.symm (h (33, 37) (by decide)))
    have e9 : c9 ≠ c10 := adjacent _ _ _ _ _ (h (11, 22) (by decide)) (Ne.symm (h (22, 33) (by decide))) (h (11, 30) (by decide))
    have e10 : c10 ≠ c11 := adjacent _ _ _ _ _ (h (22, 31) (by decide)) (h (30, 31) (by decide)) (Ne.symm (h (15, 22) (by decide)))
    have e11 : c11 ≠ c12 := adjacent _ _ _ _ _ (h (31, 32) (by decide)) (h (15, 32) (by decide)) (h (31, 41) (by decide))
    have e12 : c12 ≠ c13 := adjacent _ _ _ _ _ (Ne.symm (h (5, 32) (by decide))) (Ne.symm (h (5, 41) (by decide))) (Ne.symm (h (0, 32) (by decide)))
    have e13 : c13 ≠ c14 := adjacent _ _ _ _ _ (h (5, 14) (by decide)) (h (0, 14) (by decide)) (h (5, 21) (by decide))
    have e14 : c14 ≠ c0 := adjacent _ _ _ _ _ (Ne.symm (h (3, 14) (by decide))) (Ne.symm (h (3, 21) (by decide))) (Ne.symm (h (1, 14) (by decide)))
    apply e14
    symm
    calc
      c0 = c2 := twoStep _ _ _ _ a0 a1 a2 e0 e1
      _ = c4 := twoStep _ _ _ _ a2 a3 a4 e2 e3
      _ = c6 := twoStep _ _ _ _ a4 a5 a6 e4 e5
      _ = c8 := twoStep _ _ _ _ a6 a7 a8 e6 e7
      _ = c10 := twoStep _ _ _ _ a8 a9 a10 e8 e9
      _ = c12 := twoStep _ _ _ _ a10 a11 a12 e10 e11
      _ = c14 := twoStep _ _ _ _ a12 a13 a14 e12 e13
