import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24576 :
∀ (n L : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (p : ℕ → Fin n),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  (∀ x y, adj x y = true → c x ≠ c y) →
  p L = p 0 →
  (∀ i, i < L → adj (p i) (p (i + 1)) = true) →
  ∃ w : ℤ,
    ((Finset.range L).sum fun i => if c (p (i + 1)) - c (p i) = 1 then (1 : ℤ) else -1) = 3 * w ∧
    (Odd w ↔ Odd L) ∧ 3 * |w| ≤ (L : ℤ) := by
  intro n L adj c p _ _ proper closed edges
  let colour := fun i => c (p i)
  let step : ℕ → ℤ := fun i => if colour (i+1) - colour i = 1 then 1 else -1
  let total := (Finset.range L).sum step
  have nonunit : ∀ d : ZMod 3, d ≠ 0 → d ≠ 1 → d = -1 := by decide
  have stepCast i (hi : i < L) : (step i : ZMod 3) = colour (i+1) - colour i := by
    have distinct := proper (p i) (p (i+1)) (edges i hi)
    have nonzero : colour (i+1) - colour i ≠ 0 := sub_ne_zero.mpr distinct.symm
    by_cases h : colour (i+1) - colour i = 1
    · simp [step, h]
    · have h' := nonunit _ nonzero h
      rw [show step i = -1 by simp [step, h], Int.cast_neg, Int.cast_one, h']
  have telescopes (m : ℕ) : ((Finset.range m).sum fun i => colour (i+1) - colour i) =
      colour m - colour 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      abel
  have closedColour : colour L = colour 0 := congrArg c closed
  have castZero : (total : ZMod 3) = 0 := by
    unfold total
    rw [Int.cast_sum]
    calc
      ((Finset.range L).sum fun i => (step i : ZMod 3)) =
          (Finset.range L).sum (fun i => colour (i+1) - colour i) :=
            Finset.sum_congr rfl (fun i hi => stepCast i (Finset.mem_range.mp hi))
      _ = 0 := by rw [telescopes, closedColour, sub_self]
  have divisible : (3 : ℤ) ∣ total := (ZMod.intCast_zmod_eq_zero_iff_dvd total 3).mp castZero
  obtain ⟨w, hw⟩ := divisible
  have stepResidue i : step i % 2 = 1 := by
    unfold step
    split <;> decide
  have totalResidue (m : ℕ) : ((Finset.range m).sum step) % 2 = (m : ℤ) % 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Int.add_emod, ih, stepResidue, Nat.cast_succ, Int.add_emod (m : ℤ) 1]
      norm_num
  have residue : w % 2 = (L : ℤ) % 2 := by
    have h : total % 2 = (L : ℤ) % 2 := totalResidue L
    rw [hw, Int.mul_emod] at h
    simpa using h
  have parity : Odd w ↔ Odd L := by
    rw [← Int.odd_natCast, Int.odd_iff, Int.odd_iff, residue]
  have stepAbs i : |step i| = 1 := by
    unfold step
    split <;> decide
  refine ⟨w, hw, parity, ?_⟩
  calc
    3 * |w| = |3 * w| := by rw [abs_mul]; norm_num
    _ = |total| := by rw [hw]
    _ ≤ (Finset.range L).sum fun i => |step i| := Finset.abs_sum_le_sum_abs step _
    _ = (L : ℤ) := by simp [stepAbs]
