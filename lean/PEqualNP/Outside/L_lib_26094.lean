import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26094 : ∀ (Cl : List (List ℕ)),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  (∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  ∃ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ),
    (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) ∧
    (∀ c : ℕ, c < m →
       (∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)) = 0) ∧
    (∀ v : ℕ, (y v = 1 ∨ y v = -1)) := by
  intro Cl m len lit nae hsat
  obtain ⟨A, hA⟩ := hsat
  classical
  set val : ℕ → ℕ → Bool := fun c p => (A (lit c p / 2) != (lit c p % 2 == 1)) with hval
  set T : ℕ → ℕ := fun c => ((Finset.range (len c)).filter (fun p => val c p = true)).card with hT
  set F : ℕ → ℕ := fun c => ((Finset.range (len c)).filter (fun p => ¬ val c p = true)).card with hF
  have key : ∀ c p, (if lit c p % 2 = 0 then (1 : ℤ) else -1) * (if A (lit c p / 2) then (1 : ℤ) else -1)
      = if val c p then 1 else -1 := by
    intro c p
    simp only [hval]
    generalize lit c p = n
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases A (n / 2) <;> simp [h]
  refine ⟨fun c p => if val c p then (F c : ℤ) else (T c : ℤ), fun v => if A v then 1 else -1, ?_, ?_, ?_⟩
  · intro c hc p _
    obtain ⟨p1, hp1, q1, hq1, hne⟩ := hA c hc
    have hne' : val c p1 ≠ val c q1 := hne
    have hTpos : 0 < T c ∧ 0 < F c := by
      have mk : ∀ r, r < len c → ∀ b : Bool, val c r = b →
          0 < ((Finset.range (len c)).filter (fun p => val c p = b)).card := by
        intro r hr b hb
        exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hb⟩⟩
      have eF : F c = ((Finset.range (len c)).filter (fun p => val c p = false)).card := by
        simp only [hF, Bool.not_eq_true]
      rw [eF]
      cases h1 : val c p1 <;> cases h2 : val c q1
      · exact absurd (h1.trans h2.symm) hne'
      · exact ⟨mk q1 hq1 true h2, mk p1 hp1 false h1⟩
      · exact ⟨mk p1 hp1 true h1, mk q1 hq1 false h2⟩
      · exact absurd (h1.trans h2.symm) hne'
    show 0 < (if val c p then (F c : ℤ) else (T c : ℤ))
    split_ifs <;> omega
  · intro c _
    have : ∀ p, (if val c p then (F c : ℤ) else (T c : ℤ)) * (if lit c p % 2 = 0 then (1 : ℤ) else -1)
        * (if A (lit c p / 2) then (1 : ℤ) else -1) = if val c p = true then (F c : ℤ) else -(T c : ℤ) := by
      intro p
      rw [mul_assoc, key]
      split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul, smul_neg]
    simp only [hT, hF]
    ring
  · intro v
    by_cases h : A v <;> simp [h]
