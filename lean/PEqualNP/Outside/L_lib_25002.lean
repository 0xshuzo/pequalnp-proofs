import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25002_aux

open PEqualNP.UniformTemplate

/-! ### bits of `maskOf` -/

theorem testBit_foldMask (p : ℕ → Bool) (t : ℕ) (l : List ℕ) (m : ℕ) :
    Nat.testBit (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) m) t =
      (m.testBit t || l.any (fun i => decide (i = t) && p i)) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    by_cases hi : p i = true
    · simp [hi, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [hi]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  rw [maskOf, testBit_foldMask]
  apply Bool.eq_iff_iff.mpr
  simp

/-! ### digits -/

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n := Nat.mod_lt _ hn

theorem setDig_split {n t a v : ℕ} :
    setDig n t a v = (n * (t / n ^ (a - 1) / n) + v) * n ^ (a - 1) + t % n ^ (a - 1) := by
  have h1 := Nat.div_add_mod t (n ^ (a - 1))
  have h2 := Nat.div_add_mod (t / n ^ (a - 1)) n
  unfold setDig dig
  generalize n ^ (a - 1) = p at *
  generalize t / p = q at *
  generalize t % p = R at *
  generalize q / n = A at *
  generalize q % n = d at *
  subst h1
  subst h2
  have e : p * (n * A + d) + R = (n * A * p + R) + d * p := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem setDig_div {n t a v : ℕ} (hn : 0 < n) :
    setDig n t a v / n ^ (a - 1) = n * (t / n ^ (a - 1) / n) + v := by
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  rw [setDig_split, Nat.add_comm, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

theorem setDig_mod {n t a v : ℕ} :
    setDig n t a v % n ^ (a - 1) = t % n ^ (a - 1) := by
  rw [setDig_split, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem setDig_self (n t a : ℕ) : setDig n t a (dig n t a) = t := by
  have h1 := Nat.div_add_mod t (n ^ (a - 1))
  have h2 := Nat.div_add_mod (t / n ^ (a - 1)) n
  rw [setDig_split]
  unfold dig
  rw [h2]
  calc (t / n ^ (a - 1)) * n ^ (a - 1) + t % n ^ (a - 1)
      = n ^ (a - 1) * (t / n ^ (a - 1)) + t % n ^ (a - 1) := by ring
    _ = t := h1

theorem setDig_setDig {n t a v v' : ℕ} (hn : 0 < n) (hv : v < n) :
    setDig n (setDig n t a v) a v' = setDig n t a v' := by
  have key : setDig n t a v / n ^ (a - 1) / n = t / n ^ (a - 1) / n := by
    rw [setDig_div hn, Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv,
      Nat.zero_add]
  rw [setDig_split, key, setDig_mod, ← setDig_split]

theorem testBit_ex (n r m a : ℕ) (prv : List ℕ) (w t : ℕ) :
    Nat.testBit (evalRule n r m prv [w] (Rule.ex a 1)) t =
      (decide (t < n ^ r) && (List.range n).any fun v => Nat.testBit w (setDig n t a v)) := by
  show Nat.testBit (maskOf (n ^ r) fun t => (List.range n).any fun v =>
    Nat.testBit w (setDig n t a v)) t = _
  rw [testBit_maskOf]

end PEqualNP.Outside.L_lib_25002_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25002_aux in
theorem PEqualNP.Outside.L_lib_25002 : ∀ (n r m a w : ℕ) (prv : List ℕ),
  let e : ℕ := PEqualNP.UniformTemplate.evalRule n r m prv [w] (PEqualNP.UniformTemplate.Rule.ex a 1);
  PEqualNP.UniformTemplate.evalRule n r m prv [e] (PEqualNP.UniformTemplate.Rule.ex a 1) = e ∧
  (1 ≤ n → ∀ t : ℕ, t < n ^ r → Nat.testBit w t = true → Nat.testBit e t = true) := by
  intro n r m a w prv e
  have he : evalRule n r m prv [w] (Rule.ex a 1) = e := rfl
  clear_value e
  have hE : ∀ t, Nat.testBit e t =
      (decide (t < n ^ r) && (List.range n).any fun v => Nat.testBit w (setDig n t a v)) := by
    intro t
    rw [← he, testBit_ex]
  refine ⟨?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_ex, hE]
    by_cases ht : t < n ^ r
    · simp only [ht, decide_true, Bool.true_and]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨v, hv, hb⟩
        rw [hE] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hb
        obtain ⟨_, v', hv', hb'⟩ := hb
        have hn : 0 < n := by omega
        rw [setDig_setDig hn hv] at hb'
        exact ⟨v', hv', hb'⟩
      · rintro ⟨v', hv', hb'⟩
        have hn : 0 < n := by omega
        refine ⟨dig n t a, dig_lt hn t a, ?_⟩
        rw [hE, setDig_self]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
        exact ⟨ht, v', hv', hb'⟩
    · simp [ht]
  · intro hn t ht hw
    rw [hE]
    simp only [ht, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
    exact ⟨dig n t a, dig_lt (by omega) t a, by rw [setDig_self]; exact hw⟩
