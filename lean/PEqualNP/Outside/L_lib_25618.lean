import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25618_aux

open PEqualNP.UniformTemplate

private theorem testBit_one_shift (x t : ℕ) :
    Nat.testBit (1 <<< x) t = decide (t = x) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : x ≤ t
  · simp only [decide_eq_true h, Bool.true_and]
    by_cases h2 : t = x
    · subst h2; simp
    · have hpos : t - x ≠ 0 := by omega
      have htb : Nat.testBit 1 (t - x) = false := by
        cases hsub : t - x with
        | zero => exact absurd hsub hpos
        | succ k => simp [Nat.testBit_succ]
      simp [htb, h2]
  · have hne : t ≠ x := by omega
    simp [h, hne]

private theorem testBit_maskOf_aux (l : List ℕ) (p : ℕ → Bool) (acc t : ℕ) :
    Nat.testBit (l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc) t =
      (Nat.testBit acc t || decide (t ∈ l ∧ p t = true)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Nat.testBit_or, testBit_one_shift]
      by_cases htx : t = x
      · subst htx; simp [hpx]
      · simp [htx]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      by_cases htx : t = x
      · subst htx; simp [hpxf]
      · simp [htx]

private theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  dsimp only [maskOf]
  rw [testBit_maskOf_aux]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_range]
  by_cases h : t < N
  · by_cases hp : p t = true
    · simp [h, hp]
    · have hpf : p t = false := Bool.eq_false_iff.mpr hp
      simp [h, hpf]
  · simp [h]

private theorem pairIdx_lt (n u v : ℕ) (huv : u < v) (hvn : v < n) :
    pairIdx u v < n * (n - 1) / 2 := by
  dsimp only [pairIdx]
  rw [Nat.min_eq_left (le_of_lt huv), Nat.max_eq_right (le_of_lt huv)]
  have h1 : v * (v - 1) / 2 + u < (v + 1) * v / 2 := by
    have h2 : v * (v - 1) + 2 * v = (v + 1) * v := by
      cases v with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hev : 2 ∣ v * (v - 1) := by
      cases v with
      | zero => exact dvd_zero 2
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    rcases hev with ⟨q, hq⟩
    have hq1 : v * (v - 1) / 2 = q := by rw [hq, Nat.mul_div_cancel_left q (by decide)]
    have hq2 : (v + 1) * v / 2 = q + v := by
      have : (v + 1) * v = 2 * (q + v) := by omega
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    omega
  have h2 : (v + 1) * v ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (v + 1) * v / 2 ≤ n * (n - 1) / 2 := Nat.div_le_div_right h2
  omega

private theorem pairIdx_inj (u1 v1 u2 v2 : ℕ) (h1 : u1 < v1) (h2 : u2 < v2)
    (heq : pairIdx u1 v1 = pairIdx u2 v2) : u1 = u2 ∧ v1 = v2 := by
  dsimp only [pairIdx] at heq
  rw [Nat.min_eq_left (le_of_lt h1), Nat.max_eq_right (le_of_lt h1),
      Nat.min_eq_left (le_of_lt h2), Nat.max_eq_right (le_of_lt h2)] at heq
  have hstep : ∀ a b, a < b → a * (a - 1) / 2 + a ≤ b * (b - 1) / 2 := by
    intro a b hab
    have hev : 2 ∣ a * (a - 1) := by
      cases a with
      | zero => exact dvd_zero 2
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    rcases hev with ⟨q, hq⟩
    have hq1 : a * (a - 1) / 2 = q := by rw [hq, Nat.mul_div_cancel_left q (by decide)]
    have hq2 : (a + 1) * a = 2 * (q + a) := by
      cases a with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel] at hq
        have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        omega
    have hq3 : (a + 1) * a / 2 = q + a := by rw [hq2, Nat.mul_div_cancel_left _ (by decide)]
    have hle : (a + 1) * a ≤ b * (b - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hdiv := Nat.div_le_div_right (c := 2) hle
    omega
  by_cases hv : v1 = v2
  · subst hv; exact ⟨by omega, rfl⟩
  · rcases lt_or_gt_of_ne hv with hlt | hgt
    · have := hstep v1 v2 hlt; omega
    · have := hstep v2 v1 hgt; omega

theorem main_25618 (R C : ℕ) (d : ℕ → ℕ → Fin 3) : ∃ m : ℕ,
    ∀ u v : ℕ, u < v → v < R * C →
      (adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2))) := by
  let n := R * C
  let cond : ℕ → ℕ → Prop := fun u v =>
    (v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨
    (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
    (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)
  let m := maskOf (n * (n - 1) / 2) fun idx =>
    (List.range n).any fun u => (List.range n).any fun v =>
      decide (u < v ∧ pairIdx u v = idx ∧ cond u v)
  refine ⟨m, ?_⟩
  intro u v huv hvn
  have hne : (u != v) = true := bne_iff_ne.mpr (ne_of_lt huv)
  have hadj : adj m u v = (u != v && Nat.testBit m (pairIdx u v)) := rfl
  rw [hadj, hne, Bool.true_and]
  dsimp only [m]
  rw [testBit_maskOf, decide_eq_true (pairIdx_lt n u v huv hvn), Bool.true_and]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨u', _, v', _, h1, h2, hc⟩
    rcases pairIdx_inj u' v' u v h1 huv h2 with ⟨rfl, rfl⟩
    exact hc
  · intro hc
    exact ⟨u, by omega, v, hvn, huv, rfl, hc⟩

end PEqualNP.Outside.L_lib_25618_aux

theorem PEqualNP.Outside.L_lib_25618 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3), ∃ m : ℕ,
  (∀ u v : ℕ, u < v → v < R * C → (PEqualNP.UniformTemplate.adj m u v = true ↔ ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨ (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨ (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) := by
  intro R C d
  exact PEqualNP.Outside.L_lib_25618_aux.main_25618 R C d
