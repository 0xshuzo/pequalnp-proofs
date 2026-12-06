import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25462

def pgA (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
  let L := 2 * ne
  (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
  (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
  (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
  (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
    (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
     ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))

lemma pg_local (nb ne w : ℕ) (inc : ℕ → ℕ → ℕ) (c c' : ℕ → ℕ)
    (hcc : ∀ v : ℕ, v ≠ w → c v % 2 = c' v % 2) :
    ∀ x y : ℕ, ¬ (2 * ne ≤ x ∧ 2 * ne ≤ y ∧ (x - 2 * ne) / 8 = w ∧ (y - 2 * ne) / 8 = w) →
      (pgA nb ne inc c x y ↔ pgA nb ne inc c' x y) := by
  intro x y hnot
  dsimp [pgA]
  constructor <;> rintro (h | h | h | ⟨hx, hy, heq, hnb, h4⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨hx, hy, heq, hnb, ?_⟩))
    rcases h4 with h4a | ⟨hne, hpar⟩
    · exact Or.inl h4a
    · right
      refine ⟨hne, ?_⟩
      have hvw : (x - 2 * ne) / 8 ≠ w := fun hw => hnot ⟨hx, hy, hw, heq ▸ hw⟩
      have hmod := hcc _ hvw
      omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨hx, hy, heq, hnb, ?_⟩))
    rcases h4 with h4a | ⟨hne, hpar⟩
    · exact Or.inl h4a
    · right
      refine ⟨hne, ?_⟩
      have hvw : (x - 2 * ne) / 8 ≠ w := fun hw => hnot ⟨hx, hy, hw, heq ▸ hw⟩
      have hmod := hcc _ hvw
      omega

def pgTog (p e : ℕ) : ℕ :=
  if e / p % 2 = 0 then e + p else e - p

def pgFlE (inc : ℕ → ℕ → ℕ) (j0 e : ℕ) : ℕ :=
  if inc (e / 8) (2 * (e / 4 % 2) + 1) = j0 then
    pgTog 1 (if inc (e / 8) (2 * (e / 4 % 2)) = j0 then pgTog 2 e else e)
  else
    if inc (e / 8) (2 * (e / 4 % 2)) = j0 then pgTog 2 e else e

def pgFl (ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (x : ℕ) : ℕ :=
  let L := 2 * ne
  if x < L then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
  else L + pgFlE inc j0 (x - L)

lemma pgFlE_div8 (inc : ℕ → ℕ → ℕ) (j0 e : ℕ) :
    pgFlE inc j0 e / 8 = e / 8 := by
  dsimp [pgFlE, pgTog]
  split_ifs <;> omega

lemma pgFlE_half (inc : ℕ → ℕ → ℕ) (j0 e : ℕ) :
    pgFlE inc j0 e / 4 % 2 = e / 4 % 2 := by
  dsimp [pgFlE, pgTog]
  split_ifs <;> omega

lemma pgFlE_bit1 (inc : ℕ → ℕ → ℕ) (j0 e : ℕ) :
    pgFlE inc j0 e / 2 % 2 =
      if inc (e / 8) (2 * (e / 4 % 2)) = j0 then 1 - e / 2 % 2 else e / 2 % 2 := by
  dsimp [pgFlE, pgTog]
  split_ifs <;> omega

lemma pgFlE_bit0 (inc : ℕ → ℕ → ℕ) (j0 e : ℕ) :
    pgFlE inc j0 e % 2 =
      if inc (e / 8) (2 * (e / 4 % 2) + 1) = j0 then 1 - e % 2 else e % 2 := by
  dsimp [pgFlE, pgTog]
  split_ifs <;> omega

lemma pgFlE_invol (inc : ℕ → ℕ → ℕ) (j0 e : ℕ) :
    pgFlE inc j0 (pgFlE inc j0 e) = e := by
  have hd : pgFlE inc j0 e / 8 = e / 8 := pgFlE_div8 inc j0 e
  have hh : pgFlE inc j0 e / 4 % 2 = e / 4 % 2 := pgFlE_half inc j0 e
  set y := pgFlE inc j0 e
  dsimp only [pgFlE]
  rw [hd, hh]
  dsimp only [y, pgFlE, pgTog]
  split_ifs <;> omega

lemma pg_involution (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) :
    ∀ x : ℕ, x < 2 * ne + 8 * nb →
      pgFl ne j0 inc x < 2 * ne + 8 * nb ∧
      pgFl ne j0 inc (pgFl ne j0 inc x) = x ∧
      (pgFl ne j0 inc x < 2 * ne ↔ x < 2 * ne) ∧
      (2 * ne ≤ x → (pgFl ne j0 inc x - 2 * ne) / 8 = (x - 2 * ne) / 8) := by
  intro x hx
  by_cases hlt : x < 2 * ne
  · have hfl_lt : pgFl ne j0 inc x < 2 * ne := by
      dsimp [pgFl]; split_ifs <;> omega
    have hfl_inv : pgFl ne j0 inc (pgFl ne j0 inc x) = x := by
      dsimp [pgFl]; split_ifs <;> omega
    exact ⟨by omega, hfl_inv, ⟨fun _ => hlt, fun _ => hfl_lt⟩, fun h => by omega⟩
  · have hge : 2 * ne ≤ x := by omega
    have hfl_eq : pgFl ne j0 inc x = 2 * ne + pgFlE inc j0 (x - 2 * ne) := by
      dsimp [pgFl]; exact ite_eq_right hlt
    have hdiv : pgFlE inc j0 (x - 2 * ne) / 8 = (x - 2 * ne) / 8 :=
      pgFlE_div8 inc j0 (x - 2 * ne)
    have hlt_b : pgFl ne j0 inc x < 2 * ne + 8 * nb := by
      rw [hfl_eq]; omega
    have hfl_ge : ¬ pgFl ne j0 inc x < 2 * ne := by
      rw [hfl_eq]; omega
    have hfl_inv : pgFl ne j0 inc (pgFl ne j0 inc x) = x := by
      rw [hfl_eq]
      dsimp [pgFl]
      have hnot : ¬ 2 * ne + pgFlE inc j0 (x - 2 * ne) < 2 * ne := by omega
      rw [ite_eq_right hnot, Nat.add_sub_cancel_left, pgFlE_invol]
      omega
    refine ⟨hlt_b, hfl_inv, ⟨fun h => (hfl_ge h).elim, fun h => (hlt h).elim⟩, ?_⟩
    intro _
    rw [hfl_eq, Nat.add_sub_cancel_left, hdiv]


lemma pg_flip_mp (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) :
    ∀ x y : ℕ, pgA nb ne inc c x y →
      pgA nb ne inc
        (fun v => c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
          (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0))
        (pgFl ne j0 inc x) (pgFl ne j0 inc y) := by
  intro x y hxy
  have hlit : ∀ z, z < 2 * ne →
      pgFl ne j0 inc z < 2 * ne ∧
      pgFl ne j0 inc z / 2 = z / 2 ∧
      pgFl ne j0 inc z % 2 = if z / 2 = j0 then 1 - z % 2 else z % 2 := by
    intro z hz
    dsimp [pgFl]; split_ifs <;> omega
  have hext : ∀ z, 2 * ne ≤ z → pgFl ne j0 inc z = 2 * ne + pgFlE inc j0 (z - 2 * ne) := by
    intro z hz
    have hnot : ¬ z < 2 * ne := by omega
    dsimp [pgFl]; exact ite_eq_right hnot
  rcases hxy with ⟨hx, hy, hdiv, hne⟩ | ⟨hx, hy, hnb, hslot⟩ | ⟨hy, hx, hnb, hslot⟩ | ⟨hx, hy, hveq, hnb, hcase⟩
  · left
    obtain ⟨hfx, hfx2, hfxm⟩ := hlit x hx
    obtain ⟨hfy, hfy2, hfym⟩ := hlit y hy
    refine ⟨hfx, hfy, by omega, ?_⟩
    intro heq
    have hm : pgFl ne j0 inc x % 2 = pgFl ne j0 inc y % 2 := congrArg (· % 2) heq
    rw [hfxm, hfym, hdiv] at hm
    split_ifs at hm <;> omega
  · right; left
    obtain ⟨hfx, hfx2, hfxm⟩ := hlit x hx
    have hfy := hext y hy
    rw [hfy, Nat.add_sub_cancel_left, pgFlE_div8, pgFlE_half, pgFlE_bit1, pgFlE_bit0]
    refine ⟨hfx, by omega, hnb, ?_⟩
    rcases hslot with ⟨hi, hb⟩ | ⟨hi, hb⟩
    · left
      refine ⟨by omega, ?_⟩
      rw [hfxm, ← hi]
      split_ifs <;> omega
    · right
      refine ⟨by omega, ?_⟩
      rw [hfxm, ← hi]
      split_ifs <;> omega
  · right; right; left
    obtain ⟨hfy, hfy2, hfym⟩ := hlit y hy
    have hfx := hext x hx
    rw [hfx, Nat.add_sub_cancel_left, pgFlE_div8, pgFlE_half, pgFlE_bit1, pgFlE_bit0]
    refine ⟨hfy, by omega, hnb, ?_⟩
    rcases hslot with ⟨hi, hb⟩ | ⟨hi, hb⟩
    · left
      refine ⟨by omega, ?_⟩
      rw [hfym, ← hi]
      split_ifs <;> omega
    · right
      refine ⟨by omega, ?_⟩
      rw [hfym, ← hi]
      split_ifs <;> omega
  · right; right; right
    have hfx := hext x hx
    have hfy := hext y hy
    rw [hfx, hfy, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        pgFlE_div8, pgFlE_div8, pgFlE_half, pgFlE_half,
        pgFlE_bit1, pgFlE_bit1, pgFlE_bit0, pgFlE_bit0]
    refine ⟨by omega, by omega, hveq, hnb, ?_⟩
    rcases hcase with ⟨hh, hb0, hb1⟩ | ⟨hh, hpar⟩
    · left
      rw [hveq, hh]
      refine ⟨rfl, ?_, ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
    · right
      refine ⟨hh, ?_⟩
      rw [← hveq]
      set v := (x - 2 * ne) / 8
      set hx4 := (x - 2 * ne) / 4 % 2
      set hy4 := (y - 2 * ne) / 4 % 2
      have hcases : (hx4 = 0 ∧ hy4 = 1) ∨ (hx4 = 1 ∧ hy4 = 0) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0, h1]
        simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
        split_ifs <;> omega
      · rw [h1, h0]
        simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
        split_ifs <;> omega

lemma pg_flip (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) :
    ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb →
      (pgA nb ne inc c x y ↔
        pgA nb ne inc
          (fun v => c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
            (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0))
          (pgFl ne j0 inc x) (pgFl ne j0 inc y)) := by
  intro x y hx hy
  constructor
  · exact pg_flip_mp nb ne j0 inc c x y
  · intro h
    have h2 := pg_flip_mp nb ne j0 inc
      (fun v => c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
        (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0))
      (pgFl ne j0 inc x) (pgFl ne j0 inc y) h
    rw [(pg_involution nb ne j0 inc x hx).2.1, (pg_involution nb ne j0 inc y hy).2.1] at h2
    have hmod : ∀ v : ℕ, v ≠ nb →
        (c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
          (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0) +
          (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
          (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0)) % 2 = c v % 2 := by
      intro v _; omega
    have hnot : ¬ (2 * ne ≤ x ∧ 2 * ne ≤ y ∧ (x - 2 * ne) / 8 = nb ∧ (y - 2 * ne) / 8 = nb) := by
      intro hbad; omega
    exact (pg_local nb ne nb inc _ c hmod x y hnot).mp h2

open PEqualNP.UniformTemplate

lemma bf_mul_pow_pred (n a : ℕ) (ha : 1 ≤ a) : n * n ^ (a - 1) = n ^ a := by
  cases a with
  | zero => omega
  | succ k => simp [Nat.pow_succ']

lemma bf_dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n :=
  Nat.mod_lt _ (by omega)

lemma bf_dig_decomp (n t a : ℕ) :
    t = (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) +
        dig n t a * n ^ (a - 1) + t % n ^ (a - 1) := by
  have h1 : t = (t / n ^ (a - 1)) * n ^ (a - 1) + t % n ^ (a - 1) := by
    have := Nat.div_add_mod t (n ^ (a - 1))
    linarith
  have h2 : t / n ^ (a - 1) = (t / n ^ (a - 1) / n) * n + (t / n ^ (a - 1)) % n := by
    have := Nat.div_add_mod (t / n ^ (a - 1)) n
    linarith
  have h3 : t / n ^ (a - 1) / n = t / (n * n ^ (a - 1)) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [h3] at h2
  dsimp [dig]
  calc
    t = ((t / (n * n ^ (a - 1))) * n + (t / n ^ (a - 1)) % n) * n ^ (a - 1) + t % n ^ (a - 1) := by
      rw [← h2]; exact h1
    _ = (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) +
        (t / n ^ (a - 1)) % n * n ^ (a - 1) + t % n ^ (a - 1) := by ring

lemma bf_setDig_eq (n t a v : ℕ) :
    setDig n t a v =
      (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) +
      v * n ^ (a - 1) + t % n ^ (a - 1) := by
  have h := bf_dig_decomp n t a
  dsimp [setDig]
  have hsub : t - dig n t a * n ^ (a - 1) =
      (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + t % n ^ (a - 1) :=
    Nat.sub_eq_of_eq_add (by linarith)
  rw [hsub]
  omega

lemma bf_setDig_lt (n r t a v : ℕ) (hn : 1 ≤ n) (ha1 : 1 ≤ a) (har : a ≤ r)
    (ht : t < n ^ r) (hv : v < n) :
    setDig n t a v < n ^ r := by
  rw [bf_setDig_eq n t a v]
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos (by omega)
  have hrem : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hP
  have hpow : n ^ r = n ^ (r - a) * (n * n ^ (a - 1)) := by
    rw [bf_mul_pow_pred n a ha1, ← Nat.pow_add, Nat.sub_add_cancel har]
  have hq : t / (n * n ^ (a - 1)) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [← hpow]
    exact ht
  have hle : t / (n * n ^ (a - 1)) + 1 ≤ n ^ (r - a) := hq
  calc
    (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + v * n ^ (a - 1) + t % n ^ (a - 1)
      < (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + v * n ^ (a - 1) + n ^ (a - 1) := by omega
    _ = (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + (v + 1) * n ^ (a - 1) := by ring
    _ ≤ (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + n * n ^ (a - 1) := by
      have : (v + 1) * n ^ (a - 1) ≤ n * n ^ (a - 1) := Nat.mul_le_mul_right _ hv
      omega
    _ = (t / (n * n ^ (a - 1)) + 1) * (n * n ^ (a - 1)) := by ring
    _ ≤ n ^ (r - a) * (n * n ^ (a - 1)) := Nat.mul_le_mul_right _ hle
    _ = n ^ r := hpow.symm

lemma bf_dig_setDig_self (n t a v : ℕ) (hn : 1 ≤ n) (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  rw [bf_setDig_eq n t a v]
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos (by omega)
  have hrem : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hP
  dsimp [dig]
  have hrew :
      (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + v * n ^ (a - 1) + t % n ^ (a - 1) =
      t % n ^ (a - 1) + ((t / (n * n ^ (a - 1))) * n + v) * n ^ (a - 1) := by ring
  rw [hrew, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hrem, Nat.zero_add,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]

lemma bf_dig_setDig_ne (n t a b v : ℕ) (hn : 1 ≤ n) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hne : b ≠ a) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos (by omega)
  have hQ : 0 < n ^ (b - 1) := Nat.pow_pos (by omega)
  by_cases hba : b < a
  · have hpow : n ^ (a - 1) = n ^ (a - 1 - b) * (n * n ^ (b - 1)) := by
      rw [bf_mul_pow_pred n b hb1, ← Nat.pow_add]
      congr 1; omega
    have hdvd : n * n ^ (b - 1) ∣ n ^ (a - 1) := ⟨n ^ (a - 1 - b), by rw [hpow, Nat.mul_comm]⟩
    have hrem : setDig n t a v % (n * n ^ (b - 1)) = t % (n * n ^ (b - 1)) := by
      rw [bf_setDig_eq n t a v]
      conv_rhs => rw [bf_dig_decomp n t a]
      rcases hdvd with ⟨c, hc⟩
      have h1 : (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + v * n ^ (a - 1) + t % n ^ (a - 1) =
          t % n ^ (a - 1) + (n * n ^ (b - 1)) * (t / (n * n ^ (a - 1)) * (n * c) + v * c) := by
        rw [hc]; ring
      have h2 : (t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)) + dig n t a * n ^ (a - 1) + t % n ^ (a - 1) =
          t % n ^ (a - 1) + (n * n ^ (b - 1)) * (t / (n * n ^ (a - 1)) * (n * c) + dig n t a * c) := by
        rw [hc]; ring
      rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    have hmod : ∀ x : ℕ, (x / n ^ (b - 1)) % n = (x % (n * n ^ (b - 1))) / n ^ (b - 1) := by
      intro x
      have hx := bf_dig_decomp n x b
      dsimp [dig] at hx
      have hlt : (x / n ^ (b - 1)) % n * n ^ (b - 1) + x % n ^ (b - 1) < n * n ^ (b - 1) := by
        have h1 : (x / n ^ (b - 1)) % n + 1 ≤ n := Nat.mod_lt _ (by omega)
        have h2 : x % n ^ (b - 1) < n ^ (b - 1) := Nat.mod_lt _ hQ
        calc
          (x / n ^ (b - 1)) % n * n ^ (b - 1) + x % n ^ (b - 1)
            < (x / n ^ (b - 1)) % n * n ^ (b - 1) + n ^ (b - 1) := by omega
          _ = ((x / n ^ (b - 1)) % n + 1) * n ^ (b - 1) := by ring
          _ ≤ n * n ^ (b - 1) := Nat.mul_le_mul_right _ h1
      have hxm : x % (n * n ^ (b - 1)) = (x / n ^ (b - 1)) % n * n ^ (b - 1) + x % n ^ (b - 1) := by
        conv_lhs => rw [hx]
        rw [Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hxm, Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt (Nat.mod_lt _ hQ), Nat.zero_add]
    dsimp [dig]
    rw [hmod, hmod, hrem]
  · have hab : a < b := by omega
    have hpow : n ^ (b - 1) = (n * n ^ (a - 1)) * n ^ (b - 1 - a) := by
      rw [bf_mul_pow_pred n a ha1, ← Nat.pow_add]
      congr 1; omega
    have hsmall : ∀ u : ℕ, u < n → u * n ^ (a - 1) + t % n ^ (a - 1) < n * n ^ (a - 1) := by
      intro u hu
      have hrem : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hP
      have h1 : u + 1 ≤ n := hu
      calc
        u * n ^ (a - 1) + t % n ^ (a - 1)
          < u * n ^ (a - 1) + n ^ (a - 1) := by omega
        _ = (u + 1) * n ^ (a - 1) := by ring
        _ ≤ n * n ^ (a - 1) := Nat.mul_le_mul_right _ h1
    have hdiv_eq : setDig n t a v / n ^ (b - 1) = t / n ^ (b - 1) := by
      have hsplit : ∀ x, x / n ^ (b - 1) = (x / (n * n ^ (a - 1))) / n ^ (b - 1 - a) :=
        fun x => by rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [hsplit, hsplit]
      congr 1
      rw [bf_setDig_eq n t a v]
      conv_rhs => rw [bf_dig_decomp n t a]
      have hpos : 0 < n * n ^ (a - 1) := by positivity
      rw [Nat.add_assoc, Nat.add_assoc]
      rw [Nat.add_comm ((t / (n * n ^ (a - 1))) * (n * n ^ (a - 1))),
          Nat.add_comm ((t / (n * n ^ (a - 1))) * (n * n ^ (a - 1)))]
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos]
      rw [Nat.div_eq_of_lt (hsmall v hv), Nat.div_eq_of_lt (hsmall (dig n t a) (bf_dig_lt n t a hn))]
    dsimp [dig]
    rw [hdiv_eq]

def bfMkConst (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, p => p + n * bfMkConst n r p

lemma bfMkConst_lt (n : ℕ) (hn : 1 ≤ n) : ∀ r p, p < n → bfMkConst n r p < n ^ r
  | 0, _, _ => by simp [bfMkConst]
  | r + 1, p, hp => by
    have hr := bfMkConst_lt n hn r p hp
    dsimp [bfMkConst]
    rw [Nat.pow_succ']
    have hle : bfMkConst n r p + 1 ≤ n ^ r := hr
    calc
      p + n * bfMkConst n r p < n + n * bfMkConst n r p := by omega
      _ = n * (bfMkConst n r p + 1) := by ring
      _ ≤ n * n ^ r := Nat.mul_le_mul_left _ hle

lemma bf_dig_mkConst (n : ℕ) (hn : 1 ≤ n) :
    ∀ r p, p < n → ∀ a, 1 ≤ a → a ≤ r → dig n (bfMkConst n r p) a = p
  | 0, _, _, a, ha1, har => by omega
  | r + 1, p, hp, a, ha1, har => by
    cases a with
    | zero => omega
    | succ a' =>
      cases a' with
      | zero =>
        dsimp [dig, bfMkConst]
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
      | succ a'' =>
        have ih := bf_dig_mkConst n hn r p hp (a'' + 1) (by omega) (by omega)
        dsimp [dig, bfMkConst] at ih ⊢
        have hpow : n ^ (a'' + 1) = n * n ^ a'' := by rw [Nat.pow_succ']
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hp, Nat.zero_add]
        exact ih

lemma vmap_back_forth (r n m m' : ℕ) (P : (ℕ → ℕ) → (ℕ → Prop) → Prop)
    (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hbij : ∀ f B, P f B → (∀ q : ℕ, q < n → f q < n) ∧ (∀ p : ℕ, p < n → ∃ q : ℕ, q < n ∧ f q = p) ∧ (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q'))
    (hadj : ∀ f B, P f B → ∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → adj m (f q) (f q') = adj m' q q')
    (hmove : ∀ f B, P f B → ∀ S : Finset ℕ, S.card + 1 ≤ r → (∀ p ∈ S, p < n ∧ ¬ B p) →
      ∃ f' B', P f' B' ∧ (∀ p ∈ S, ¬ B' p) ∧ (∀ p : ℕ, p < n → B p → ¬ B' p) ∧ (∀ q : ℕ, q < n → f q ∈ S → f' q = f q) ∧ (∀ q : ℕ, q < n → B (f q) → B (f' q)))
    (hstart : ∃ f B, P f B ∧ ∃ p : ℕ, p < n ∧ ¬ B p) :
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
         adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∃ s t : ℕ, Z s t) := by
  let Z : ℕ → ℕ → Prop := fun s t =>
    s < n ^ r ∧ t < n ^ r ∧
    ∃ f B, P f B ∧ ∀ a : ℕ, 1 ≤ a → a ≤ r → dig n s a = f (dig n t a) ∧ ¬ B (dig n s a)
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hZ; exact ⟨hZ.1, hZ.2.1⟩
  · intro s t ⟨_, _, f, B, hP, hst⟩ a b ha1 har hb1 hbr
    have hta : dig n t a < n := bf_dig_lt n t a hn
    have htb : dig n t b < n := bf_dig_lt n t b hn
    obtain ⟨hsa, hba⟩ := hst a ha1 har
    obtain ⟨hsb, hbb⟩ := hst b hb1 hbr
    rw [hsa] at hba; rw [hsb] at hbb; rw [hsa, hsb]
    exact ⟨⟨fun h => (hbij f B hP).2.2 _ _ hta htb h, fun h => congrArg f h⟩, hadj f B hP _ _ hta htb hba hbb⟩
  · intro s t ⟨hs, ht, f, B, hP, hst⟩ a v ha1 har hv
    by_cases hBv : B v
    · let S : Finset ℕ := ((Finset.range r).filter (fun j => j + 1 ≠ a)).image (fun j => dig n s (j + 1))
      have hScard : S.card + 1 ≤ r := by
        have h1 : S.card ≤ ((Finset.range r).filter (fun j => j + 1 ≠ a)).card := Finset.card_image_le
        have hmem : a - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hsub : (Finset.range r).filter (fun j => j + 1 ≠ a) ⊆ (Finset.range r).erase (a - 1) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hj.1⟩
        have h2 : ((Finset.range r).filter (fun j => j + 1 ≠ a)).card ≤ ((Finset.range r).erase (a - 1)).card :=
          Finset.card_le_card hsub
        have h3 : ((Finset.range r).erase (a - 1)).card = r - 1 := by
          rw [Finset.card_erase_of_mem hmem, Finset.card_range]
        omega
      have hSprop : ∀ p ∈ S, p < n ∧ ¬ B p := by
        intro p hp
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
        rcases hp with ⟨j, ⟨hjr, _⟩, rfl⟩
        exact ⟨bf_dig_lt n s (j + 1) hn, (hst (j + 1) (by omega) (by omega)).2⟩
      obtain ⟨f', B', hP', hSB', hBB', hagree, _⟩ := hmove f B hP S hScard hSprop
      have hvB' : ¬ B' v := hBB' v hv hBv
      obtain ⟨w, hw, hfw⟩ := (hbij f' B' hP').2.1 v hv
      refine ⟨w, hw, bf_setDig_lt n r s a v hn ha1 har hs hv, bf_setDig_lt n r t a w hn ha1 har ht hw,
        f', B', hP', ?_⟩
      intro b hb1 hbr
      by_cases hba : b = a
      · subst b
        rw [bf_dig_setDig_self n s a v hn hv, bf_dig_setDig_self n t a w hn hw]
        exact ⟨hfw.symm, hvB'⟩
      · rw [bf_dig_setDig_ne n s a b v hn ha1 hb1 hba hv, bf_dig_setDig_ne n t a b w hn ha1 hb1 hba hw]
        have hmemS : dig n s b ∈ S := by
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          exact ⟨b - 1, ⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel hb1]⟩
        obtain ⟨hsb, _⟩ := hst b hb1 hbr
        have hf'eq : f' (dig n t b) = f (dig n t b) :=
          hagree (dig n t b) (bf_dig_lt n t b hn) (hsb ▸ hmemS)
        exact ⟨hsb.trans hf'eq.symm, hSB' _ hmemS⟩
    · obtain ⟨w, hw, hfw⟩ := (hbij f B hP).2.1 v hv
      refine ⟨w, hw, bf_setDig_lt n r s a v hn ha1 har hs hv, bf_setDig_lt n r t a w hn ha1 har ht hw,
        f, B, hP, ?_⟩
      intro b hb1 hbr
      by_cases hba : b = a
      · subst b
        rw [bf_dig_setDig_self n s a v hn hv, bf_dig_setDig_self n t a w hn hw]
        exact ⟨hfw.symm, hBv⟩
      · rw [bf_dig_setDig_ne n s a b v hn ha1 hb1 hba hv, bf_dig_setDig_ne n t a b w hn ha1 hb1 hba hw]
        exact hst b hb1 hbr
  · intro s t ⟨hs, ht, f, B, hP, hst⟩ a w ha1 har hw
    by_cases hBfw : B (f w)
    · let S : Finset ℕ := ((Finset.range r).filter (fun j => j + 1 ≠ a)).image (fun j => dig n s (j + 1))
      have hScard : S.card + 1 ≤ r := by
        have h1 : S.card ≤ ((Finset.range r).filter (fun j => j + 1 ≠ a)).card := Finset.card_image_le
        have hmem : a - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hsub : (Finset.range r).filter (fun j => j + 1 ≠ a) ⊆ (Finset.range r).erase (a - 1) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hj.1⟩
        have h2 : ((Finset.range r).filter (fun j => j + 1 ≠ a)).card ≤ ((Finset.range r).erase (a - 1)).card :=
          Finset.card_le_card hsub
        have h3 : ((Finset.range r).erase (a - 1)).card = r - 1 := by
          rw [Finset.card_erase_of_mem hmem, Finset.card_range]
        omega
      have hSprop : ∀ p ∈ S, p < n ∧ ¬ B p := by
        intro p hp
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
        rcases hp with ⟨j, ⟨hjr, _⟩, rfl⟩
        exact ⟨bf_dig_lt n s (j + 1) hn, (hst (j + 1) (by omega) (by omega)).2⟩
      obtain ⟨f', B', hP', hSB', hBB', hagree, hkeepB⟩ := hmove f B hP S hScard hSprop
      have hfw'lt : f' w < n := (hbij f' B' hP').1 w hw
      have hfw'B : B (f' w) := hkeepB w hw hBfw
      have hfw'B' : ¬ B' (f' w) := hBB' (f' w) hfw'lt hfw'B
      refine ⟨f' w, hfw'lt, bf_setDig_lt n r s a (f' w) hn ha1 har hs hfw'lt, bf_setDig_lt n r t a w hn ha1 har ht hw,
        f', B', hP', ?_⟩
      intro b hb1 hbr
      by_cases hba : b = a
      · subst b
        rw [bf_dig_setDig_self n s a (f' w) hn hfw'lt, bf_dig_setDig_self n t a w hn hw]
        exact ⟨rfl, hfw'B'⟩
      · rw [bf_dig_setDig_ne n s a b (f' w) hn ha1 hb1 hba hfw'lt, bf_dig_setDig_ne n t a b w hn ha1 hb1 hba hw]
        have hmemS : dig n s b ∈ S := by
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          exact ⟨b - 1, ⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel hb1]⟩
        obtain ⟨hsb, _⟩ := hst b hb1 hbr
        have hf'eq : f' (dig n t b) = f (dig n t b) :=
          hagree (dig n t b) (bf_dig_lt n t b hn) (hsb ▸ hmemS)
        exact ⟨hsb.trans hf'eq.symm, hSB' _ hmemS⟩
    · have hfwlt : f w < n := (hbij f B hP).1 w hw
      refine ⟨f w, hfwlt, bf_setDig_lt n r s a (f w) hn ha1 har hs hfwlt, bf_setDig_lt n r t a w hn ha1 har ht hw,
        f, B, hP, ?_⟩
      intro b hb1 hbr
      by_cases hba : b = a
      · subst b
        rw [bf_dig_setDig_self n s a (f w) hn hfwlt, bf_dig_setDig_self n t a w hn hw]
        exact ⟨rfl, hBfw⟩
      · rw [bf_dig_setDig_ne n s a b (f w) hn ha1 hb1 hba hfwlt, bf_dig_setDig_ne n t a b w hn ha1 hb1 hba hw]
        exact hst b hb1 hbr
  · obtain ⟨f, B, hP, p, hp, hBp⟩ := hstart
    obtain ⟨q, hq, hfq⟩ := (hbij f B hP).2.1 p hp
    refine ⟨bfMkConst n r p, bfMkConst n r q,
      bfMkConst_lt n hn r p hp, bfMkConst_lt n hn r q hq, f, B, hP, ?_⟩
    intro a ha1 har
    rw [bf_dig_mkConst n hn r p hp a ha1 har, bf_dig_mkConst n hn r q hq a ha1 har]
    exact ⟨hfq.symm, hBp⟩

lemma pg_congr_lt (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c1 c2 : ℕ → ℕ)
    (hcc : ∀ v : ℕ, v < nb → c1 v % 2 = c2 v % 2) :
    ∀ x y : ℕ, pgA nb ne inc c1 x y ↔ pgA nb ne inc c2 x y := by
  intro x y
  dsimp [pgA]
  constructor <;> rintro (h | h | h | ⟨hx, hy, heq, hnb, h4⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨hx, hy, heq, hnb, ?_⟩))
    rcases h4 with h4a | ⟨hne, hpar⟩
    · exact Or.inl h4a
    · right; refine ⟨hne, ?_⟩; have hmod := hcc _ hnb; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨hx, hy, heq, hnb, ?_⟩))
    rcases h4 with h4a | ⟨hne, hpar⟩
    · exact Or.inl h4a
    · right; refine ⟨hne, ?_⟩; have hmod := hcc _ hnb; omega

lemma deg2_unique_slot (nb ne j : ℕ) (inc : ℕ → ℕ → ℕ)
    (hdeg2 : ∀ j' : ℕ, j' < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j')).card = 2)
    (hj : j < ne) (v1 i1 v2 i2 : ℕ)
    (hv1 : v1 < nb) (hi1 : i1 < 4) (hv2 : v2 < nb) (hi2 : i2 < 4)
    (hne : v1 ≠ v2) (heq1 : inc v1 i1 = j) (heq2 : inc v2 i2 = j) :
    ∀ v k : ℕ, v < nb → k < 4 → inc v k = j → (v = v1 ∧ k = i1) ∨ (v = v2 ∧ k = i2) := by
  let F := (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)
  have hmem1 : (v1, i1) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hv1, hi1⟩, heq1⟩
  have hmem2 : (v2, i2) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hv2, hi2⟩, heq2⟩
  have hsub : ({(v1, i1), (v2, i2)} : Finset (ℕ × ℕ)) ⊆ F := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hpair_ne : (v1, i1) ≠ (v2, i2) := fun h => hne (congrArg Prod.fst h)
  have hcard : ({(v1, i1), (v2, i2)} : Finset (ℕ × ℕ)).card = 2 := Finset.card_pair hpair_ne
  have hFeq : ({(v1, i1), (v2, i2)} : Finset (ℕ × ℕ)) = F :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hdeg2 j hj])
  intro v k hv hk hinc
  have hmem : (v, k) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hv, hk⟩, hinc⟩
  rw [← hFeq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  exact hmem

lemma pg_escape_bf (r nb ne w0 m m' : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (hr : 1 ≤ r) (hw0 : w0 < nb)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hdeg2 : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2)
    (hnb : ∀ v : ℕ, v < nb → r ≤ ((Finset.range nb).filter (fun u => u ≠ v ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc v i = inc u i')).card)
    (hm : ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb → (adj m x y = true ↔ pgA nb ne inc c x y))
    (hm' : ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb → (adj m' x y = true ↔ pgA nb ne inc (fun v => c v + (if v = w0 then 1 else 0)) x y)) :
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < (2 * ne + 8 * nb) ^ r ∧ t < (2 * ne + 8 * nb) ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((dig (2 * ne + 8 * nb) s a = dig (2 * ne + 8 * nb) s b ↔ dig (2 * ne + 8 * nb) t a = dig (2 * ne + 8 * nb) t b) ∧
         adj m (dig (2 * ne + 8 * nb) s a) (dig (2 * ne + 8 * nb) s b) = adj m' (dig (2 * ne + 8 * nb) t a) (dig (2 * ne + 8 * nb) t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < (2 * ne + 8 * nb) → ∃ w : ℕ, w < (2 * ne + 8 * nb) ∧ Z (setDig (2 * ne + 8 * nb) s a v) (setDig (2 * ne + 8 * nb) t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < (2 * ne + 8 * nb) → ∃ v : ℕ, v < (2 * ne + 8 * nb) ∧ Z (setDig (2 * ne + 8 * nb) s a v) (setDig (2 * ne + 8 * nb) t a w)) ∧
      (∃ s t : ℕ, Z s t) := by
  let n := 2 * ne + 8 * nb
  have hn : 1 ≤ n := by dsimp [n]; omega
  let P : (ℕ → ℕ) → (ℕ → Prop) → Prop := fun f B =>
    ∃ w < nb,
      B = (fun x => 2 * ne ≤ x ∧ (x - 2 * ne) / 8 = w) ∧
      (∀ q : ℕ, q < n → f q < n) ∧
      (∀ p : ℕ, p < n → ∃ q : ℕ, q < n ∧ f q = p) ∧
      (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q') ∧
      (∀ x y : ℕ, x < n → y < n →
        (pgA nb ne inc (fun v => c v + (if v = w then 1 else 0)) (f x) (f y) ↔
         pgA nb ne inc (fun v => c v + (if v = w0 then 1 else 0)) x y))
  apply vmap_back_forth r n m m' P hr hn
  · rintro f B ⟨w, _, _, h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · rintro f B ⟨w, _, rfl, hlt, _, _, hiso⟩ q q' hq hq' hBq hBq'
    apply Bool.eq_iff_iff.mpr
    rw [hm (f q) (f q') (hlt q hq) (hlt q' hq'), hm' q q' hq hq', ← hiso q q' hq hq']
    have hmod : ∀ v : ℕ, v ≠ w → c v % 2 = (c v + (if v = w then 1 else 0)) % 2 := by
      intro v hvw; simp [hvw]
    have hnot : ¬ (2 * ne ≤ f q ∧ 2 * ne ≤ f q' ∧ (f q - 2 * ne) / 8 = w ∧ (f q' - 2 * ne) / 8 = w) := by
      rintro ⟨h1, _, h3, _⟩; exact hBq ⟨h1, h3⟩
    exact pg_local nb ne w inc c (fun v => c v + (if v = w then 1 else 0)) hmod (f q) (f q') hnot
  · rintro f B ⟨w, hw, rfl, hlt, hsurj, hinj, hiso⟩ S hScard hSprop
    classical
    let Nw := (Finset.range nb).filter (fun u => u ≠ w ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc w i = inc u i')
    let blk : ℕ → ℕ := fun p =>
      if 2 * ne ≤ p then (p - 2 * ne) / 8
      else if h : ∃ u < nb, u ≠ w ∧ ∃ i' < 4, inc u i' = p / 2 then Classical.choose h else 0
    have hcard_lt : (S.image blk).card < Nw.card := by
      have h1 : (S.image blk).card ≤ S.card := Finset.card_image_le
      have h2 : r ≤ Nw.card := hnb w hw
      omega
    have hex_u : ∃ u ∈ Nw, u ∉ S.image blk := by
      by_contra hall
      have hsub : Nw ⊆ S.image blk := fun u hu => by
        by_contra hnot
        exact hall ⟨u, hu, hnot⟩
      have hle : Nw.card ≤ (S.image blk).card := Finset.card_le_card hsub
      omega
    rcases hex_u with ⟨u, huNw, huNot⟩
    simp only [Nw, Finset.mem_filter, Finset.mem_range] at huNw
    rcases huNw with ⟨hu_nb, hu_ne, i, hi4, i', hi'4, hinc_eq⟩
    set j0 := inc w i
    have hj0_lt : j0 < ne := hinc w i hw hi4
    have huniq := deg2_unique_slot nb ne j0 inc hdeg2 hj0_lt w i u i' hw hi4 hu_nb hi'4 hu_ne.symm rfl hinc_eq.symm
    let f' : ℕ → ℕ := fun q => pgFl ne j0 inc (f q)
    let B' : ℕ → Prop := fun x => 2 * ne ≤ x ∧ (x - 2 * ne) / 8 = u
    have hfl_fix : ∀ p ∈ S, pgFl ne j0 inc p = p := by
      intro p hpS
      obtain ⟨hp_lt, hp_notB⟩ := hSprop p hpS
      by_cases hpL : p < 2 * ne
      · have hpj : p / 2 ≠ j0 := by
          intro heq
          have hex : ∃ u' < nb, u' ≠ w ∧ ∃ k' < 4, inc u' k' = p / 2 :=
            ⟨u, hu_nb, hu_ne, i', hi'4, hinc_eq.symm.trans heq.symm⟩
          have hch := Classical.choose_spec hex
          set u' := Classical.choose hex
          rcases hch with ⟨hu'_nb, hu'_ne, k', hk'4, hinc'⟩
          rcases huniq u' k' hu'_nb hk'4 (hinc'.trans heq) with ⟨hvw, _⟩ | ⟨hvu, _⟩
          · exact hu'_ne hvw
          · apply huNot
            refine Finset.mem_image.mpr ⟨p, hpS, ?_⟩
            dsimp [blk]
            have hnotge : ¬ 2 * ne ≤ p := by omega
            rw [ite_eq_right hnotge, dite_eq_left hex]
            exact hvu
        dsimp [pgFl]
        simp only [hpL, hpj, ↓reduceIte]
      · have hpge : 2 * ne ≤ p := by omega
        have hv_lt : (p - 2 * ne) / 8 < nb := by dsimp [n] at hp_lt; omega
        have hv_new : (p - 2 * ne) / 8 ≠ w := fun hw' => hp_notB ⟨hpge, hw'⟩
        have hv_neu : (p - 2 * ne) / 8 ≠ u := by
          intro hu'
          apply huNot
          refine Finset.mem_image.mpr ⟨p, hpS, ?_⟩
          dsimp [blk]
          simp only [hpge, ↓reduceIte]
          exact hu'
        have hno_slot : ∀ k < 4, inc ((p - 2 * ne) / 8) k ≠ j0 := by
          intro k hk hinc_k
          rcases huniq ((p - 2 * ne) / 8) k hv_lt hk hinc_k with ⟨hvw, _⟩ | ⟨hvu, _⟩
          · exact hv_new hvw
          · exact hv_neu hvu
        have h0 : inc ((p - 2 * ne) / 8) (2 * ((p - 2 * ne) / 4 % 2)) ≠ j0 := hno_slot _ (by omega)
        have h1 : inc ((p - 2 * ne) / 8) (2 * ((p - 2 * ne) / 4 % 2) + 1) ≠ j0 := hno_slot _ (by omega)
        dsimp [pgFl, pgFlE]
        rw [ite_eq_right hpL, ite_eq_right h1, ite_eq_right h0]
        omega
    refine ⟨f', B', ⟨u, hu_nb, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro q hq
      exact (pg_involution nb ne j0 inc (f q) (hlt q hq)).1
    · intro p hp
      obtain ⟨q, hq, hfq⟩ := hsurj (pgFl ne j0 inc p) (pg_involution nb ne j0 inc p hp).1
      refine ⟨q, hq, ?_⟩
      dsimp [f']
      rw [hfq, (pg_involution nb ne j0 inc p hp).2.1]
    · intro q q' hq hq' heq
      have h1 : pgFl ne j0 inc (pgFl ne j0 inc (f q)) = pgFl ne j0 inc (pgFl ne j0 inc (f q')) :=
        congrArg (pgFl ne j0 inc) heq
      rw [(pg_involution nb ne j0 inc (f q) (hlt q hq)).2.1,
          (pg_involution nb ne j0 inc (f q') (hlt q' hq')).2.1] at h1
      exact hinj q q' hq hq' h1
    · intro x y hx hy
      rw [← hiso x y hx hy]
      have hflip := pg_flip nb ne j0 inc (fun v => c v + (if v = w then 1 else 0)) (f x) (f y) (hlt x hx) (hlt y hy)
      rw [hflip]
      have hmod : ∀ v : ℕ, v < nb →
          (c v + (if v = w then 1 else 0) +
            (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
            (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0)) % 2 =
          (c v + (if v = u then 1 else 0)) % 2 := by
        intro v hv_lt
        by_cases hvw : v = w
        · subst hvw
          have hs : ∀ k < 4, inc v k = j0 ↔ k = i := by
            intro k hk
            constructor
            · intro h
              rcases huniq v k hv_lt hk h with ⟨_, hki⟩ | ⟨hvu, _⟩
              · exact hki
              · exact (hu_ne hvu.symm).elim
            · rintro rfl; rfl
          have h0 := hs 0 (by omega); have h1 := hs 1 (by omega)
          have h2 := hs 2 (by omega); have h3 := hs 3 (by omega)
          have hne_vu : v ≠ u := hu_ne.symm
          have hsum : (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
              (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0) = 1 := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
          rw [show c v + (if v = v then 1 else 0) +
              (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
              (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0) =
              c v + 1 + ((if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
              (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0)) by simp only [↓reduceIte]; omega]
          rw [hsum, ite_eq_right hne_vu]
          omega
        · by_cases hvu : v = u
          · subst hvu
            have hs : ∀ k < 4, inc v k = j0 ↔ k = i' := by
              intro k hk
              constructor
              · intro h
                rcases huniq v k hv_lt hk h with ⟨hvw', _⟩ | ⟨_, hki'⟩
                · exact (hvw hvw').elim
                · exact hki'
              · rintro rfl; exact hinc_eq.symm
            have h0 := hs 0 (by omega); have h1 := hs 1 (by omega)
            have h2 := hs 2 (by omega); have h3 := hs 3 (by omega)
            have hsum : (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
                (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0) = 1 := by
              have : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
            rw [show c v + (if v = w then 1 else 0) +
                (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
                (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0) =
                c v + (if v = w then 1 else 0) + ((if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
                (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0)) by omega]
            simp only [hsum, hvw, ↓reduceIte]
          · have hs : ∀ k < 4, inc v k ≠ j0 := by
              intro k hk h
              rcases huniq v k hv_lt hk h with ⟨hvw', _⟩ | ⟨hvu', _⟩
              · exact hvw hvw'
              · exact hvu hvu'
            have h0 := hs 0 (by omega); have h1 := hs 1 (by omega)
            have h2 := hs 2 (by omega); have h3 := hs 3 (by omega)
            simp [hvw, hvu, h0, h1, h2, h3]
      exact (pg_congr_lt nb ne inc _ _ hmod (f' x) (f' y)).symm
    · intro p hpS ⟨hpge, hpu⟩
      apply huNot
      refine Finset.mem_image.mpr ⟨p, hpS, ?_⟩
      dsimp [blk]; simp only [hpge, ↓reduceIte]; exact hpu
    · intro p _ ⟨_, hpw⟩ ⟨_, hpu⟩
      exact hu_ne (hpu.symm.trans hpw)
    · intro q _ hfqS
      exact hfl_fix (f q) hfqS
    · intro q hq ⟨hge, hdiv⟩
      have hinv := pg_involution nb ne j0 inc (f q) (hlt q hq)
      exact ⟨by dsimp [f']; by_contra hlt'; exact absurd (hinv.2.2.1.mp (by omega)) (by omega),
             by dsimp [f']; rw [hinv.2.2.2 hge, hdiv]⟩
  · refine ⟨id, fun x => 2 * ne ≤ x ∧ (x - 2 * ne) / 8 = w0,
      ⟨w0, hw0, rfl, fun q hq => hq, fun p hp => ⟨p, hp, rfl⟩, fun _ _ _ _ h => h, fun _ _ _ _ => Iff.rfl⟩,
      0, ?_, ?_⟩
    · dsimp [n]; omega
    · have hne_pos : 0 < ne := by
        have := hinc w0 0 hw0 (by omega); omega
      intro h; omega


def omitCol (p : Bool → Fin 3) : Fin 3 :=
  ⟨(3 - (p false).val - (p true).val) % 3, Nat.mod_lt _ (by decide)⟩

lemma omitCol_ne (p : Bool → Fin 3) (hp : p false ≠ p true) :
    ∀ t : Bool, p t ≠ omitCol p := by
  have h0 : (p false).val < 3 := (p false).isLt
  have h1 : (p true).val < 3 := (p true).isLt
  have hne : (p false).val ≠ (p true).val := fun h => hp (Fin.ext h)
  intro t
  cases t <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp [omitCol] at hv <;> omega

lemma half_same_omit (p0 p1 : Bool → Fin 3) (m : Bool → Bool → Fin 3)
    (hp0 : p0 false ≠ p0 true) (hp1 : p1 false ≠ p1 true)
    (hm : ∀ a b, m a b ≠ p0 a ∧ m a b ≠ p1 b)
    (hmatch : ∀ b, m false b ≠ m true b)
    (hsame : omitCol p0 = omitCol p1) :
    let k := omitCol p0
    (∀ a b, m a b = k ↔ p0 a ≠ p1 b) ∧
    (∀ x : Fin 3, x ≠ k → ∃ a b, p0 a = p1 b ∧ m a b = x) ∧
    (∀ a b, (p0 a = p1 b) ↔ ((p0 false = p1 false) ↔ (a = b))) := by
  intro k
  have hk0 : ∀ t, p0 t ≠ k := omitCol_ne p0 hp0
  have hk1 : ∀ t, p1 t ≠ k := fun t => by dsimp [k]; rw [hsame]; exact omitCol_ne p1 hp1 t
  have hpair_eq : ∀ a b, (p0 a = p1 b) ↔ ((p0 false = p1 false) ↔ (a = b)) := by
    have hk : k.val < 3 := k.isLt
    have ha0 : (p0 false).val < 3 := (p0 false).isLt
    have ha1 : (p0 true).val < 3 := (p0 true).isLt
    have hb0 : (p1 false).val < 3 := (p1 false).isLt
    have hb1 : (p1 true).val < 3 := (p1 true).isLt
    have hne0 : (p0 false).val ≠ (p0 true).val := fun h => hp0 (Fin.ext h)
    have hne1 : (p1 false).val ≠ (p1 true).val := fun h => hp1 (Fin.ext h)
    have h00 : (p0 false).val ≠ k.val := fun h => hk0 false (Fin.ext h)
    have h01 : (p0 true).val ≠ k.val := fun h => hk0 true (Fin.ext h)
    have h10 : (p1 false).val ≠ k.val := fun h => hk1 false (Fin.ext h)
    have h11 : (p1 true).val ≠ k.val := fun h => hk1 true (Fin.ext h)
    intro a b
    cases a <;> cases b <;>
      simp only [Fin.ext_iff, Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false] <;>
      constructor <;> intro h <;> omega
  have hmk : ∀ a b, m a b = k ↔ p0 a ≠ p1 b := by
    intro a b
    constructor
    · intro hmak heq
      have hne_a : p0 (!a) ≠ p1 b := by
        intro heq'
        have heq_p : p0 a = p0 (!a) := heq.trans heq'.symm
        cases a
        · exact hp0 heq_p
        · exact hp0 heq_p.symm
      have hother : m (!a) b = k := by
        have h1 := (hm (!a) b).1
        have h2 := (hm (!a) b).2
        have h3 := hk0 (!a)
        have h4 := hk1 b
        have hv1 : (m (!a) b).val < 3 := (m (!a) b).isLt
        have hv2 : (p0 (!a)).val < 3 := (p0 (!a)).isLt
        have hv3 : (p1 b).val < 3 := (p1 b).isLt
        have hv4 : k.val < 3 := k.isLt
        apply Fin.ext
        have : (m (!a) b).val ≠ (p0 (!a)).val := fun h => h1 (Fin.ext h)
        have : (m (!a) b).val ≠ (p1 b).val := fun h => h2 (Fin.ext h)
        have : (p0 (!a)).val ≠ (p1 b).val := fun h => hne_a (Fin.ext h)
        have : (p0 (!a)).val ≠ k.val := fun h => h3 (Fin.ext h)
        have : (p1 b).val ≠ k.val := fun h => h4 (Fin.ext h)
        omega
      have hcoll : m false b = m true b := by
        cases a
        · exact hmak.trans hother.symm
        · exact hother.trans hmak.symm
      exact hmatch b hcoll
    · intro hne_ab
      have h1 := (hm a b).1
      have h2 := (hm a b).2
      have h3 := hk0 a
      have h4 := hk1 b
      have hv1 : (m a b).val < 3 := (m a b).isLt
      have hv2 : (p0 a).val < 3 := (p0 a).isLt
      have hv3 : (p1 b).val < 3 := (p1 b).isLt
      have hv4 : k.val < 3 := k.isLt
      apply Fin.ext
      have : (m a b).val ≠ (p0 a).val := fun h => h1 (Fin.ext h)
      have : (m a b).val ≠ (p1 b).val := fun h => h2 (Fin.ext h)
      have : (p0 a).val ≠ (p1 b).val := fun h => hne_ab (Fin.ext h)
      have : (p0 a).val ≠ k.val := fun h => h3 (Fin.ext h)
      have : (p1 b).val ≠ k.val := fun h => h4 (Fin.ext h)
      omega
  refine ⟨hmk, ?_, hpair_eq⟩
  intro x hxk
  have hmem : x = p0 false ∨ x = p0 true := by
    have hv1 : x.val < 3 := x.isLt
    have hv2 : (p0 false).val < 3 := (p0 false).isLt
    have hv3 : (p0 true).val < 3 := (p0 true).isLt
    have hv4 : k.val < 3 := k.isLt
    have : x.val ≠ k.val := fun h => hxk (Fin.ext h)
    have : (p0 false).val ≠ k.val := fun h => hk0 false (Fin.ext h)
    have : (p0 true).val ≠ k.val := fun h => hk0 true (Fin.ext h)
    have : (p0 false).val ≠ (p0 true).val := fun h => hp0 (Fin.ext h)
    by_cases h : x.val = (p0 false).val
    · left; exact Fin.ext h
    · right; exact Fin.ext (by omega)
  have hchoose : ∀ a : Bool, ∃ b : Bool, p0 a = p1 b := by
    intro a
    by_cases h : p0 a = p1 false
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      have h1 := hpair_eq a false
      have h2 := hpair_eq a true
      cases a <;> simp only [Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false] at h1 h2 <;> tauto
  have hval : ∀ a b, p0 a = p1 b → m a b = p0 (!a) := by
    intro a b heq
    have hne1 : m a b ≠ p0 a := (hm a b).1
    have hne2 : m a b ≠ k := fun h => (hmk a b).mp h heq
    have hv1 : (m a b).val < 3 := (m a b).isLt
    have hv2 : (p0 a).val < 3 := (p0 a).isLt
    have hv3 : (p0 (!a)).val < 3 := (p0 (!a)).isLt
    have hv4 : k.val < 3 := k.isLt
    have hne_p : p0 a ≠ p0 (!a) := by cases a; exact hp0; exact hp0.symm
    have : (m a b).val ≠ (p0 a).val := fun h => hne1 (Fin.ext h)
    have : (m a b).val ≠ k.val := fun h => hne2 (Fin.ext h)
    have : (p0 a).val ≠ k.val := fun h => hk0 a (Fin.ext h)
    have : (p0 (!a)).val ≠ k.val := fun h => hk0 (!a) (Fin.ext h)
    have : (p0 a).val ≠ (p0 (!a)).val := fun h => hne_p (Fin.ext h)
    exact Fin.ext (by omega)
  rcases hmem with rfl | rfl
  · rcases hchoose true with ⟨b, hb⟩
    exact ⟨true, b, hb, by simpa using hval true b hb⟩
  · rcases hchoose false with ⟨b, hb⟩
    exact ⟨false, b, hb, by simpa using hval false b hb⟩

lemma half_diff_omit (p0 p1 : Bool → Fin 3) (m : Bool → Bool → Fin 3)
    (hp0 : p0 false ≠ p0 true) (hp1 : p1 false ≠ p1 true)
    (hm : ∀ a b, m a b ≠ p0 a ∧ m a b ≠ p1 b)
    (hdiff : omitCol p0 ≠ omitCol p1) :
    ∀ s : Bool, ∃ x y : Fin 3, x ≠ y ∧
      (∃ a b, xor a b = s ∧ m a b = x) ∧
      (∃ a b, xor a b = s ∧ m a b = y) := by
  have hk0 := omitCol_ne p0 hp0
  have hk1 := omitCol_ne p1 hp1
  -- Find a1 where p0 a1 = omitCol p1, and b0 where p1 b0 = omitCol p0
  have hex_a : ∃ a : Bool, p0 a = omitCol p1 := by
    have hv0 : (p0 false).val < 3 := (p0 false).isLt
    have hv1 : (p0 true).val < 3 := (p0 true).isLt
    have hvo0 : (omitCol p0).val < 3 := (omitCol p0).isLt
    have hvo1 : (omitCol p1).val < 3 := (omitCol p1).isLt
    have : (p0 false).val ≠ (p0 true).val := fun h => hp0 (Fin.ext h)
    have : (p0 false).val ≠ (omitCol p0).val := fun h => hk0 false (Fin.ext h)
    have : (p0 true).val ≠ (omitCol p0).val := fun h => hk0 true (Fin.ext h)
    have : (omitCol p0).val ≠ (omitCol p1).val := fun h => hdiff (Fin.ext h)
    by_cases h : (p0 false).val = (omitCol p1).val
    · exact ⟨false, Fin.ext h⟩
    · exact ⟨true, Fin.ext (by omega)⟩
  have hex_b : ∃ b : Bool, p1 b = omitCol p0 := by
    have hv0 : (p1 false).val < 3 := (p1 false).isLt
    have hv1 : (p1 true).val < 3 := (p1 true).isLt
    have hvo0 : (omitCol p0).val < 3 := (omitCol p0).isLt
    have hvo1 : (omitCol p1).val < 3 := (omitCol p1).isLt
    have : (p1 false).val ≠ (p1 true).val := fun h => hp1 (Fin.ext h)
    have : (p1 false).val ≠ (omitCol p1).val := fun h => hk1 false (Fin.ext h)
    have : (p1 true).val ≠ (omitCol p1).val := fun h => hk1 true (Fin.ext h)
    have : (omitCol p0).val ≠ (omitCol p1).val := fun h => hdiff (Fin.ext h)
    by_cases h : (p1 false).val = (omitCol p0).val
    · exact ⟨false, Fin.ext h⟩
    · exact ⟨true, Fin.ext (by omega)⟩
  rcases hex_a with ⟨a, ha⟩
  rcases hex_b with ⟨b, hb⟩
  have h1 : m a b ≠ m (!a) (!b) := by
    have hma1 : m a b ≠ p0 a := (hm a b).1
    have hma2 : m a b ≠ p1 b := (hm a b).2
    have hmb1 : m (!a) (!b) ≠ p0 (!a) := (hm (!a) (!b)).1
    have hmb2 : m (!a) (!b) ≠ p1 (!b) := (hm (!a) (!b)).2
    have heq_ab : p0 (!a) = p1 (!b) := by
      have hv0 : (p0 (!a)).val < 3 := (p0 (!a)).isLt
      have hv1 : (p1 (!b)).val < 3 := (p1 (!b)).isLt
      have hvo0 : (omitCol p0).val < 3 := (omitCol p0).isLt
      have hvo1 : (omitCol p1).val < 3 := (omitCol p1).isLt
      have hp0n : p0 a ≠ p0 (!a) := by cases a; exact hp0; exact hp0.symm
      have hp1n : p1 b ≠ p1 (!b) := by cases b; exact hp1; exact hp1.symm
      rw [ha] at hp0n; rw [hb] at hp1n
      have : (p0 (!a)).val ≠ (omitCol p0).val := fun h => hk0 (!a) (Fin.ext h)
      have : (p0 (!a)).val ≠ (omitCol p1).val := fun h => hp0n (Fin.ext h.symm)
      have : (p1 (!b)).val ≠ (omitCol p1).val := fun h => hk1 (!b) (Fin.ext h)
      have : (p1 (!b)).val ≠ (omitCol p0).val := fun h => hp1n (Fin.ext h.symm)
      have : (omitCol p0).val ≠ (omitCol p1).val := fun h => hdiff (Fin.ext h)
      exact Fin.ext (by omega)
    have hma_eq : m a b = p0 (!a) := by
      have hv : (m a b).val < 3 := (m a b).isLt
      have hv0 : (p0 (!a)).val < 3 := (p0 (!a)).isLt
      have hvo0 : (omitCol p0).val < 3 := (omitCol p0).isLt
      have hvo1 : (omitCol p1).val < 3 := (omitCol p1).isLt
      rw [ha] at hma1; rw [hb] at hma2
      have hp0n : p0 a ≠ p0 (!a) := by cases a; exact hp0; exact hp0.symm
      rw [ha] at hp0n
      have : (m a b).val ≠ (omitCol p1).val := fun h => hma1 (Fin.ext h)
      have : (m a b).val ≠ (omitCol p0).val := fun h => hma2 (Fin.ext h)
      have : (p0 (!a)).val ≠ (omitCol p0).val := fun h => hk0 (!a) (Fin.ext h)
      have : (p0 (!a)).val ≠ (omitCol p1).val := fun h => hp0n (Fin.ext h.symm)
      have : (omitCol p0).val ≠ (omitCol p1).val := fun h => hdiff (Fin.ext h)
      exact Fin.ext (by omega)
    rw [hma_eq]; exact hmb1.symm
  have h2 : m a (!b) ≠ m (!a) b := by
    have hma1 : m a (!b) ≠ p0 a := (hm a (!b)).1
    have hma2 : m a (!b) ≠ p1 (!b) := (hm a (!b)).2
    have hmb1 : m (!a) b ≠ p0 (!a) := (hm (!a) b).1
    have hmb2 : m (!a) b ≠ p1 b := (hm (!a) b).2
    have hma_eq : m a (!b) = omitCol p0 := by
      have hv : (m a (!b)).val < 3 := (m a (!b)).isLt
      have hv1 : (p1 (!b)).val < 3 := (p1 (!b)).isLt
      have hvo0 : (omitCol p0).val < 3 := (omitCol p0).isLt
      have hvo1 : (omitCol p1).val < 3 := (omitCol p1).isLt
      rw [ha] at hma1
      have hp1n : p1 b ≠ p1 (!b) := by cases b; exact hp1; exact hp1.symm
      rw [hb] at hp1n
      have : (m a (!b)).val ≠ (omitCol p1).val := fun h => hma1 (Fin.ext h)
      have : (m a (!b)).val ≠ (p1 (!b)).val := fun h => hma2 (Fin.ext h)
      have : (p1 (!b)).val ≠ (omitCol p1).val := fun h => hk1 (!b) (Fin.ext h)
      have : (p1 (!b)).val ≠ (omitCol p0).val := fun h => hp1n (Fin.ext h.symm)
      have : (omitCol p0).val ≠ (omitCol p1).val := fun h => hdiff (Fin.ext h)
      exact Fin.ext (by omega)
    rw [hma_eq, ← hb]; exact hmb2.symm
  intro s
  by_cases hs : xor a b = s
  · exact ⟨m a b, m (!a) (!b), h1, ⟨a, b, hs, rfl⟩, ⟨!a, !b, by cases a <;> cases b <;> simpa using hs, rfl⟩⟩
  · have hs' : xor a (!b) = s := by cases a <;> cases b <;> cases s <;> simp_all
    exact ⟨m a (!b), m (!a) b, h2, ⟨a, !b, hs', rfl⟩, ⟨!a, b, by cases a <;> cases b <;> simpa using hs', rfl⟩⟩

lemma fin3_pigeon (x1 x2 y1 y2 : Fin 3) (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (h11 : x1 ≠ y1) (h12 : x1 ≠ y2) (h21 : x2 ≠ y1) (h22 : x2 ≠ y2) : False := by
  have := x1.isLt; have := x2.isLt; have := y1.isLt; have := y2.isLt
  have : x1.val ≠ x2.val := fun h => hx (Fin.ext h)
  have : y1.val ≠ y2.val := fun h => hy (Fin.ext h)
  have : x1.val ≠ y1.val := fun h => h11 (Fin.ext h)
  have : x1.val ≠ y2.val := fun h => h12 (Fin.ext h)
  have : x2.val ≠ y1.val := fun h => h21 (Fin.ext h)
  have : x2.val ≠ y2.val := fun h => h22 (Fin.ext h)
  omega


lemma pg_force_thm : ∀ (c : Bool) (l : Fin 4 → Bool → Fin 3) (m n : Bool → Bool → Fin 3),
  (∀ i : Fin 4, l i false ≠ l i true) →
  (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
  (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
  (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d) →
  (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) ∧ (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false) := by
  intro c l m n hpair ⟨hmn, hmatch, hcross⟩
  have hm_ne : ∀ a b, m a b ≠ l 0 a ∧ m a b ≠ l 1 b := fun a b => ⟨(hmn a b).1, (hmn a b).2.1⟩
  have hn_ne : ∀ a b, n a b ≠ l 2 a ∧ n a b ≠ l 3 b := fun a b => ⟨(hmn a b).2.2.1, (hmn a b).2.2.2⟩
  have hm_m : ∀ b, m false b ≠ m true b := fun b => (hmatch b).1
  have hn_m : ∀ b, n false b ≠ n true b := fun b => (hmatch b).2
  have hhas2_m : ∃ s : Bool, ∃ x y : Fin 3, x ≠ y ∧
      (∃ a b, xor a b = s ∧ m a b = x) ∧ (∃ a b, xor a b = s ∧ m a b = y) := by
    by_cases h01 : omitCol (l 0) = omitCol (l 1)
    · obtain ⟨_, hcov, hpeq⟩ := half_same_omit (l 0) (l 1) m (hpair 0) (hpair 1) hm_ne hm_m h01
      set k := omitCol (l 0)
      have h0ne : l 0 false ≠ k := omitCol_ne (l 0) (hpair 0) false
      have h1ne : l 0 true ≠ k := omitCol_ne (l 0) (hpair 0) true
      rcases hcov (l 0 false) h0ne with ⟨a1, b1, heq1, hm1⟩
      rcases hcov (l 0 true) h1ne with ⟨a2, b2, heq2, hm2⟩
      have hs : xor a1 b1 = xor a2 b2 := by
        have h1 := (hpeq a1 b1).mp heq1
        have h2 := (hpeq a2 b2).mp heq2
        cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false] at h1 h2 ⊢ <;>
          tauto
      exact ⟨xor a1 b1, l 0 false, l 0 true, hpair 0, ⟨a1, b1, rfl, hm1⟩, ⟨a2, b2, hs.symm, hm2⟩⟩
    · exact ⟨false, half_diff_omit (l 0) (l 1) m (hpair 0) (hpair 1) hm_ne h01 false⟩
  have hhas2_n : ∃ s : Bool, ∃ x y : Fin 3, x ≠ y ∧
      (∃ g d, xor g d = s ∧ n g d = x) ∧ (∃ g d, xor g d = s ∧ n g d = y) := by
    by_cases h23 : omitCol (l 2) = omitCol (l 3)
    · obtain ⟨_, hcov, hpeq⟩ := half_same_omit (l 2) (l 3) n (hpair 2) (hpair 3) hn_ne hn_m h23
      set k := omitCol (l 2)
      have h0ne : l 2 false ≠ k := omitCol_ne (l 2) (hpair 2) false
      have h1ne : l 2 true ≠ k := omitCol_ne (l 2) (hpair 2) true
      rcases hcov (l 2 false) h0ne with ⟨g1, d1, heq1, hn1⟩
      rcases hcov (l 2 true) h1ne with ⟨g2, d2, heq2, hn2⟩
      have hs : xor g1 d1 = xor g2 d2 := by
        have h1 := (hpeq g1 d1).mp heq1
        have h2 := (hpeq g2 d2).mp heq2
        cases g1 <;> cases d1 <;> cases g2 <;> cases d2 <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false] at h1 h2 ⊢ <;>
          tauto
      exact ⟨xor g1 d1, l 2 false, l 2 true, hpair 2, ⟨g1, d1, rfl, hn1⟩, ⟨g2, d2, hs.symm, hn2⟩⟩
    · exact ⟨false, half_diff_omit (l 2) (l 3) n (hpair 2) (hpair 3) hn_ne h23 false⟩
  have h01 : omitCol (l 0) = omitCol (l 1) := by
    by_contra hdiff
    rcases hhas2_n with ⟨sn, y1, y2, hy, ⟨g1, d1, hgd1, hny1⟩, ⟨g2, d2, hgd2, hny2⟩⟩
    rcases half_diff_omit (l 0) (l 1) m (hpair 0) (hpair 1) hm_ne hdiff (xor sn (!c)) with
      ⟨x1, x2, hx, ⟨a1, b1, hab1, hmx1⟩, ⟨a2, b2, hab2, hmx2⟩⟩
    have hc11 : x1 ≠ y1 := by
      rw [← hmx1, ← hny1]; exact hcross a1 b1 g1 d1 (by rw [hab1, hgd1]; cases sn <;> cases c <;> decide)
    have hc12 : x1 ≠ y2 := by
      rw [← hmx1, ← hny2]; exact hcross a1 b1 g2 d2 (by rw [hab1, hgd2]; cases sn <;> cases c <;> decide)
    have hc21 : x2 ≠ y1 := by
      rw [← hmx2, ← hny1]; exact hcross a2 b2 g1 d1 (by rw [hab2, hgd1]; cases sn <;> cases c <;> decide)
    have hc22 : x2 ≠ y2 := by
      rw [← hmx2, ← hny2]; exact hcross a2 b2 g2 d2 (by rw [hab2, hgd2]; cases sn <;> cases c <;> decide)
    exact fin3_pigeon x1 x2 y1 y2 hx hy hc11 hc12 hc21 hc22
  have h23 : omitCol (l 2) = omitCol (l 3) := by
    by_contra hdiff
    rcases hhas2_m with ⟨sm, x1, x2, hx, ⟨a1, b1, hab1, hmx1⟩, ⟨a2, b2, hab2, hmx2⟩⟩
    rcases half_diff_omit (l 2) (l 3) n (hpair 2) (hpair 3) hn_ne hdiff (xor sm (!c)) with
      ⟨y1, y2, hy, ⟨g1, d1, hgd1, hny1⟩, ⟨g2, d2, hgd2, hny2⟩⟩
    have hc11 : x1 ≠ y1 := by
      rw [← hmx1, ← hny1]; exact hcross a1 b1 g1 d1 (by rw [hab1, hgd1]; cases sm <;> cases c <;> decide)
    have hc12 : x1 ≠ y2 := by
      rw [← hmx1, ← hny2]; exact hcross a1 b1 g2 d2 (by rw [hab1, hgd2]; cases sm <;> cases c <;> decide)
    have hc21 : x2 ≠ y1 := by
      rw [← hmx2, ← hny1]; exact hcross a2 b2 g1 d1 (by rw [hab2, hgd1]; cases sm <;> cases c <;> decide)
    have hc22 : x2 ≠ y2 := by
      rw [← hmx2, ← hny2]; exact hcross a2 b2 g2 d2 (by rw [hab2, hgd2]; cases sm <;> cases c <;> decide)
    exact fin3_pigeon x1 x2 y1 y2 hx hy hc11 hc12 hc21 hc22
  obtain ⟨hmk, hcov_m, hpeq_m⟩ := half_same_omit (l 0) (l 1) m (hpair 0) (hpair 1) hm_ne hm_m h01
  obtain ⟨hnk, hcov_n, hpeq_n⟩ := half_same_omit (l 2) (l 3) n (hpair 2) (hpair 3) hn_ne hn_m h23
  set k1 := omitCol (l 0)
  set k2 := omitCol (l 2)
  have hpar_eq : ((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false := by
    by_contra hbad
    -- Then the size-2 class of m (where p0 a = p1 b) and the size-2 class of n (where p2 g = p3 d) cross!
    have h0ne : l 0 false ≠ k1 := omitCol_ne (l 0) (hpair 0) false
    have h1ne : l 0 true ≠ k1 := omitCol_ne (l 0) (hpair 0) true
    have h2ne : l 2 false ≠ k2 := omitCol_ne (l 2) (hpair 2) false
    have h3ne : l 2 true ≠ k2 := omitCol_ne (l 2) (hpair 2) true
    rcases hcov_m (l 0 false) h0ne with ⟨a1, b1, heqm1, hmx1⟩
    rcases hcov_m (l 0 true) h1ne with ⟨a2, b2, heqm2, hmx2⟩
    rcases hcov_n (l 2 false) h2ne with ⟨g1, d1, heqn1, hny1⟩
    rcases hcov_n (l 2 true) h3ne with ⟨g2, d2, heqn2, hny2⟩
    have hxor_pair : ∀ a b g d, l 0 a = l 1 b → l 2 g = l 3 d → xor (xor a b) (xor g d) = !c := by
      intro a b g d hab hgd
      have h1 := (hpeq_m a b).mp hab
      have h2 := (hpeq_n g d).mp hgd
      cases c <;> cases a <;> cases b <;> cases g <;> cases d <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false] at h1 h2 hbad ⊢ <;>
        tauto
    exact fin3_pigeon (l 0 false) (l 0 true) (l 2 false) (l 2 true) (hpair 0) (hpair 2)
      (by rw [← hmx1, ← hny1]; exact hcross a1 b1 g1 d1 (hxor_pair a1 b1 g1 d1 heqm1 heqn1))
      (by rw [← hmx1, ← hny2]; exact hcross a1 b1 g2 d2 (hxor_pair a1 b1 g2 d2 heqm1 heqn2))
      (by rw [← hmx2, ← hny1]; exact hcross a2 b2 g1 d1 (hxor_pair a2 b2 g1 d1 heqm2 heqn1))
      (by rw [← hmx2, ← hny2]; exact hcross a2 b2 g2 d2 (hxor_pair a2 b2 g2 d2 heqm2 heqn2))
  have hk_eq : k1 = k2 := by
    by_contra hne
    rcases hcov_m k2 (Ne.symm hne) with ⟨a, b, hab, hmx⟩
    -- Pick (g, d) with l 2 g ≠ l 3 d and xor (xor a b) (xor g d) = !c
    have hex_gd : ∃ g d : Bool, l 2 g ≠ l 3 d ∧ xor (xor a b) (xor g d) = !c := by
      have h1 := (hpeq_m a b).mp hab
      by_cases hgd0 : l 2 false = l 3 false
      · refine ⟨false, true, ?_, ?_⟩
        · intro heq; exact absurd ((hpeq_n false true).mp heq) (by simp [hgd0])
        · cases c <;> cases a <;> cases b <;>
            simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false] at h1 hpar_eq ⊢ <;>
            tauto
      · refine ⟨false, false, hgd0, ?_⟩
        cases c <;> cases a <;> cases b <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false] at h1 hpar_eq ⊢ <;>
          tauto
    rcases hex_gd with ⟨g, d, hne_gd, hxor⟩
    have hngd : n g d = k2 := (hnk g d).mpr hne_gd
    exact hcross a b g d hxor (hmx.trans hngd.symm)
  refine ⟨⟨k1, ?_⟩, hpar_eq⟩
  intro i t
  fin_cases i
  · exact omitCol_ne (l 0) (hpair 0) t
  · rw [h01]; exact omitCol_ne (l 1) (hpair 1) t
  · rw [hk_eq]; exact omitCol_ne (l 2) (hpair 2) t
  · rw [hk_eq, h23]; exact omitCol_ne (l 3) (hpair 3) t

lemma df_testBit_maskOf (N : ℕ) (p : ℕ → Bool) (k : ℕ) :
    Nat.testBit (maskOf N p) k = (decide (k < N) && p k) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have hstep : maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ]
    rw [hstep]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte, Nat.testBit_or, ih]
      have h1 : Nat.testBit (1 <<< N) k = decide (k = N) := by
        rw [Nat.testBit_shiftLeft]
        by_cases hkn : N ≤ k
        · simp only [decide_eq_true hkn, Bool.true_and]
          by_cases heq : k = N
          · subst heq; simp
          · have htb : Nat.testBit 1 (k - N) = false := by
              cases h : k - N with
              | zero => omega
              | succ m => simp [Nat.testBit_succ]
            simp [htb, heq]
        · have hne : k ≠ N := by omega
          simp [hkn, hne]
      rw [h1]
      by_cases hk : k = N
      · subst hk; simp [hp]
      · by_cases hlt : k < N
        · have hlt' : k < N + 1 := by omega
          simp [hk, hlt, hlt']
        · have hge : ¬ k < N + 1 := by omega
          simp [hk, hlt, hge]
    · have hp' : p N = false := Bool.eq_false_iff.mpr hp
      simp only [hp', Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hk : k = N
      · subst hk; simp [hp']
      · by_cases hlt : k < N
        · have hlt' : k < N + 1 := by omega
          simp [hlt, hlt']
        · have hge : ¬ k < N + 1 := by omega
          simp [hlt, hge]

lemma df_maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have hstep : maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ]
    rw [hstep]
    split_ifs
    · have hlt2 : 1 <<< N < 2 ^ (N + 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hlt1 : maskOf N p < 2 ^ (N + 1) := by rw [Nat.pow_succ]; omega
      exact Nat.or_lt_two_pow hlt1 hlt2
    · rw [Nat.pow_succ]; omega

lemma df_pairIdx_lt (n u v : ℕ) (huv : u < v) (hvn : v < n) :
    pairIdx u v < n * (n - 1) / 2 := by
  dsimp [pairIdx]
  rw [min_eq_left (by omega), max_eq_right (by omega)]
  have h1 : v * (v - 1) / 2 + u < v * (v - 1) / 2 + v := by omega
  have h2 : v * (v - 1) / 2 + v = (v + 1) * v / 2 := by
    have hev : 2 ∣ v * (v - 1) := by
      rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; exact ⟨(2 * k + 1) * k, by ring⟩
    rcases hev with ⟨q, hq⟩
    have hq2 : (v + 1) * v = 2 * (q + v) := by
      have : (v + 1) * v = v * (v - 1) + 2 * v := by
        cases v with | zero => omega | succ v' => simp; ring
      rw [this, hq]; ring
    rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have h3 : (v + 1) * v ≤ n * (n - 1) := by
    have hv1 : v + 1 ≤ n := hvn
    have hv2 : v ≤ n - 1 := by omega
    exact Nat.mul_le_mul hv1 hv2
  have h4 : (v + 1) * v / 2 ≤ n * (n - 1) / 2 := Nat.div_le_div_right h3
  omega

lemma df_pairIdx_inj (u1 v1 u2 v2 : ℕ) (h1 : u1 < v1) (h2 : u2 < v2)
    (heq : pairIdx u1 v1 = pairIdx u2 v2) : u1 = u2 ∧ v1 = v2 := by
  dsimp [pairIdx] at heq
  rw [min_eq_left (by omega), max_eq_right (by omega),
      min_eq_left (by omega), max_eq_right (by omega)] at heq
  have hlt_imp : ∀ a b c d : ℕ, a < b → c < d → b < d → b * (b - 1) / 2 + a < d * (d - 1) / 2 + c := by
    intro a b c d hab hcd hbd
    have hstep := df_pairIdx_lt d a b hab hbd
    dsimp [pairIdx] at hstep
    rw [min_eq_left (by omega), max_eq_right (by omega)] at hstep
    omega
  by_cases hbv : v1 = v2
  · subst hbv; exact ⟨by omega, rfl⟩
  · by_cases hlt : v1 < v2
    · exact absurd heq (Nat.ne_of_lt (hlt_imp u1 v1 u2 v2 h1 h2 hlt))
    · exact absurd heq.symm (Nat.ne_of_lt (hlt_imp u2 v2 u1 v1 h2 h1 (by omega)))

lemma df_exists_graph_mask (n : ℕ) (A : ℕ → ℕ → Prop)
    (hirr : ∀ x, x < n → ¬ A x x) (hsym : ∀ x y, x < n → y < n → A x y → A y x) :
    ∃ m : ℕ, m < 2 ^ (n * (n - 1) / 2) ∧
      ∀ x y : ℕ, x < n → y < n → (adj m x y = true ↔ A x y) := by
  classical
  let p : ℕ → Bool := fun idx =>
    decide (∃ u < n, ∃ v < n, u < v ∧ pairIdx u v = idx ∧ A u v)
  refine ⟨maskOf (n * (n - 1) / 2) p, df_maskOf_lt _ p, ?_⟩
  intro x y hx hy
  dsimp [adj]
  by_cases hxy : x = y
  · subst hxy; simp [hirr x hx]
  · have hne : (x != y) = true := bne_iff_ne.mpr hxy
    rw [hne, Bool.true_and, df_testBit_maskOf]
    by_cases hlt : x < y
    · have hp_lt := df_pairIdx_lt n x y hlt hy
      simp only [hp_lt, decide_true, Bool.true_and, p, decide_eq_true_eq]
      constructor
      · rintro ⟨u, _, v, _, huv, heq, hA⟩
        obtain ⟨rfl, rfl⟩ := df_pairIdx_inj u v x y huv hlt heq
        exact hA
      · intro hA; exact ⟨x, hx, y, hy, hlt, rfl, hA⟩
    · have hgt : y < x := by omega
      have hcomm : pairIdx x y = pairIdx y x := by dsimp [pairIdx]; rw [min_comm, max_comm]
      rw [hcomm]
      have hp_lt := df_pairIdx_lt n y x hgt hx
      simp only [hp_lt, decide_true, Bool.true_and, p, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu, v, hv, huv, heq, hA⟩
        obtain ⟨rfl, rfl⟩ := df_pairIdx_inj u v y x huv hgt heq
        exact hsym u v hu hv hA
      · intro hA; exact ⟨y, hy, x, hx, hgt, rfl, hsym x y hx hy hA⟩

lemma pgA_irr (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x : ℕ) : ¬ pgA nb ne inc c x x := by
  rintro (⟨_, _, _, hne⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, _, _, h4⟩)
  · exact hne rfl
  · omega
  · omega
  · rcases h4 with ⟨_, _, hne⟩ | ⟨hne, _⟩ <;> exact hne rfl

lemma pgA_sym (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x y : ℕ) :
    pgA nb ne inc c x y → pgA nb ne inc c y x := by
  rintro (⟨h1, h2, h3, h4⟩ | h2 | h3 | ⟨h1, h2, h3, h4, h5⟩)
  · exact Or.inl ⟨h2, h1, h3.symm, h4.symm⟩
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inl h3)
  · refine Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm, h3 ▸ h4, ?_⟩))
    rcases h5 with ⟨a, b, d⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm, b.symm, d.symm⟩
    · right; refine ⟨a.symm, ?_⟩; rw [← h3]; omega

def dfMkTuple (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + b * dfMkTuple b n (fun i => f (i + 1))

lemma dfMkTuple_lt (b : ℕ) (hb : 1 ≤ b) :
    ∀ n f, (∀ i < n, f i < b) → dfMkTuple b n f < b ^ n
  | 0, _, _ => by simp [dfMkTuple]
  | n + 1, f, hf => by
    have h0 := hf 0 (by omega)
    have hr := dfMkTuple_lt b hb n (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
    dsimp [dfMkTuple]; rw [Nat.pow_succ']
    have hle : dfMkTuple b n (fun i => f (i + 1)) + 1 ≤ b ^ n := hr
    calc
      f 0 + b * dfMkTuple b n (fun i => f (i + 1)) < b + b * dfMkTuple b n (fun i => f (i + 1)) := by omega
      _ = b * (dfMkTuple b n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_left _ hle

lemma df_dig_mkTuple (b : ℕ) (hb : 1 ≤ b) :
    ∀ n f, (∀ i < n, f i < b) → ∀ i < n, dig b (dfMkTuple b n f) (i + 1) = f i
  | 0, _, _, i, hi => by omega
  | n + 1, f, hf, i, hi => by
    have h0 := hf 0 (by omega)
    cases i with
    | zero =>
      dsimp [dig, dfMkTuple]
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i' =>
      have ih := df_dig_mkTuple b hb n (fun j => f (j + 1)) (fun j hj => hf (j + 1) (by omega)) i' (by omega)
      dsimp [dig, dfMkTuple] at ih ⊢
      have hpow : b ^ (i' + 1) = b * b ^ i' := by rw [Nat.pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih

lemma pgA_zero_threeCol (nb ne m : ℕ) (inc : ℕ → ℕ → ℕ)
    (hm : ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb → (adj m x y = true ↔ pgA nb ne inc (fun _ => 0) x y)) :
    threeCol (2 * ne + 8 * nb) m = true := by
  let L := 2 * ne
  let n := L + 8 * nb
  let col : ℕ → ℕ := fun x =>
    if x < L then x % 2
    else if (x - L) / 2 % 2 = (x - L) % 2 then 1 - (x - L) % 2 else 2
  have hcol_lt : ∀ x, col x < 3 := by intro x; dsimp [col]; split_ifs <;> omega
  let C := dfMkTuple 3 n col
  have hC_lt : C < 3 ^ n := dfMkTuple_lt 3 (by decide) n col (fun i _ => hcol_lt i)
  dsimp [threeCol]
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Bool.and_eq_true, beq_iff_eq, not_and]
  refine ⟨C, hC_lt, ?_⟩
  intro u hu v hv hadj
  rw [df_dig_mkTuple 3 (by decide) n col (fun i _ => hcol_lt i) u hu,
      df_dig_mkTuple 3 (by decide) n col (fun i _ => hcol_lt i) v hv]
  have hA := (hm u v hu hv).mp hadj
  rcases hA with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, _, hslot⟩ | ⟨h1, h2, _, hslot⟩ | ⟨h1, h2, _, _, hcase⟩
  · dsimp only [col, L]; simp only [h1, h2, ↓reduceIte]; omega
  · dsimp only [col, L]
    have h2' : ¬ v < 2 * ne := by omega
    rw [ite_eq_right h2']; simp only [h1, ↓reduceIte]
    rcases hslot with ⟨_, hb⟩ | ⟨_, hb⟩ <;> split_ifs <;> omega
  · dsimp only [col, L]
    have h2' : ¬ u < 2 * ne := by omega
    rw [ite_eq_right h2']; simp only [h1, ↓reduceIte]
    rcases hslot with ⟨_, hb⟩ | ⟨_, hb⟩ <;> split_ifs <;> omega
  · dsimp only [col, L]
    have h1' : ¬ u < 2 * ne := by omega
    have h2' : ¬ v < 2 * ne := by omega
    rw [ite_eq_right h1', ite_eq_right h2']
    rcases hcase with ⟨_, hb0, hb1⟩ | ⟨_, hpar⟩
    · split_ifs <;> omega
    · dsimp only at hpar; split_ifs <;> omega

lemma pgA_one_not_threeCol (nb ne m' : ℕ) (inc : ℕ → ℕ → ℕ)
    (hnb1 : 1 ≤ nb)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hdeg2 : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2)
    (hm' : ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb →
      (adj m' x y = true ↔ pgA nb ne inc (fun v => if v = 0 then 1 else 0) x y)) :
    threeCol (2 * ne + 8 * nb) m' = false := by
  by_contra htrue
  have h3 : threeCol (2 * ne + 8 * nb) m' = true := by
    cases h : threeCol (2 * ne + 8 * nb) m'
    · exact absurd h htrue
    · rfl
  dsimp [threeCol] at h3
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq] at h3
  rcases h3 with ⟨C, _, hC⟩
  let L := 2 * ne
  let n := L + 8 * nb
  let col : ℕ → Fin 3 := fun x => ⟨dig 3 C (x + 1), Nat.mod_lt _ (by decide)⟩
  have hcol_ne : ∀ x y, x < n → y < n → pgA nb ne inc (fun v => if v = 0 then 1 else 0) x y → col x ≠ col y := by
    intro x y hx hy hA heq
    have ha : adj m' x y = true := (hm' x y hx hy).mpr hA
    have hv : dig 3 C (x + 1) = dig 3 C (y + 1) := congrArg Fin.val heq
    exact hC x hx y hy (by simp [ha, hv])
  let x : ℕ → ZMod 2 := fun j => if (col (2 * j)).val < (col (2 * j + 1)).val then 0 else 1
  have hsum_zero : ∑ v ∈ Finset.range nb, ∑ i : Fin 4, x (inc v i.val) = 0 := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range ne)
      (g := fun p : ℕ × Fin 4 => inc p.1 p.2.val)
      (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp ⊢
        exact hinc p.1 p.2.val hp p.2.isLt)]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hcard4 : ((Finset.range nb ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun p => inc p.1 p.2.val = j)).card = 2 := by
      let F1 := (Finset.range nb ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun p => inc p.1 p.2.val = j)
      let F2 := (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)
      have hbij : F1.card = F2.card := by
        apply Finset.card_bij (fun p _ => (p.1, p.2.val))
        · intro p hp
          simp only [F1, F2, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp ⊢
          exact ⟨⟨hp.1, p.2.isLt⟩, hp.2⟩
        · intro p1 _ p2 _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (Fin.ext heq.2)
        · intro q hq
          simp only [F1, F2, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hq ⊢
          exact ⟨(q.1, ⟨q.2, hq.1.2⟩), ⟨hq.1.1, hq.2⟩, rfl⟩
      rw [hbij, hdeg2 j hj]
    have hsum : ∑ p ∈ (Finset.range nb ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun p => inc p.1 p.2.val = j), x (inc p.1 p.2.val) =
        ∑ _p ∈ (Finset.range nb ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun p => inc p.1 p.2.val = j), x j :=
      Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    rw [hsum, Finset.sum_const, hcard4]
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [nsmul_eq_mul, h2]
  have hv_eq : ∀ v ∈ Finset.range nb, (∑ i : Fin 4, x (inc v i.val)) = if v = 0 then (1 : ZMod 2) else 0 := by
    intro v hv
    rw [Finset.mem_range] at hv
    let l : Fin 4 → Bool → Fin 3 := fun i t => col (2 * inc v i.val + if t then 1 else 0)
    let mv : Bool → Bool → Fin 3 := fun a b => col (L + 8 * v + 2 * (if a then 1 else 0) + (if b then 1 else 0))
    let nv : Bool → Bool → Fin 3 := fun a b => col (L + 8 * v + 4 + 2 * (if a then 1 else 0) + (if b then 1 else 0))
    let cv : Bool := decide (v = 0)
    have hpair : ∀ i : Fin 4, l i false ≠ l i true := by
      intro i
      have hje : inc v i.val < ne := hinc v i.val hv i.isLt
      exact hcol_ne _ _ (by simp only [n, L, Bool.false_eq_true, ↓reduceIte]; omega)
        (by simp only [n, L, ↓reduceIte]; omega)
        (Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
          by simp only [↓reduceIte]; omega,
          by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
          by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩)
    have hmn : ∀ a b : Bool, mv a b ≠ l 0 a ∧ mv a b ≠ l 1 b ∧ nv a b ≠ l 2 a ∧ nv a b ≠ l 3 b := by
      intro a b
      have h0 : inc v 0 < ne := hinc v 0 hv (by omega)
      have h1 : inc v 1 < ne := hinc v 1 hv (by omega)
      have h2 : inc v 2 < ne := hinc v 2 hv (by omega)
      have h3 : inc v 3 < ne := hinc v 3 hv (by omega)
      have hfin3 : (3 : Fin 4).val = 3 := rfl
      have hdiv_m : (L + 8 * v + 2 * (if a then 1 else 0) + (if b then 1 else 0) - 2 * ne) / 8 = v := by
        cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hhalf_m : (L + 8 * v + 2 * (if a then 1 else 0) + (if b then 1 else 0) - 2 * ne) / 4 % 2 = 0 := by
        cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hdiv_n : (L + 8 * v + 4 + 2 * (if a then 1 else 0) + (if b then 1 else 0) - 2 * ne) / 8 = v := by
        cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hhalf_n : (L + 8 * v + 4 + 2 * (if a then 1 else 0) + (if b then 1 else 0) - 2 * ne) / 4 % 2 = 1 := by
        cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (hcol_ne _ _ (by cases a <;> simp only [n, L, Fin.val_zero, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (by cases a <;> cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (Or.inr (Or.inl ⟨by cases a <;> simp only [Fin.val_zero, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            Or.inl ⟨by rw [hdiv_m, hhalf_m]; cases a <;> simp only [Fin.val_zero, Bool.false_eq_true, ↓reduceIte] <;> (change inc v 0 = _; omega),
              by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega⟩⟩))).symm
      · exact (hcol_ne _ _ (by cases b <;> simp only [n, L, Fin.val_one, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (by cases a <;> cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (Or.inr (Or.inl ⟨by cases b <;> simp only [Fin.val_one, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            Or.inr ⟨by rw [hdiv_m, hhalf_m]; cases b <;> simp only [Fin.val_one, Bool.false_eq_true, ↓reduceIte] <;> (change inc v 1 = _; omega),
              by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega⟩⟩))).symm
      · exact (hcol_ne _ _ (by cases a <;> simp only [n, L, Fin.val_two, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (by cases a <;> cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (Or.inr (Or.inl ⟨by cases a <;> simp only [Fin.val_two, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            Or.inl ⟨by rw [hdiv_n, hhalf_n]; cases a <;> simp only [Fin.val_two, Bool.false_eq_true, ↓reduceIte] <;> (change inc v 2 = _; omega),
              by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega⟩⟩))).symm
      · exact (hcol_ne _ _ (by cases b <;> simp only [n, L, hfin3, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (by cases a <;> cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (Or.inr (Or.inl ⟨by cases b <;> simp only [hfin3, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            Or.inr ⟨by rw [hdiv_n, hhalf_n]; cases b <;> simp only [hfin3, Bool.false_eq_true, ↓reduceIte] <;> (change inc v 3 = _; omega),
              by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega⟩⟩))).symm
    have hmatch : ∀ b : Bool, mv false b ≠ mv true b ∧ nv false b ≠ nv true b := by
      intro b
      constructor
      · exact hcol_ne _ _ (by cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (by cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (Or.inr (Or.inr (Or.inr ⟨by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            Or.inl ⟨by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
              by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
              by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega⟩⟩)))
      · exact hcol_ne _ _ (by cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (by cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
          (Or.inr (Or.inr (Or.inr ⟨by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
            Or.inl ⟨by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
              by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
              by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega⟩⟩)))
    have hcross : ∀ a b g d : Bool, xor (xor a b) (xor g d) = !cv → mv a b ≠ nv g d := by
      intro a b g d hxor
      exact hcol_ne _ _ (by cases a <;> cases b <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
        (by cases g <;> cases d <;> simp only [n, L, Bool.false_eq_true, ↓reduceIte] <;> omega)
        (Or.inr (Or.inr (Or.inr ⟨by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
          by cases g <;> cases d <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
          by cases a <;> cases b <;> cases g <;> cases d <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
          by cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega,
          Or.inr ⟨by cases a <;> cases b <;> cases g <;> cases d <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega, by
            have hv0 : (L + 8 * v + 2 * (if a then 1 else 0) + (if b then 1 else 0) - 2 * ne) / 8 = v := by
              cases a <;> cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega
            rw [hv0]
            by_cases hzv : v = 0
            · subst hzv
              cases a <;> cases b <;> cases g <;> cases d <;>
                simp only [cv, L, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                  Bool.false_eq_true, Bool.true_eq_false, decide_true, ↓reduceIte] at hxor ⊢ <;>
                omega
            · cases a <;> cases b <;> cases g <;> cases d <;>
                simp only [cv, hzv, L, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                  Bool.false_eq_true, decide_false, ↓reduceIte] at hxor ⊢ <;>
                omega⟩⟩)))
    obtain ⟨⟨k, hk⟩, hpar⟩ := pg_force_thm cv l mv nv hpair ⟨hmn, hmatch, hcross⟩
    have hx_val : ∀ i : Fin 4, x (inc v i.val) = if (l i false).val < (l i true).val then 0 else 1 := fun _ => rfl
    have hx_eq_iff : ∀ i1 i2 : Fin 4, x (inc v i1.val) = x (inc v i2.val) ↔ l i1 false = l i2 false := by
      intro i1 i2
      have ha0 : (l i1 false).val < 3 := (l i1 false).isLt
      have ha1 : (l i1 true).val < 3 := (l i1 true).isLt
      have hb0 : (l i2 false).val < 3 := (l i2 false).isLt
      have hb1 : (l i2 true).val < 3 := (l i2 true).isLt
      have hklt : k.val < 3 := k.isLt
      have hne1 : (l i1 false).val ≠ (l i1 true).val := fun h => hpair i1 (Fin.ext h)
      have hne2 : (l i2 false).val ≠ (l i2 true).val := fun h => hpair i2 (Fin.ext h)
      have h1k0 : (l i1 false).val ≠ k.val := fun h => hk i1 false (Fin.ext h)
      have h1k1 : (l i1 true).val ≠ k.val := fun h => hk i1 true (Fin.ext h)
      have h2k0 : (l i2 false).val ≠ k.val := fun h => hk i2 false (Fin.ext h)
      have h2k1 : (l i2 true).val ≠ k.val := fun h => hk i2 true (Fin.ext h)
      rw [hx_val i1, hx_val i2]
      split_ifs with hlt1 hlt2 hlt2
      · exact ⟨fun _ => Fin.ext (by omega), fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by have := congrArg Fin.val h; omega⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by have := congrArg Fin.val h; omega⟩
      · exact ⟨fun _ => Fin.ext (by omega), fun _ => rfl⟩
    rw [Fin.sum_univ_four]
    have h01 := hx_eq_iff 0 1
    have h23 := hx_eq_iff 2 3
    have hcv : cv = false ↔ v ≠ 0 := by simp [cv]
    rw [hcv] at hpar
    have hz : ∀ a b c d : ZMod 2, ((a = b ↔ c = d) ↔ v ≠ 0) → a + b + c + d = if v = 0 then 1 else 0 := by
      intro a b c d hiff
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
        intro z
        match z with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr rfl
        | ⟨m + 2, hm⟩ => exact absurd hm (Nat.not_lt.mpr (Nat.le_add_left 2 m))
      by_cases hzv : v = 0
      · subst hzv; simp only [↓reduceIte, ne_eq, not_true_eq_false, iff_false] at hiff ⊢
        rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
        rcases h2 c with rfl | rfl <;> rcases h2 d with rfl | rfl <;>
        first | rfl | (exfalso; apply hiff; decide)
      · simp only [hzv, ↓reduceIte, ne_eq, not_false_eq_true, iff_true] at hiff ⊢
        rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
        rcases h2 c with rfl | rfl <;> rcases h2 d with rfl | rfl <;>
        first | rfl | (exfalso; have := hiff; revert this; decide)
    exact hz _ _ _ _ (by rw [h01, h23]; exact hpar)
  have hsum_one : ∑ v ∈ Finset.range nb, ∑ i : Fin 4, x (inc v i.val) = 1 := by
    rw [Finset.sum_congr rfl hv_eq, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (by omega : 0 < nb)]
  rw [hsum_zero] at hsum_one
  exact absurd hsum_one (by decide)

lemma df_roundFrom_eq_len (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule) :
    (rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur).length = cur.length + rules.length := by
  induction rules generalizing cur with
  | nil => simp
  | cons rl rest ih => simp [List.foldl, ih]; omega

lemma df_getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hil : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  dsimp [getRel]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

lemma df_getRel_append_singleton (l : List ℕ) (x : ℕ) :
    getRel (l ++ [x]) (l.length + 1) = x := by
  dsimp [getRel]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp

lemma df_evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : ∀ i, getRel prv i < 2 ^ (n ^ r)) (hcur : ∀ i, getRel cur i < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact df_maskOf_lt _ _
  | eq a b => exact df_maskOf_lt _ _
  | lt a b => exact df_maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (hcur k)
  | or i k => exact Nat.or_lt_two_pow (hcur i) (hcur k)
  | not i => exact Nat.xor_lt_two_pow (by have : 0 < 2 ^ (n ^ r) := Nat.pow_pos (by decide); omega) (hcur i)
  | ex a i => exact df_maskOf_lt _ _
  | prev i => exact hprv i

lemma df_round_lt (n r m : ℕ) (rules : List Rule) (prv : List ℕ)
    (hprv : ∀ i, getRel prv i < 2 ^ (n ^ r)) :
    ∀ i, getRel (round n r m rules prv) i < 2 ^ (n ^ r) := by
  have haux : ∀ (B : List Rule) (cur : List ℕ),
      (∀ i, getRel cur i < 2 ^ (n ^ r)) →
      ∀ i, getRel (B.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur) i < 2 ^ (n ^ r) := by
    intro B
    induction B with
    | nil => intro cur hcur i; exact hcur i
    | cons rl rest ih =>
      intro cur hcur
      apply ih
      intro i
      by_cases hi0 : i = 0
      · subst hi0; cases cur with
        | nil => simpa [getRel] using df_evalRule_lt n r m prv [] rl hprv hcur
        | cons hd tl => simpa [getRel] using hcur 0
      · by_cases hil : i ≤ cur.length
        · rw [df_getRel_append_left cur _ i (by omega) hil]; exact hcur i
        · by_cases hieq : i = cur.length + 1
          · subst hieq; rw [df_getRel_append_singleton]; exact df_evalRule_lt n r m prv cur rl hprv hcur
          · dsimp [getRel]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
            simp
  apply haux
  intro i; dsimp [getRel]; simp

lemma df_iter_lt (n r m : ℕ) (rules : List Rule) (k : ℕ) :
    ∀ i, getRel (iter n r m rules k (rules.map fun _ => 0)) i < 2 ^ (n ^ r) := by
  have haux : ∀ k s, (∀ i, getRel s i < 2 ^ (n ^ r)) → ∀ i, getRel (iter n r m rules k s) i < 2 ^ (n ^ r) := by
    intro k
    induction k with
    | zero => intro s hs i; exact hs i
    | succ k ih => intro s hs; exact ih _ (df_round_lt n r m rules s hs)
  apply haux
  intro i; dsimp [getRel]; rw [List.getD_eq_getElem?_getD]
  cases h : (rules.map fun _ => 0)[i - 1]? with
  | none => simp
  | some v =>
    have hmem : v ∈ rules.map (fun _ => 0) := List.mem_of_getElem? h
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    simp

lemma df_bf_evalRule_inv (n r m m' : ℕ) (Z : ℕ → ℕ → Prop)
    (hZ_bd : ∀ s t, Z s t → s < n ^ r ∧ t < n ^ r)
    (hZ_pat : ∀ s t, Z s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
      adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b))
    (hZ_forth : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n → ∃ w < n, Z (setDig n s a v) (setDig n t a w))
    (hZ_back : ∀ s t, Z s t → ∀ a w, 1 ≤ a → a ≤ r → w < n → ∃ v < n, Z (setDig n s a v) (setDig n t a w))
    (D : ℕ) (prv1 prv2 cur1 cur2 : List ℕ) (rl : Rule)
    (hwf : wfAux r D false cur1.length [rl] = true)
    (hprv_inv : ∀ i, 1 ≤ i → i ≤ D → ∀ s t, Z s t → Nat.testBit (getRel prv1 i) s = Nat.testBit (getRel prv2 i) t)
    (hcur_inv : ∀ i, 1 ≤ i → i ≤ cur1.length → ∀ s t, Z s t → Nat.testBit (getRel cur1 i) s = Nat.testBit (getRel cur2 i) t) :
    ∀ s t, Z s t → Nat.testBit (evalRule n r m prv1 cur1 rl) s = Nat.testBit (evalRule n r m' prv2 cur2 rl) t := by
  intro s t hZ
  obtain ⟨hs, ht⟩ := hZ_bd s t hZ
  cases rl with
  | E a b =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp [evalRule]; rw [df_testBit_maskOf, df_testBit_maskOf]
    simp only [hs, ht, decide_true, Bool.true_and]
    exact (hZ_pat s t hZ a b hwf.1.1 hwf.1.2 hwf.2.1 hwf.2.2).2
  | eq a b =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp [evalRule]; rw [df_testBit_maskOf, df_testBit_maskOf]
    simp only [hs, ht, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    exact (hZ_pat s t hZ a b hwf.1.1 hwf.1.2 hwf.2.1 hwf.2.2).1
  | lt a b =>
    simp [wfAux] at hwf
  | and i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp [evalRule]; rw [Nat.testBit_and, Nat.testBit_and,
      hcur_inv i hwf.1.1 hwf.1.2 s t hZ, hcur_inv k hwf.2.1 hwf.2.2 s t hZ]
  | or i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp [evalRule]; rw [Nat.testBit_or, Nat.testBit_or,
      hcur_inv i hwf.1.1 hwf.1.2 s t hZ, hcur_inv k hwf.2.1 hwf.2.2 s t hZ]
  | not i =>
    simp only [wfAux, Bool.and_true, decide_eq_true_eq] at hwf
    dsimp [evalRule]; rw [Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
      hcur_inv i hwf.1 hwf.2 s t hZ]
    simp [hs, ht]
  | ex a i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp [evalRule]; rw [df_testBit_maskOf, df_testBit_maskOf]
    simp only [hs, ht, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, htb⟩
      obtain ⟨w, hw, hZ'⟩ := hZ_forth s t hZ a v hwf.1.1 hwf.1.2 hv
      exact ⟨w, hw, (hcur_inv i hwf.2.1 hwf.2.2 _ _ hZ').symm.trans htb⟩
    · rintro ⟨w, hw, htb⟩
      obtain ⟨v, hv, hZ'⟩ := hZ_back s t hZ a w hwf.1.1 hwf.1.2 hw
      exact ⟨v, hv, (hcur_inv i hwf.2.1 hwf.2.2 _ _ hZ').trans htb⟩
  | prev i =>
    simp only [wfAux, Bool.and_true, decide_eq_true_eq] at hwf
    exact hprv_inv i hwf.1 hwf.2 s t hZ

lemma df_bf_answer_eq (n r m m' : ℕ) (rules : List Rule) (Z : ℕ → ℕ → Prop)
    (hn : 1 ≤ n)
    (hwf : WellFormed r false rules = true)
    (hZ_bd : ∀ s t, Z s t → s < n ^ r ∧ t < n ^ r)
    (hZ_pat : ∀ s t, Z s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
      adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b))
    (hZ_forth : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n → ∃ w < n, Z (setDig n s a v) (setDig n t a w))
    (hZ_back : ∀ s t, Z s t → ∀ a w, 1 ≤ a → a ≤ r → w < n → ∃ v < n, Z (setDig n s a v) (setDig n t a w))
    (hZ_ne : ∃ s t, Z s t) :
    answer n r m rules = answer n r m' rules := by
  dsimp [WellFormed] at hwf
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hwf
  rcases hwf with ⟨hne, hwf_aux⟩
  have hround_inv : ∀ prv1 prv2,
      (∀ i, 1 ≤ i → i ≤ rules.length → ∀ s t, Z s t → Nat.testBit (getRel prv1 i) s = Nat.testBit (getRel prv2 i) t) →
      ∀ i, 1 ≤ i → i ≤ rules.length → ∀ s t, Z s t →
        Nat.testBit (getRel (round n r m rules prv1) i) s = Nat.testBit (getRel (round n r m' rules prv2) i) t := by
    intro prv1 prv2 hprv
    have hfold : ∀ (B : List Rule) (cur1 cur2 : List ℕ),
        cur1.length = cur2.length →
        wfAux r rules.length false cur1.length B = true →
        (∀ i, 1 ≤ i → i ≤ cur1.length → ∀ s t, Z s t → Nat.testBit (getRel cur1 i) s = Nat.testBit (getRel cur2 i) t) →
        ∀ i, 1 ≤ i → i ≤ cur1.length + B.length → ∀ s t, Z s t →
          Nat.testBit (getRel (B.foldl (fun c rl => c ++ [evalRule n r m prv1 c rl]) cur1) i) s =
          Nat.testBit (getRel (B.foldl (fun c rl => c ++ [evalRule n r m' prv2 c rl]) cur2) i) t := by
      intro B
      induction B with
      | nil => intro cur1 cur2 _ _ hcur i hi1 hil s t hZ; exact hcur i hi1 (by simpa using hil) s t hZ
      | cons rl rest ih =>
        intro cur1 cur2 hlen hwfB hcur
        simp only [wfAux, Bool.and_eq_true] at hwfB
        have hrl_wf : wfAux r rules.length false cur1.length [rl] = true := by
          dsimp only [wfAux]; rw [hwfB.1]; rfl
        have hstep := df_bf_evalRule_inv n r m m' Z hZ_bd hZ_pat hZ_forth hZ_back
          rules.length prv1 prv2 cur1 cur2 rl hrl_wf hprv hcur
        have hih := ih (cur1 ++ [evalRule n r m prv1 cur1 rl]) (cur2 ++ [evalRule n r m' prv2 cur2 rl])
          (by simp [hlen]) (by simpa using hwfB.2)
          (by
            intro i hi1 hil s t hZ
            simp only [List.length_append, List.length_singleton] at hil
            by_cases hle : i ≤ cur1.length
            · rw [df_getRel_append_left cur1 _ i hi1 hle, df_getRel_append_left cur2 _ i hi1 (by omega)]
              exact hcur i hi1 hle s t hZ
            · have heq : i = cur1.length + 1 := by omega
              subst heq
              rw [df_getRel_append_singleton, hlen, df_getRel_append_singleton]
              exact hstep s t hZ)
        intro i hi1 hil s t hZ
        exact hih i hi1 (by simp at hil ⊢; omega) s t hZ
    intro i hi1 hil s t hZ
    exact hfold rules [] [] rfl hwf_aux (fun _ h1 h2 => by simp at h2; omega) i hi1 (by simpa using hil) s t hZ
  have hiter_inv : ∀ k, ∀ i, 1 ≤ i → i ≤ rules.length → ∀ s t, Z s t →
      Nat.testBit (getRel (iter n r m rules k (rules.map fun _ => 0)) i) s =
      Nat.testBit (getRel (iter n r m' rules k (rules.map fun _ => 0)) i) t := by
    have haux : ∀ k s1 s2,
        (∀ i, 1 ≤ i → i ≤ rules.length → ∀ s t, Z s t → Nat.testBit (getRel s1 i) s = Nat.testBit (getRel s2 i) t) →
        ∀ i, 1 ≤ i → i ≤ rules.length → ∀ s t, Z s t →
          Nat.testBit (getRel (iter n r m rules k s1) i) s = Nat.testBit (getRel (iter n r m' rules k s2) i) t := by
      intro k
      induction k with
      | zero => intro s1 s2 hs; exact hs
      | succ k ih => intro s1 s2 hs; exact ih _ _ (hround_inv s1 s2 hs)
    intro k
    apply haux
    intro i _ _ s t _
    have h0 : getRel (rules.map fun _ => 0) i = 0 := by
      dsimp [getRel]; rw [List.getD_eq_getElem?_getD]
      cases h : (rules.map fun _ => 0)[i - 1]? with
      | none => rfl
      | some v =>
        have hmem := List.mem_of_getElem? h
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨_, _, rfl⟩
        rfl
    rw [h0]; simp
  have hcov_l : ∀ s < n ^ r, ∃ t < n ^ r, Z s t := by
    intro s hs
    rcases hZ_ne with ⟨s0, t0, hZ0⟩
    have hstep : ∀ k ≤ r, ∃ s' t', Z s' t' ∧ ∀ a, 1 ≤ a → a ≤ k → dig n s' a = dig n s a := by
      intro k
      induction k with
      | zero => intro _; exact ⟨s0, t0, hZ0, fun _ h1 h2 => by omega⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨s1, t1, hZ1, hdig1⟩
        obtain ⟨w, hw, hZ2⟩ := hZ_forth s1 t1 hZ1 (k + 1) (dig n s (k + 1)) (by omega) hk (bf_dig_lt n s (k + 1) hn)
        refine ⟨setDig n s1 (k + 1) (dig n s (k + 1)), setDig n t1 (k + 1) w, hZ2, ?_⟩
        intro a ha1 hak
        by_cases ha : a = k + 1
        · subst ha; exact bf_dig_setDig_self n s1 (k + 1) (dig n s (k + 1)) hn (bf_dig_lt n s (k + 1) hn)
        · rw [bf_dig_setDig_ne n s1 (k + 1) a (dig n s (k + 1)) hn (by omega) ha1 ha (bf_dig_lt n s (k + 1) hn)]
          exact hdig1 a ha1 (by omega)
    rcases hstep r (Nat.le_refl r) with ⟨s', t', hZ', hdig'⟩
    have heq_s : s' = s := by
      have huniq : ∀ d x y, x < n ^ d → y < n ^ d → (∀ a, 1 ≤ a → a ≤ d → dig n x a = dig n y a) → x = y := by
        intro d
        induction d with
        | zero => intro x y hx hy _; simp at hx hy; omega
        | succ d ih =>
          intro x y hx hy hd
          have hm : x % n = y % n := by simpa [dig] using hd 1 (by omega) (by omega)
          have hdv : x / n = y / n := by
            apply ih
            · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at hx; exact hx
            · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at hy; exact hy
            · intro a ha1 had
              have := hd (a + 1) (by omega) (by omega)
              dsimp [dig] at this ⊢
              rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, bf_mul_pow_pred n a ha1]
              exact this
          have hx' := Nat.div_add_mod x n
          have hy' := Nat.div_add_mod y n
          rw [hm, hdv] at hx'; omega
      exact huniq r s' s (hZ_bd s' t' hZ').1 hs hdig'
    subst heq_s
    exact ⟨t', (hZ_bd s' t' hZ').2, hZ'⟩
  have hcov_r : ∀ t < n ^ r, ∃ s < n ^ r, Z s t := by
    intro t ht
    rcases hZ_ne with ⟨s0, t0, hZ0⟩
    have hstep : ∀ k ≤ r, ∃ s' t', Z s' t' ∧ ∀ a, 1 ≤ a → a ≤ k → dig n t' a = dig n t a := by
      intro k
      induction k with
      | zero => intro _; exact ⟨s0, t0, hZ0, fun _ h1 h2 => by omega⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨s1, t1, hZ1, hdig1⟩
        obtain ⟨v, hv, hZ2⟩ := hZ_back s1 t1 hZ1 (k + 1) (dig n t (k + 1)) (by omega) hk (bf_dig_lt n t (k + 1) hn)
        refine ⟨setDig n s1 (k + 1) v, setDig n t1 (k + 1) (dig n t (k + 1)), hZ2, ?_⟩
        intro a ha1 hak
        by_cases ha : a = k + 1
        · subst ha; exact bf_dig_setDig_self n t1 (k + 1) (dig n t (k + 1)) hn (bf_dig_lt n t (k + 1) hn)
        · rw [bf_dig_setDig_ne n t1 (k + 1) a (dig n t (k + 1)) hn (by omega) ha1 ha (bf_dig_lt n t (k + 1) hn)]
          exact hdig1 a ha1 (by omega)
    rcases hstep r (Nat.le_refl r) with ⟨s', t', hZ', hdig'⟩
    have heq_t : t' = t := by
      have huniq : ∀ d x y, x < n ^ d → y < n ^ d → (∀ a, 1 ≤ a → a ≤ d → dig n x a = dig n y a) → x = y := by
        intro d
        induction d with
        | zero => intro x y hx hy _; simp at hx hy; omega
        | succ d ih =>
          intro x y hx hy hd
          have hm : x % n = y % n := by simpa [dig] using hd 1 (by omega) (by omega)
          have hdv : x / n = y / n := by
            apply ih
            · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at hx; exact hx
            · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at hy; exact hy
            · intro a ha1 had
              have := hd (a + 1) (by omega) (by omega)
              dsimp [dig] at this ⊢
              rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, bf_mul_pow_pred n a ha1]
              exact this
          have hx' := Nat.div_add_mod x n
          have hy' := Nat.div_add_mod y n
          rw [hm, hdv] at hx'; omega
      exact huniq r t' t (hZ_bd s' t' hZ').2 ht hdig'
    subst heq_t
    exact ⟨s', (hZ_bd s' t' hZ').1, hZ'⟩
  have hlen_pos : 1 ≤ rules.length := by rcases hne with ⟨_, hmem⟩; exact List.length_pos_of_mem hmem
  have hfull_iff : ∀ x, x < 2 ^ (n ^ r) → (x = 2 ^ (n ^ r) - 1 ↔ ∀ k < n ^ r, Nat.testBit x k = true) := by
    intro x hx
    constructor
    · intro rfl k hk; rw [Nat.testBit_two_pow_sub_one]; simp [hk]
    · intro hall
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hk : k < n ^ r
      · simp [hk, hall k hk]
      · simp only [hk, decide_false]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  dsimp [answer]
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  rw [hfull_iff _ (df_iter_lt n r m rules _ _), hfull_iff _ (df_iter_lt n r m' rules _ _)]
  have hfin := hiter_inv (rules.length * n ^ r) rules.length hlen_pos (Nat.le_refl _)
  constructor
  · intro hall t ht
    obtain ⟨s, hs, hZ⟩ := hcov_r t ht
    rw [← hfin s t hZ]; exact hall s hs
  · intro hall s hs
    obtain ⟨t, ht, hZ⟩ := hcov_l s hs
    rw [hfin s t hZ]; exact hall t ht


def incK5 : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 6
  | 2, 0 => 1 | 2, 1 => 4 | 2, 2 => 7 | 2, 3 => 8
  | 3, 0 => 2 | 3, 1 => 5 | 3, 2 => 7 | 3, 3 => 9
  | 4, 0 => 3 | 4, 1 => 6 | 4, 2 => 8 | 4, 3 => 9
  | _, _ => 0


def mask0 : ℕ := 19754495922287933550319643005062402466339103454729663284487759227053502586886326541938237687545931074737523066855970156138317781777128243395479779407017778541171676989506738071150868896667757844567431722100187939025220307523280039201862563896765781658205657156894944553975455671641525620229547170808414608272808431722651573441123934998455356878666621599457816538733467781254042599850593069258806921660074809674828467082865348711359774109417032576101935963190382495529555308342269121122364845119091914386256408399242229984901810110497

def predicate0 (x y : Fin 60) : Bool :=
  PEqualNP.UniformTemplate.adj mask0 x y == (by
    haveI : Decidable (pgA 5 10 incK5 (fun _ => 0) x y) := by unfold pgA; infer_instance
    exact decide (pgA 5 10 incK5 (fun _ => 0) x y))

lemma mask0Spec : ∀ x y : ℕ, x < 60 → y < 60 →
    (PEqualNP.UniformTemplate.adj mask0 x y = true ↔ pgA 5 10 incK5 (fun _ => 0) x y) := by
  have cert : ∀ x y : Fin 60, predicate0 x y = true := by decide
  intro x y hx hy
  have e := cert ⟨x,hx⟩ ⟨y,hy⟩
  unfold predicate0 at e
  simp only [beq_iff_eq] at e
  rw [e]
  simp only [decide_eq_true_eq]

def mask1 : ℕ := 19754495922287933550319643005062402466339103454729663284487759227053502586886326541938237687545931074737523066855970156138317781777128243395479779407017778541171676989506738071150868896667757844567431722100187939025220307523280039201862563896765781658205657156894944553975455671641525620229547170808414608272808431722651573441123934998455356878666621599457816538733467781254042599850593069258806921660074809674828467082879778156773321039112155614856610506483084095235280290843659991581425286198794219839277000893326065099001884065825

def predicate1 (x y : Fin 60) : Bool :=
  PEqualNP.UniformTemplate.adj mask1 x y == (by
    haveI : Decidable (pgA 5 10 incK5 (fun v => if v = 0 then 1 else 0) x y) := by unfold pgA; infer_instance
    exact decide (pgA 5 10 incK5 (fun v => if v = 0 then 1 else 0) x y))

lemma mask1Spec : ∀ x y : ℕ, x < 60 → y < 60 →
    (PEqualNP.UniformTemplate.adj mask1 x y = true ↔ pgA 5 10 incK5 (fun v => if v = 0 then 1 else 0) x y) := by
  have cert : ∀ x y : Fin 60, predicate1 x y = true := by decide
  intro x y hx hy
  have e := cert ⟨x,hx⟩ ⟨y,hy⟩
  unfold predicate1 at e
  simp only [beq_iff_eq] at e
  rw [e]
  simp only [decide_eq_true_eq]

lemma result : (∀ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 4 false rules = true → PEqualNP.UniformTemplate.answer 60 4 mask1 rules = PEqualNP.UniformTemplate.answer 60 4 mask0 rules) ∧ PEqualNP.UniformTemplate.threeCol 60 mask0 = true ∧ PEqualNP.UniformTemplate.threeCol 60 mask1 = false := by
  have hinc : ∀ v i : ℕ, v < 5 → i < 4 → incK5 v i < 10 := by
    intro v i hv hi; interval_cases v <;> interval_cases i <;> decide
  have hdeg2 : ∀ j : ℕ, j < 10 → ((Finset.range 5 ×ˢ Finset.range 4).filter (fun p => incK5 p.1 p.2 = j)).card = 2 := by
    intro j hj; interval_cases j <;> decide
  have hnb : ∀ v : ℕ, v < 5 → 4 ≤ ((Finset.range 5).filter (fun u => u ≠ v ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ incK5 v i = incK5 u i')).card := by
    intro v hv; interval_cases v <;> decide
  have one : ∀ x y : ℕ, x < 60 → y < 60 →
      (PEqualNP.UniformTemplate.adj mask1 x y = true ↔ pgA 5 10 incK5 (fun v => (fun _ => 0) v + (if v = 0 then 1 else 0)) x y) := by
    simpa using mask1Spec
  obtain ⟨Z, bd, pat, forth, back, ne⟩ :=
    pg_escape_bf 4 5 10 0 mask0 mask1 incK5 (fun _ => 0) (by decide) (by decide) hinc hdeg2 hnb mask0Spec one
  exact ⟨fun rules wf => (df_bf_answer_eq 60 4 mask0 mask1 rules Z (by decide) wf bd pat forth back ne).symm,
    pgA_zero_threeCol 5 10 mask0 incK5 mask0Spec, pgA_one_not_threeCol 5 10 mask1 incK5 (by decide) hinc hdeg2 mask1Spec⟩

end PEqualNP.Outside.L_lib_25462

theorem PEqualNP.Outside.L_lib_25462 :
let M0 : ℕ := 19754495922287933550319643005062402466339103454729663284487759227053502586886326541938237687545931074737523066855970156138317781777128243395479779407017778541171676989506738071150868896667757844567431722100187939025220307523280039201862563896765781658205657156894944553975455671641525620229547170808414608272808431722651573441123934998455356878666621599457816538733467781254042599850593069258806921660074809674828467082865348711359774109417032576101935963190382495529555308342269121122364845119091914386256408399242229984901810110497
let M1 : ℕ := 19754495922287933550319643005062402466339103454729663284487759227053502586886326541938237687545931074737523066855970156138317781777128243395479779407017778541171676989506738071150868896667757844567431722100187939025220307523280039201862563896765781658205657156894944553975455671641525620229547170808414608272808431722651573441123934998455356878666621599457816538733467781254042599850593069258806921660074809674828467082879778156773321039112155614856610506483084095235280290843659991581425286198794219839277000893326065099001884065825
(∀ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 4 false rules = true → PEqualNP.UniformTemplate.answer 60 4 M1 rules = PEqualNP.UniformTemplate.answer 60 4 M0 rules) ∧
  PEqualNP.UniformTemplate.threeCol 60 M0 = true ∧ PEqualNP.UniformTemplate.threeCol 60 M1 = false := by
  exact PEqualNP.Outside.L_lib_25462.result
