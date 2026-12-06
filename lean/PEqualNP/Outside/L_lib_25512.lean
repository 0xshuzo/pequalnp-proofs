import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25512_aux

private lemma adj_irrefl (m x : ℕ) : PEqualNP.UniformTemplate.adj m x x = false := by
  simp [PEqualNP.UniformTemplate.adj]

private lemma adj_symm (m x y : ℕ) :
    PEqualNP.UniformTemplate.adj m x y = PEqualNP.UniformTemplate.adj m y x := by
  simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun hy => h hy.symm
    have hx : (x != y) = true := bne_iff_ne.mpr h
    have hy : (y != x) = true := bne_iff_ne.mpr h'
    simp [hx, hy, min_comm, max_comm]

private lemma dig_lt {n s a : ℕ} (hn : 1 ≤ n) : PEqualNP.UniformTemplate.dig n s a < n := by
  exact Nat.mod_lt _ (by omega)

private lemma dig_zero (n a : ℕ) : PEqualNP.UniformTemplate.dig n 0 a = 0 := by
  simp [PEqualNP.UniformTemplate.dig]

private lemma setDig_lt {n r s a v : ℕ} (hn : 1 ≤ n) (hs : s < n ^ r)
    (ha1 : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    PEqualNP.UniformTemplate.setDig n s a v < n ^ r := by
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  set k := a - 1 with hk_def
  have hkr : k < r := by omega
  have hpow : 0 < n ^ k := Nat.pow_pos (by omega)
  have hdiv : s = (s / n ^ k) * n ^ k + s % n ^ k := (Nat.div_add_mod' s (n ^ k)).symm
  have hdiv2 : s / n ^ k = (s / n ^ k / n) * n + (s / n ^ k) % n := (Nat.div_add_mod' _ n).symm
  have hle : ((s / n ^ k) % n) * n ^ k ≤ s := by
    calc ((s / n ^ k) % n) * n ^ k ≤ (s / n ^ k) * n ^ k :=
          Nat.mul_le_mul_right _ (Nat.mod_le _ _)
      _ ≤ s := Nat.div_mul_le_self _ _
  have hsub : s - ((s / n ^ k) % n) * n ^ k =
      (s / n ^ k / n) * (n * n ^ k) + s % n ^ k := by
    have h1 : s = (s / n ^ k / n) * (n * n ^ k) + ((s / n ^ k) % n) * n ^ k + s % n ^ k := by
      calc s = (s / n ^ k) * n ^ k + s % n ^ k := hdiv
        _ = ((s / n ^ k / n) * n + (s / n ^ k) % n) * n ^ k + s % n ^ k := by rw [← hdiv2]
        _ = (s / n ^ k / n) * (n * n ^ k) + ((s / n ^ k) % n) * n ^ k + s % n ^ k := by ring
    omega
  rw [hsub]
  have hq_lt : s / n ^ k / n < n ^ (r - k - 1) := by
    rw [Nat.div_div_eq_div_mul]
    have hpow_eq : n ^ r = n ^ (r - k - 1) * (n ^ k * n) := by
      have : r = (r - k - 1) + (k + 1) := by omega
      conv_lhs => rw [this, pow_add, pow_succ]
    rw [hpow_eq] at hs
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hmod_lt : s % n ^ k < n ^ k := Nat.mod_lt _ hpow
  have hpow_eq2 : n ^ r = n ^ (r - k - 1) * (n * n ^ k) := by
    have : r = (r - k - 1) + (k + 1) := by omega
    conv_lhs => rw [this]
    rw [pow_add, pow_succ]
    ring
  rw [hpow_eq2]
  have h1 : (s / n ^ k / n) + 1 ≤ n ^ (r - k - 1) := hq_lt
  have h2 : v + 1 ≤ n := hv
  calc (s / n ^ k / n) * (n * n ^ k) + s % n ^ k + v * n ^ k
      < (s / n ^ k / n) * (n * n ^ k) + n ^ k + v * n ^ k := by omega
    _ = (s / n ^ k / n) * (n * n ^ k) + (v + 1) * n ^ k := by ring
    _ ≤ (s / n ^ k / n) * (n * n ^ k) + n * n ^ k := by gcongr
    _ = ((s / n ^ k / n) + 1) * (n * n ^ k) := by ring
    _ ≤ n ^ (r - k - 1) * (n * n ^ k) := by gcongr

private lemma dig_setDig_same {n s a v : ℕ} (hn : 1 ≤ n) (hv : v < n) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n s a v) a = v := by
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  set k := a - 1
  have hpow : 0 < n ^ k := Nat.pow_pos (by omega)
  have hdiv : s = (s / n ^ k) * n ^ k + s % n ^ k := (Nat.div_add_mod' s (n ^ k)).symm
  have hdiv2 : s / n ^ k = (s / n ^ k / n) * n + (s / n ^ k) % n := (Nat.div_add_mod' _ n).symm
  have hsub : s - ((s / n ^ k) % n) * n ^ k + v * n ^ k =
      n ^ k * ((s / n ^ k / n) * n + v) + s % n ^ k := by
    have h1 : s = ((s / n ^ k / n) * (n * n ^ k) + s % n ^ k) + ((s / n ^ k) % n) * n ^ k := by
      calc s = (s / n ^ k) * n ^ k + s % n ^ k := hdiv
        _ = ((s / n ^ k / n) * n + (s / n ^ k) % n) * n ^ k + s % n ^ k := by rw [← hdiv2]
        _ = ((s / n ^ k / n) * (n * n ^ k) + s % n ^ k) + ((s / n ^ k) % n) * n ^ k := by ring
    have hsub1 : s - ((s / n ^ k) % n) * n ^ k = (s / n ^ k / n) * (n * n ^ k) + s % n ^ k := by
      calc s - ((s / n ^ k) % n) * n ^ k
          = ((s / n ^ k / n) * (n * n ^ k) + s % n ^ k + ((s / n ^ k) % n) * n ^ k) -
              ((s / n ^ k) % n) * n ^ k := congrArg (· - ((s / n ^ k) % n) * n ^ k) h1
        _ = (s / n ^ k / n) * (n * n ^ k) + s % n ^ k := Nat.add_sub_cancel _ _
    rw [hsub1]
    ring
  rw [hsub, Nat.mul_add_div hpow, Nat.div_eq_of_lt (Nat.mod_lt _ hpow), add_zero]
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hv]

private lemma dig_setDig_ne {n s a b v : ℕ} (hn : 1 ≤ n) (hv : v < n)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : b ≠ a) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n s a v) b =
      PEqualNP.UniformTemplate.dig n s b := by
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  set ka := a - 1
  set kb := b - 1
  have hkab : kb ≠ ka := by omega
  have hpowA : 0 < n ^ ka := Nat.pow_pos (by omega)
  have hpowB : 0 < n ^ kb := Nat.pow_pos (by omega)
  have hdiv : s = (s / n ^ ka) * n ^ ka + s % n ^ ka := (Nat.div_add_mod' s (n ^ ka)).symm
  have hdiv2 : s / n ^ ka = (s / n ^ ka / n) * n + (s / n ^ ka) % n := (Nat.div_add_mod' _ n).symm
  have hsub : s - ((s / n ^ ka) % n) * n ^ ka + v * n ^ ka =
      ((s / n ^ ka / n) * n + v) * n ^ ka + s % n ^ ka := by
    have h1 : s = ((s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka) + ((s / n ^ ka) % n) * n ^ ka := by
      calc s = (s / n ^ ka) * n ^ ka + s % n ^ ka := hdiv
        _ = ((s / n ^ ka / n) * n + (s / n ^ ka) % n) * n ^ ka + s % n ^ ka := by rw [← hdiv2]
        _ = ((s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka) + ((s / n ^ ka) % n) * n ^ ka := by ring
    have hsub1 : s - ((s / n ^ ka) % n) * n ^ ka = (s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka := by
      calc s - ((s / n ^ ka) % n) * n ^ ka
          = ((s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka + ((s / n ^ ka) % n) * n ^ ka) -
              ((s / n ^ ka) % n) * n ^ ka := congrArg (· - ((s / n ^ ka) % n) * n ^ ka) h1
        _ = (s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka := Nat.add_sub_cancel _ _
    rw [hsub1]
    ring
  rcases lt_or_gt_of_ne hkab with hlt | hgt
  ·
    have hka_eq : ka = (kb + 1) + (ka - kb - 1) := by omega
    have hpow_fac : n ^ ka = n ^ kb * (n * n ^ (ka - kb - 1)) := by
      conv_lhs => rw [hka_eq]
      rw [pow_add, pow_succ]
      ring
    have h1 : s - ((s / n ^ ka) % n) * n ^ ka + v * n ^ ka =
        n ^ kb * (((s / n ^ ka / n) * n + v) * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by
      rw [hsub, hpow_fac]; ring
    have h2 : s = n ^ kb * ((s / n ^ ka) * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by
      calc s = (s / n ^ ka) * n ^ ka + s % n ^ ka := hdiv
        _ = (s / n ^ ka) * (n ^ kb * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by rw [hpow_fac]
        _ = n ^ kb * ((s / n ^ ka) * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by ring
    rw [h1, Nat.mul_add_div hpowB]
    conv_rhs => rw [h2, Nat.mul_add_div hpowB]
    have hm1 : (((s / n ^ ka / n) * n + v) * (n * n ^ (ka - kb - 1))) % n = 0 := by
      have : ((s / n ^ ka / n) * n + v) * (n * n ^ (ka - kb - 1)) =
          n * (((s / n ^ ka / n) * n + v) * n ^ (ka - kb - 1)) := by ring
      rw [this, Nat.mul_mod_right]
    have hm2 : ((s / n ^ ka) * (n * n ^ (ka - kb - 1))) % n = 0 := by
      have : (s / n ^ ka) * (n * n ^ (ka - kb - 1)) = n * ((s / n ^ ka) * n ^ (ka - kb - 1)) := by ring
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_mod, hm1, zero_add, Nat.mod_mod]
    conv_rhs => rw [Nat.add_mod, hm2, zero_add, Nat.mod_mod]
  ·
    have hkb_eq : kb = (ka + 1) + (kb - ka - 1) := by omega
    have hpow_fac : n ^ kb = (n * n ^ ka) * n ^ (kb - ka - 1) := by
      conv_lhs => rw [hkb_eq]
      rw [pow_add, pow_succ]
      ring
    have hrem1 : v * n ^ ka + s % n ^ ka < n * n ^ ka := by
      have hmlt : s % n ^ ka < n ^ ka := Nat.mod_lt _ hpowA
      have : v + 1 ≤ n := hv
      calc v * n ^ ka + s % n ^ ka < v * n ^ ka + n ^ ka := by omega
        _ = (v + 1) * n ^ ka := by ring
        _ ≤ n * n ^ ka := by gcongr
    have hd1 : (s - ((s / n ^ ka) % n) * n ^ ka + v * n ^ ka) / (n * n ^ ka) = s / n ^ ka / n := by
      rw [hsub]
      have : ((s / n ^ ka / n) * n + v) * n ^ ka + s % n ^ ka =
          (n * n ^ ka) * (s / n ^ ka / n) + (v * n ^ ka + s % n ^ ka) := by ring
      rw [this, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem1, add_zero]
    have hd2 : s / (n * n ^ ka) = s / n ^ ka / n := by
      rw [mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hpow_fac, ← Nat.div_div_eq_div_mul, hd1, ← Nat.div_div_eq_div_mul, hd2]

private lemma step_color (n m : ℕ) (hn : 1 ≤ n)
    (htf : ∀ x y z : ℕ, x < n → y < n → z < n →
      PEqualNP.UniformTemplate.adj m x y = true →
      PEqualNP.UniformTemplate.adj m y z = true →
      PEqualNP.UniformTemplate.adj m x z = true → False)
    (u1 u2 u3 v : ℕ) (hu1 : u1 < n) (hu2 : u2 < n) (hu3 : u3 < n) (hv : v < n)
    (k1 k2 k3 : ℕ) (hk1 : k1 < 3) (hk2 : k2 < 3) (hk3 : k3 < 3)
    (heq12 : u1 = u2 → k1 = k2) (heq13 : u1 = u3 → k1 = k3) (heq23 : u2 = u3 → k2 = k3)
    (hadj12 : PEqualNP.UniformTemplate.adj m u1 u2 = true → k1 ≠ k2)
    (hadj13 : PEqualNP.UniformTemplate.adj m u1 u3 = true → k1 ≠ k3)
    (hadj23 : PEqualNP.UniformTemplate.adj m u2 u3 = true → k2 ≠ k3)
    (hinv : k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
      PEqualNP.UniformTemplate.adj m u1 u2 = true ∨
      PEqualNP.UniformTemplate.adj m u1 u3 = true ∨
      PEqualNP.UniformTemplate.adj m u2 u3 = true) :
    ∃ k : ℕ, k < 3 ∧
      (v = u1 → k = k1) ∧ (v = u2 → k = k2) ∧ (v = u3 → k = k3) ∧
      (PEqualNP.UniformTemplate.adj m v u1 = true → k ≠ k1) ∧
      (PEqualNP.UniformTemplate.adj m v u2 = true → k ≠ k2) ∧
      (PEqualNP.UniformTemplate.adj m v u3 = true → k ≠ k3) ∧
      (k ≠ k1 → k ≠ k2 → k1 ≠ k2 →
        PEqualNP.UniformTemplate.adj m v u1 = true ∨
        PEqualNP.UniformTemplate.adj m v u2 = true ∨
        PEqualNP.UniformTemplate.adj m u1 u2 = true) ∧
      (k ≠ k1 → k ≠ k3 → k1 ≠ k3 →
        PEqualNP.UniformTemplate.adj m v u1 = true ∨
        PEqualNP.UniformTemplate.adj m v u3 = true ∨
        PEqualNP.UniformTemplate.adj m u1 u3 = true) ∧
      (k ≠ k2 → k ≠ k3 → k2 ≠ k3 →
        PEqualNP.UniformTemplate.adj m v u2 = true ∨
        PEqualNP.UniformTemplate.adj m v u3 = true ∨
        PEqualNP.UniformTemplate.adj m u2 u3 = true) := by

  by_cases hv1 : v = u1
  · subst hv1
    refine ⟨k1, hk1, fun _ => rfl, heq12, heq13,
      (fun h => by rw [adj_irrefl] at h; cases h), hadj12, hadj13,
      fun h => (h rfl).elim, fun h => (h rfl).elim, hinv⟩
  by_cases hv2 : v = u2
  · subst hv2
    refine ⟨k2, hk2, fun h => (heq12 h.symm).symm, fun _ => rfl, heq23,
      fun h => (hadj12 (by rw [adj_symm]; exact h)).symm,
      (fun h => by rw [adj_irrefl] at h; cases h), hadj23,
      fun _ h => (h rfl).elim, fun h21 h23 h13 => ?_, fun h => (h rfl).elim⟩
    rcases hinv h21.symm h13 h23 with h | h | h
    · exact Or.inl (by rw [adj_symm]; exact h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  by_cases hv3 : v = u3
  · subst hv3
    refine ⟨k3, hk3, fun h => (heq13 h.symm).symm, fun h => (heq23 h.symm).symm, fun _ => rfl,
      fun h => (hadj13 (by rw [adj_symm]; exact h)).symm,
      fun h => (hadj23 (by rw [adj_symm]; exact h)).symm,
      (fun h => by rw [adj_irrefl] at h; cases h),
      fun h31 h32 h12 => ?_, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
    rcases hinv h12 h31.symm h32.symm with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (by rw [adj_symm]; exact h)
    · exact Or.inr (Or.inl (by rw [adj_symm]; exact h))

  have ha12 := PEqualNP.UniformTemplate.adj m u1 u2
  have ha13 := PEqualNP.UniformTemplate.adj m u1 u3
  have ha23 := PEqualNP.UniformTemplate.adj m u2 u3
  have hv1a := PEqualNP.UniformTemplate.adj m v u1
  have hv2a := PEqualNP.UniformTemplate.adj m v u2
  have hv3a := PEqualNP.UniformTemplate.adj m v u3
  have htf12 : PEqualNP.UniformTemplate.adj m v u1 = true →
      PEqualNP.UniformTemplate.adj m v u2 = true →
      PEqualNP.UniformTemplate.adj m u1 u2 = true → False :=
    fun h1 h2 h3 => htf v u1 u2 hv hu1 hu2 h1 h3 h2
  have htf13 : PEqualNP.UniformTemplate.adj m v u1 = true →
      PEqualNP.UniformTemplate.adj m v u3 = true →
      PEqualNP.UniformTemplate.adj m u1 u3 = true → False :=
    fun h1 h2 h3 => htf v u1 u3 hv hu1 hu3 h1 h3 h2
  have htf23 : PEqualNP.UniformTemplate.adj m v u2 = true →
      PEqualNP.UniformTemplate.adj m v u3 = true →
      PEqualNP.UniformTemplate.adj m u2 u3 = true → False :=
    fun h1 h2 h3 => htf v u2 u3 hv hu2 hu3 h1 h3 h2

  by_cases h12 : k1 = k2
  ·
    by_cases h13 : k1 = k3
    ·
      by_cases hadj : PEqualNP.UniformTemplate.adj m v u1 = true ∨
          PEqualNP.UniformTemplate.adj m v u2 = true ∨
          PEqualNP.UniformTemplate.adj m v u3 = true
      · refine ⟨(k1 + 1) % 3, Nat.mod_lt _ (by omega),
          fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
          fun _ => by omega, fun _ => by omega, fun _ => by omega,
          fun _ _ h => (h h12).elim, fun _ _ h => (h h13).elim,
          fun _ _ h => (h (h12.symm.trans h13)).elim⟩
      · push_neg at hadj
        refine ⟨k1, hk1, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
          fun h => (hadj.1 h).elim, fun h => (hadj.2.1 h).elim, fun h => (hadj.2.2 h).elim,
          fun h => (h rfl).elim, fun h => (h rfl).elim,
          fun h => (h h12).elim⟩
    ·
      by_cases hv3e : PEqualNP.UniformTemplate.adj m v u3 = true
      · by_cases hv12e : PEqualNP.UniformTemplate.adj m v u1 = true ∨
            PEqualNP.UniformTemplate.adj m v u2 = true
        ·
          refine ⟨3 - k1 - k3, by omega,
            fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
            fun _ => by omega, fun _ => by omega, fun _ => by omega,
            fun _ _ h => (h h12).elim,
            fun _ _ _ => Or.inr (Or.inl hv3e),
            fun _ _ _ => Or.inr (Or.inl hv3e)⟩
        · push_neg at hv12e
          refine ⟨k1, hk1, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
            fun h => (hv12e.1 h).elim, fun h => (hv12e.2 h).elim, fun _ => h13,
            fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h h12).elim⟩
      ·
        refine ⟨k3, hk3, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
          fun _ => fun h => h13 h.symm, fun _ => fun h => h13 (h12.trans h.symm),
          fun h => (hv3e h).elim,
          fun _ _ h => (h h12).elim, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
  · by_cases h13 : k1 = k3
    ·
      by_cases hv2e : PEqualNP.UniformTemplate.adj m v u2 = true
      · by_cases hv13e : PEqualNP.UniformTemplate.adj m v u1 = true ∨
            PEqualNP.UniformTemplate.adj m v u3 = true
        · refine ⟨3 - k1 - k2, by omega,
            fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
            fun _ => by omega, fun _ => by omega, fun _ => by omega,
            fun _ _ _ => Or.inr (Or.inl hv2e),
            fun _ _ h => (h h13).elim,
            fun _ _ _ => Or.inl hv2e⟩
        · push_neg at hv13e
          refine ⟨k1, hk1, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
            fun h => (hv13e.1 h).elim, fun _ => h12, fun h => (hv13e.2 h).elim,
            fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ h => (h h13).elim⟩
      · refine ⟨k2, hk2, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
          fun _ => fun h => h12 h.symm, fun h => (hv2e h).elim,
          fun _ => fun h => h12 (h13.trans h.symm),
          fun _ h => (h rfl).elim, fun _ _ h => (h h13).elim, fun h => (h rfl).elim⟩
    · by_cases h23 : k2 = k3
      ·
        by_cases hv1e : PEqualNP.UniformTemplate.adj m v u1 = true
        · by_cases hv23e : PEqualNP.UniformTemplate.adj m v u2 = true ∨
              PEqualNP.UniformTemplate.adj m v u3 = true
          · refine ⟨3 - k1 - k2, by omega,
              fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
              fun _ => by omega, fun _ => by omega, fun _ => by omega,
              fun _ _ _ => Or.inl hv1e,
              fun _ _ _ => Or.inl hv1e,
              fun _ _ h => (h h23).elim⟩
          · push_neg at hv23e
            refine ⟨k2, hk2, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
              fun _ => fun h => h12 h.symm, fun h => (hv23e.1 h).elim, fun h => (hv23e.2 h).elim,
              fun _ h => (h rfl).elim, fun _ h => (h h23).elim, fun h => (h rfl).elim⟩
        · refine ⟨k1, hk1, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
            fun h => (hv1e h).elim, fun _ => h12, fun _ => h13,
            fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ _ h => (h h23).elim⟩
      ·
        rcases hinv h12 h13 h23 with he12 | he13 | he23
        ·
          by_cases hv3e : PEqualNP.UniformTemplate.adj m v u3 = true
          · by_cases hv1e : PEqualNP.UniformTemplate.adj m v u1 = true
            · have hv2e : PEqualNP.UniformTemplate.adj m v u2 ≠ true :=
                fun h => htf12 hv1e h he12
              refine ⟨k2, hk2, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
                fun _ => fun h => h12 h.symm, fun h => (hv2e h).elim, fun _ => h23,
                fun _ h => (h rfl).elim, fun _ _ _ => Or.inl hv1e, fun h => (h rfl).elim⟩
            · refine ⟨k1, hk1, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
                fun h => (hv1e h).elim, fun _ => h12, fun _ => h13,
                fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ _ _ => Or.inr (Or.inl hv3e)⟩
          · refine ⟨k3, hk3, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
              fun _ => fun h => h13 h.symm, fun _ => fun h => h23 h.symm, fun h => (hv3e h).elim,
              fun _ _ _ => Or.inr (Or.inr he12), fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
        ·
          by_cases hv2e : PEqualNP.UniformTemplate.adj m v u2 = true
          · by_cases hv1e : PEqualNP.UniformTemplate.adj m v u1 = true
            · have hv3e : PEqualNP.UniformTemplate.adj m v u3 ≠ true :=
                fun h => htf13 hv1e h he13
              refine ⟨k3, hk3, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
                fun _ => fun h => h13 h.symm, fun _ => fun h => h23 h.symm, fun h => (hv3e h).elim,
                fun _ _ _ => Or.inl hv1e, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
            · refine ⟨k1, hk1, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
                fun h => (hv1e h).elim, fun _ => h12, fun _ => h13,
                fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ _ _ => Or.inl hv2e⟩
          · refine ⟨k2, hk2, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
              fun _ => fun h => h12 h.symm, fun h => (hv2e h).elim, fun _ => h23,
              fun _ h => (h rfl).elim, fun _ _ _ => Or.inr (Or.inr he13), fun h => (h rfl).elim⟩
        ·
          by_cases hv1e : PEqualNP.UniformTemplate.adj m v u1 = true
          · by_cases hv2e : PEqualNP.UniformTemplate.adj m v u2 = true
            · have hv3e : PEqualNP.UniformTemplate.adj m v u3 ≠ true :=
                fun h => htf23 hv2e h he23
              refine ⟨k3, hk3, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
                fun _ => fun h => h13 h.symm, fun _ => fun h => h23 h.symm, fun h => (hv3e h).elim,
                fun _ _ _ => Or.inl hv1e, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
            · refine ⟨k2, hk2, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
                fun _ => fun h => h12 h.symm, fun h => (hv2e h).elim, fun _ => h23,
                fun _ h => (h rfl).elim, fun _ _ _ => Or.inl hv1e, fun h => (h rfl).elim⟩
          · refine ⟨k1, hk1, fun h => (hv1 h).elim, fun h => (hv2 h).elim, fun h => (hv3 h).elim,
              fun h => (hv1e h).elim, fun _ => h12, fun _ => h13,
              fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ _ _ => Or.inr (Or.inr he23)⟩

private lemma passes4_of_tf : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (n m : ℕ), 1 ≤ n →
    (∀ x y z : ℕ, x < n → y < n → z < n →
      PEqualNP.UniformTemplate.adj m x y = true → PEqualNP.UniformTemplate.adj m y z = true → PEqualNP.UniformTemplate.adj m x z = true → False) →
    Passes 4 n m := by
  intro Passes n m hn htf
  let W : ℕ → ℕ → Prop := fun s c =>
    s < n ^ 4 ∧ c < 3 ^ 4 ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 →
      (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b →
        PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a)
          (PEqualNP.UniformTemplate.dig n s b) = true →
        PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
    (∀ a b d : ℕ, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 → 1 ≤ d → d ≤ 4 →
      PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b →
      PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c d →
      PEqualNP.UniformTemplate.dig 3 c b ≠ PEqualNP.UniformTemplate.dig 3 c d →
      PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true ∨
      PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s d) = true ∨
      PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s b) (PEqualNP.UniformTemplate.dig n s d) = true)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨0, 0, Nat.pow_pos (by omega), by decide, ?_, ?_⟩
    · intro a b _ _ _ _
      simp only [PEqualNP.Outside.L_lib_25512_aux.dig_zero, PEqualNP.Outside.L_lib_25512_aux.adj_irrefl]
      exact ⟨fun _ => trivial, fun h => by cases h⟩
    · intro a b d _ _ _ _ _ _ hab
      simp only [PEqualNP.Outside.L_lib_25512_aux.dig_zero] at hab
      exact (hab rfl).elim
  · intro s c hW; exact ⟨hW.1, hW.2.1⟩
  · intro s c hW; exact hW.2.2.1
  · intro s c hW a v ha1 ha4 hv

    have hother : ∃ i1 i2 i3 : ℕ,
        1 ≤ i1 ∧ i1 ≤ 4 ∧ 1 ≤ i2 ∧ i2 ≤ 4 ∧ 1 ≤ i3 ∧ i3 ≤ 4 ∧
        i1 ≠ a ∧ i2 ≠ a ∧ i3 ≠ a ∧
        ∀ x : ℕ, 1 ≤ x → x ≤ 4 → x = a ∨ x = i1 ∨ x = i2 ∨ x = i3 := by
      interval_cases a
      · exact ⟨2, 3, 4, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, fun x h1 h4 => by omega⟩
      · exact ⟨1, 3, 4, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, fun x h1 h4 => by omega⟩
      · exact ⟨1, 2, 4, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, fun x h1 h4 => by omega⟩
      · exact ⟨1, 2, 3, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, fun x h1 h4 => by omega⟩
    obtain ⟨i1, i2, i3, hi1a, hi1b, hi2a, hi2b, hi3a, hi3b, h1a, h2a, h3a, hall⟩ := hother
    obtain ⟨k, hk, heq1, heq2, heq3, hadj1, hadj2, hadj3, htr12, htr13, htr23⟩ :=
      PEqualNP.Outside.L_lib_25512_aux.step_color n m hn htf
        (PEqualNP.UniformTemplate.dig n s i1)
        (PEqualNP.UniformTemplate.dig n s i2)
        (PEqualNP.UniformTemplate.dig n s i3) v
        (PEqualNP.Outside.L_lib_25512_aux.dig_lt hn)
        (PEqualNP.Outside.L_lib_25512_aux.dig_lt hn)
        (PEqualNP.Outside.L_lib_25512_aux.dig_lt hn) hv
        (PEqualNP.UniformTemplate.dig 3 c i1)
        (PEqualNP.UniformTemplate.dig 3 c i2)
        (PEqualNP.UniformTemplate.dig 3 c i3)
        (PEqualNP.Outside.L_lib_25512_aux.dig_lt (by omega))
        (PEqualNP.Outside.L_lib_25512_aux.dig_lt (by omega))
        (PEqualNP.Outside.L_lib_25512_aux.dig_lt (by omega))
        (hW.2.2.1 i1 i2 hi1a hi1b hi2a hi2b).1
        (hW.2.2.1 i1 i3 hi1a hi1b hi3a hi3b).1
        (hW.2.2.1 i2 i3 hi2a hi2b hi3a hi3b).1
        (hW.2.2.1 i1 i2 hi1a hi1b hi2a hi2b).2
        (hW.2.2.1 i1 i3 hi1a hi1b hi3a hi3b).2
        (hW.2.2.1 i2 i3 hi2a hi2b hi3a hi3b).2
        (hW.2.2.2 i1 i2 i3 hi1a hi1b hi2a hi2b hi3a hi3b)
    refine ⟨k, hk, ?_, ?_, ?_, ?_⟩
    · exact PEqualNP.Outside.L_lib_25512_aux.setDig_lt hn hW.1 ha1 ha4 hv
    · exact PEqualNP.Outside.L_lib_25512_aux.setDig_lt (by omega) hW.2.1 ha1 ha4 hk
    ·
      intro x y hx1 hx4 hy1 hy4
      have hdx : ∀ z, 1 ≤ z → z ≤ 4 →
          (z = a → PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n s a v) z = v ∧
                   PEqualNP.UniformTemplate.dig 3 (PEqualNP.UniformTemplate.setDig 3 c a k) z = k) ∧
          (z ≠ a → PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n s a v) z =
                     PEqualNP.UniformTemplate.dig n s z ∧
                   PEqualNP.UniformTemplate.dig 3 (PEqualNP.UniformTemplate.setDig 3 c a k) z =
                     PEqualNP.UniformTemplate.dig 3 c z) := by
        intro z hz1 _
        exact ⟨fun hza => by subst hza; exact ⟨PEqualNP.Outside.L_lib_25512_aux.dig_setDig_same hn hv,
                 PEqualNP.Outside.L_lib_25512_aux.dig_setDig_same (by omega) hk⟩,
               fun hza => ⟨PEqualNP.Outside.L_lib_25512_aux.dig_setDig_ne hn hv ha1 hz1 hza,
                 PEqualNP.Outside.L_lib_25512_aux.dig_setDig_ne (by omega) hk ha1 hz1 hza⟩⟩
      rcases hall x hx1 hx4 with hx | hx | hx | hx <;>
      rcases hall y hy1 hy4 with hy | hy | hy | hy <;> rw [hx, hy]
      · simp [(hdx a ha1 ha4).1 rfl, PEqualNP.Outside.L_lib_25512_aux.adj_irrefl]
      · simp only [(hdx a ha1 ha4).1 rfl, (hdx i1 hi1a hi1b).2 h1a]; exact ⟨heq1, hadj1⟩
      · simp only [(hdx a ha1 ha4).1 rfl, (hdx i2 hi2a hi2b).2 h2a]; exact ⟨heq2, hadj2⟩
      · simp only [(hdx a ha1 ha4).1 rfl, (hdx i3 hi3a hi3b).2 h3a]; exact ⟨heq3, hadj3⟩
      · simp only [(hdx i1 hi1a hi1b).2 h1a, (hdx a ha1 ha4).1 rfl]
        exact ⟨fun h => (heq1 h.symm).symm,
               fun h => (hadj1 (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h)).symm⟩
      · simp only [(hdx i1 hi1a hi1b).2 h1a]; exact ⟨fun _ => trivial, (hW.2.2.1 i1 i1 hi1a hi1b hi1a hi1b).2⟩
      · simp only [(hdx i1 hi1a hi1b).2 h1a, (hdx i2 hi2a hi2b).2 h2a]; exact hW.2.2.1 i1 i2 hi1a hi1b hi2a hi2b
      · simp only [(hdx i1 hi1a hi1b).2 h1a, (hdx i3 hi3a hi3b).2 h3a]; exact hW.2.2.1 i1 i3 hi1a hi1b hi3a hi3b
      · simp only [(hdx i2 hi2a hi2b).2 h2a, (hdx a ha1 ha4).1 rfl]
        exact ⟨fun h => (heq2 h.symm).symm,
               fun h => (hadj2 (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h)).symm⟩
      · simp only [(hdx i2 hi2a hi2b).2 h2a, (hdx i1 hi1a hi1b).2 h1a]; exact hW.2.2.1 i2 i1 hi2a hi2b hi1a hi1b
      · simp only [(hdx i2 hi2a hi2b).2 h2a]; exact ⟨fun _ => trivial, (hW.2.2.1 i2 i2 hi2a hi2b hi2a hi2b).2⟩
      · simp only [(hdx i2 hi2a hi2b).2 h2a, (hdx i3 hi3a hi3b).2 h3a]; exact hW.2.2.1 i2 i3 hi2a hi2b hi3a hi3b
      · simp only [(hdx i3 hi3a hi3b).2 h3a, (hdx a ha1 ha4).1 rfl]
        exact ⟨fun h => (heq3 h.symm).symm,
               fun h => (hadj3 (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h)).symm⟩
      · simp only [(hdx i3 hi3a hi3b).2 h3a, (hdx i1 hi1a hi1b).2 h1a]; exact hW.2.2.1 i3 i1 hi3a hi3b hi1a hi1b
      · simp only [(hdx i3 hi3a hi3b).2 h3a, (hdx i2 hi2a hi2b).2 h2a]; exact hW.2.2.1 i3 i2 hi3a hi3b hi2a hi2b
      · simp only [(hdx i3 hi3a hi3b).2 h3a]; exact ⟨fun _ => trivial, (hW.2.2.1 i3 i3 hi3a hi3b hi3a hi3b).2⟩
    ·
      intro x y z hx1 hx4 hy1 hy4 hz1 hz4 hxy hxz hyz
      set s' := PEqualNP.UniformTemplate.setDig n s a v
      set c' := PEqualNP.UniformTemplate.setDig 3 c a k
      have hsa : PEqualNP.UniformTemplate.dig n s' a = v :=
        PEqualNP.Outside.L_lib_25512_aux.dig_setDig_same hn hv
      have hca : PEqualNP.UniformTemplate.dig 3 c' a = k :=
        PEqualNP.Outside.L_lib_25512_aux.dig_setDig_same (by omega) hk
      have hsne : ∀ w, 1 ≤ w → w ≠ a → PEqualNP.UniformTemplate.dig n s' w = PEqualNP.UniformTemplate.dig n s w :=
        fun w hw1 hwa => PEqualNP.Outside.L_lib_25512_aux.dig_setDig_ne hn hv ha1 hw1 hwa
      have hcne : ∀ w, 1 ≤ w → w ≠ a → PEqualNP.UniformTemplate.dig 3 c' w = PEqualNP.UniformTemplate.dig 3 c w :=
        fun w hw1 hwa => PEqualNP.Outside.L_lib_25512_aux.dig_setDig_ne (by omega) hk ha1 hw1 hwa
      have htr_symm : ∀ p q r : ℕ,
          (PEqualNP.UniformTemplate.adj m p q = true ∨ PEqualNP.UniformTemplate.adj m p r = true ∨
            PEqualNP.UniformTemplate.adj m q r = true) →
          (PEqualNP.UniformTemplate.adj m q p = true ∨ PEqualNP.UniformTemplate.adj m q r = true ∨
            PEqualNP.UniformTemplate.adj m p r = true) := by
        intro p q r h
        rcases h with h | h | h
        · exact Or.inl (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have htr_rot : ∀ p q r : ℕ,
          (PEqualNP.UniformTemplate.adj m p q = true ∨ PEqualNP.UniformTemplate.adj m p r = true ∨
            PEqualNP.UniformTemplate.adj m q r = true) →
          (PEqualNP.UniformTemplate.adj m q r = true ∨ PEqualNP.UniformTemplate.adj m q p = true ∨
            PEqualNP.UniformTemplate.adj m r p = true) := by
        intro p q r h
        rcases h with h | h | h
        · exact Or.inr (Or.inl (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
        · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
        · exact Or.inl h

      by_cases hxa : x = a
      · rw [hxa] at hxy hxz ⊢
        have hya : y ≠ a := fun h => by rw [h] at hxy; exact hxy rfl
        have hza : z ≠ a := fun h => by rw [h] at hxz; exact hxz rfl
        rw [hsa, hsne y hy1 hya, hsne z hz1 hza]
        simp only [hca, hcne y hy1 hya, hcne z hz1 hza] at hxy hxz hyz
        rcases hall y hy1 hy4 with hy | hy | hy | hy <;> rw [hy] at hya hxy hyz ⊢
        · exact (hya rfl).elim
        · rcases hall z hz1 hz4 with hz | hz | hz | hz <;> rw [hz] at hza hxz hyz ⊢
          · exact (hza rfl).elim
          · exact (hyz rfl).elim
          · exact htr12 hxy hxz hyz
          · exact htr13 hxy hxz hyz
        · rcases hall z hz1 hz4 with hz | hz | hz | hz <;> rw [hz] at hza hxz hyz ⊢
          · exact (hza rfl).elim
          · rcases htr12 hxz hxy hyz.symm with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
          · exact (hyz rfl).elim
          · exact htr23 hxy hxz hyz
        · rcases hall z hz1 hz4 with hz | hz | hz | hz <;> rw [hz] at hza hxz hyz ⊢
          · exact (hza rfl).elim
          · rcases htr13 hxz hxy hyz.symm with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
          · rcases htr23 hxz hxy hyz.symm with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
          · exact (hyz rfl).elim
      · by_cases hya : y = a
        · rw [hya] at hxy hyz ⊢
          have hza : z ≠ a := fun h => by rw [h] at hyz; exact hyz rfl
          rw [hsa, hsne x hx1 hxa, hsne z hz1 hza]
          simp only [hca, hcne x hx1 hxa, hcne z hz1 hza] at hxy hxz hyz
          apply htr_symm
          rcases hall x hx1 hx4 with hx | hx | hx | hx <;> rw [hx] at hxa hxy hxz ⊢
          · exact (hxa rfl).elim
          · rcases hall z hz1 hz4 with hz | hz | hz | hz <;> rw [hz] at hza hxz hyz ⊢
            · exact (hza rfl).elim
            · exact (hxz rfl).elim
            · exact htr12 hxy.symm hyz hxz
            · exact htr13 hxy.symm hyz hxz
          · rcases hall z hz1 hz4 with hz | hz | hz | hz <;> rw [hz] at hza hxz hyz ⊢
            · exact (hza rfl).elim
            · rcases htr12 hyz hxy.symm hxz.symm with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
            · exact (hxz rfl).elim
            · exact htr23 hxy.symm hyz hxz
          · rcases hall z hz1 hz4 with hz | hz | hz | hz <;> rw [hz] at hza hxz hyz ⊢
            · exact (hza rfl).elim
            · rcases htr13 hyz hxy.symm hxz.symm with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
            · rcases htr23 hyz hxy.symm hxz.symm with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
            · exact (hxz rfl).elim
        · by_cases hza : z = a
          · rw [hza] at hxz hyz ⊢
            rw [hsa, hsne x hx1 hxa, hsne y hy1 hya]
            simp only [hca, hcne x hx1 hxa, hcne y hy1 hya] at hxy hxz hyz
            apply htr_rot
            rcases hall x hx1 hx4 with hx | hx | hx | hx <;> rw [hx] at hxa hxy hxz ⊢
            · exact (hxa rfl).elim
            · rcases hall y hy1 hy4 with hy | hy | hy | hy <;> rw [hy] at hya hxy hyz ⊢
              · exact (hya rfl).elim
              · exact (hxy rfl).elim
              · exact htr12 hxz.symm hyz.symm hxy
              · exact htr13 hxz.symm hyz.symm hxy
            · rcases hall y hy1 hy4 with hy | hy | hy | hy <;> rw [hy] at hya hxy hyz ⊢
              · exact (hya rfl).elim
              · rcases htr12 hyz.symm hxz.symm hxy.symm with h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
              · exact (hxy rfl).elim
              · exact htr23 hxz.symm hyz.symm hxy
            · rcases hall y hy1 hy4 with hy | hy | hy | hy <;> rw [hy] at hya hxy hyz ⊢
              · exact (hya rfl).elim
              · rcases htr13 hyz.symm hxz.symm hxy.symm with h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
              · rcases htr23 hyz.symm hxz.symm hxy.symm with h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (by rw [PEqualNP.Outside.L_lib_25512_aux.adj_symm]; exact h))
              · exact (hxy rfl).elim
          · rw [hsne x hx1 hxa, hsne y hy1 hya, hsne z hz1 hza]
            simp only [hcne x hx1 hxa, hcne y hy1 hya, hcne z hz1 hza] at hxy hxz hyz
            exact hW.2.2.2 x y z hx1 hx4 hy1 hy4 hz1 hz4 hxy hxz hyz

private def grotzsch : ℕ := 34903520977275493

private lemma grotzsch_lt : grotzsch < 2 ^ 55 := by decide

private lemma adj_grotzsch_ge11 (u v : ℕ) (h : 11 ≤ u ∨ 11 ≤ v) :
    PEqualNP.UniformTemplate.adj grotzsch u v = false := by
  unfold PEqualNP.UniformTemplate.adj PEqualNP.UniformTemplate.pairIdx
  have hmax : 11 ≤ max u v := by omega
  have hidx : 55 ≤ max u v * (max u v - 1) / 2 + min u v := by
    have h1 : 11 * 10 ≤ max u v * (max u v - 1) := by
      exact Nat.mul_le_mul hmax (by omega)
    omega
  have hbit : Nat.testBit grotzsch (max u v * (max u v - 1) / 2 + min u v) = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le grotzsch_lt (Nat.pow_le_pow_right (by omega) hidx))
  simp [hbit]

private lemma grotzsch_tf_fin11 :
    ∀ x y z : Fin 11,
      PEqualNP.UniformTemplate.adj grotzsch x.val y.val = true →
      PEqualNP.UniformTemplate.adj grotzsch y.val z.val = true →
      PEqualNP.UniformTemplate.adj grotzsch x.val z.val = true → False := by
  decide

private lemma grotzsch_tf (n : ℕ) :
    ∀ x y z : ℕ, x < n → y < n → z < n →
      PEqualNP.UniformTemplate.adj grotzsch x y = true →
      PEqualNP.UniformTemplate.adj grotzsch y z = true →
      PEqualNP.UniformTemplate.adj grotzsch x z = true → False := by
  intro x y z _ _ _ hxy hyz hxz
  by_cases hx : x < 11
  · by_cases hy : y < 11
    · by_cases hz : z < 11
      · exact grotzsch_tf_fin11 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz hxz
      · rw [adj_grotzsch_ge11 y z (Or.inr (by omega))] at hyz; cases hyz
    · rw [adj_grotzsch_ge11 x y (Or.inr (by omega))] at hxy; cases hxy
  · rw [adj_grotzsch_ge11 x y (Or.inl (by omega))] at hxy; cases hxy

private lemma grotzsch_no_col_core :
    ∀ a0 a1 a2 a3 a4 a10 : Fin 3,
      a0 ≠ a1 → a1 ≠ a2 → a2 ≠ a3 → a3 ≠ a4 → a4 ≠ a0 →
      (∃ a5 : Fin 3, a5 ≠ a1 ∧ a5 ≠ a4 ∧ a5 ≠ a10) →
      (∃ a6 : Fin 3, a6 ≠ a0 ∧ a6 ≠ a2 ∧ a6 ≠ a10) →
      (∃ a7 : Fin 3, a7 ≠ a1 ∧ a7 ≠ a3 ∧ a7 ≠ a10) →
      (∃ a8 : Fin 3, a8 ≠ a2 ∧ a8 ≠ a4 ∧ a8 ≠ a10) →
      (∃ a9 : Fin 3, a9 ≠ a0 ∧ a9 ≠ a3 ∧ a9 ≠ a10) →
      False := by
  rintro a0 a1 a2 a3 a4 a10 h01 h12 h23 h34 h40
    ⟨a5, h51, h54, h5a⟩ ⟨a6, h60, h62, h6a⟩ ⟨a7, h71, h73, h7a⟩
    ⟨a8, h82, h84, h8a⟩ ⟨a9, h90, h93, h9a⟩
  have hsh : ∀ x y z : Fin 3, z ≠ x → z ≠ y → z ≠ a10 → x ≠ a10 → y ≠ a10 → x = y := by
    intro x y z h1 h2 h3 h4 h5
    exact Fin.ext (by
      have hx := x.isLt; have hy := y.isLt; have hz := z.isLt; have ha := a10.isLt
      have h1' : z.val ≠ x.val := fun h => h1 (Fin.ext h)
      have h2' : z.val ≠ y.val := fun h => h2 (Fin.ext h)
      have h3' : z.val ≠ a10.val := fun h => h3 (Fin.ext h)
      have h4' : x.val ≠ a10.val := fun h => h4 (Fin.ext h)
      have h5' : y.val ≠ a10.val := fun h => h5 (Fin.ext h)
      omega)
  have h02 : a0 ≠ a10 → a2 ≠ a10 → a0 = a2 := hsh a0 a2 a6 h60 h62 h6a
  have h13 : a1 ≠ a10 → a3 ≠ a10 → a1 = a3 := hsh a1 a3 a7 h71 h73 h7a
  have h24 : a2 ≠ a10 → a4 ≠ a10 → a2 = a4 := hsh a2 a4 a8 h82 h84 h8a
  have h30 : a3 ≠ a10 → a0 ≠ a10 → a3 = a0 := hsh a3 a0 a9 h93 h90 h9a
  have h41 : a4 ≠ a10 → a1 ≠ a10 → a4 = a1 := hsh a4 a1 a5 h54 h51 h5a
  by_cases p0 : a0 = a10
  · have p1 : a1 ≠ a10 := fun h => h01 (p0.trans h.symm)
    have p4 : a4 ≠ a10 := fun h => h40 (h.trans p0.symm)
    have e41 : a4 = a1 := h41 p4 p1
    by_cases p2 : a2 = a10
    · have p3 : a3 ≠ a10 := fun h => h23 (p2.trans h.symm)
      exact h34 ((h13 p1 p3).symm.trans e41.symm)
    · by_cases p3 : a3 = a10
      · exact h12 (e41.symm.trans (h24 p2 p4).symm)
      · exact h12 (e41.symm.trans (h24 p2 p4).symm)
  · by_cases p1 : a1 = a10
    · have p2 : a2 ≠ a10 := fun h => h12 (p1.trans h.symm)
      have e02 : a0 = a2 := h02 p0 p2
      by_cases p3 : a3 = a10
      · have p4 : a4 ≠ a10 := fun h => h34 (p3.trans h.symm)
        exact h40 ((h24 p2 p4).symm.trans e02.symm)
      · exact h23 (e02.symm.trans (h30 p3 p0).symm)
    ·
      by_cases p2 : a2 = a10
      · have p3 : a3 ≠ a10 := fun h => h23 (p2.trans h.symm)
        exact h01 ((h30 p3 p0).symm.trans (h13 p1 p3).symm)
      · by_cases p3 : a3 = a10
        · have p4 : a4 ≠ a10 := fun h => h34 (p3.trans h.symm)
          exact h01 ((h02 p0 p2).trans ((h24 p2 p4).trans (h41 p4 p1)))
        · exact h01 ((h30 p3 p0).symm.trans (h13 p1 p3).symm)

private lemma grotzsch_edges :
    PEqualNP.UniformTemplate.adj grotzsch 0 1 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 1 2 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 2 3 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 3 4 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 4 0 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 5 1 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 5 4 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 5 10 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 6 0 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 6 2 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 6 10 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 7 1 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 7 3 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 7 10 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 8 2 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 8 4 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 8 10 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 9 0 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 9 3 = true ∧
    PEqualNP.UniformTemplate.adj grotzsch 9 10 = true := by
  decide

private lemma grotzsch_threeCol_false (n : ℕ) (hn : 11 ≤ n) :
    PEqualNP.UniformTemplate.threeCol n grotzsch = false := by
  unfold PEqualNP.UniformTemplate.threeCol
  rw [Bool.eq_false_iff]
  intro hany
  rw [List.any_eq_true] at hany
  obtain ⟨c, _, hvalid⟩ := hany
  have hall : ∀ u < 11, ∀ v < 11, PEqualNP.UniformTemplate.adj grotzsch u v = true →
      PEqualNP.UniformTemplate.dig 3 c (u + 1) ≠ PEqualNP.UniformTemplate.dig 3 c (v + 1) := by
    intro u hu v hv hadj heq
    rw [List.all_eq_true] at hvalid
    have hu_mem : u ∈ List.range n := List.mem_range.mpr (by omega)
    have hv_mem : v ∈ List.range n := List.mem_range.mpr (by omega)
    have h1 := hvalid u hu_mem
    rw [List.all_eq_true] at h1
    have h2 := h1 v hv_mem
    simp [hadj, heq] at h2
  let f : Fin 11 → Fin 3 := fun i =>
    ⟨PEqualNP.UniformTemplate.dig 3 c (i.val + 1), dig_lt (by omega)⟩
  have hf : ∀ u v : ℕ, (hu : u < 11) → (hv : v < 11) →
      PEqualNP.UniformTemplate.adj grotzsch u v = true →
      f ⟨u, hu⟩ ≠ f ⟨v, hv⟩ := by
    intro u v hu hv hadj h
    exact hall u hu v hv hadj (congrArg Fin.val h)
  have he := grotzsch_edges
  exact grotzsch_no_col_core
    (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩)
    (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) (f ⟨10, by omega⟩)
    (hf 0 1 (by omega) (by omega) he.1)
    (hf 1 2 (by omega) (by omega) he.2.1)
    (hf 2 3 (by omega) (by omega) he.2.2.1)
    (hf 3 4 (by omega) (by omega) he.2.2.2.1)
    (hf 4 0 (by omega) (by omega) he.2.2.2.2.1)
    ⟨f ⟨5, by omega⟩, hf 5 1 (by omega) (by omega) he.2.2.2.2.2.1,
      hf 5 4 (by omega) (by omega) he.2.2.2.2.2.2.1,
      hf 5 10 (by omega) (by omega) he.2.2.2.2.2.2.2.1⟩
    ⟨f ⟨6, by omega⟩, hf 6 0 (by omega) (by omega) he.2.2.2.2.2.2.2.2.1,
      hf 6 2 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.1,
      hf 6 10 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨f ⟨7, by omega⟩, hf 7 1 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.1,
      hf 7 3 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hf 7 10 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨f ⟨8, by omega⟩, hf 8 2 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hf 8 4 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hf 8 10 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨f ⟨9, by omega⟩, hf 9 0 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hf 9 3 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hf 9 10 (by omega) (by omega) he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end PEqualNP.Outside.L_lib_25512_aux

theorem PEqualNP.Outside.L_lib_25512 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ n : ℕ, 11 ≤ n → ∃ m : ℕ, PEqualNP.UniformTemplate.threeCol n m = false ∧ Passes 4 n m := by
  intro Passes n hn
  exact ⟨PEqualNP.Outside.L_lib_25512_aux.grotzsch,
    PEqualNP.Outside.L_lib_25512_aux.grotzsch_threeCol_false n hn,
    PEqualNP.Outside.L_lib_25512_aux.passes4_of_tf n PEqualNP.Outside.L_lib_25512_aux.grotzsch
      (by omega) (PEqualNP.Outside.L_lib_25512_aux.grotzsch_tf n)⟩
