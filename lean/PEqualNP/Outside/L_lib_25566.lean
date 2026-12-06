import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25566_aux

open PEqualNP.UniformTemplate

private def pt (a x y : ℕ) : ℕ := y * a + x

private theorem pt_mod (a x y : ℕ) (hx : x < a) : pt a x y % a = x := by
  dsimp only [pt]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

private theorem pt_div (a x y : ℕ) (hx : x < a) : pt a x y / a = y := by
  dsimp only [pt]
  have ha : 0 < a := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem pt_lt (a b x y : ℕ) (hx : x < a) (hy : y < b) : pt a x y < a * b := by
  dsimp only [pt]
  have h1 : (y + 1) * a ≤ a * b := by
    rw [Nat.mul_comm a b]
    exact Nat.mul_le_mul_right a (by omega)
  have h2 : y * a + x < (y + 1) * a := by rw [Nat.add_mul, Nat.one_mul]; omega
  omega

private theorem pt_div_mod (a u : ℕ) : pt a (u % a) (u / a) = u := by
  dsimp only [pt]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod u a

private def pot (a : ℕ) (s : ℕ → ℕ → ℤ) (u : ℕ) : ℤ :=
  (∑ t ∈ Finset.range (u % a), s (pt a t 0) (pt a (t + 1) 0)) +
  (∑ r ∈ Finset.range (u / a), s (pt a (u % a) r) (pt a (u % a) (r + 1)))

private def sqVert (a cx cy : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => pt a cx cy
  | ⟨1, _⟩ => pt a (cx + 1) cy
  | ⟨2, _⟩ => pt a (cx + 1) (cy + 1)
  | ⟨3, _⟩ => pt a cx (cy + 1)

private def sqSum (a : ℕ) (s : ℕ → ℕ → ℤ) (cx cy : ℕ) : ℤ :=
  ∑ j : Fin 4, s (sqVert a cx cy j) (sqVert a cx cy (j + 1))

private theorem sqSum_eq (a : ℕ) (s : ℕ → ℕ → ℤ) (cx cy : ℕ) :
    sqSum a s cx cy =
      s (pt a cx cy) (pt a (cx + 1) cy) +
      s (pt a (cx + 1) cy) (pt a (cx + 1) (cy + 1)) +
      s (pt a (cx + 1) (cy + 1)) (pt a cx (cy + 1)) +
      s (pt a cx (cy + 1)) (pt a cx cy) := by
  dsimp only [sqSum]
  rw [Fin.sum_univ_four]
  rfl

private theorem sum_sqSum_col (a x y : ℕ) (s : ℕ → ℕ → ℤ)
    (hs : ∀ u v, s v u = -s u v) :
    ∑ r ∈ Finset.range y, sqSum a s x r =
      s (pt a x 0) (pt a (x + 1) 0) - s (pt a x y) (pt a (x + 1) y) +
      (∑ r ∈ Finset.range y, s (pt a (x + 1) r) (pt a (x + 1) (r + 1))) -
      (∑ r ∈ Finset.range y, s (pt a x r) (pt a x (r + 1))) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, sqSum_eq]
    have h1 : s (pt a (x + 1) (y + 1)) (pt a x (y + 1)) = -s (pt a x (y + 1)) (pt a (x + 1) (y + 1)) := hs _ _
    have h2 : s (pt a x (y + 1)) (pt a x y) = -s (pt a x y) (pt a x (y + 1)) := hs _ _
    linarith

private theorem pot_horiz_step (a x y : ℕ) (hx1 : x + 1 < a) (s : ℕ → ℕ → ℤ)
    (hs : ∀ u v, s v u = -s u v) :
    s (pt a x y) (pt a (x + 1) y) - (pot a s (pt a (x + 1) y) - pot a s (pt a x y)) =
      -(∑ r ∈ Finset.range y, sqSum a s x r) := by
  have hx : x < a := by omega
  dsimp only [pot]
  rw [pt_mod a x y hx, pt_div a x y hx, pt_mod a (x + 1) y hx1, pt_div a (x + 1) y hx1,
      Finset.sum_range_succ, sum_sqSum_col a x y s hs]
  ring

private theorem pot_vert_step (a x y : ℕ) (hx : x < a) (s : ℕ → ℕ → ℤ) :
    s (pt a x y) (pt a x (y + 1)) - (pot a s (pt a x (y + 1)) - pot a s (pt a x y)) = 0 := by
  dsimp only [pot]
  rw [pt_mod a x y hx, pt_div a x y hx, pt_mod a x (y + 1) hx, pt_div a x (y + 1) hx,
      Finset.sum_range_succ]
  ring

private def stepCoeff (a u v cx cy : ℕ) : ℤ :=
  if u / a = v / a ∧ u % a + 1 = v % a ∧ cx = u % a ∧ cy < u / a then -1
  else if u / a = v / a ∧ v % a + 1 = u % a ∧ cx = v % a ∧ cy < u / a then 1
  else 0

private theorem sum_fin_col (a b x y : ℕ) (hx1 : x + 1 < a) (hy : y < b) (f : ℕ → ℕ → ℤ) :
    ∑ i : Fin ((a - 1) * (b - 1)),
        (if i.val % (a - 1) = x ∧ i.val / (a - 1) < y then f (i.val % (a - 1)) (i.val / (a - 1)) else 0) =
      ∑ r ∈ Finset.range y, f x r := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun r hr => ⟨r * (a - 1) + x, ?_⟩) ?_ ?_ ?_ ?_
  · have hr' : r < y := Finset.mem_range.mp hr
    have h1 : (r + 1) * (a - 1) ≤ (a - 1) * (b - 1) := by
      rw [Nat.mul_comm (a - 1) (b - 1)]
      exact Nat.mul_le_mul_right (a - 1) (by omega)
    have h2 : r * (a - 1) + x < (r + 1) * (a - 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  · intro r hr
    have hr' : r < y := Finset.mem_range.mp hr
    have ha1 : 0 < a - 1 := by omega
    have hx' : x < a - 1 := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx']
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha1, Nat.div_eq_of_lt hx', Nat.zero_add]
      exact hr'
  · intro r1 hr1 r2 hr2 h
    have hval : r1 * (a - 1) + x = r2 * (a - 1) + x := congrArg Fin.val h
    have hmul : r1 * (a - 1) = r2 * (a - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.val / (a - 1), Finset.mem_range.mpr hi.2, ?_⟩
    apply Fin.ext
    dsimp only
    rw [← hi.1, Nat.mul_comm (i.val / (a - 1)) (a - 1)]
    exact Nat.div_add_mod i.val (a - 1)
  · intro r hr
    have ha1 : 0 < a - 1 := by omega
    have hx' : x < a - 1 := by omega
    dsimp only
    rw [Nat.add_comm (r * (a - 1)) x, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx',
        Nat.add_mul_div_right _ _ ha1, Nat.div_eq_of_lt hx', Nat.zero_add]

private theorem single_step_decomp (a b u v : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : u < a * b) (hv : v < a * b)
    (hstep : (u / a = v / a ∧ (u % a + 1 = v % a ∨ v % a + 1 = u % a)) ∨
             (u % a = v % a ∧ (u / a + 1 = v / a ∨ v / a + 1 = u / a)))
    (s : ℕ → ℕ → ℤ) (hs : ∀ p q, s q p = -s p q) :
    s u v - (pot a s v - pot a s u) =
      ∑ i : Fin ((a - 1) * (b - 1)),
        stepCoeff a u v (i.val % (a - 1)) (i.val / (a - 1)) *
          sqSum a s (i.val % (a - 1)) (i.val / (a - 1)) := by
  have ha0 : 0 < a := by omega
  have hux : u % a < a := Nat.mod_lt u ha0
  have hvx : v % a < a := Nat.mod_lt v ha0
  have huy : u / a < b := by
    rw [Nat.div_lt_iff_lt_mul ha0, Nat.mul_comm]; exact hu
  have hvy : v / a < b := by
    rw [Nat.div_lt_iff_lt_mul ha0, Nat.mul_comm]; exact hv
  rcases hstep with ⟨hdy, hdx | hdx⟩ | ⟨hdx, hdy | hdy⟩
  · have hcoeff : ∀ i : Fin ((a - 1) * (b - 1)),
        stepCoeff a u v (i.val % (a - 1)) (i.val / (a - 1)) *
          sqSum a s (i.val % (a - 1)) (i.val / (a - 1)) =
        if i.val % (a - 1) = u % a ∧ i.val / (a - 1) < u / a then
          -sqSum a s (i.val % (a - 1)) (i.val / (a - 1))
        else 0 := by
      intro i
      dsimp only [stepCoeff]
      by_cases hc : i.val % (a - 1) = u % a ∧ i.val / (a - 1) < u / a
      · have h1 : u / a = v / a ∧ u % a + 1 = v % a ∧ i.val % (a - 1) = u % a ∧ i.val / (a - 1) < u / a :=
          ⟨hdy, hdx, hc.1, hc.2⟩
        rw [if_pos h1, if_pos hc]; ring
      · have h1 : ¬(u / a = v / a ∧ u % a + 1 = v % a ∧ i.val % (a - 1) = u % a ∧ i.val / (a - 1) < u / a) :=
          fun h => hc ⟨h.2.2.1, h.2.2.2⟩
        have h2 : ¬(u / a = v / a ∧ v % a + 1 = u % a ∧ i.val % (a - 1) = v % a ∧ i.val / (a - 1) < u / a) := by
          omega
        rw [if_neg h1, if_neg h2, if_neg hc]; ring
    simp_rw [hcoeff]
    rw [sum_fin_col a b (u % a) (u / a) (by omega) huy (fun cx cy => -sqSum a s cx cy),
        Finset.sum_neg_distrib]
    have hu_eq : u = pt a (u % a) (u / a) := (pt_div_mod a u).symm
    have hv_eq : v = pt a (u % a + 1) (u / a) := by rw [hdx, hdy]; exact (pt_div_mod a v).symm
    conv_lhs => rw [hu_eq, hv_eq]
    exact pot_horiz_step a (u % a) (u / a) (by omega) s hs
  · have hcoeff : ∀ i : Fin ((a - 1) * (b - 1)),
        stepCoeff a u v (i.val % (a - 1)) (i.val / (a - 1)) *
          sqSum a s (i.val % (a - 1)) (i.val / (a - 1)) =
        if i.val % (a - 1) = v % a ∧ i.val / (a - 1) < u / a then
          sqSum a s (i.val % (a - 1)) (i.val / (a - 1))
        else 0 := by
      intro i
      dsimp only [stepCoeff]
      have h1 : ¬(u / a = v / a ∧ u % a + 1 = v % a ∧ i.val % (a - 1) = u % a ∧ i.val / (a - 1) < u / a) := by
        omega
      rw [if_neg h1]
      by_cases hc : i.val % (a - 1) = v % a ∧ i.val / (a - 1) < u / a
      · have h2 : u / a = v / a ∧ v % a + 1 = u % a ∧ i.val % (a - 1) = v % a ∧ i.val / (a - 1) < u / a :=
          ⟨hdy, hdx, hc.1, hc.2⟩
        rw [if_pos h2, if_pos hc]; ring
      · have h2 : ¬(u / a = v / a ∧ v % a + 1 = u % a ∧ i.val % (a - 1) = v % a ∧ i.val / (a - 1) < u / a) :=
          fun h => hc ⟨h.2.2.1, h.2.2.2⟩
        rw [if_neg h2, if_neg hc]; ring
    simp_rw [hcoeff]
    rw [sum_fin_col a b (v % a) (u / a) (by omega) huy (fun cx cy => sqSum a s cx cy)]
    have hu_eq : u = pt a (v % a + 1) (u / a) := by rw [hdx]; exact (pt_div_mod a u).symm
    have hv_eq : v = pt a (v % a) (u / a) := by rw [hdy]; exact (pt_div_mod a v).symm
    have hs_eq : s u v = s (pt a (v % a + 1) (u / a)) (pt a (v % a) (u / a)) := by
      exact congrArg₂ s hu_eq hv_eq
    have hpu : pot a s u = pot a s (pt a (v % a + 1) (u / a)) := congrArg (pot a s) hu_eq
    have hpv : pot a s v = pot a s (pt a (v % a) (u / a)) := congrArg (pot a s) hv_eq
    have hrev := pot_horiz_step a (v % a) (u / a) (by omega) s hs
    have hanti := hs (pt a (v % a) (u / a)) (pt a (v % a + 1) (u / a))
    linarith
  · have hzero : ∀ i : Fin ((a - 1) * (b - 1)),
        stepCoeff a u v (i.val % (a - 1)) (i.val / (a - 1)) *
          sqSum a s (i.val % (a - 1)) (i.val / (a - 1)) = 0 := by
      intro i
      dsimp only [stepCoeff]
      have h1 : ¬(u / a = v / a ∧ u % a + 1 = v % a ∧ i.val % (a - 1) = u % a ∧ i.val / (a - 1) < u / a) := by omega
      have h2 : ¬(u / a = v / a ∧ v % a + 1 = u % a ∧ i.val % (a - 1) = v % a ∧ i.val / (a - 1) < u / a) := by omega
      rw [if_neg h1, if_neg h2]; ring
    simp_rw [hzero, Finset.sum_const_zero]
    have hu_eq : u = pt a (u % a) (u / a) := (pt_div_mod a u).symm
    have hv_eq : v = pt a (u % a) (u / a + 1) := by rw [hdx, hdy]; exact (pt_div_mod a v).symm
    rw [hu_eq, hv_eq]
    exact pot_vert_step a (u % a) (u / a) hux s
  · have hzero : ∀ i : Fin ((a - 1) * (b - 1)),
        stepCoeff a u v (i.val % (a - 1)) (i.val / (a - 1)) *
          sqSum a s (i.val % (a - 1)) (i.val / (a - 1)) = 0 := by
      intro i
      dsimp only [stepCoeff]
      have h1 : ¬(u / a = v / a ∧ u % a + 1 = v % a ∧ i.val % (a - 1) = u % a ∧ i.val / (a - 1) < u / a) := by omega
      have h2 : ¬(u / a = v / a ∧ v % a + 1 = u % a ∧ i.val % (a - 1) = v % a ∧ i.val / (a - 1) < u / a) := by omega
      rw [if_neg h1, if_neg h2]; ring
    simp_rw [hzero, Finset.sum_const_zero]
    have hu_eq : u = pt a (v % a) (v / a + 1) := by rw [← hdx, hdy]; exact (pt_div_mod a u).symm
    have hv_eq : v = pt a (v % a) (v / a) := (pt_div_mod a v).symm
    have hs_eq : s u v = s (pt a (v % a) (v / a + 1)) (pt a (v % a) (v / a)) :=
      congrArg₂ s hu_eq hv_eq
    have hpu : pot a s u = pot a s (pt a (v % a) (v / a + 1)) := congrArg (pot a s) hu_eq
    have hpv : pot a s v = pot a s (pt a (v % a) (v / a)) := congrArg (pot a s) hv_eq
    have hrev := pot_vert_step a (v % a) (v / a) hvx s
    have hanti := hs (pt a (v % a) (v / a)) (pt a (v % a) (v / a + 1))
    linarith

private theorem pairIdx_symm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  simp only [pairIdx, Nat.min_comm, Nat.max_comm]

private theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  simp only [adj, pairIdx_symm u v]
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

private def enc3 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => enc3 f k + f k * 3 ^ k

private theorem enc3_lt (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < 3) :
    enc3 f k < 3 ^ k := by
  induction k with
  | zero => simp [enc3]
  | succ k ih =>
    simp only [enc3]
    have h1 : enc3 f k < 3 ^ k := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f k ≤ 2 := Nat.le_of_lt_succ (hf k (Nat.lt_succ_self k))
    have h3 : f k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ h2
    rw [pow_succ']
    omega

private theorem dig_enc3 (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < 3) :
    ∀ u < k, dig 3 (enc3 f k) (u + 1) = f u := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu
    simp only [enc3, dig, Nat.add_sub_cancel]
    have hprev : enc3 f k < 3 ^ k := enc3_lt f k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    by_cases huk : u = k
    · subst huk
      have hpos : 0 < 3 ^ u := Nat.pow_pos (by decide)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hprev, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf u (Nat.lt_succ_self u))
    · have hult : u < k := by omega
      have hpow : 3 ^ k = 3 ^ u * (3 * 3 ^ (k - 1 - u)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hpos : 0 < 3 ^ u := Nat.pow_pos (by decide)
      have hmul : f k * 3 ^ k = (f k * 3 ^ (k - 1 - u) * 3) * 3 ^ u := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) u hult

private def inv3 (a0 a1 _a2 x : Fin 3) : Fin 3 :=
  if x = a0 then 0 else if x = a1 then 1 else 2

private theorem inv3_spec :
    ∀ a0 a1 a2 : Fin 3, a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 →
      inv3 a0 a1 a2 a0 = 0 ∧ inv3 a0 a1 a2 a1 = 1 ∧ inv3 a0 a1 a2 a2 = 2 ∧
      ∀ x y : Fin 3, inv3 a0 a1 a2 x = inv3 a0 a1 a2 y → x = y := by
  decide

end PEqualNP.Outside.L_lib_25566_aux

theorem PEqualNP.Outside.L_lib_25566 : ∀ a b m : ℕ, 1 ≤ a → 1 ≤ b →
  PEqualNP.UniformTemplate.adj m 0 1 = true → PEqualNP.UniformTemplate.adj m 0 2 = true → PEqualNP.UniformTemplate.adj m 1 2 = true →
  (∀ u v : ℕ, u < a * b → v < a * b →
    (PEqualNP.UniformTemplate.adj m (u + 3) (v + 3) = true ↔
      (u / a = v / a ∧ (u % a + 1 = v % a ∨ v % a + 1 = u % a)) ∨
      (u % a = v % a ∧ (u / a + 1 = v / a ∨ v / a + 1 = u / a)))) →
  (∀ u : ℕ, u < a * b →
    (∀ i : ℕ, i < 3 → PEqualNP.UniformTemplate.adj m i (u + 3) = false) ∨
    (∃ j : ℕ, j < 3 ∧ PEqualNP.UniformTemplate.adj m j (u + 3) = false ∧
      ∀ i : ℕ, i < 3 → i ≠ j → PEqualNP.UniformTemplate.adj m i (u + 3) = true)) →
  let G0 : ℕ → ℕ → Bool := fun u v => PEqualNP.UniformTemplate.adj m (u + 3) (v + 3)
  let side : ℕ → Bool := fun u => decide ((u % a + u / a) % 2 = 1)
  let tied : ℕ → Prop := fun u =>
    u < a * b ∧ ∃ i : ℕ, i < 3 ∧ PEqualNP.UniformTemplate.adj m i (u + 3) = true;
  ((∀ u v : ℕ, u < a * b → v < a * b → G0 u v = true → side u ≠ side v) ∧
   (∀ (L : ℕ) (w : ℕ → ℕ), w L = w 0 →
    (∀ i : ℕ, i < L → w i < a * b ∧ w (i + 1) < a * b ∧ G0 (w i) (w (i + 1)) = true) →
    ∃ (k : ℕ) (q : Fin k → Fin 4 → ℕ) (lam : Fin k → ℤ) (N : ℤ), N ≠ 0 ∧
      (∀ (i : Fin k) (j : Fin 4), q i j < a * b ∧ G0 (q i j) (q i (j + 1)) = true) ∧
      ∀ s : ℕ → ℕ → ℤ, (∀ x y : ℕ, s y x = - s x y) →
        N * (∑ i ∈ Finset.range L, s (w i) (w (i + 1))) =
          ∑ i : Fin k, lam i * ∑ j : Fin 4, s (q i j) (q i (j + 1)))) ∧
  (PEqualNP.UniformTemplate.threeCol (a * b + 3) m = true ↔
    ∃ col : ℕ → Fin 3,
      (∀ u j : ℕ, tied u → j < 3 → PEqualNP.UniformTemplate.adj m j (u + 3) = false → (col u).val = j) ∧
      ∀ u v : ℕ, u < a * b → v < a * b → G0 u v = true → col u ≠ col v) := by
  intro a b m ha hb h01 h02 h12 hgrid htie
  dsimp only
  constructor
  · constructor
    · intro u v hu hv huv
      have hst := (hgrid u v hu hv).mp huv
      have hpar : (u % a + u / a) % 2 = 1 ↔ ¬((v % a + v / a) % 2 = 1) := by
        rcases hst with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
      intro heq
      have hiff : ((u % a + u / a) % 2 = 1) ↔ ((v % a + v / a) % 2 = 1) := by
        simpa only [decide_eq_decide] using heq
      exact (hpar.mp (hiff.mpr (by tauto))) (by tauto)
    · intro L w hclose hwalk
      let k := (a - 1) * (b - 1)
      let q : Fin k → Fin 4 → ℕ := fun i j =>
        PEqualNP.Outside.L_lib_25566_aux.sqVert a (i.val % (a - 1)) (i.val / (a - 1)) j
      let lam : Fin k → ℤ := fun i =>
        ∑ t ∈ Finset.range L,
          PEqualNP.Outside.L_lib_25566_aux.stepCoeff a (w t) (w (t + 1)) (i.val % (a - 1)) (i.val / (a - 1))
      refine ⟨k, q, lam, 1, by decide, ?_, ?_⟩
      · intro i j
        have hi_lt : i.val < (a - 1) * (b - 1) := i.isLt
        have ha1 : 0 < a - 1 := by
          by_contra h0
          have : a - 1 = 0 := by omega
          rw [this, Nat.zero_mul] at hi_lt
          omega
        have hcx : i.val % (a - 1) < a - 1 := Nat.mod_lt i.val ha1
        have hcy : i.val / (a - 1) < b - 1 := by
          rw [Nat.div_lt_iff_lt_mul ha1, Nat.mul_comm]
          exact hi_lt
        have hb1 : 0 < b - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hcy
        set cx := i.val % (a - 1)
        set cy := i.val / (a - 1)
        have hlt0 : PEqualNP.Outside.L_lib_25566_aux.pt a cx cy < a * b :=
          PEqualNP.Outside.L_lib_25566_aux.pt_lt a b cx cy (by omega) (by omega)
        have hlt1 : PEqualNP.Outside.L_lib_25566_aux.pt a (cx + 1) cy < a * b :=
          PEqualNP.Outside.L_lib_25566_aux.pt_lt a b (cx + 1) cy (by omega) (by omega)
        have hlt2 : PEqualNP.Outside.L_lib_25566_aux.pt a (cx + 1) (cy + 1) < a * b :=
          PEqualNP.Outside.L_lib_25566_aux.pt_lt a b (cx + 1) (cy + 1) (by omega) (by omega)
        have hlt3 : PEqualNP.Outside.L_lib_25566_aux.pt a cx (cy + 1) < a * b :=
          PEqualNP.Outside.L_lib_25566_aux.pt_lt a b cx (cy + 1) (by omega) (by omega)
        fin_cases j
        · refine ⟨hlt0, (hgrid _ _ hlt0 hlt1).mpr ?_⟩
          left
          rw [PEqualNP.Outside.L_lib_25566_aux.pt_div a cx cy (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_div a (cx + 1) cy (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_mod a cx cy (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_mod a (cx + 1) cy (by omega)]
          exact ⟨rfl, Or.inl rfl⟩
        · refine ⟨hlt1, (hgrid _ _ hlt1 hlt2).mpr ?_⟩
          right
          rw [PEqualNP.Outside.L_lib_25566_aux.pt_mod a (cx + 1) cy (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_mod a (cx + 1) (cy + 1) (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_div a (cx + 1) cy (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_div a (cx + 1) (cy + 1) (by omega)]
          exact ⟨rfl, Or.inl rfl⟩
        · refine ⟨hlt2, (hgrid _ _ hlt2 hlt3).mpr ?_⟩
          left
          rw [PEqualNP.Outside.L_lib_25566_aux.pt_div a (cx + 1) (cy + 1) (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_div a cx (cy + 1) (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_mod a (cx + 1) (cy + 1) (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_mod a cx (cy + 1) (by omega)]
          exact ⟨rfl, Or.inr rfl⟩
        · refine ⟨hlt3, (hgrid _ _ hlt3 hlt0).mpr ?_⟩
          right
          rw [PEqualNP.Outside.L_lib_25566_aux.pt_mod a cx (cy + 1) (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_mod a cx cy (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_div a cx (cy + 1) (by omega),
              PEqualNP.Outside.L_lib_25566_aux.pt_div a cx cy (by omega)]
          exact ⟨rfl, Or.inr rfl⟩
      · intro s hs
        rw [one_mul]
        have htele : ∑ t ∈ Finset.range L,
            (PEqualNP.Outside.L_lib_25566_aux.pot a s (w (t + 1)) -
             PEqualNP.Outside.L_lib_25566_aux.pot a s (w t)) = 0 := by
          rw [Finset.sum_range_sub (fun t => PEqualNP.Outside.L_lib_25566_aux.pot a s (w t)) L, hclose, sub_self]
        have hstep_sum :
            ∑ t ∈ Finset.range L, s (w t) (w (t + 1)) =
            ∑ t ∈ Finset.range L,
              (s (w t) (w (t + 1)) -
                (PEqualNP.Outside.L_lib_25566_aux.pot a s (w (t + 1)) -
                 PEqualNP.Outside.L_lib_25566_aux.pot a s (w t))) := by
          rw [Finset.sum_sub_distrib, htele, sub_zero]
        rw [hstep_sum]
        have hterm : ∀ t ∈ Finset.range L,
            s (w t) (w (t + 1)) -
              (PEqualNP.Outside.L_lib_25566_aux.pot a s (w (t + 1)) -
               PEqualNP.Outside.L_lib_25566_aux.pot a s (w t)) =
            ∑ i : Fin k,
              PEqualNP.Outside.L_lib_25566_aux.stepCoeff a (w t) (w (t + 1)) (i.val % (a - 1)) (i.val / (a - 1)) *
                PEqualNP.Outside.L_lib_25566_aux.sqSum a s (i.val % (a - 1)) (i.val / (a - 1)) := by
          intro t ht
          have ht' : t < L := Finset.mem_range.mp ht
          rcases hwalk t ht' with ⟨hwt, hwt1, hedge⟩
          exact PEqualNP.Outside.L_lib_25566_aux.single_step_decomp a b (w t) (w (t + 1)) ha hb hwt hwt1
            ((hgrid (w t) (w (t + 1)) hwt hwt1).mp hedge) s hs
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← Finset.sum_mul]
        rfl
  · constructor
    · intro htc
      simp only [PEqualNP.UniformTemplate.threeCol, List.any_eq_true, List.all_eq_true,
        List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at htc
      rcases htc with ⟨c, hc, hprop⟩
      let d : ℕ → Fin 3 := fun x =>
        ⟨PEqualNP.UniformTemplate.dig 3 c (x + 1), Nat.mod_lt _ (by decide)⟩
      have hd_ne : ∀ u v : ℕ, u < a * b + 3 → v < a * b + 3 →
          PEqualNP.UniformTemplate.adj m u v = true → d u ≠ d v := by
        intro u v hu hv huv heq
        have h1 := hprop u hu v hv
        rcases h1 with hfalse | hne
        · rw [huv] at hfalse; exact Bool.noConfusion hfalse
        · exact hne (congrArg Fin.val heq)
      have hd01 : d 0 ≠ d 1 := hd_ne 0 1 (by omega) (by omega) h01
      have hd02 : d 0 ≠ d 2 := hd_ne 0 2 (by omega) (by omega) h02
      have hd12 : d 1 ≠ d 2 := hd_ne 1 2 (by omega) (by omega) h12
      rcases PEqualNP.Outside.L_lib_25566_aux.inv3_spec (d 0) (d 1) (d 2) hd01 hd02 hd12 with
        ⟨hinv0, hinv1, hinv2, hinv_inj⟩
      refine ⟨fun u => PEqualNP.Outside.L_lib_25566_aux.inv3 (d 0) (d 1) (d 2) (d (u + 3)), ?_, ?_⟩
      · intro u j htied hj hfalse
        rcases htied with ⟨hu, i0, hi0, hi0_true⟩
        rcases htie u hu with hall_false | ⟨j', hj', hj'_false, hj'_other⟩
        · rw [hall_false i0 hi0] at hi0_true; exact Bool.noConfusion hi0_true
        · have hjj' : j = j' := by
            by_contra hne
            have htrue := hj'_other j hj hne
            rw [htrue] at hfalse; exact Bool.noConfusion hfalse
          subst hjj'
          have hne_i : ∀ i : ℕ, i < 3 → i ≠ j →
              (PEqualNP.Outside.L_lib_25566_aux.inv3 (d 0) (d 1) (d 2) (d (u + 3))).val ≠ i := by
            intro i hi hne heqv
            have hadji : PEqualNP.UniformTemplate.adj m i (u + 3) = true := hj'_other i hi hne
            have hdi : d i ≠ d (u + 3) := hd_ne i (u + 3) (by omega) (by omega) hadji
            have hinv_i : (PEqualNP.Outside.L_lib_25566_aux.inv3 (d 0) (d 1) (d 2) (d i)).val = i := by
              have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              rcases this with rfl | rfl | rfl
              · simp [hinv0]
              · simp [hinv1]
              · simp [hinv2]
            have heq_fin : PEqualNP.Outside.L_lib_25566_aux.inv3 (d 0) (d 1) (d 2) (d i) =
                PEqualNP.Outside.L_lib_25566_aux.inv3 (d 0) (d 1) (d 2) (d (u + 3)) :=
              Fin.ext (by omega)
            exact hdi (hinv_inj _ _ heq_fin)
          have hlt3 := (PEqualNP.Outside.L_lib_25566_aux.inv3 (d 0) (d 1) (d 2) (d (u + 3))).isLt
          by_contra hne_j
          have hval_ne := hne_i (PEqualNP.Outside.L_lib_25566_aux.inv3 (d 0) (d 1) (d 2) (d (u + 3))).val hlt3 hne_j
          exact hval_ne rfl
      · intro u v hu hv huv heq
        have hduv := hd_ne (u + 3) (v + 3) (by omega) (by omega) huv
        exact hduv (hinv_inj _ _ heq)
    · rintro ⟨col, hpin, hprop⟩
      let f : ℕ → ℕ := fun x => if x < 3 then x else (col (x - 3)).val
      have hf3 : ∀ x < a * b + 3, f x < 3 := by
        intro x _
        dsimp only [f]
        split_ifs
        · omega
        · exact (col (x - 3)).isLt
      simp only [PEqualNP.UniformTemplate.threeCol, List.any_eq_true, List.all_eq_true,
        List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨PEqualNP.Outside.L_lib_25566_aux.enc3 f (a * b + 3),
        PEqualNP.Outside.L_lib_25566_aux.enc3_lt f (a * b + 3) hf3, ?_⟩
      intro u hu v hv
      by_cases huv : PEqualNP.UniformTemplate.adj m u v = true
      · right
        rw [PEqualNP.Outside.L_lib_25566_aux.dig_enc3 f (a * b + 3) hf3 u hu,
            PEqualNP.Outside.L_lib_25566_aux.dig_enc3 f (a * b + 3) hf3 v hv]
        dsimp only [f]
        split_ifs with hu3 hv3 hv3
        · intro heq; subst heq
          simp [PEqualNP.UniformTemplate.adj] at huv
        · have hv' : v - 3 < a * b := by omega
          have hv_eq : v - 3 + 3 = v := by omega
          have huv' : PEqualNP.UniformTemplate.adj m u (v - 3 + 3) = true := by rwa [hv_eq]
          have htied : v - 3 < a * b ∧ ∃ i : ℕ, i < 3 ∧ PEqualNP.UniformTemplate.adj m i (v - 3 + 3) = true :=
            ⟨hv', u, hu3, huv'⟩
          rcases htie (v - 3) hv' with hall_f | ⟨j, hj, hjf, _⟩
          · rw [hall_f u hu3] at huv'; exact Bool.noConfusion huv'
          · have hcol := hpin (v - 3) j htied hj hjf
            intro heq
            have huj : u = j := by omega
            subst huj
            rw [huv'] at hjf; exact Bool.noConfusion hjf
        · have hu' : u - 3 < a * b := by omega
          have hu_eq : u - 3 + 3 = u := by omega
          have hvu : PEqualNP.UniformTemplate.adj m v u = true := by
            rw [PEqualNP.Outside.L_lib_25566_aux.adj_symm]; exact huv
          have hvu' : PEqualNP.UniformTemplate.adj m v (u - 3 + 3) = true := by rwa [hu_eq]
          have htied : u - 3 < a * b ∧ ∃ i : ℕ, i < 3 ∧ PEqualNP.UniformTemplate.adj m i (u - 3 + 3) = true :=
            ⟨hu', v, hv3, hvu'⟩
          rcases htie (u - 3) hu' with hall_f | ⟨j, hj, hjf, _⟩
          · rw [hall_f v hv3] at hvu'; exact Bool.noConfusion hvu'
          · have hcol := hpin (u - 3) j htied hj hjf
            intro heq
            have hvj : v = j := by omega
            subst hvj
            rw [hvu'] at hjf; exact Bool.noConfusion hjf
        · have hu' : u - 3 < a * b := by omega
          have hv' : v - 3 < a * b := by omega
          have huv' : PEqualNP.UniformTemplate.adj m (u - 3 + 3) (v - 3 + 3) = true := by
            rwa [show u - 3 + 3 = u by omega, show v - 3 + 3 = v by omega]
          intro heq
          exact hprop (u - 3) (v - 3) hu' hv' huv' (Fin.ext heq)
      · left
        exact Bool.eq_false_iff.mpr huv
