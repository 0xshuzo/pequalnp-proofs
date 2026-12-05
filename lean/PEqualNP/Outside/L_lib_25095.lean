import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25095_aux

open PEqualNP.UniformTemplate

private def rules : List Rule :=
  [ .prev 24,
    .eq 1 2,
    .eq 1 3,
    .and 2 1,
    .ex 1 4,
    .and 3 1,
    .ex 1 6,
    .not 5,
    .not 7,
    .E 1 2,
    .E 1 3,
    .and 10 8,
    .and 11 9,
    .lt 2 3,
    .lt 3 2,
    .and 14 13,
    .ex 3 16,
    .and 15 13,
    .ex 3 18,
    .and 12 19,
    .and 20 17,
    .ex 2 21,
    .not 22,
    .or 1 23,
    .not 1,
    .or 2 10,
    .not 26,
    .and 8 27,
    .ex 2 28,
    .not 29,
    .and 25 30,
    .ex 1 31
  ]

private theorem rules_wf : WellFormed 3 true rules = true := by decide

private theorem rules_len : rules.length = 32 := rfl

private def hasDegGe3 (n m : Nat) (rem : Nat → Bool) (v : Nat) : Bool :=
  (List.range n).any fun x2 =>
    adj m v x2 && !rem x2 &&
    ((List.range n).any fun x3 => decide (x3 < x2) && (adj m v x3 && !rem x3)) &&
    ((List.range n).any fun x3 => decide (x2 < x3) && (adj m v x3 && !rem x3))

private def peelStep (n m : Nat) (rem : Nat → Bool) (v : Nat) : Bool :=
  rem v || !hasDegGe3 n m rem v

private def peel (n m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, v => peelStep n m (peel n m k) v

private def hasUniv (n m : Nat) (rem : Nat → Bool) : Bool :=
  (List.range n).any fun x1 =>
    !rem x1 && !((List.range n).any fun x2 => !rem x2 && !(decide (x1 = x2) || adj m x1 x2))

private theorem testBit_one_shiftLeft (x t : Nat) :
    Nat.testBit (1 <<< x) t = decide (x = t) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem testBit_maskOf_foldl (p : Nat → Bool) (l : List Nat) (acc t : Nat) :
    Nat.testBit (l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc) t =
    (Nat.testBit acc t || l.any (fun x => decide (x = t) && p x)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    cases hpx : p x
    · simp
    · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, Bool.and_true, Bool.or_assoc]

private theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_maskOf_foldl]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases h : decide (t < N) && p t
  · rw [List.any_eq_false]
    intro x hx
    rw [List.mem_range] at hx
    by_cases hxt : x = t
    · subst hxt
      simp only [decide_true, Bool.true_and]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      cases h with
      | inl hnt => exact absurd hx hnt
      | inr hpt => simp [hpt]
    · simp [hxt]
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.any_eq_true]
    exact ⟨t, List.mem_range.mpr h.1, by simp [h.2]⟩

private theorem testBit_allOnes (N t : Nat) :
    Nat.testBit (2 ^ N - 1) t = decide (t < N) :=
  Nat.testBit_two_pow_sub_one N t

private theorem tb_and {N w1 w2 : Nat} {f1 f2 : Nat → Bool}
    (h1 : ∀ t, Nat.testBit w1 t = (decide (t < N) && f1 t))
    (h2 : ∀ t, Nat.testBit w2 t = (decide (t < N) && f2 t)) :
    ∀ t, Nat.testBit (w1 &&& w2) t = (decide (t < N) && (f1 t && f2 t)) := by
  intro t
  rw [Nat.testBit_and, h1, h2]
  cases decide (t < N) <;> simp

private theorem tb_or {N w1 w2 : Nat} {f1 f2 : Nat → Bool}
    (h1 : ∀ t, Nat.testBit w1 t = (decide (t < N) && f1 t))
    (h2 : ∀ t, Nat.testBit w2 t = (decide (t < N) && f2 t)) :
    ∀ t, Nat.testBit (w1 ||| w2) t = (decide (t < N) && (f1 t || f2 t)) := by
  intro t
  rw [Nat.testBit_or, h1, h2]
  cases decide (t < N) <;> simp

private theorem tb_not {N w : Nat} {f : Nat → Bool}
    (hw : ∀ t, Nat.testBit w t = (decide (t < N) && f t)) :
    ∀ t, Nat.testBit ((2 ^ N - 1) ^^^ w) t = (decide (t < N) && !f t) := by
  intro t
  rw [Nat.testBit_xor, testBit_allOnes, hw]
  cases decide (t < N) <;> cases f t <;> simp

private theorem pair_lt_sq {n a b : Nat} (ha : a < n) (hb : b < n) :
    a + b * n < n ^ 2 := by
  have h1 : (b + 1) * n ≤ n * n := Nat.mul_le_mul_right n hb
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_two] at h1
  omega

private theorem triple_lt {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n) :
    a + b * n + c * n ^ 2 < n ^ 3 := by
  have hab : a + b * n < n ^ 2 := pair_lt_sq ha hb
  have h1 : (c + 1) * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hc
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h3 : n ^ 3 = n * n ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

private theorem triple_reorg (n a b c : Nat) :
    a + b * n + c * n ^ 2 = a + (b + c * n) * n := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem dig1_triple {n a b c : Nat} (ha : a < n) :
    dig n (a + b * n + c * n ^ 2) 1 = a := by
  unfold dig
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
  rw [triple_reorg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

private theorem dig2_triple {n a b c : Nat} (ha : a < n) (hb : b < n) :
    dig n (a + b * n + c * n ^ 2) 2 = b := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  unfold dig
  simp only [show 2 - 1 = 1 from rfl, Nat.pow_one]
  rw [triple_reorg, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem dig3_triple {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n) :
    dig n (a + b * n + c * n ^ 2) 3 = c := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hn2 : 0 < n ^ 2 := Nat.pow_pos hn
  have hab : a + b * n < n ^ 2 := pair_lt_sq ha hb
  unfold dig
  simp only [show 3 - 1 = 2 from rfl]
  rw [Nat.add_mul_div_right _ _ hn2, Nat.div_eq_of_lt hab, Nat.zero_add, Nat.mod_eq_of_lt hc]

private theorem dig_lt {n : Nat} (hn : 1 ≤ n) (t a : Nat) : dig n t a < n :=
  Nat.mod_lt _ hn

private theorem triple_eq {n t : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    t = dig n t 1 + dig n t 2 * n + dig n t 3 * n ^ 2 := by
  have hn2 : 0 < n ^ 2 := Nat.pow_pos hn
  have h3 : n ^ 3 = n * n ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hq3 : t / n ^ 2 < n := by
    rw [Nat.div_lt_iff_lt_mul hn2]
    omega
  have hd1 : dig n t 1 = t % n := by unfold dig; simp
  have hd2 : dig n t 2 = (t / n) % n := by unfold dig; simp
  have hd3 : dig n t 3 = t / n ^ 2 := by
    unfold dig
    simp only [show 3 - 1 = 2 from rfl]
    exact Nat.mod_eq_of_lt hq3
  have hdiv2 : (t / n) / n = t / n ^ 2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_two]
  have hstep1 : t = t % n + (t / n) * n := by
    have := Nat.div_add_mod t n
    rw [Nat.mul_comm] at this
    omega
  have hstep2 : t / n = (t / n) % n + (t / n ^ 2) * n := by
    have := Nat.div_add_mod (t / n) n
    rw [hdiv2, Nat.mul_comm] at this
    omega
  rw [hd1, hd2, hd3, triple_reorg, ← hstep2, ← hstep1]

private theorem setDig1_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 1 v = v + dig n t 2 * n + dig n t 3 * n ^ 2 := by
  unfold setDig
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  have heq := triple_eq hn ht
  omega

private theorem setDig2_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 2 v = dig n t 1 + v * n + dig n t 3 * n ^ 2 := by
  unfold setDig
  simp only [show 2 - 1 = 1 from rfl, Nat.pow_one]
  have heq := triple_eq hn ht
  omega

private theorem setDig3_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 3 v = dig n t 1 + dig n t 2 * n + v * n ^ 2 := by
  unfold setDig
  simp only [show 3 - 1 = 2 from rfl]
  have heq := triple_eq hn ht
  omega

private theorem tb_ex1 {n w : Nat} (hn : 1 ≤ n) {P : Nat → Nat → Nat → Bool}
    (hw : ∀ t, Nat.testBit w t = (decide (t < n ^ 3) && P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, Nat.testBit (maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t 1 v)) t =
      (decide (t < n ^ 3) && (List.range n).any fun v => P v (dig n t 2) (dig n t 3)) := by
  intro t
  rw [testBit_maskOf]
  by_cases ht : t < n ^ 3
  · simp only [ht, decide_true, Bool.true_and]
    apply any_congr_mem
    intro v hv
    rw [List.mem_range] at hv
    rw [hw, setDig1_eq hn ht]
    have hd2 := dig_lt hn t 2
    have hd3 := dig_lt hn t 3
    rw [decide_eq_true (triple_lt hv hd2 hd3), Bool.true_and,
        dig1_triple hv, dig2_triple hv hd2, dig3_triple hv hd2 hd3]
  · simp [ht]

private theorem tb_ex2 {n w : Nat} (hn : 1 ≤ n) {P : Nat → Nat → Nat → Bool}
    (hw : ∀ t, Nat.testBit w t = (decide (t < n ^ 3) && P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, Nat.testBit (maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t 2 v)) t =
      (decide (t < n ^ 3) && (List.range n).any fun v => P (dig n t 1) v (dig n t 3)) := by
  intro t
  rw [testBit_maskOf]
  by_cases ht : t < n ^ 3
  · simp only [ht, decide_true, Bool.true_and]
    apply any_congr_mem
    intro v hv
    rw [List.mem_range] at hv
    rw [hw, setDig2_eq hn ht]
    have hd1 := dig_lt hn t 1
    have hd3 := dig_lt hn t 3
    rw [decide_eq_true (triple_lt hd1 hv hd3), Bool.true_and,
        dig1_triple hd1, dig2_triple hd1 hv, dig3_triple hd1 hv hd3]
  · simp [ht]

private theorem tb_ex3 {n w : Nat} (hn : 1 ≤ n) {P : Nat → Nat → Nat → Bool}
    (hw : ∀ t, Nat.testBit w t = (decide (t < n ^ 3) && P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, Nat.testBit (maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t 3 v)) t =
      (decide (t < n ^ 3) && (List.range n).any fun v => P (dig n t 1) (dig n t 2) v) := by
  intro t
  rw [testBit_maskOf]
  by_cases ht : t < n ^ 3
  · simp only [ht, decide_true, Bool.true_and]
    apply any_congr_mem
    intro v hv
    rw [List.mem_range] at hv
    rw [hw, setDig3_eq hn ht]
    have hd1 := dig_lt hn t 1
    have hd2 := dig_lt hn t 2
    rw [decide_eq_true (triple_lt hd1 hd2 hv), Bool.true_and,
        dig1_triple hd1, dig2_triple hd1 hd2, dig3_triple hd1 hd2 hv]
  · simp [ht]

private theorem any_eq_and {n d : Nat} (hd : d < n) (f : Nat → Bool) :
    ((List.range n).any fun v => (v == d) && f v) = f d := by
  cases hfd : f d
  · rw [List.any_eq_false]
    intro v _
    by_cases hvd : v = d
    · subst hvd; simp [hfd]
    · simp [hvd]
  · rw [List.any_eq_true]
    exact ⟨d, List.mem_range.mpr hd, by simp [hfd]⟩

private def unaryMask (n : Nat) (rem : Nat → Bool) : Nat :=
  maskOf (n ^ 3) fun t => rem (dig n t 1)

private theorem round_eq_list (n m : Nat) (prv : List Nat)
    (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
     r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 : Nat)
    (e1 : getRel prv 24 = r1)
    (e2 : maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 2) = r2)
    (e3 : maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 3) = r3)
    (e4 : r2 &&& r1 = r4)
    (e5 : maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit r4 (setDig n t 1 v)) = r5)
    (e6 : r3 &&& r1 = r6)
    (e7 : maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit r6 (setDig n t 1 v)) = r7)
    (e8 : (2 ^ (n ^ 3) - 1) ^^^ r5 = r8)
    (e9 : (2 ^ (n ^ 3) - 1) ^^^ r7 = r9)
    (e10 : maskOf (n ^ 3) (fun t => adj m (dig n t 1) (dig n t 2)) = r10)
    (e11 : maskOf (n ^ 3) (fun t => adj m (dig n t 1) (dig n t 3)) = r11)
    (e12 : r10 &&& r8 = r12)
    (e13 : r11 &&& r9 = r13)
    (e14 : maskOf (n ^ 3) (fun t => decide (dig n t 2 < dig n t 3)) = r14)
    (e15 : maskOf (n ^ 3) (fun t => decide (dig n t 3 < dig n t 2)) = r15)
    (e16 : r14 &&& r13 = r16)
    (e17 : maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit r16 (setDig n t 3 v)) = r17)
    (e18 : r15 &&& r13 = r18)
    (e19 : maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit r18 (setDig n t 3 v)) = r19)
    (e20 : r12 &&& r19 = r20)
    (e21 : r20 &&& r17 = r21)
    (e22 : maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit r21 (setDig n t 2 v)) = r22)
    (e23 : (2 ^ (n ^ 3) - 1) ^^^ r22 = r23)
    (e24 : r1 ||| r23 = r24)
    (e25 : (2 ^ (n ^ 3) - 1) ^^^ r1 = r25)
    (e26 : r2 ||| r10 = r26)
    (e27 : (2 ^ (n ^ 3) - 1) ^^^ r26 = r27)
    (e28 : r8 &&& r27 = r28)
    (e29 : maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit r28 (setDig n t 2 v)) = r29)
    (e30 : (2 ^ (n ^ 3) - 1) ^^^ r29 = r30)
    (e31 : r25 &&& r30 = r31)
    (e32 : maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit r31 (setDig n t 1 v)) = r32) :
    round n 3 m rules prv =
    [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
     r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32] := by
  unfold UniformTemplate.round rules
  rw [List.foldl_cons, show evalRule n 3 m prv [] (.prev 24) = r1 from e1]; dsimp only [List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1] (.eq 1 2) = r2 from e2]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2] (.eq 1 3) = r3 from e3]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3] (.and 2 1) = r4 from e4]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4] (.ex 1 4) = r5 from e5]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5] (.and 3 1) = r6 from e6]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6] (.ex 1 6) = r7 from e7]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7] (.not 5) = r8 from e8]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8] (.not 7) = r9 from e9]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9] (.E 1 2) = r10 from e10]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] (.E 1 3) = r11 from e11]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11] (.and 10 8) = r12 from e12]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] (.and 11 9) = r13 from e13]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13] (.lt 2 3) = r14 from e14]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14] (.lt 3 2) = r15 from e15]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15] (.and 14 13) = r16 from e16]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] (.ex 3 16) = r17 from e17]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17] (.and 15 13) = r18 from e18]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18] (.ex 3 18) = r19 from e19]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19] (.and 12 19) = r20 from e20]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20] (.and 20 17) = r21 from e21]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21] (.ex 2 21) = r22 from e22]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22] (.not 22) = r23 from e23]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23] (.or 1 23) = r24 from e24]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] (.not 1) = r25 from e25]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25] (.or 2 10) = r26 from e26]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26] (.not 26) = r27 from e27]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27] (.and 8 27) = r28 from e28]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28] (.ex 2 28) = r29 from e29]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29] (.not 29) = r30 from e30]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30] (.and 25 30) = r31 from e31]; dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, show evalRule n 3 m prv [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31] (.ex 1 31) = r32 from e32]; dsimp only [List.cons_append, List.nil_append, List.foldl_nil]

private theorem round_spec (n m : Nat) (hn : 1 ≤ n) (prv : List Nat) (rem : Nat → Bool)
    (hprv : getRel prv 24 = unaryMask n rem) :
    getRel (round n 3 m rules prv) 24 = unaryMask n (peelStep n m rem) ∧
    getRel (round n 3 m rules prv) 32 = maskOf (n ^ 3) (fun _ => hasUniv n m rem) := by
  let r1 := getRel prv 24
  let r2 := maskOf (n ^ 3) fun t => dig n t 1 == dig n t 2
  let r3 := maskOf (n ^ 3) fun t => dig n t 1 == dig n t 3
  let r4 := r2 &&& r1
  let r5 := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit r4 (setDig n t 1 v)
  let r6 := r3 &&& r1
  let r7 := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit r6 (setDig n t 1 v)
  let r8 := (2 ^ (n ^ 3) - 1) ^^^ r5
  let r9 := (2 ^ (n ^ 3) - 1) ^^^ r7
  let r10 := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 2)
  let r11 := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 3)
  let r12 := r10 &&& r8
  let r13 := r11 &&& r9
  let r14 := maskOf (n ^ 3) fun t => decide (dig n t 2 < dig n t 3)
  let r15 := maskOf (n ^ 3) fun t => decide (dig n t 3 < dig n t 2)
  let r16 := r14 &&& r13
  let r17 := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit r16 (setDig n t 3 v)
  let r18 := r15 &&& r13
  let r19 := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit r18 (setDig n t 3 v)
  let r20 := r12 &&& r19
  let r21 := r20 &&& r17
  let r22 := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit r21 (setDig n t 2 v)
  let r23 := (2 ^ (n ^ 3) - 1) ^^^ r22
  let r24 := r1 ||| r23
  let r25 := (2 ^ (n ^ 3) - 1) ^^^ r1
  let r26 := r2 ||| r10
  let r27 := (2 ^ (n ^ 3) - 1) ^^^ r26
  let r28 := r8 &&& r27
  let r29 := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit r28 (setDig n t 2 v)
  let r30 := (2 ^ (n ^ 3) - 1) ^^^ r29
  let r31 := r25 &&& r30
  let r32 := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit r31 (setDig n t 1 v)
  have hround := round_eq_list n m prv
    r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
    r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 : ∀ t, Nat.testBit r1 t = (decide (t < n ^ 3) && rem (dig n t 1)) := by
    intro t; change Nat.testBit (getRel prv 24) t = _; rw [hprv]; exact testBit_maskOf _ _ _
  have h2 : ∀ t, Nat.testBit r2 t = (decide (t < n ^ 3) && (dig n t 1 == dig n t 2)) :=
    fun t => testBit_maskOf _ _ _
  have h3 : ∀ t, Nat.testBit r3 t = (decide (t < n ^ 3) && (dig n t 1 == dig n t 3)) :=
    fun t => testBit_maskOf _ _ _
  have h4 := tb_and h2 h1
  have h5a := tb_ex1 hn (P := fun x1 x2 _ => (x1 == x2) && rem x1) h4
  have h5 : ∀ t, Nat.testBit r5 t = (decide (t < n ^ 3) && rem (dig n t 2)) := by
    intro t; rw [h5a, any_eq_and (dig_lt hn t 2)]
  have h6 := tb_and h3 h1
  have h7a := tb_ex1 hn (P := fun x1 _ x3 => (x1 == x3) && rem x1) h6
  have h7 : ∀ t, Nat.testBit r7 t = (decide (t < n ^ 3) && rem (dig n t 3)) := by
    intro t; rw [h7a, any_eq_and (dig_lt hn t 3)]
  have h8 := tb_not h5
  have h9 := tb_not h7
  have h10 : ∀ t, Nat.testBit r10 t = (decide (t < n ^ 3) && adj m (dig n t 1) (dig n t 2)) :=
    fun t => testBit_maskOf _ _ _
  have h11 : ∀ t, Nat.testBit r11 t = (decide (t < n ^ 3) && adj m (dig n t 1) (dig n t 3)) :=
    fun t => testBit_maskOf _ _ _
  have h12 := tb_and h10 h8
  have h13 := tb_and h11 h9
  have h14 : ∀ t, Nat.testBit r14 t = (decide (t < n ^ 3) && decide (dig n t 2 < dig n t 3)) :=
    fun t => testBit_maskOf _ _ _
  have h15 : ∀ t, Nat.testBit r15 t = (decide (t < n ^ 3) && decide (dig n t 3 < dig n t 2)) :=
    fun t => testBit_maskOf _ _ _
  have h16 := tb_and h14 h13
  have h17 := tb_ex3 hn (P := fun x1 x2 x3 => decide (x2 < x3) && (adj m x1 x3 && !rem x3)) h16
  have h18 := tb_and h15 h13
  have h19 := tb_ex3 hn (P := fun x1 x2 x3 => decide (x3 < x2) && (adj m x1 x3 && !rem x3)) h18
  have h20 := tb_and h12 h19
  have h21 := tb_and h20 h17
  have h22 := tb_ex2 hn (P := fun x1 x2 _ =>
    (adj m x1 x2 && !rem x2) &&
    ((List.range n).any fun x3 => decide (x3 < x2) && (adj m x1 x3 && !rem x3)) &&
    ((List.range n).any fun x3 => decide (x2 < x3) && (adj m x1 x3 && !rem x3))) h21
  have h23 := tb_not h22
  have h24 := tb_or h1 h23
  have h25 := tb_not h1
  have h26 := tb_or h2 h10
  have h27 := tb_not h26
  have h28 := tb_and h8 h27
  have h29 := tb_ex2 hn (P := fun x1 x2 _ => !rem x2 && !((x1 == x2) || adj m x1 x2)) h28
  have h30 := tb_not h29
  have h31 := tb_and h25 h30
  have h32 := tb_ex1 hn (P := fun x1 _ _ =>
    !rem x1 && !((List.range n).any fun x2 => !rem x2 && !((x1 == x2) || adj m x1 x2))) h31
  rw [hround]
  constructor
  · change r24 = unaryMask n (peelStep n m rem)
    apply Nat.eq_of_testBit_eq
    intro t
    rw [h24, unaryMask, testBit_maskOf]
    rfl
  · change r32 = maskOf (n ^ 3) (fun _ => hasUniv n m rem)
    apply Nat.eq_of_testBit_eq
    intro t
    rw [h32, testBit_maskOf]
    rfl

private theorem iter_succ_right (n r m : Nat) (rs : List Rule) (k : Nat) (s : List Nat) :
    iter n r m rs (k + 1) s = round n r m rs (iter n r m rs k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n r m rs s)

private theorem iter_rem (n m : Nat) (hn : 1 ≤ n) (k : Nat) :
    getRel (iter n 3 m rules k (rules.map fun _ => 0)) 24 = unaryMask n (peel n m k) := by
  induction k with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro t
    change Nat.testBit 0 t = Nat.testBit (unaryMask n (peel n m 0)) t
    rw [unaryMask, testBit_maskOf]
    simp [peel]
  | succ k ih =>
    rw [iter_succ_right]
    exact (round_spec n m hn _ _ ih).1

private theorem iter_ans_mask (n m : Nat) (hn : 1 ≤ n) (k : Nat) :
    getRel (iter n 3 m rules (k + 1) (rules.map fun _ => 0)) 32 =
    maskOf (n ^ 3) (fun _ => hasUniv n m (peel n m k)) := by
  rw [iter_succ_right]
  exact (round_spec n m hn _ _ (iter_rem n m hn k)).2

private theorem maskOf_const_eq_allOnes (N : Nat) (hN : 0 < N) (b : Bool) :
    (maskOf N (fun _ => b) == 2 ^ N - 1) = b := by
  cases b
  · rw [beq_eq_false_iff_ne]
    intro heq
    have h0 := congrArg (fun x => Nat.testBit x 0) heq
    rw [testBit_maskOf, testBit_allOnes] at h0
    simp [hN] at h0
  · rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf, testBit_allOnes]
    simp

private theorem iter_ans_bool (n m : Nat) (hn : 1 ≤ n) (k : Nat) :
    (getRel (iter n 3 m rules (k + 1) (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) =
    hasUniv n m (peel n m k) := by
  rw [rules_len, iter_ans_mask n m hn k]
  exact maskOf_const_eq_allOnes (n ^ 3) (Nat.pow_pos hn) _

private theorem peel_mono (n m k v : Nat) (h : peel n m k v = true) :
    peel n m (k + 1) v = true := by
  simp [peel, peelStep, h]

private theorem peel_mono_le (n m : Nat) {k1 k2 : Nat} (hle : k1 ≤ k2) (v : Nat)
    (h : peel n m k1 v = true) : peel n m k2 v = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact peel_mono n m _ v ih

private theorem hasDegGe3_ext (n m : Nat) {r1 r2 : Nat → Bool}
    (heq : ∀ v, v < n → r1 v = r2 v) (v : Nat) :
    hasDegGe3 n m r1 v = hasDegGe3 n m r2 v := by
  unfold hasDegGe3
  apply any_congr_mem
  intro x2 hx2
  rw [List.mem_range] at hx2
  rw [heq x2 hx2]
  have ha : ((List.range n).any fun x3 => decide (x3 < x2) && (adj m v x3 && !r1 x3)) =
            ((List.range n).any fun x3 => decide (x3 < x2) && (adj m v x3 && !r2 x3)) := by
    apply any_congr_mem
    intro x3 hx3
    rw [List.mem_range] at hx3
    rw [heq x3 hx3]
  have hb : ((List.range n).any fun x3 => decide (x2 < x3) && (adj m v x3 && !r1 x3)) =
            ((List.range n).any fun x3 => decide (x2 < x3) && (adj m v x3 && !r2 x3)) := by
    apply any_congr_mem
    intro x3 hx3
    rw [List.mem_range] at hx3
    rw [heq x3 hx3]
  rw [ha, hb]

private theorem hasUniv_ext (n m : Nat) {r1 r2 : Nat → Bool}
    (heq : ∀ v, v < n → r1 v = r2 v) :
    hasUniv n m r1 = hasUniv n m r2 := by
  unfold hasUniv
  apply any_congr_mem
  intro x1 hx1
  rw [List.mem_range] at hx1
  rw [heq x1 hx1]
  have hinner : ((List.range n).any fun x2 => !r1 x2 && !(decide (x1 = x2) || adj m x1 x2)) =
                ((List.range n).any fun x2 => !r2 x2 && !(decide (x1 = x2) || adj m x1 x2)) := by
    apply any_congr_mem
    intro x2 hx2
    rw [List.mem_range] at hx2
    rw [heq x2 hx2]
  rw [hinner]

private theorem peel_fix (n m k : Nat)
    (hfix : ∀ v, v < n → peel n m (k + 1) v = peel n m k v) :
    ∀ j v, v < n → peel n m (k + j) v = peel n m k v := by
  intro j
  induction j with
  | zero => intro v _; rfl
  | succ j ih =>
    intro v hv
    show peelStep n m (peel n m (k + j)) v = peel n m k v
    unfold peelStep
    rw [ih v hv, hasDegGe3_ext n m ih v]
    exact hfix v hv

private theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x List.mem_cons_self
    cases hpx : p x <;> cases hqx : q x <;> simp_all; omega

private theorem countP_lt_of_strict {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hs : ∃ x ∈ l, p x = false ∧ q x = true) : l.countP p < l.countP q := by
  induction l with
  | nil => rcases hs with ⟨_, hmem, _⟩; cases hmem
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hxs_le := countP_le_of_imp xs p q (fun y hy => h y (List.mem_cons_of_mem x hy))
    rcases hs with ⟨w, hw, hpw, hqw⟩
    cases hw with
    | head =>
      rw [hpw, hqw]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    | tail _ hmem =>
      have hxs_lt := ih (fun y hy => h y (List.mem_cons_of_mem x hy)) ⟨w, hmem, hpw, hqw⟩
      have hx := h x List.mem_cons_self
      cases hpx : p x <;> cases hqx : q x <;> simp_all

private theorem peel_stab_step (n m : Nat) :
    ∀ v, v < n → peel n m (n + 1) v = peel n m n v := by
  by_contra hnot
  have hstep : ∀ i, i ≤ n → ∃ v, v < n ∧ peel n m i v = false ∧ peel n m (i + 1) v = true := by
    intro i hi
    by_contra hnone
    have heq : ∀ v, v < n → peel n m (i + 1) v = peel n m i v := by
      intro v hv
      cases h1 : peel n m i v
      · cases h2 : peel n m (i + 1) v
        · rfl
        · exact absurd ⟨v, hv, h1, h2⟩ hnone
      · exact peel_mono n m i v h1
    apply hnot
    intro v hv
    have h1 := peel_fix n m i heq (n - i + 1) v hv
    have h2 := peel_fix n m i heq (n - i) v hv
    have e1 : i + (n - i + 1) = n + 1 := by omega
    have e2 : i + (n - i) = n := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
  have hcnt : ∀ j, j ≤ n + 1 → j ≤ (List.range n).countP (peel n m j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j ≤ n := by omega
      have hprev := ih (by omega)
      rcases hstep j hj' with ⟨v, hv, hf, ht⟩
      have hlt : (List.range n).countP (peel n m j) < (List.range n).countP (peel n m (j + 1)) := by
        apply countP_lt_of_strict
        · intro x _ hx; exact peel_mono n m j x hx
        · exact ⟨v, List.mem_range.mpr hv, hf, ht⟩
      omega
  have hbound : (List.range n).countP (peel n m (n + 1)) ≤ n := by
    have := List.countP_le_length (p := peel n m (n + 1)) (l := List.range n)
    rw [List.length_range] at this
    exact this
  have hcontra := hcnt (n + 1) (Nat.le_refl _)
  omega

private theorem peel_stab (n m : Nat) {k : Nat} (hk : n ≤ k) (v : Nat) (hv : v < n) :
    peel n m k v = peel n m n v := by
  have h := peel_fix n m n (peel_stab_step n m) (k - n) v hv
  have he : n + (k - n) = k := by omega
  rw [he] at h
  exact h

private theorem clock_ge (n : Nat) (hn : 1 ≤ n) : n + 1 ≤ rules.length * n ^ 3 := by
  have h1 : n ≤ n ^ 3 := by
    have hsq : 1 ≤ n ^ 2 := Nat.pow_pos hn
    have hmul : n * 1 ≤ n * n ^ 2 := Nat.mul_le_mul_left n hsq
    have h3 : n ^ 3 = n * n ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  rw [rules_len]
  omega

private theorem answer_eq_hasUniv (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m rules = hasUniv n m (peel n m n) := by
  unfold answer
  have hclk := clock_ge n hn
  obtain ⟨j, hj⟩ : ∃ j, rules.length * n ^ 3 = j + 1 := ⟨rules.length * n ^ 3 - 1, by omega⟩
  rw [hj, iter_ans_bool n m hn j]
  exact hasUniv_ext n m (fun v hv => peel_stab n m (by omega) v hv)

private theorem stable_after_clock (n m : Nat) (hn : 1 ≤ n) (k : Nat)
    (hk : rules.length * n ^ 3 ≤ k) :
    (getRel (iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) =
    answer n 3 m rules := by
  have hclk := clock_ge n hn
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, iter_ans_bool n m hn j, answer_eq_hasUniv n m hn]
  exact hasUniv_ext n m (fun v hv => peel_stab n m (by omega) v hv)

private theorem hasDegGe3_iff (n m : Nat) (rem : Nat → Bool) (v : Nat) :
    hasDegGe3 n m rem v = true ↔
    ∃ u1 u2 u3 : Nat, u1 < n ∧ u2 < n ∧ u3 < n ∧
      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      rem u1 = false ∧ rem u2 = false ∧ rem u3 = false ∧
      adj m v u1 = true ∧ adj m v u2 = true ∧ adj m v u3 = true := by
  constructor
  · intro h
    unfold hasDegGe3 at h
    rw [List.any_eq_true] at h
    rcases h with ⟨x2, hx2, h2⟩
    rw [List.mem_range] at hx2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    rcases h2 with ⟨⟨⟨ha2, hr2⟩, hsm⟩, hbg⟩
    rw [List.any_eq_true] at hsm hbg
    rcases hsm with ⟨x1, hx1, h1⟩
    rcases hbg with ⟨x3, hx3, h3⟩
    rw [List.mem_range] at hx1 hx3
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h3
    exact ⟨x1, x2, x3, hx1, hx2, hx3, by omega, by omega, by omega,
      h1.2.2, hr2, h3.2.2, h1.2.1, ha2, h3.2.1⟩
  · rintro ⟨u1, u2, u3, hlt1, hlt2, hlt3, hne12, hne13, hne23, hr1, hr2, hr3, ha1, ha2, ha3⟩
    have mk : ∀ a b c, a < n → b < n → c < n → a < b → b < c →
        rem a = false → rem b = false → rem c = false →
        adj m v a = true → adj m v b = true → adj m v c = true →
        hasDegGe3 n m rem v = true := by
      intro a b c ha hb hc hab hbc hra hrb hrc hea heb hec
      unfold hasDegGe3
      rw [List.any_eq_true]
      refine ⟨b, List.mem_range.mpr hb, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
      exact ⟨⟨⟨heb, hrb⟩,
        ⟨a, List.mem_range.mpr ha, by simp [hab, hea, hra]⟩⟩,
        ⟨c, List.mem_range.mpr hc, by simp [hbc, hec, hrc]⟩⟩
    by_cases h12 : u1 < u2 <;> by_cases h23 : u2 < u3 <;> by_cases h13 : u1 < u3
    · exact mk u1 u2 u3 hlt1 hlt2 hlt3 h12 h23 hr1 hr2 hr3 ha1 ha2 ha3
    · omega
    · exact mk u1 u3 u2 hlt1 hlt3 hlt2 h13 (by omega) hr1 hr3 hr2 ha1 ha3 ha2
    · exact mk u3 u1 u2 hlt3 hlt1 hlt2 (by omega) h12 hr3 hr1 hr2 ha3 ha1 ha2
    · exact mk u2 u1 u3 hlt2 hlt1 hlt3 (by omega) h13 hr2 hr1 hr3 ha2 ha1 ha3
    · exact mk u2 u3 u1 hlt2 hlt3 hlt1 h23 (by omega) hr2 hr3 hr1 ha2 ha3 ha1
    · omega
    · exact mk u3 u2 u1 hlt3 hlt2 hlt1 (by omega) (by omega) hr3 hr2 hr1 ha3 ha2 ha1

private def firstPeel (n m v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if peel n m k v then firstPeel n m v k else k

private theorem firstPeel_le (n m v : Nat) : ∀ k, firstPeel n m v k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold firstPeel
    split
    · exact Nat.le_trans (firstPeel_le n m v k) (Nat.le_succ k)
    · exact Nat.le_succ k

private theorem firstPeel_spec (n m v : Nat) : ∀ k, peel n m k v = true →
    peel n m (firstPeel n m v k) v = false ∧ peel n m (firstPeel n m v k + 1) v = true
  | 0, h => by simp [peel] at h
  | k + 1, h => by
    unfold firstPeel
    split
    · rename_i hk
      exact firstPeel_spec n m v k hk
    · rename_i hk
      exact ⟨Bool.eq_false_iff.mpr hk, h⟩

private theorem hasUniv_iff_spec (n m : Nat) :
    hasUniv n m (peel n m n) = true ↔
    (∃ (c : ℕ → Bool) (p : ℕ → ℕ),
      (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        adj m v u1 = true → adj m v u2 = true → adj m v u3 = true →
        (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧
      (∀ v : ℕ, v < n → c v = true → ∃ u1 u2 u3 : ℕ, u1 < n ∧ u2 < n ∧ u3 < n ∧
        u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ c u1 = true ∧ c u2 = true ∧ c u3 = true ∧
        adj m v u1 = true ∧ adj m v u2 = true ∧ adj m v u3 = true) ∧
      (∃ a : ℕ, a < n ∧ c a = true ∧ ∀ v : ℕ, v < n → c v = true → v ≠ a → adj m a v = true)) := by
  constructor
  · intro huniv
    refine ⟨fun v => !peel n m n v, fun v => firstPeel n m v n, ?_, ?_, ?_⟩
    · intro v u1 u2 u3 _ hu1 hu2 hu3 hcv hne12 hne13 hne23 ha1 ha2 ha3 hord1 hord2 hord3
      have hpv_true : peel n m n v = true := by simpa using hcv
      have hspec := firstPeel_spec n m v n hpv_true
      have hpv_le : firstPeel n m v n ≤ n := firstPeel_le n m v n
      have hlive : ∀ u, (!peel n m n u = true ∨ firstPeel n m v n ≤ firstPeel n m u n) →
          peel n m (firstPeel n m v n) u = false := by
        intro u hu
        cases hu with
        | inl hcu =>
          have hnu : peel n m n u = false := by simpa using hcu
          cases hpu : peel n m (firstPeel n m v n) u
          · rfl
          · exact absurd (peel_mono_le n m hpv_le u hpu) (by simp [hnu])
        | inr hle =>
          cases hnu : peel n m n u
          · cases hpu : peel n m (firstPeel n m v n) u
            · rfl
            · exact absurd (peel_mono_le n m hpv_le u hpu) (by simp [hnu])
          · have hsu := firstPeel_spec n m u n hnu
            cases hpu : peel n m (firstPeel n m v n) u
            · rfl
            · exact absurd (peel_mono_le n m hle u hpu) (by simp [hsu.1])
      have hdeg : hasDegGe3 n m (peel n m (firstPeel n m v n)) v = true :=
        (hasDegGe3_iff n m _ v).mpr ⟨u1, u2, u3, hu1, hu2, hu3, hne12, hne13, hne23,
          hlive u1 hord1, hlive u2 hord2, hlive u3 hord3, ha1, ha2, ha3⟩
      have hnext : peel n m (firstPeel n m v n + 1) v = false := by
        simp [peel, peelStep, hspec.1, hdeg]
      rw [hspec.2] at hnext
      cases hnext
    · intro v hv hcv
      have hfv : peel n m n v = false := by simpa using hcv
      have hfnext : peel n m (n + 1) v = false := by rw [peel_stab_step n m v hv]; exact hfv
      have hdeg : hasDegGe3 n m (peel n m n) v = true := by
        simp [peel, peelStep, hfv] at hfnext
        exact hfnext
      rcases (hasDegGe3_iff n m _ v).mp hdeg with
        ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23, hr1, hr2, hr3, ha1, ha2, ha3⟩
      exact ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23,
        by simp [hr1], by simp [hr2], by simp [hr3], ha1, ha2, ha3⟩
    · unfold hasUniv at huniv
      rw [List.any_eq_true] at huniv
      rcases huniv with ⟨a, ha, hrest⟩
      rw [List.mem_range] at ha
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hrest
      refine ⟨a, ha, by simp [hrest.1], ?_⟩
      intro v hv hcv hva
      have hfv : peel n m n v = false := by simpa using hcv
      have hno := hrest.2 v (List.mem_range.mpr hv)
      cases hadj : adj m a v
      · simp [hfv, hadj, Ne.symm hva] at hno
      · rfl
  · rintro ⟨c, p, h1, h2, h3⟩
    have hkeep : ∀ k v, v < n → c v = true → peel n m k v = false := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro v hv hcv
        rcases h2 v hv hcv with
          ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23, hc1, hc2, hc3, ha1, ha2, ha3⟩
        have hdeg : hasDegGe3 n m (peel n m k) v = true :=
          (hasDegGe3_iff n m _ v).mpr ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23,
            ih u1 hu1 hc1, ih u2 hu2 hc2, ih u3 hu3 hc3, ha1, ha2, ha3⟩
        simp [peel, peelStep, ih v hv hcv, hdeg]
    have hdrop : ∀ B v, v < n → c v = false → p v < B → peel n m n v = true := by
      intro B
      induction B with
      | zero => intro _ _ _ hlt; omega
      | succ B ih =>
        intro v hv hcv hlt
        cases hpv : peel n m n v
        · have hfnext : peel n m (n + 1) v = false := by rw [peel_stab_step n m v hv]; exact hpv
          have hdeg : hasDegGe3 n m (peel n m n) v = true := by
            simp [peel, peelStep, hpv] at hfnext
            exact hfnext
          rcases (hasDegGe3_iff n m _ v).mp hdeg with
            ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23, hr1, hr2, hr3, ha1, ha2, ha3⟩
          have hord : ∀ u, u < n → peel n m n u = false → c u = true ∨ p v ≤ p u := by
            intro u hu hru
            cases hcu : c u
            · right
              by_contra hlt'
              have hpu : p u < B := by omega
              have htr := ih u hu hcu hpu
              rw [hru] at htr
              cases htr
            · left; rfl
          exact False.elim (h1 v u1 u2 u3 hv hu1 hu2 hu3 hcv h12 h13 h23 ha1 ha2 ha3
            (hord u1 hu1 hr1) (hord u2 hu2 hr2) (hord u3 hu3 hr3))
        · rfl
    rcases h3 with ⟨a, ha, hca, hadj⟩
    unfold hasUniv
    rw [List.any_eq_true]
    refine ⟨a, List.mem_range.mpr ha, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
    refine ⟨hkeep n a ha hca, ?_⟩
    intro v hv
    rw [List.mem_range] at hv
    cases hcv : c v
    · have htr := hdrop (p v + 1) v hv hcv (Nat.lt_succ_self _)
      simp [htr]
    · by_cases hva : a = v
      · simp [hva]
      · have hne : v ≠ a := fun h => hva h.symm
        simp [hadj v hv hcv hne]

theorem main_thm :
    ∃ rules : List PEqualNP.UniformTemplate.Rule,
      PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 48 ∧
      ∀ n m : ℕ, 1 ≤ n →
        (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
          (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
        (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
        (∃ (c : ℕ → Bool) (p : ℕ → ℕ),
          (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
            u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
            PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true → PEqualNP.UniformTemplate.adj m v u3 = true →
            (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧
          (∀ v : ℕ, v < n → c v = true → ∃ u1 u2 u3 : ℕ, u1 < n ∧ u2 < n ∧ u3 < n ∧
            u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ c u1 = true ∧ c u2 = true ∧ c u3 = true ∧
            PEqualNP.UniformTemplate.adj m v u1 = true ∧ PEqualNP.UniformTemplate.adj m v u2 = true ∧ PEqualNP.UniformTemplate.adj m v u3 = true) ∧
          (∃ a : ℕ, a < n ∧ c a = true ∧ ∀ v : ℕ, v < n → c v = true → v ≠ a → PEqualNP.UniformTemplate.adj m a v = true))) := by
  refine ⟨rules, rules_wf, by decide, ?_⟩
  intro n m hn
  refine ⟨stable_after_clock n m hn, ?_⟩
  rw [answer_eq_hasUniv n m hn]
  exact hasUniv_iff_spec n m

end PEqualNP.Outside.L_lib_25095_aux

theorem PEqualNP.Outside.L_lib_25095 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 48 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
      (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      (∃ (c : ℕ → Bool) (p : ℕ → ℕ),
        (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
          u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
          PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true → PEqualNP.UniformTemplate.adj m v u3 = true →
          (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧
        (∀ v : ℕ, v < n → c v = true → ∃ u1 u2 u3 : ℕ, u1 < n ∧ u2 < n ∧ u3 < n ∧
          u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ c u1 = true ∧ c u2 = true ∧ c u3 = true ∧
          PEqualNP.UniformTemplate.adj m v u1 = true ∧ PEqualNP.UniformTemplate.adj m v u2 = true ∧ PEqualNP.UniformTemplate.adj m v u3 = true) ∧
        (∃ a : ℕ, a < n ∧ c a = true ∧ ∀ v : ℕ, v < n → c v = true → v ≠ a → PEqualNP.UniformTemplate.adj m a v = true)))
  ) := PEqualNP.Outside.L_lib_25095_aux.main_thm
