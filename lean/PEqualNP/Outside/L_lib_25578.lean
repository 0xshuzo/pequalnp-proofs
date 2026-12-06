import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25578_aux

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

private theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ N → (∀ x ∈ l, x < N) →
      l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc < 2 ^ N := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hmem
      simp only [List.foldl_cons]
      apply ih
      · split_ifs
        · have hx : x < N := hmem x (List.mem_cons_self ..)
          have h1 : 1 <<< x < 2 ^ N := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact Nat.pow_lt_pow_right (by decide) hx
          exact Nat.or_lt_two_pow hacc h1
        · exact hacc
      · intro y hy; exact hmem y (List.mem_cons_of_mem x hy)
  exact haux (List.range N) 0 (Nat.pow_pos (by decide)) (fun x hx => List.mem_range.mp hx)

private theorem testBit_allOnes (N t : ℕ) :
    Nat.testBit (2 ^ N - 1) t = decide (t < N) := by
  have h := Nat.testBit_two_pow_sub_one N t
  by_cases hlt : t < N
  · simpa [hlt] using h
  · simpa [hlt] using h

private theorem xor_allOnes_lt (N w : ℕ) (hw : w < 2 ^ N) :
    (2 ^ N - 1) ^^^ w < 2 ^ N := by
  have h1 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  exact Nat.xor_lt_two_pow h1 hw

private theorem testBit_xor_allOnes (N w t : ℕ) (ht : t < N) :
    Nat.testBit ((2 ^ N - 1) ^^^ w) t = !Nat.testBit w t := by
  rw [Nat.testBit_xor, testBit_allOnes, decide_eq_true ht]
  cases Nat.testBit w t <;> rfl

private theorem maskOf_not_eq (N : ℕ) (p : ℕ → Bool) :
    maskOf N (fun t => !p t) = (2 ^ N - 1) ^^^ maskOf N p := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, Nat.testBit_xor, testBit_allOnes, testBit_maskOf]
  by_cases ht : t < N
  · simp only [decide_eq_true ht, Bool.true_and]
    cases p t <;> rfl
  · simp [ht]

private theorem xor_allOnes_invol (N w : ℕ) (hw : w < 2 ^ N) :
    (2 ^ N - 1) ^^^ ((2 ^ N - 1) ^^^ w) = w := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_allOnes]
  by_cases ht : t < N
  · simp only [decide_eq_true ht]
    cases Nat.testBit w t <;> rfl
  · simp only [decide_eq_false ht, Bool.false_xor]

private theorem maskOf_congr (N : ℕ) (p q : ℕ → Bool) (h : ∀ t < N, p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

private theorem setDig_lt (n r t a v : ℕ) (hn : 0 < n) (ht : t < n ^ r)
    (ha1 : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    setDig n t a v < n ^ r := by
  dsimp only [setDig, dig]
  set p := n ^ (a - 1)
  have hp_pos : 0 < p := Nat.pow_pos hn
  have h1 : t = t % p + (t / p) * p := by
    have := Nat.mod_add_div t p
    rw [Nat.mul_comm] at this
    exact this.symm
  have h2 : t / p = (t / p) % n + ((t / p) / n) * n := by
    have := Nat.mod_add_div (t / p) n
    rw [Nat.mul_comm] at this
    exact this.symm
  have hdecomp : t = t % p + ((t / p) % n) * p + ((t / p) / n) * (n * p) := by
    calc t = t % p + (t / p) * p := h1
      _ = t % p + ((t / p) % n + ((t / p) / n) * n) * p := by rw [← h2]
      _ = t % p + ((t / p) % n) * p + ((t / p) / n) * (n * p) := by ring
  have hsub : t - ((t / p) % n) * p + v * p = t % p + v * p + ((t / p) / n) * (n * p) := by
    omega
  rw [hsub]
  have hnp : n * p = n ^ a := by
    dsimp only [p]
    rw [← pow_succ', show a - 1 + 1 = a by omega]
  have hrem : t % p < p := Nat.mod_lt t hp_pos
  have hvp : t % p + v * p < n * p := by
    have : v + 1 ≤ n := by omega
    have hmul : (v + 1) * p ≤ n * p := Nat.mul_le_mul_right p this
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hpow : n ^ r = n ^ (r - a) * (n * p) := by
    rw [hnp, ← pow_add]
    congr 1; omega
  have hq_lt : (t / p) / n < n ^ (r - a) := by
    have hq_eq : (t / p) / n = t / (n * p) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hq_eq, Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hp_pos)]
    rw [hpow] at ht
    exact ht
  have hq1 : ((t / p) / n + 1) * (n * p) ≤ n ^ (r - a) * (n * p) :=
    Nat.mul_le_mul_right (n * p) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hq1
  rw [hpow]
  omega

private theorem dig_setDig (n t a b v : ℕ) (hn : 0 < n) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hv : v < n) :
    dig n (setDig n t a v) b = if b = a then v else dig n t b := by
  dsimp only [setDig, dig]
  set p := n ^ (a - 1)
  have hp_pos : 0 < p := Nat.pow_pos hn
  have hdecomp : t = t % p + ((t / p) % n) * p + ((t / p) / n) * (n * p) := by
    have h1 := Nat.mod_add_div t p
    have h2 := Nat.mod_add_div (t / p) n
    have h1' : t = t % p + (t / p) * p := by rw [Nat.mul_comm] at h1; exact h1.symm
    have h2' : t / p = (t / p) % n + ((t / p) / n) * n := by rw [Nat.mul_comm] at h2; exact h2.symm
    calc t = t % p + (t / p) * p := h1'
      _ = t % p + ((t / p) % n + ((t / p) / n) * n) * p := by rw [← h2']
      _ = t % p + ((t / p) % n) * p + ((t / p) / n) * (n * p) := by ring
  have hsub : t - ((t / p) % n) * p + v * p = t % p + v * p + ((t / p) / n) * (n * p) := by
    omega
  rw [hsub]
  by_cases hba : b = a
  · subst hba
    rw [if_pos rfl]
    have hrem : t % p < p := Nat.mod_lt t hp_pos
    have h1 : t % p + v * p + ((t / p) / n) * (n * p) = t % p + (v + ((t / p) / n) * n) * p := by ring
    rw [h1, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hrem, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  · rw [if_neg hba]
    by_cases hlt : b < a
    · have hpb_pos : 0 < n ^ (b - 1) := Nat.pow_pos hn
      have hfac : p = (n * n ^ (a - b - 1)) * n ^ (b - 1) := by
        dsimp only [p]
        rw [Nat.mul_comm n _, Nat.mul_assoc, ← pow_succ', ← pow_add]
        congr 1; omega
      have h1 : t % p + v * p + ((t / p) / n) * (n * p) =
          t % p + ((v + ((t / p) / n) * n) * n ^ (a - b - 1) * n) * n ^ (b - 1) := by
        calc t % p + v * p + ((t / p) / n) * (n * p)
            = t % p + (v + ((t / p) / n) * n) * p := by ring
          _ = t % p + (v + ((t / p) / n) * n) * ((n * n ^ (a - b - 1)) * n ^ (b - 1)) := by rw [hfac]
          _ = t % p + ((v + ((t / p) / n) * n) * n ^ (a - b - 1) * n) * n ^ (b - 1) := by ring
      have h2 : t = t % p + ((((t / p) % n) + ((t / p) / n) * n) * n ^ (a - b - 1) * n) * n ^ (b - 1) := by
        calc t = t % p + ((t / p) % n) * p + ((t / p) / n) * (n * p) := hdecomp
          _ = t % p + (((t / p) % n) + ((t / p) / n) * n) * p := by ring
          _ = t % p + (((t / p) % n) + ((t / p) / n) * n) * ((n * n ^ (a - b - 1)) * n ^ (b - 1)) := by rw [hfac]
          _ = t % p + ((((t / p) % n) + ((t / p) / n) * n) * n ^ (a - b - 1) * n) * n ^ (b - 1) := by ring
      rw [h1, Nat.add_mul_div_right _ _ hpb_pos, Nat.add_mul_mod_self_right]
      conv_rhs => rw [h2]
      rw [Nat.add_mul_div_right _ _ hpb_pos, Nat.add_mul_mod_self_right]
    · have hgt : a < b := by omega
      have hfac : n ^ (b - 1) = n ^ (b - 1 - a) * (n * p) := by
        dsimp only [p]
        rw [← pow_succ', show a - 1 + 1 = a by omega, ← pow_add]
        congr 1; omega
      have hrem : t % p < p := Nat.mod_lt t hp_pos
      have hvp : t % p + v * p < n * p := by
        have hmul : (v + 1) * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hop : t % p + ((t / p) % n) * p < n * p := by
        have hmod : (t / p) % n < n := Nat.mod_lt _ hn
        have hmul : ((t / p) % n + 1) * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hdiv1 : (t % p + v * p + ((t / p) / n) * (n * p)) / (n * p) = (t / p) / n := by
        rw [Nat.add_mul_div_right _ _ (Nat.mul_pos hn hp_pos), Nat.div_eq_of_lt hvp, Nat.zero_add]
      have hdiv2 : t / (n * p) = (t / p) / n := by
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_div_right _ _ (Nat.mul_pos hn hp_pos), Nat.div_eq_of_lt hop, Nat.zero_add]
      rw [hfac, Nat.mul_comm (n ^ (b - 1 - a)) (n * p)]
      conv_lhs => rw [← Nat.div_div_eq_div_mul]
      conv_rhs => rw [← Nat.div_div_eq_div_mul]
      rw [hdiv1, hdiv2]

private theorem pairIdx_symm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  simp only [pairIdx, Nat.min_comm, Nat.max_comm]

private theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  simp only [adj, pairIdx_symm u v]
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

private theorem adj_self_false (m u : ℕ) : adj m u u = false := by
  simp [adj]

private def RelEq (r m1 m2 w1 w2 : ℕ) : Prop :=
  (w1 < 2 ^ (4 ^ r) ∧ w2 < 2 ^ (4 ^ r)) ∧
  (w1 = w2 ∨
   ∃ a b : ℕ, 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r ∧ a ≠ b ∧
     ((w1 = maskOf (4 ^ r) (fun t => adj m1 (dig 4 t a) (dig 4 t b)) ∧
       w2 = maskOf (4 ^ r) (fun t => adj m2 (dig 4 t a) (dig 4 t b))) ∨
      (w1 = (2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t => adj m1 (dig 4 t a) (dig 4 t b)) ∧
       w2 = (2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t => adj m2 (dig 4 t a) (dig 4 t b)))))

private theorem relEq_zero (r m1 m2 : ℕ) : RelEq r m1 m2 0 0 :=
  ⟨⟨Nat.pow_pos (by decide), Nat.pow_pos (by decide)⟩, Or.inl rfl⟩

private def wfVar (r : ℕ) : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .eq a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .lt a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .ex a _ => decide (1 ≤ a ∧ a ≤ r)
  | _ => true

private theorem evalRule_relEq (r m1 m2 : ℕ)
    (hdeg1 : ∀ u < 4, ∃ v < 4, adj m1 u v = true)
    (hdeg2 : ∀ u < 4, ∃ v < 4, adj m2 u v = true)
    (prv1 prv2 cur1 cur2 : List ℕ)
    (hprv : ∀ i, RelEq r m1 m2 (getRel prv1 i) (getRel prv2 i))
    (hcur : ∀ i, RelEq r m1 m2 (getRel cur1 i) (getRel cur2 i))
    (rl : Rule)
    (hnoand : ∀ i k, rl ≠ Rule.and i k) (hnoor : ∀ i k, rl ≠ Rule.or i k)
    (hwf : wfVar r rl = true) :
    RelEq r m1 m2 (evalRule 4 r m1 prv1 cur1 rl) (evalRule 4 r m2 prv2 cur2 rl) := by
  cases rl with
  | E a b =>
    simp only [wfVar, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨ha1, har⟩, ⟨hb1, hbr⟩⟩
    dsimp only [evalRule]
    refine ⟨⟨maskOf_lt _ _, maskOf_lt _ _⟩, ?_⟩
    by_cases hab : a = b
    · subst hab
      left
      apply maskOf_congr
      intro t _
      rw [adj_self_false, adj_self_false]
    · right
      exact ⟨a, b, ha1, har, hb1, hbr, hab, Or.inl ⟨rfl, rfl⟩⟩
  | eq a b =>
    dsimp only [evalRule]
    exact ⟨⟨maskOf_lt _ _, maskOf_lt _ _⟩, Or.inl rfl⟩
  | lt a b =>
    dsimp only [evalRule]
    exact ⟨⟨maskOf_lt _ _, maskOf_lt _ _⟩, Or.inl rfl⟩
  | and i k => exact absurd rfl (hnoand i k)
  | or i k => exact absurd rfl (hnoor i k)
  | prev i =>
    dsimp only [evalRule]
    exact hprv i
  | not i =>
    dsimp only [evalRule]
    rcases hcur i with ⟨⟨h1, h2⟩, heq | ⟨a, b, ha1, har, hb1, hbr, hab, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩⟩⟩
    · exact ⟨⟨xor_allOnes_lt _ _ h1, xor_allOnes_lt _ _ h2⟩, Or.inl (by rw [heq])⟩
    · exact ⟨⟨xor_allOnes_lt _ _ h1, xor_allOnes_lt _ _ h2⟩,
        Or.inr ⟨a, b, ha1, har, hb1, hbr, hab, Or.inr ⟨by rw [hw1], by rw [hw2]⟩⟩⟩
    · rw [hw1, hw2, xor_allOnes_invol _ _ (maskOf_lt _ _), xor_allOnes_invol _ _ (maskOf_lt _ _)]
      exact ⟨⟨maskOf_lt _ _, maskOf_lt _ _⟩,
        Or.inr ⟨a, b, ha1, har, hb1, hbr, hab, Or.inl ⟨rfl, rfl⟩⟩⟩
  | ex c i =>
    simp only [wfVar, decide_eq_true_eq] at hwf
    rcases hwf with ⟨hc1, hcr⟩
    dsimp only [evalRule]
    refine ⟨⟨maskOf_lt _ _, maskOf_lt _ _⟩, ?_⟩
    rcases hcur i with ⟨⟨h1, h2⟩, heq | ⟨a, b, ha1, har, hb1, hbr, hab, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩⟩⟩
    · left; rw [heq]
    · by_cases hca : c = a
      · subst hca
        left
        have htr : ∀ (m : ℕ) (hdeg : ∀ u < 4, ∃ v < 4, adj m u v = true),
            maskOf (4 ^ r) (fun t => (List.range 4).any (fun v =>
              Nat.testBit (maskOf (4 ^ r) (fun t' => adj m (dig 4 t' c) (dig 4 t' b))) (setDig 4 t c v))) =
            maskOf (4 ^ r) (fun _ => true) := by
          intro m hdeg
          apply maskOf_congr
          intro t ht
          simp only [List.any_eq_true, List.mem_range]
          have hdb : dig 4 t b < 4 := Nat.mod_lt _ (by decide)
          rcases hdeg (dig 4 t b) hdb with ⟨v, hv, hadj⟩
          refine ⟨v, hv, ?_⟩
          rw [testBit_maskOf, decide_eq_true (setDig_lt 4 r t c v (by decide) ht hc1 hcr hv), Bool.true_and,
              dig_setDig 4 t c c v (by decide) hc1 hc1 hv, if_pos rfl,
              dig_setDig 4 t c b v (by decide) hc1 hb1 hv, if_neg (Ne.symm hab),
              adj_symm]
          exact hadj
        rw [hw1, hw2, htr m1 hdeg1, htr m2 hdeg2]
      · by_cases hcb : c = b
        · subst hcb
          left
          have htr : ∀ (m : ℕ) (hdeg : ∀ u < 4, ∃ v < 4, adj m u v = true),
              maskOf (4 ^ r) (fun t => (List.range 4).any (fun v =>
                Nat.testBit (maskOf (4 ^ r) (fun t' => adj m (dig 4 t' a) (dig 4 t' c))) (setDig 4 t c v))) =
              maskOf (4 ^ r) (fun _ => true) := by
            intro m hdeg
            apply maskOf_congr
            intro t ht
            simp only [List.any_eq_true, List.mem_range]
            have hda : dig 4 t a < 4 := Nat.mod_lt _ (by decide)
            rcases hdeg (dig 4 t a) hda with ⟨v, hv, hadj⟩
            refine ⟨v, hv, ?_⟩
            rw [testBit_maskOf, decide_eq_true (setDig_lt 4 r t c v (by decide) ht hc1 hcr hv), Bool.true_and,
                dig_setDig 4 t c a v (by decide) hc1 ha1 hv, if_neg hab,
                dig_setDig 4 t c c v (by decide) hc1 hc1 hv, if_pos rfl]
            exact hadj
          rw [hw1, hw2, htr m1 hdeg1, htr m2 hdeg2]
        · right
          refine ⟨a, b, ha1, har, hb1, hbr, hab, Or.inl ?_⟩
          have hsame : ∀ m : ℕ,
              maskOf (4 ^ r) (fun t => (List.range 4).any (fun v =>
                Nat.testBit (maskOf (4 ^ r) (fun t' => adj m (dig 4 t' a) (dig 4 t' b))) (setDig 4 t c v))) =
              maskOf (4 ^ r) (fun t => adj m (dig 4 t a) (dig 4 t b)) := by
            intro m
            apply maskOf_congr
            intro t ht
            have heval : ∀ v < 4,
                Nat.testBit (maskOf (4 ^ r) (fun t' => adj m (dig 4 t' a) (dig 4 t' b))) (setDig 4 t c v) =
                adj m (dig 4 t a) (dig 4 t b) := by
              intro v hv
              rw [testBit_maskOf, decide_eq_true (setDig_lt 4 r t c v (by decide) ht hc1 hcr hv), Bool.true_and,
                  dig_setDig 4 t c a v (by decide) hc1 ha1 hv, if_neg (Ne.symm hca),
                  dig_setDig 4 t c b v (by decide) hc1 hb1 hv, if_neg (Ne.symm hcb)]
            cases hval : adj m (dig 4 t a) (dig 4 t b)
            · simp only [List.any_eq_false, List.mem_range]
              intro v hv
              rw [heval v hv, hval]; decide
            · simp only [List.any_eq_true, List.mem_range]
              exact ⟨0, by decide, by rw [heval 0 (by decide), hval]⟩
          rw [hw1, hw2]
          exact ⟨hsame m1, hsame m2⟩
    · by_cases hca : c = a
      · subst hca
        left
        have htr : ∀ m : ℕ,
            maskOf (4 ^ r) (fun t => (List.range 4).any (fun v =>
              Nat.testBit ((2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t' => adj m (dig 4 t' c) (dig 4 t' b))) (setDig 4 t c v))) =
            maskOf (4 ^ r) (fun _ => true) := by
          intro m
          apply maskOf_congr
          intro t ht
          simp only [List.any_eq_true, List.mem_range]
          have hdb : dig 4 t b < 4 := Nat.mod_lt _ (by decide)
          refine ⟨dig 4 t b, hdb, ?_⟩
          rw [testBit_xor_allOnes _ _ _ (setDig_lt 4 r t c (dig 4 t b) (by decide) ht hc1 hcr hdb),
              testBit_maskOf, decide_eq_true (setDig_lt 4 r t c (dig 4 t b) (by decide) ht hc1 hcr hdb), Bool.true_and,
              dig_setDig 4 t c c (dig 4 t b) (by decide) hc1 hc1 hdb, if_pos rfl,
              dig_setDig 4 t c b (dig 4 t b) (by decide) hc1 hb1 hdb, if_neg (Ne.symm hab),
              adj_self_false]
          rfl
        rw [hw1, hw2, htr m1, htr m2]
      · by_cases hcb : c = b
        · subst hcb
          left
          have htr : ∀ m : ℕ,
              maskOf (4 ^ r) (fun t => (List.range 4).any (fun v =>
                Nat.testBit ((2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t' => adj m (dig 4 t' a) (dig 4 t' c))) (setDig 4 t c v))) =
              maskOf (4 ^ r) (fun _ => true) := by
            intro m
            apply maskOf_congr
            intro t ht
            simp only [List.any_eq_true, List.mem_range]
            have hda : dig 4 t a < 4 := Nat.mod_lt _ (by decide)
            refine ⟨dig 4 t a, hda, ?_⟩
            rw [testBit_xor_allOnes _ _ _ (setDig_lt 4 r t c (dig 4 t a) (by decide) ht hc1 hcr hda),
                testBit_maskOf, decide_eq_true (setDig_lt 4 r t c (dig 4 t a) (by decide) ht hc1 hcr hda), Bool.true_and,
                dig_setDig 4 t c a (dig 4 t a) (by decide) hc1 ha1 hda, if_neg hab,
                dig_setDig 4 t c c (dig 4 t a) (by decide) hc1 hc1 hda, if_pos rfl,
                adj_self_false]
            rfl
          rw [hw1, hw2, htr m1, htr m2]
        · right
          refine ⟨a, b, ha1, har, hb1, hbr, hab, Or.inr ?_⟩
          have hsame : ∀ m : ℕ,
              maskOf (4 ^ r) (fun t => (List.range 4).any (fun v =>
                Nat.testBit ((2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t' => adj m (dig 4 t' a) (dig 4 t' b))) (setDig 4 t c v))) =
              (2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t => adj m (dig 4 t a) (dig 4 t b)) := by
            intro m
            conv_rhs => rw [← maskOf_not_eq]
            apply maskOf_congr
            intro t ht
            have heval : ∀ v < 4,
                Nat.testBit ((2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t' => adj m (dig 4 t' a) (dig 4 t' b))) (setDig 4 t c v) =
                !adj m (dig 4 t a) (dig 4 t b) := by
              intro v hv
              rw [testBit_xor_allOnes _ _ _ (setDig_lt 4 r t c v (by decide) ht hc1 hcr hv),
                  testBit_maskOf, decide_eq_true (setDig_lt 4 r t c v (by decide) ht hc1 hcr hv), Bool.true_and,
                  dig_setDig 4 t c a v (by decide) hc1 ha1 hv, if_neg (Ne.symm hca),
                  dig_setDig 4 t c b v (by decide) hc1 hb1 hv, if_neg (Ne.symm hcb)]
            cases hval : !adj m (dig 4 t a) (dig 4 t b)
            · simp only [List.any_eq_false, List.mem_range]
              intro v hv
              rw [heval v hv, hval]; decide
            · simp only [List.any_eq_true, List.mem_range]
              exact ⟨0, by decide, by rw [heval 0 (by decide), hval]⟩
          rw [hw1, hw2]
          exact ⟨hsame m1, hsame m2⟩

private theorem wfAux_rules (r d : ℕ) (ordered : Bool) (j : ℕ) (rules : List Rule)
    (hwf : wfAux r d ordered j rules = true) :
    ∀ rl ∈ rules, wfVar r rl = true := by
  induction rules generalizing j with
  | nil => intro rl h; cases h
  | cons hd tl ih =>
    simp only [wfAux, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hhd, htl⟩
    intro rl hmem
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · cases rl with
      | E a b => simpa [wfVar, Bool.and_eq_true] using hhd
      | eq a b => simpa [wfVar, Bool.and_eq_true] using hhd
      | lt a b =>
        simp only [wfVar, Bool.and_eq_true] at hhd ⊢
        exact ⟨hhd.1.2, hhd.2⟩
      | ex a i =>
        simp only [wfVar, Bool.and_eq_true] at hhd ⊢
        exact hhd.1
      | _ => rfl
    · exact ih (j + 1) htl rl hmem_tl

private theorem getRel_append_relEq (r m1 m2 : ℕ) (l1 l2 : List ℕ) (x1 x2 : ℕ)
    (hlen : l1.length = l2.length)
    (hl : ∀ i, RelEq r m1 m2 (getRel l1 i) (getRel l2 i))
    (hx : RelEq r m1 m2 x1 x2) :
    ∀ i, RelEq r m1 m2 (getRel (l1 ++ [x1]) i) (getRel (l2 ++ [x2]) i) := by
  intro i
  dsimp only [getRel]
  by_cases hlt : i - 1 < l1.length
  · have hlt2 : i - 1 < l2.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left hlt, List.getElem_append_left hlt2]
    have h := hl i
    dsimp only [getRel] at h
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt2] at h
    exact h
  · by_cases heq : i - 1 = l1.length
    · have heq2 : i - 1 = l2.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [heq, heq2, Nat.sub_self, List.getElem_singleton]
      exact hx
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      exact relEq_zero r m1 m2

private theorem round_foldl_relEq (r m1 m2 : ℕ)
    (hdeg1 : ∀ u < 4, ∃ v < 4, adj m1 u v = true)
    (hdeg2 : ∀ u < 4, ∃ v < 4, adj m2 u v = true)
    (prv1 prv2 : List ℕ)
    (hprv : ∀ i, RelEq r m1 m2 (getRel prv1 i) (getRel prv2 i))
    (rules : List Rule)
    (hnoand : ∀ rl ∈ rules, ∀ i k, rl ≠ Rule.and i k)
    (hnoor : ∀ rl ∈ rules, ∀ i k, rl ≠ Rule.or i k)
    (hwf : ∀ rl ∈ rules, wfVar r rl = true) :
    ∀ cur1 cur2 : List ℕ, cur1.length = cur2.length →
      (∀ i, RelEq r m1 m2 (getRel cur1 i) (getRel cur2 i)) →
      (rules.foldl (fun cur rl => cur ++ [evalRule 4 r m1 prv1 cur rl]) cur1).length =
      (rules.foldl (fun cur rl => cur ++ [evalRule 4 r m2 prv2 cur rl]) cur2).length ∧
      ∀ i, RelEq r m1 m2
        (getRel (rules.foldl (fun cur rl => cur ++ [evalRule 4 r m1 prv1 cur rl]) cur1) i)
        (getRel (rules.foldl (fun cur rl => cur ++ [evalRule 4 r m2 prv2 cur rl]) cur2) i) := by
  induction rules with
  | nil =>
    intro cur1 cur2 hlen hcur
    exact ⟨hlen, hcur⟩
  | cons rl rest ih =>
    intro cur1 cur2 hlen hcur
    simp only [List.foldl_cons]
    have hstep := evalRule_relEq r m1 m2 hdeg1 hdeg2 prv1 prv2 cur1 cur2 hprv hcur rl
      (hnoand rl (List.mem_cons_self ..)) (hnoor rl (List.mem_cons_self ..))
      (hwf rl (List.mem_cons_self ..))
    apply ih
    · intro x hx; exact hnoand x (List.mem_cons_of_mem rl hx)
    · intro x hx; exact hnoor x (List.mem_cons_of_mem rl hx)
    · intro x hx; exact hwf x (List.mem_cons_of_mem rl hx)
    · simp [hlen]
    · exact getRel_append_relEq r m1 m2 cur1 cur2 _ _ hlen hcur hstep

private theorem iter_relEq (r m1 m2 : ℕ)
    (hdeg1 : ∀ u < 4, ∃ v < 4, adj m1 u v = true)
    (hdeg2 : ∀ u < 4, ∃ v < 4, adj m2 u v = true)
    (rules : List Rule)
    (hnoand : ∀ rl ∈ rules, ∀ i k, rl ≠ Rule.and i k)
    (hnoor : ∀ rl ∈ rules, ∀ i k, rl ≠ Rule.or i k)
    (hwf : ∀ rl ∈ rules, wfVar r rl = true) :
    ∀ k s1 s2, (∀ i, RelEq r m1 m2 (getRel s1 i) (getRel s2 i)) →
      ∀ i, RelEq r m1 m2 (getRel (iter 4 r m1 rules k s1) i) (getRel (iter 4 r m2 rules k s2) i) := by
  intro k
  induction k with
  | zero => intro s1 s2 hs; exact hs
  | succ k ih =>
    intro s1 s2 hs
    dsimp only [iter]
    apply ih
    exact (round_foldl_relEq r m1 m2 hdeg1 hdeg2 s1 s2 hs rules hnoand hnoor hwf [] [] rfl
      (fun _ => relEq_zero r m1 m2)).2

private theorem maskOf_edge_ne_allOnes (r m a b : ℕ) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hb1 : 1 ≤ b) (hbr : b ≤ r) :
    maskOf (4 ^ r) (fun t => adj m (dig 4 t a) (dig 4 t b)) ≠ 2 ^ (4 ^ r) - 1 := by
  intro h
  have h0 : Nat.testBit (maskOf (4 ^ r) (fun t => adj m (dig 4 t a) (dig 4 t b))) 0 =
      Nat.testBit (2 ^ (4 ^ r) - 1) 0 := congrArg (fun x => Nat.testBit x 0) h
  rw [testBit_maskOf, testBit_allOnes, decide_eq_true (Nat.pow_pos (by decide)), Bool.true_and] at h0
  simp only [dig, Nat.zero_div, Nat.zero_mod, adj_self_false] at h0
  exact Bool.noConfusion h0

private theorem not_maskOf_edge_ne_allOnes (r m a b : ℕ) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hb1 : 1 ≤ b) (hbr : b ≤ r) (hab : a ≠ b)
    (hedge : ∃ u < 4, ∃ v < 4, adj m u v = true) :
    (2 ^ (4 ^ r) - 1) ^^^ maskOf (4 ^ r) (fun t => adj m (dig 4 t a) (dig 4 t b)) ≠ 2 ^ (4 ^ r) - 1 := by
  rcases hedge with ⟨u, hu, v, hv, huv⟩
  let t := setDig 4 (setDig 4 0 a u) b v
  have ht0 : 0 < 4 ^ r := Nat.pow_pos (by decide)
  have ht1 : setDig 4 0 a u < 4 ^ r := setDig_lt 4 r 0 a u (by decide) ht0 ha1 har hu
  have ht2 : t < 4 ^ r := setDig_lt 4 r (setDig 4 0 a u) b v (by decide) ht1 hb1 hbr hv
  have hda : dig 4 t a = u := by
    dsimp only [t]
    rw [dig_setDig 4 _ b a v (by decide) hb1 ha1 hv, if_neg hab,
        dig_setDig 4 0 a a u (by decide) ha1 ha1 hu, if_pos rfl]
  have hdb : dig 4 t b = v := by
    dsimp only [t]
    rw [dig_setDig 4 _ b b v (by decide) hb1 hb1 hv, if_pos rfl]
  intro h
  have hbit := congrArg (fun x => Nat.testBit x t) h
  rw [testBit_xor_allOnes _ _ _ ht2, testBit_maskOf, decide_eq_true ht2, Bool.true_and,
      testBit_allOnes, decide_eq_true ht2, hda, hdb, huv] at hbit
  exact Bool.noConfusion hbit

private theorem answer_eq_of_deg (r m1 m2 : ℕ) (ordered : Bool) (rules : List Rule)
    (hwf : WellFormed r ordered rules = true)
    (hno : ∀ rl ∈ rules, (∀ i k, rl ≠ Rule.and i k) ∧ (∀ i k, rl ≠ Rule.or i k))
    (hdeg1 : ∀ u < 4, ∃ v < 4, adj m1 u v = true)
    (hdeg2 : ∀ u < 4, ∃ v < 4, adj m2 u v = true) :
    answer 4 r m1 rules = answer 4 r m2 rules := by
  simp only [WellFormed, Bool.and_eq_true] at hwf
  have hwf_rules := wfAux_rules r rules.length ordered 0 rules hwf.2
  have hinit : ∀ i, RelEq r m1 m2 (getRel (rules.map fun _ => 0) i) (getRel (rules.map fun _ => 0) i) := by
    intro i
    dsimp only [getRel]
    by_cases hlt : i - 1 < (rules.map fun _ => 0).length
    · rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]
      exact relEq_zero r m1 m2
    · rw [List.getD_eq_default _ _ (by omega)]
      exact relEq_zero r m1 m2
  have hfinal := iter_relEq r m1 m2 hdeg1 hdeg2 rules
    (fun rl h => (hno rl h).1) (fun rl h => (hno rl h).2) hwf_rules
    (rules.length * 4 ^ r) (rules.map fun _ => 0) (rules.map fun _ => 0) hinit rules.length
  dsimp only [answer]
  rcases hfinal with ⟨_, heq | ⟨a, b, ha1, har, hb1, hbr, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
  · rw [heq]
  · rw [h1, h2]
    have hn1 := maskOf_edge_ne_allOnes r m1 a b ha1 har hb1 hbr
    have hn2 := maskOf_edge_ne_allOnes r m2 a b ha1 har hb1 hbr
    simp [hn1, hn2]
  · rw [h1, h2]
    have he1 : ∃ u < 4, ∃ v < 4, adj m1 u v = true := ⟨0, by decide, hdeg1 0 (by decide)⟩
    have he2 : ∃ u < 4, ∃ v < 4, adj m2 u v = true := ⟨0, by decide, hdeg2 0 (by decide)⟩
    have hn1 := not_maskOf_edge_ne_allOnes r m1 a b ha1 har hb1 hbr hab he1
    have hn2 := not_maskOf_edge_ne_allOnes r m2 a b ha1 har hb1 hbr hab he2
    simp [hn1, hn2]

private theorem deg_ge1_list :
    ∀ m ∈ ([63, 62, 61, 59, 55, 47, 31] : List ℕ),
      (List.range 4).all (fun u => (List.range 4).any (fun v => adj m u v)) = true := by
  decide

private theorem threeCol_63 : threeCol 4 63 = false := by decide

private theorem threeCol_m' :
    ∀ m' ∈ ([62, 61, 59, 55, 47, 31] : List ℕ), threeCol 4 m' = true := by
  decide

end PEqualNP.Outside.L_lib_25578_aux

theorem PEqualNP.Outside.L_lib_25578 : ∀ (r : ℕ) (ordered : Bool) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r ordered rules = true →
  (∀ rl ∈ rules, (∀ i k : ℕ, rl ≠ PEqualNP.UniformTemplate.Rule.and i k) ∧ (∀ i k : ℕ, rl ≠ PEqualNP.UniformTemplate.Rule.or i k)) →
  PEqualNP.UniformTemplate.rightTo 4 r rules = false ∧
  PEqualNP.UniformTemplate.threeCol 4 63 = false ∧
  ∀ m' ∈ ([62, 61, 59, 55, 47, 31] : List ℕ),
    PEqualNP.UniformTemplate.threeCol 4 m' = true ∧
    PEqualNP.UniformTemplate.answer 4 r m' rules = PEqualNP.UniformTemplate.answer 4 r 63 rules := by
  intro r ordered rules hwf hno
  have hdeg : ∀ m ∈ ([63, 62, 61, 59, 55, 47, 31] : List ℕ),
      ∀ u < 4, ∃ v < 4, PEqualNP.UniformTemplate.adj m u v = true := by
    intro m hm
    have h := PEqualNP.Outside.L_lib_25578_aux.deg_ge1_list m hm
    simp only [List.all_eq_true, List.any_eq_true, List.mem_range] at h
    exact h
  have hdeg63 := hdeg 63 (by simp)
  have hans : ∀ m' ∈ ([62, 61, 59, 55, 47, 31] : List ℕ),
      PEqualNP.UniformTemplate.answer 4 r m' rules = PEqualNP.UniformTemplate.answer 4 r 63 rules := by
    intro m' hm'
    exact PEqualNP.Outside.L_lib_25578_aux.answer_eq_of_deg r m' 63 ordered rules hwf hno
      (hdeg m' (List.mem_cons_of_mem 63 hm')) hdeg63
  have hrt : PEqualNP.UniformTemplate.rightTo 4 r rules = false := by
    by_contra h
    have htrue : PEqualNP.UniformTemplate.rightTo 4 r rules = true := Bool.eq_true_of_not_eq_false h
    simp only [PEqualNP.UniformTemplate.rightTo, List.all_eq_true, List.mem_range, beq_iff_eq] at htrue
    have h63 := htrue 3 (by decide) 63 (by decide)
    have h62 := htrue 3 (by decide) 62 (by decide)
    rw [PEqualNP.Outside.L_lib_25578_aux.threeCol_63] at h63
    rw [PEqualNP.Outside.L_lib_25578_aux.threeCol_m' 62 (by simp)] at h62
    have heq := hans 62 (by simp)
    rw [h62, h63] at heq
    exact Bool.noConfusion heq
  refine ⟨hrt, PEqualNP.Outside.L_lib_25578_aux.threeCol_63, ?_⟩
  intro m' hm'
  exact ⟨PEqualNP.Outside.L_lib_25578_aux.threeCol_m' m' hm', hans m' hm'⟩
