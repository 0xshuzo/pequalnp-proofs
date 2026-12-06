import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25538_aux

open PEqualNP.UniformTemplate

private def bitLe (a b : ℕ) : Prop :=
  ∀ t : ℕ, Nat.testBit a t = true → Nat.testBit b t = true

private def bitBound (N a : ℕ) : Prop :=
  ∀ t : ℕ, N ≤ t → Nat.testBit a t = false

private def listLe (l1 l2 : List ℕ) : Prop :=
  l1.length = l2.length ∧ ∀ i : ℕ, bitLe (getRel l1 i) (getRel l2 i)

private def listBound (N : ℕ) (l : List ℕ) : Prop :=
  ∀ i : ℕ, bitBound N (getRel l i)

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
      (Nat.testBit acc t || (decide (t ∈ l) && p t)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    have hstep : Nat.testBit (if p x then acc ||| (1 <<< x) else acc) t =
        (Nat.testBit acc t || (decide (t = x) && p t)) := by
      by_cases hpx : p x = true
      · rw [if_pos hpx, Nat.testBit_or, testBit_one_shift]
        by_cases htx : t = x
        · subst htx; simp [hpx]
        · simp [htx]
      · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
        rw [if_neg hpx]
        by_cases htx : t = x
        · subst htx; simp [hpxf]
        · simp [htx]
    rw [hstep]
    cases Nat.testBit acc t <;> cases p t <;> by_cases htx : t = x <;> by_cases hxs : t ∈ xs <;> simp [htx, hxs]

private theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp [List.mem_range]

private theorem testBit_two_pow_sub_one (N t : ℕ) :
    Nat.testBit (2 ^ N - 1) t = decide (t < N) := by
  induction N generalizing t with
  | zero => simp
  | succ N ih =>
    cases t with
    | zero =>
      have h2 : 2 ^ (N + 1) - 1 = 2 * (2 ^ N - 1) + 1 := by
        have hp : 1 ≤ 2 ^ N := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [h2]
      simp [Nat.testBit_zero]
    | succ t =>
      have h2 : 2 ^ (N + 1) - 1 = 2 * (2 ^ N - 1) + 1 := by
        have hp : 1 ≤ 2 ^ N := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [h2, Nat.testBit_succ]
      have hdiv : (2 * (2 ^ N - 1) + 1) / 2 = 2 ^ N - 1 := by omega
      rw [hdiv, ih]
      simp

private theorem getRel_append_singleton (l : List ℕ) (x i : ℕ) :
    getRel (l ++ [x]) i = if i - 1 = l.length then x else getRel l i := by
  unfold getRel
  by_cases h : i - 1 < l.length
  · have hne : i - 1 ≠ l.length := by omega
    rw [if_neg hne]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · by_cases heq : i - 1 = l.length
    · rw [if_pos heq, heq]
      simp [List.getD_eq_getElem?_getD]
    · rw [if_neg heq]
      have hgt : l.length + 1 ≤ i - 1 := by omega
      have hgt1 : (l ++ [x]).length ≤ i - 1 := by simp; omega
      have hgt2 : l.length ≤ i - 1 := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt1, List.getElem?_eq_none hgt2]

private theorem evalRule_bitBound (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : listBound (n ^ r) prv) (hcur : listBound (n ^ r) cur)
    (hnot : ∀ i, rl ≠ Rule.not i) :
    bitBound (n ^ r) (evalRule n r m prv cur rl) := by
  cases rl with
  | E a b =>
    intro t ht; simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | eq a b =>
    intro t ht; simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | lt a b =>
    intro t ht; simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | and i k =>
    intro t ht; simp [evalRule, Nat.testBit_and, hcur i t ht, hcur k t ht]
  | or i k =>
    intro t ht; simp [evalRule, Nat.testBit_or, hcur i t ht, hcur k t ht]
  | not i =>
    exact absurd rfl (hnot i)
  | ex a i =>
    intro t ht; simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | prev i =>
    exact hprv i

private theorem evalRule_mono (n r m1 m2 : ℕ) (prv1 prv2 cur1 cur2 : List ℕ) (rl : Rule)
    (hadj : ∀ u v, adj m1 u v = true → adj m2 u v = true)
    (hprv : listLe prv1 prv2) (hcur : listLe cur1 cur2)
    (hnot : ∀ i, rl ≠ Rule.not i) :
    bitLe (evalRule n r m1 prv1 cur1 rl) (evalRule n r m2 prv2 cur2 rl) := by
  cases rl with
  | E a b =>
    intro t ht
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
    exact ⟨ht.1, hadj _ _ ht.2⟩
  | eq a b =>
    intro t ht; exact ht
  | lt a b =>
    intro t ht; exact ht
  | and i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at ht ⊢
    exact ⟨hcur.2 i t ht.1, hcur.2 k t ht.2⟩
  | or i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at ht ⊢
    rcases ht with h1 | h2
    · exact Or.inl (hcur.2 i t h1)
    · exact Or.inr (hcur.2 k t h2)
  | not i =>
    exact absurd rfl (hnot i)
  | ex a i =>
    intro t ht
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht ⊢
    rcases ht with ⟨htlt, v, hv, htb⟩
    exact ⟨htlt, v, hv, hcur.2 i _ htb⟩
  | prev i =>
    exact hprv.2 i

private theorem foldl_bound (n r m : ℕ) (prv : List ℕ) (rs : List Rule) (cur : List ℕ)
    (hprv : listBound (n ^ r) prv) (hcur : listBound (n ^ r) cur)
    (hnot : ∀ rl ∈ rs, ∀ i, rl ≠ Rule.not i) :
    listBound (n ^ r) (rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur) := by
  induction rs generalizing cur with
  | nil => exact hcur
  | cons rl rest ih =>
    simp only [List.foldl_cons]
    refine ih (cur ++ [evalRule n r m prv cur rl]) ?_ (fun x hx => hnot x (List.mem_cons_of_mem rl hx))
    intro i t ht
    rw [getRel_append_singleton]
    split_ifs
    · exact evalRule_bitBound n r m prv cur rl hprv hcur (hnot rl (List.mem_cons_self ..)) t ht
    · exact hcur i t ht

private theorem foldl_mono (n r m1 m2 : ℕ) (prv1 prv2 : List ℕ) (rs : List Rule) (cur1 cur2 : List ℕ)
    (hadj : ∀ u v, adj m1 u v = true → adj m2 u v = true)
    (hprv : listLe prv1 prv2) (hcur : listLe cur1 cur2)
    (hnot : ∀ rl ∈ rs, ∀ i, rl ≠ Rule.not i) :
    listLe (rs.foldl (fun c rl => c ++ [evalRule n r m1 prv1 c rl]) cur1)
           (rs.foldl (fun c rl => c ++ [evalRule n r m2 prv2 c rl]) cur2) := by
  induction rs generalizing cur1 cur2 with
  | nil => exact hcur
  | cons rl rest ih =>
    simp only [List.foldl_cons]
    refine ih _ _ ?_ (fun x hx => hnot x (List.mem_cons_of_mem rl hx))
    refine ⟨by simp [hcur.1], fun i t ht => ?_⟩
    rw [getRel_append_singleton] at ht
    rw [getRel_append_singleton, ← hcur.1]
    split_ifs at ht ⊢
    · exact evalRule_mono n r m1 m2 prv1 prv2 cur1 cur2 rl hadj hprv hcur (hnot rl (List.mem_cons_self ..)) t ht
    · exact hcur.2 i t ht

private theorem round_bound (n r m : ℕ) (rules : List Rule) (prv : List ℕ)
    (hprv : listBound (n ^ r) prv) (hnot : ∀ i, Rule.not i ∉ rules) :
    listBound (n ^ r) (UniformTemplate.round n r m rules prv) := by
  unfold UniformTemplate.round
  refine foldl_bound n r m prv rules [] hprv ?_ ?_
  · intro i t _; simp [getRel]
  · intro rl hrl i heq; subst heq; exact hnot i hrl

private theorem round_mono (n r m1 m2 : ℕ) (rules : List Rule) (prv1 prv2 : List ℕ)
    (hadj : ∀ u v, adj m1 u v = true → adj m2 u v = true)
    (hprv : listLe prv1 prv2) (hnot : ∀ i, Rule.not i ∉ rules) :
    listLe (UniformTemplate.round n r m1 rules prv1) (UniformTemplate.round n r m2 rules prv2) := by
  unfold UniformTemplate.round
  refine foldl_mono n r m1 m2 prv1 prv2 rules [] [] hadj hprv ⟨rfl, fun i t ht => ht⟩ ?_
  intro rl hrl i heq; subst heq; exact hnot i hrl

private theorem iter_bound (n r m : ℕ) (rules : List Rule) (k : ℕ) (s : List ℕ)
    (hs : listBound (n ^ r) s) (hnot : ∀ i, Rule.not i ∉ rules) :
    listBound (n ^ r) (iter n r m rules k s) := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => exact ih _ (round_bound n r m rules s hs hnot)

private theorem iter_mono (n r m1 m2 : ℕ) (rules : List Rule) (k : ℕ) (s1 s2 : List ℕ)
    (hadj : ∀ u v, adj m1 u v = true → adj m2 u v = true)
    (hs : listLe s1 s2) (hnot : ∀ i, Rule.not i ∉ rules) :
    listLe (iter n r m1 rules k s1) (iter n r m2 rules k s2) := by
  induction k generalizing s1 s2 with
  | zero => exact hs
  | succ k ih => exact ih _ _ (round_mono n r m1 m2 rules s1 s2 hadj hs hnot)

private theorem listBound_map_zero (N : ℕ) (rules : List Rule) :
    listBound N (rules.map fun _ => 0) := by
  intro i t _
  unfold getRel
  by_cases h : i - 1 < (rules.map fun _ => 0).length
  · rw [List.getD_eq_getElem _ _ h]; simp
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; simp

private theorem answer_mono_zero (n r m : ℕ) (rules : List Rule)
    (hnot : ∀ i, Rule.not i ∉ rules)
    (h0 : answer n r 0 rules = true) :
    answer n r m rules = true := by
  unfold answer at h0 ⊢
  simp only [beq_iff_eq] at h0 ⊢
  have hadj : ∀ u v, adj 0 u v = true → adj m u v = true := by
    intro u v h; simp [adj] at h
  have hle := iter_mono n r 0 m rules (rules.length * n ^ r) (rules.map fun _ => 0) (rules.map fun _ => 0)
    hadj ⟨rfl, fun i t ht => ht⟩ hnot
  have hbd := iter_bound n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)
    (listBound_map_zero (n ^ r) rules) hnot
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_two_pow_sub_one]
  by_cases ht : t < n ^ r
  · simp only [decide_eq_true ht]
    apply hle.2 rules.length t
    rw [h0, testBit_two_pow_sub_one]
    exact decide_eq_true ht
  · simp only [decide_eq_false ht]
    exact hbd rules.length t (Nat.le_of_not_lt ht)

private theorem threeCol_4_0 : threeCol 4 0 = true := by decide

private theorem threeCol_4_63 : threeCol 4 63 = false := by decide

end PEqualNP.Outside.L_lib_25538_aux

theorem PEqualNP.Outside.L_lib_25538 : ∀ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true →
  (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∉ rules) →
  (PEqualNP.UniformTemplate.answer 4 r 0 rules = true → PEqualNP.UniformTemplate.answer 4 r 63 rules = true) ∧
  PEqualNP.UniformTemplate.rightTo 4 r rules = false := by
  intro r rules _ hnot
  have hmono : PEqualNP.UniformTemplate.answer 4 r 0 rules = true →
      PEqualNP.UniformTemplate.answer 4 r 63 rules = true :=
    PEqualNP.Outside.L_lib_25538_aux.answer_mono_zero 4 r 63 rules hnot
  refine ⟨hmono, ?_⟩
  rw [Bool.eq_false_iff]
  intro hR
  unfold PEqualNP.UniformTemplate.rightTo at hR
  rw [List.all_eq_true] at hR
  have h4 := hR 3 (by decide)
  dsimp only at h4
  rw [List.all_eq_true] at h4
  have hm0 := h4 0 (by decide)
  have hm63 := h4 63 (by decide)
  simp only [beq_iff_eq] at hm0 hm63
  rw [PEqualNP.Outside.L_lib_25538_aux.threeCol_4_0] at hm0
  rw [PEqualNP.Outside.L_lib_25538_aux.threeCol_4_63] at hm63
  have h63 := hmono hm0
  rw [hm63] at h63
  exact Bool.false_ne_true h63
