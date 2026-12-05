import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24611 : (
  ∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule), 1 ≤ n →
    (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∉ rules) →
    ∀ k : ℕ, rules.length * n ^ r ≤ k →
      PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0) =
        PEqualNP.UniformTemplate.iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)
  ) := by

  have hmask : ∀ (N : ℕ) (p : ℕ → Bool) (j : ℕ),
      (PEqualNP.UniformTemplate.maskOf N p).testBit j = (decide (j < N) && p j) := by
    intro N p j
    induction N with
    | zero => simp [PEqualNP.UniformTemplate.maskOf]
    | succ N ih =>
      have : PEqualNP.UniformTemplate.maskOf (N+1) p = if p N then PEqualNP.UniformTemplate.maskOf N p ||| (1 <<< N) else PEqualNP.UniformTemplate.maskOf N p := by
        simp only [PEqualNP.UniformTemplate.maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [this]
      split_ifs with h
      · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hj : j = N
        · subst hj; simp [h]
        · have : (N = j) = False := by simp [Ne.symm hj]
          by_cases hj2 : j < N
          · simp [hj2, show j < N + 1 by omega, Ne.symm hj]
          · simp [hj2, show ¬ j < N + 1 by omega, Ne.symm hj]
      · rw [ih]
        by_cases hj : j = N
        · subst hj; simp [h]
        · by_cases hj2 : j < N
          · simp [hj2, show j < N + 1 by omega]
          · simp [hj2, show ¬ j < N + 1 by omega]
  have hmaskLt : ∀ (N : ℕ) (p : ℕ → Bool), PEqualNP.UniformTemplate.maskOf N p < 2 ^ N := by
    intro N p
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [hmask]; simp; omega

  have hgetD : ∀ (l : List ℕ) (a i : ℕ), (l ++ [a]).getD i 0 =
      if i < l.length then l.getD i 0 else if i = l.length then a else 0 := by
    intro l a i
    split_ifs with h1 h2
    · rw [List.getD_append _ _ _ _ h1]
    · subst h2; simp
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      have : i - l.length ≠ 0 := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero this
      rw [ht]; simp

  intro n r m rules _hn hnot
  set N := n ^ r with hN
  set L := rules.length with hL
  let f := PEqualNP.UniformTemplate.round n r m rules

  let SLE : List ℕ → List ℕ → Prop := fun s t =>
    ∀ i j, (s.getD i 0).testBit j = true → (t.getD i 0).testBit j = true
  have hgetRel : ∀ s t, SLE s t → ∀ i j, (PEqualNP.UniformTemplate.getRel s i).testBit j = true → (PEqualNP.UniformTemplate.getRel t i).testBit j = true := by
    intro s t h i j; exact h (i-1) j

  have hevalMono : ∀ (prv prv' cur cur' : List ℕ) (rl : PEqualNP.UniformTemplate.Rule), rl ∈ rules → SLE prv prv' → SLE cur cur' →
      ∀ j, (PEqualNP.UniformTemplate.evalRule n r m prv cur rl).testBit j = true → (PEqualNP.UniformTemplate.evalRule n r m prv' cur' rl).testBit j = true := by
    intro prv prv' cur cur' rl hrl hp hc j
    cases rl with
    | E a b => exact id
    | eq a b => exact id
    | lt a b => exact id
    | and i k =>
      simp only [PEqualNP.UniformTemplate.evalRule, Nat.testBit_and, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨hgetRel _ _ hc i j h1, hgetRel _ _ hc k j h2⟩
    | or i k =>
      simp only [PEqualNP.UniformTemplate.evalRule, Nat.testBit_or, Bool.or_eq_true]
      rintro (h1 | h2)
      · exact Or.inl (hgetRel _ _ hc i j h1)
      · exact Or.inr (hgetRel _ _ hc k j h2)
    | not i => exact absurd hrl (hnot i)
    | ex a i =>
      simp only [PEqualNP.UniformTemplate.evalRule, hmask, Bool.and_eq_true, List.any_eq_true]
      rintro ⟨h1, v, hv, h2⟩
      exact ⟨h1, v, hv, hgetRel _ _ hc i _ h2⟩
    | prev i =>
      simp only [PEqualNP.UniformTemplate.evalRule]
      exact hgetRel _ _ hp i j
  have hevalLt : ∀ (prv cur : List ℕ) (rl : PEqualNP.UniformTemplate.Rule), (∀ i, prv.getD i 0 < 2 ^ N) → (∀ i, cur.getD i 0 < 2 ^ N) →
      PEqualNP.UniformTemplate.evalRule n r m prv cur rl < 2 ^ N := by
    intro prv cur rl hp hc
    have hg : ∀ l : List ℕ, (∀ i, l.getD i 0 < 2 ^ N) → ∀ i, PEqualNP.UniformTemplate.getRel l i < 2 ^ N := fun l h i => h (i-1)
    cases rl with
    | E a b => exact hmaskLt _ _
    | eq a b => exact hmaskLt _ _
    | lt a b => exact hmaskLt _ _
    | and i k => exact Nat.and_lt_two_pow _ (hg _ hc k)
    | or i k => exact Nat.or_lt_two_pow (hg _ hc i) (hg _ hc k)
    | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (hg _ hc i)
    | ex a i => exact hmaskLt _ _
    | prev i => exact hg _ hp i

  have hfoldMono : ∀ (prv prv' : List ℕ), SLE prv prv' → ∀ (rs : List PEqualNP.UniformTemplate.Rule), (∀ rl ∈ rs, rl ∈ rules) →
      ∀ cur cur', cur.length = cur'.length → SLE cur cur' →
      SLE (rs.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) cur)
          (rs.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv' cur rl]) cur') := by
    intro prv prv' hp rs
    induction rs with
    | nil => intro _ cur cur' _ h; exact h
    | cons rl rs ih =>
      intro hrs cur cur' hlen hc
      simp only [List.foldl_cons]
      apply ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
      · simp [hlen]
      · intro i j
        rw [hgetD, hgetD, ← hlen]
        split_ifs
        · exact hc i j
        · exact hevalMono _ _ _ _ rl (hrs rl List.mem_cons_self) hp hc j
        · exact id
  have hfoldLen : ∀ (prv : List ℕ) (rs : List PEqualNP.UniformTemplate.Rule) (cur : List ℕ),
      (rs.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) cur).length = cur.length + rs.length := by
    intro prv rs
    induction rs with
    | nil => intro cur; simp
    | cons rl rs ih => intro cur; simp only [List.foldl_cons]; rw [ih]; simp; omega
  have hfoldLt : ∀ (prv : List ℕ), (∀ i, prv.getD i 0 < 2 ^ N) → ∀ (rs : List PEqualNP.UniformTemplate.Rule) (cur : List ℕ),
      (∀ i, cur.getD i 0 < 2 ^ N) →
      ∀ i, (rs.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) cur).getD i 0 < 2 ^ N := by
    intro prv hp rs
    induction rs with
    | nil => intro cur h; exact h
    | cons rl rs ih =>
      intro cur hc
      simp only [List.foldl_cons]
      apply ih
      intro i
      rw [hgetD]
      split_ifs
      · exact hc i
      · exact hevalLt _ _ _ hp hc
      · exact Nat.two_pow_pos _
  have hfMono : ∀ s t, SLE s t → SLE (f s) (f t) := by
    intro s t h
    exact hfoldMono s t h rules (fun _ h => h) [] [] rfl (fun i j h => h)
  have hfLen : ∀ s, (f s).length = L := by
    intro s; show (rules.foldl _ []).length = _; rw [hfoldLen]; simp [hL]
  have hfLt : ∀ s, (∀ i, s.getD i 0 < 2 ^ N) → ∀ i, (f s).getD i 0 < 2 ^ N := by
    intro s hs
    exact hfoldLt s hs rules [] (fun i => by simp)

  have hiter : ∀ k s, PEqualNP.UniformTemplate.iter n r m rules k s = f^[k] s := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; simp only [PEqualNP.UniformTemplate.iter]; rw [ih, Function.iterate_succ_apply]
  set s0 : List ℕ := rules.map fun _ => 0 with hs0
  have hs0z : ∀ i, s0.getD i 0 = 0 := by
    intro i; simp [hs0, List.getD_eq_getElem?_getD]
  let sq : ℕ → List ℕ := fun k => f^[k] s0
  have hsq : ∀ k, sq (k+1) = f (sq k) := fun k => Function.iterate_succ_apply' f k s0
  have hchain : ∀ k, SLE (sq k) (sq (k+1)) := by
    intro k
    induction k with
    | zero =>
      intro i j h
      change (s0.getD i 0).testBit j = true at h
      rw [hs0z] at h; simp at h
    | succ k ih => rw [hsq (k+1), hsq k]; exact hfMono _ _ (by rw [← hsq k]; exact ih)
  have hsqLt : ∀ k i, (sq k).getD i 0 < 2 ^ N := by
    intro k
    induction k with
    | zero => intro i; show s0.getD i 0 < _; rw [hs0z]; exact Nat.two_pow_pos _
    | succ k ih => rw [hsq]; exact hfLt _ ih
  have hsqLen : ∀ k, (sq k).length = L := by
    intro k
    cases k with
    | zero => simp [sq, hs0, hL]
    | succ k => rw [hsq]; exact hfLen _
  let B : List ℕ → Finset (ℕ × ℕ) := fun s =>
    ((Finset.range L) ×ˢ (Finset.range N)).filter (fun p => (s.getD p.1 0).testBit p.2)
  have hBcard : ∀ s, (B s).card ≤ L * N := by
    intro s
    calc (B s).card ≤ ((Finset.range L) ×ˢ (Finset.range N)).card := Finset.card_filter_le _ _
      _ = L * N := by simp
  have hBsub : ∀ s t, SLE s t → B s ⊆ B t := by
    intro s t h p hp
    simp only [B, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, h _ _ hp.2⟩
  have hBinj : ∀ s t, s.length = L → t.length = L → (∀ i, s.getD i 0 < 2 ^ N) →
      (∀ i, t.getD i 0 < 2 ^ N) → B s = B t → s = t := by
    intro s t hsl htl hsb htb hB
    apply List.ext_getElem (by rw [hsl, htl])
    intro i h1 h2
    have e1 : s[i] = s.getD i 0 := by simp [List.getD_eq_getElem?_getD, h1]
    have e2 : t[i] = t.getD i 0 := by simp [List.getD_eq_getElem?_getD, h2]
    rw [e1, e2]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < N
    · have hm : ((i, j) ∈ B s) ↔ ((i, j) ∈ B t) := by rw [hB]
      simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm
      have hi : i < L := by omega
      have hij : i < L ∧ j < N := ⟨hi, hj⟩
      cases h3 : (s.getD i 0).testBit j <;> cases h4 : (t.getD i 0).testBit j
      · rfl
      · have := (hm.mpr ⟨hij, h4⟩).2; rw [h3] at this; exact absurd this (by decide)
      · have := (hm.mp ⟨hij, h3⟩).2; rw [h4] at this; exact absurd this (by decide)
      · rfl
    · have hp : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hsb i) hp),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (htb i) hp)]
  have hmain : ∀ k, (∃ j < k, sq j = sq (j+1)) ∨ k ≤ (B (sq k)).card := by
    intro k
    induction k with
    | zero => right; exact Nat.zero_le _
    | succ k ih =>
      rcases ih with ⟨j, hj, he⟩ | hc
      · left; exact ⟨j, by omega, he⟩
      · by_cases he : sq k = sq (k+1)
        · left; exact ⟨k, by omega, he⟩
        · right
          have hsub := hBsub _ _ (hchain k)
          have hne : B (sq k) ≠ B (sq (k+1)) := fun hB =>
            he (hBinj _ _ (hsqLen k) (hsqLen (k+1)) (hsqLt k) (hsqLt (k+1)) hB)
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          omega
  obtain ⟨j, hj, he⟩ : ∃ j < L * N + 1, sq j = sq (j+1) := by
    rcases hmain (L * N + 1) with h | h
    · exact h
    · have := hBcard (sq (L * N + 1)); omega
  have hstab : ∀ t, sq (j + t) = sq j := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [← Nat.add_assoc, hsq, ih, ← hsq, he]
  intro k hk
  rw [hiter, hiter]
  show sq k = sq (L * N)
  rw [show k = j + (k - j) by omega, hstab, show L * N = j + (L * N - j) by omega, hstab]
