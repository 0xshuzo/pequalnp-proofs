import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24973

open PEqualNP.UniformTemplate

lemma dig_lt {N : ℕ} (hN : 0 < N) (x c : ℕ) : dig N x c < N := Nat.mod_lt _ hN

lemma dig_one (N x : ℕ) : dig N x 1 = x % N := by simp [dig]

lemma dig_succ (N x c : ℕ) (hc : 1 ≤ c) : dig N x (c + 1) = dig N (x / N) c := by
  unfold dig
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

lemma dig_split {N : ℕ} (hN : 0 < N) (a c low Y : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hlow : low < N ^ (a - 1)) :
    dig N (low + N ^ (a - 1) * Y) c =
      if c = a then Y % N else if c < a then (low / N ^ (c - 1)) % N
      else ((Y / N) / N ^ (c - a - 1)) % N := by
  have hP : 0 < N ^ (a - 1) := pow_pos hN _
  unfold dig
  split_ifs with h1 h2
  · subst h1
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlow, zero_add]
  · have hQ : 0 < N ^ (c - 1) := pow_pos hN _
    have e : N ^ (a - 1) = N ^ (c - 1) * (N * N ^ (a - c - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [e, mul_assoc, Nat.add_mul_div_left _ _ hQ, mul_assoc, Nat.add_mul_mod_self_left]
  · have e : N ^ (c - 1) = N ^ (a - 1) * (N * N ^ (c - a - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlow, zero_add,
      ← Nat.div_div_eq_div_mul]

lemma decomp {N : ℕ} (s a : ℕ) :
    s = s % N ^ (a - 1) + N ^ (a - 1) * (dig N s a + N * (s / (N ^ (a - 1) * N))) := by
  unfold dig
  rw [← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]

lemma setDig_eq (N s a v : ℕ) :
    setDig N s a v = s % N ^ (a - 1) + N ^ (a - 1) * (v + N * (s / (N ^ (a - 1) * N))) := by
  have hs := decomp (N := N) s a
  unfold setDig
  generalize s % N ^ (a - 1) = low at hs ⊢
  generalize dig N s a = d at hs ⊢
  generalize s / (N ^ (a - 1) * N) = h at hs ⊢
  generalize N ^ (a - 1) = P at hs ⊢
  have e1 : P * (d + N * h) = d * P + P * (N * h) := by ring
  have e2 : P * (v + N * h) = v * P + P * (N * h) := by ring
  rw [e1] at hs; rw [e2]
  generalize d * P = A at hs ⊢
  generalize P * (N * h) = B at hs ⊢
  omega

lemma dig_setDig {N : ℕ} (hN : 0 < N) (s a v c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hv : v < N) :
    dig N (setDig N s a v) c = if c = a then v else dig N s c := by
  have hP : 0 < N ^ (a - 1) := pow_pos hN _
  have hlow : s % N ^ (a - 1) < N ^ (a - 1) := Nat.mod_lt _ hP
  have hs := decomp (N := N) s a
  rw [setDig_eq, dig_split hN a c _ _ ha hc hlow]
  conv => rhs; rw [hs, dig_split hN a c _ _ ha hc hlow]
  have hd : dig N s a < N := dig_lt hN s a
  split_ifs with h1 h2
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hv
  · rfl
  · rw [Nat.add_mul_div_left _ _ hN, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hv,
      Nat.div_eq_of_lt hd]

lemma setDig_lt {N : ℕ} (hN : 0 < N) (r s a v : ℕ) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < N)
    (hs : s < N ^ r) : setDig N s a v < N ^ r := by
  have hP : 0 < N ^ (a - 1) := pow_pos hN _
  have hlow : s % N ^ (a - 1) < N ^ (a - 1) := Nat.mod_lt _ hP
  rw [setDig_eq]
  have ePN : N ^ (a - 1) * N = N ^ a := by rw [← pow_succ]; congr 1; omega
  have eR : N ^ r = N ^ a * N ^ (r - a) := by rw [← pow_add]; congr 1; omega
  have hh : s / (N ^ (a - 1) * N) < N ^ (r - a) := by
    rw [ePN, Nat.div_lt_iff_lt_mul (pow_pos hN _), mul_comm, ← eR]; exact hs
  generalize s / (N ^ (a - 1) * N) = h at hh ⊢
  calc s % N ^ (a - 1) + N ^ (a - 1) * (v + N * h)
      < N ^ (a - 1) + N ^ (a - 1) * (v + N * h) := by omega
    _ = N ^ (a - 1) * (v + 1 + N * h) := by ring
    _ ≤ N ^ (a - 1) * (N + N * h) := Nat.mul_le_mul_left _ (by omega)
    _ = (N ^ (a - 1) * N) * (h + 1) := by ring
    _ ≤ (N ^ (a - 1) * N) * N ^ (r - a) := Nat.mul_le_mul_left _ (by omega)
    _ = N ^ r := by rw [ePN, eR]

lemma ext_dig {N : ℕ} (hN : 0 < N) : ∀ (r s s' : ℕ), s < N ^ r → s' < N ^ r →
    (∀ c, 1 ≤ c → c ≤ r → dig N s c = dig N s' c) → s = s' := by
  intro r
  induction r with
  | zero => intro s s' hs hs' _; simp at hs hs'; omega
  | succ r ih =>
    intro s s' hs hs' h
    have h1 := h 1 le_rfl (by omega)
    rw [dig_one, dig_one] at h1
    have h2 : s / N = s' / N := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul hN, ← pow_succ]; exact hs
      · rw [Nat.div_lt_iff_lt_mul hN, ← pow_succ]; exact hs'
      · intro c hc hcr
        have := h (c + 1) (by omega) (by omega)
        rwa [dig_succ _ _ _ hc, dig_succ _ _ _ hc] at this
    rw [← Nat.mod_add_div s N, ← Nat.mod_add_div s' N, h1, h2]

lemma dig_top {N : ℕ} (hN : 0 < N) : ∀ (c r : ℕ), 1 ≤ c → c ≤ r → dig N (N ^ r - 1) c = N - 1 := by
  intro c
  induction c with
  | zero => intro r h; omega
  | succ c ih =>
    intro r hc hcr
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hp : 0 < N ^ r := pow_pos hN _
    have e : N ^ (r + 1) - 1 = (N - 1) + N * (N ^ r - 1) := by
      rw [pow_succ, Nat.mul_sub, mul_one, mul_comm]
      have : N ≤ N * N ^ r := Nat.le_mul_of_pos_right _ hp
      omega
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0
      rw [dig_one, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [dig_succ _ _ _ hpos, e, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (by omega), zero_add]
      exact ih r hpos (by omega)

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (s : ℕ) :
    (maskOf N p).testBit s = (decide (s < N) && p s) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with h
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      rcases lt_trichotomy s N with h1 | h1 | h1
      · simp [h1, show s < N + 1 by omega, show N ≠ s by omega]
      · subst h1; simp [h]
      · simp [show ¬ s < N by omega, show ¬ s < N + 1 by omega, show N ≠ s by omega]
    · rw [ih]
      rcases lt_trichotomy s N with h1 | h1 | h1
      · simp [h1, show s < N + 1 by omega]
      · subst h1; simp [h]
      · simp [show ¬ s < N by omega, show ¬ s < N + 1 by omega]

def VarsOk (r : ℕ) : Rule → Prop
  | .E a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
  | .eq a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
  | .lt _ _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True

lemma wfAux_vars (r d : ℕ) : ∀ (rules : List Rule) (j : ℕ),
    wfAux r d false j rules = true → ∀ rl ∈ rules, VarsOk r rl := by
  intro rules
  induction rules with
  | nil => intro j _ rl h; simp at h
  | cons x rest ih =>
    intro j h rl hrl
    simp only [wfAux, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hrl with rfl | hm
    · cases rl <;> simp [VarsOk] at h1 ⊢ <;> omega
    · exact ih _ h2 rl hm

lemma getRel_snoc (L : List ℕ) (x i : ℕ) :
    getRel (L ++ [x]) i =
      if i - 1 < L.length then getRel L i else if i - 1 = L.length then x else 0 := by
  unfold getRel
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega), h2, Nat.sub_self]; simp
  · rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_eq_none (by simp; omega)]; simp

lemma getRel_zeros (rules : List Rule) (i : ℕ) : getRel (rules.map fun _ => 0) i = 0 := by
  unfold getRel
  simp [List.getD_eq_getElem?_getD]

def Bdd (M x : ℕ) : Prop := ∀ i, M ≤ i → x.testBit i = false

def BddL (M : ℕ) (L : List ℕ) : Prop := ∀ i, Bdd M (getRel L i)

def Agree (R : ℕ → ℕ → Prop) (L L' : List ℕ) : Prop :=
  L.length = L'.length ∧ ∀ i s t, R s t → (getRel L i).testBit s = (getRel L' i).testBit t

structure Good (N r m m' : ℕ) (R : ℕ → ℕ → Prop) : Prop where
  lt : ∀ s t, R s t → s < N ^ r ∧ t < N ^ r
  loc : ∀ s t, R s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (dig N s a = dig N s b ↔ dig N t a = dig N t b) ∧
        adj m (dig N s a) (dig N s b) = adj m' (dig N t a) (dig N t b)
  forth : ∀ s t, R s t → ∀ a v, 1 ≤ a → a ≤ r → v < N →
      ∃ w, w < N ∧ R (setDig N s a v) (setDig N t a w)
  back : ∀ s t, R s t → ∀ a w, 1 ≤ a → a ≤ r → w < N →
      ∃ v, v < N ∧ R (setDig N s a v) (setDig N t a w)

lemma eval_agree {N r m m' : ℕ} {R : ℕ → ℕ → Prop} (hG : Good N r m m' R)
    {prv prv' cur cur' : List ℕ} (hp : Agree R prv prv') (hc : Agree R cur cur')
    (rl : Rule) (hv : VarsOk r rl) (s t : ℕ) (hst : R s t) :
    (evalRule N r m prv cur rl).testBit s = (evalRule N r m' prv' cur' rl).testBit t := by
  obtain ⟨hs, ht⟩ := hG.lt s t hst
  cases rl with
  | E a b =>
    obtain ⟨h1, h2, h3, h4⟩ := hv
    simp only [evalRule, testBit_maskOf, hs, ht, decide_true, Bool.true_and]
    exact (hG.loc s t hst a b h1 h2 h3 h4).2
  | eq a b =>
    obtain ⟨h1, h2, h3, h4⟩ := hv
    simp only [evalRule, testBit_maskOf, hs, ht, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact (hG.loc s t hst a b h1 h2 h3 h4).1
  | lt a b => exact hv.elim
  | and i k =>
    simp only [evalRule, Nat.testBit_and]
    rw [hc.2 i s t hst, hc.2 k s t hst]
  | or i k =>
    simp only [evalRule, Nat.testBit_or]
    rw [hc.2 i s t hst, hc.2 k s t hst]
  | not i =>
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hs, ht, decide_true]
    rw [hc.2 i s t hst]
  | ex a i =>
    obtain ⟨h1, h2⟩ := hv
    simp only [evalRule, testBit_maskOf, hs, ht, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      rw [List.mem_range] at hv
      obtain ⟨w, hw, hR⟩ := hG.forth s t hst a v h1 h2 hv
      exact ⟨w, List.mem_range.mpr hw, by rw [← hc.2 i _ _ hR]; exact hb⟩
    · rintro ⟨w, hw, hb⟩
      rw [List.mem_range] at hw
      obtain ⟨v, hv, hR⟩ := hG.back s t hst a w h1 h2 hw
      exact ⟨v, List.mem_range.mpr hv, by rw [hc.2 i _ _ hR]; exact hb⟩
  | prev i =>
    simp only [evalRule]
    exact hp.2 i s t hst

lemma eval_bdd {N r m : ℕ} {prv cur : List ℕ} (hp : BddL (N ^ r) prv) (hc : BddL (N ^ r) cur)
    (rl : Rule) : Bdd (N ^ r) (evalRule N r m prv cur rl) := by
  intro j hj
  cases rl with
  | E a b => simp [evalRule, testBit_maskOf, show ¬ j < N ^ r by omega]
  | eq a b => simp [evalRule, testBit_maskOf, show ¬ j < N ^ r by omega]
  | lt a b => simp [evalRule, testBit_maskOf, show ¬ j < N ^ r by omega]
  | and i k => simp only [evalRule, Nat.testBit_and, hc i j hj, Bool.false_and]
  | or i k => simp only [evalRule, Nat.testBit_or, hc i j hj, hc k j hj, Bool.false_or]
  | not i =>
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hc i j hj]
    simp; omega
  | ex a i => simp [evalRule, testBit_maskOf, show ¬ j < N ^ r by omega]
  | prev i => exact hp i j hj

lemma foldl_agree {N r m m' : ℕ} {R : ℕ → ℕ → Prop} (hG : Good N r m m' R) {prv prv' : List ℕ}
    (hp : Agree R prv prv') : ∀ (rules : List Rule), (∀ rl ∈ rules, VarsOk r rl) →
    ∀ cur cur', Agree R cur cur' →
      Agree R (rules.foldl (fun cur rl => cur ++ [evalRule N r m prv cur rl]) cur)
        (rules.foldl (fun cur rl => cur ++ [evalRule N r m' prv' cur rl]) cur') := by
  intro rules
  induction rules with
  | nil => intro _ cur cur' h; exact h
  | cons x rest ih =>
    intro hv cur cur' h
    simp only [List.foldl_cons]
    apply ih (fun rl hrl => hv rl (List.mem_cons_of_mem _ hrl))
    refine ⟨by simp [h.1], fun i s t hst => ?_⟩
    rw [getRel_snoc, getRel_snoc, h.1]
    split_ifs
    · exact h.2 i s t hst
    · exact eval_agree hG hp h x (hv x (List.mem_cons_self ..)) s t hst
    · simp

lemma foldl_bdd {N r m : ℕ} {prv : List ℕ} (hp : BddL (N ^ r) prv) : ∀ (rules : List Rule),
    ∀ cur, BddL (N ^ r) cur →
      BddL (N ^ r) (rules.foldl (fun cur rl => cur ++ [evalRule N r m prv cur rl]) cur) := by
  intro rules
  induction rules with
  | nil => intro cur h; exact h
  | cons x rest ih =>
    intro cur h
    simp only [List.foldl_cons]
    apply ih
    intro i
    rw [getRel_snoc]
    split_ifs
    · exact h i
    · exact eval_bdd hp h x
    · intro j _; simp

lemma iter_agree {N r m m' : ℕ} {R : ℕ → ℕ → Prop} (hG : Good N r m m' R) (rules : List Rule)
    (hv : ∀ rl ∈ rules, VarsOk r rl) : ∀ (k : ℕ) (prv prv' : List ℕ), Agree R prv prv' →
      Agree R (iter N r m rules k prv) (iter N r m' rules k prv') := by
  intro k
  induction k with
  | zero => intro prv prv' h; exact h
  | succ k ih =>
    intro prv prv' h
    apply ih
    exact foldl_agree hG h rules hv [] [] ⟨rfl, fun i s t _ => by simp [getRel]⟩

lemma iter_bdd {N r m : ℕ} (rules : List Rule) : ∀ (k : ℕ) (prv : List ℕ), BddL (N ^ r) prv →
    BddL (N ^ r) (iter N r m rules k prv) := by
  intro k
  induction k with
  | zero => intro prv h; exact h
  | succ k ih =>
    intro prv h
    apply ih
    exact foldl_bdd h rules [] (fun i j _ => by simp [getRel])

lemma full_iff {M x : ℕ} (hx : Bdd M x) : x = 2 ^ M - 1 ↔ ∀ s, s < M → x.testBit s = true := by
  constructor
  · rintro rfl s hs; simp [Nat.testBit_two_pow_sub_one, hs]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < M
    · simp [hi, h i hi]
    · simp [hi, hx i (by omega)]

lemma answer_eq {N r m m' : ℕ} {rules : List Rule} {R : ℕ → ℕ → Prop} (hG : Good N r m m' R)
    (hv : ∀ rl ∈ rules, VarsOk r rl) (tot : ∀ s, s < N ^ r → ∃ t, R s t)
    (tot' : ∀ t, t < N ^ r → ∃ s, R s t) :
    answer N r m rules = answer N r m' rules := by
  unfold answer
  have hA := iter_agree hG rules hv (rules.length * N ^ r) _ _
    (⟨rfl, fun i s t _ => by rw [getRel_zeros]; simp⟩ : Agree R (rules.map fun _ => 0) (rules.map fun _ => 0))
  have hB := iter_bdd (N := N) (r := r) (m := m) rules (rules.length * N ^ r) (rules.map fun _ => 0)
    (fun i j _ => by rw [getRel_zeros]; simp)
  have hB' := iter_bdd (N := N) (r := r) (m := m') rules (rules.length * N ^ r) (rules.map fun _ => 0)
    (fun i j _ => by rw [getRel_zeros]; simp)
  dsimp only
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, full_iff (hB _), full_iff (hB' _)]
  constructor
  · intro h t ht
    obtain ⟨s, hst⟩ := tot' t ht
    rw [← hA.2 _ s t hst]; exact h s (hG.lt s t hst).1
  · intro h s hs
    obtain ⟨t, hst⟩ := tot s hs
    rw [hA.2 _ s t hst]; exact h t (hG.lt s t hst).2

lemma adj_new {n m u v : ℕ} (hm : m < 2 ^ (n * (n - 1) / 2)) (h : n ≤ u ∨ n ≤ v) :
    adj m u v = false := by
  unfold adj pairIdx
  dsimp only
  by_cases huv : u = v
  · simp [huv]
  · have e : (u != v) = true := by simp [huv]
    rw [e, Bool.true_and]
    apply Nat.testBit_eq_false_of_lt
    have hhi : n ≤ max u v := by omega
    have : n * (n - 1) / 2 ≤ max u v * (max u v - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hhi (by omega))
    calc m < 2 ^ (n * (n - 1) / 2) := hm
      _ ≤ 2 ^ (max u v * (max u v - 1) / 2 + min u v) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

def Rel (N r n n' : ℕ) (Z : ℕ → ℕ → Prop) (s t : ℕ) : Prop :=
  s < N ^ r ∧ t < N ^ r ∧
  (∀ c, 1 ≤ c → c ≤ r → (dig N s c < n ↔ dig N t c < n')) ∧
  (∀ c d, 1 ≤ c → c ≤ r → 1 ≤ d → d ≤ r → (dig N s c = dig N s d ↔ dig N t c = dig N t d)) ∧
  ∃ s0 t0, Z s0 t0 ∧ ∀ c, 1 ≤ c → c ≤ r → dig N s c < n →
    dig n s0 c = dig N s c ∧ dig n' t0 c = dig N t c

lemma rel_swap {N r n n' : ℕ} {Z : ℕ → ℕ → Prop} {s t : ℕ} (h : Rel N r n n' Z s t) :
    Rel N r n' n (fun x y => Z y x) t s := by
  obtain ⟨hs, ht, hp, he, s0, t0, hz, ha⟩ := h
  refine ⟨ht, hs, fun c h1 h2 => (hp c h1 h2).symm,
    fun c d h1 h2 h3 h4 => (he c d h1 h2 h3 h4).symm, t0, s0, hz, ?_⟩
  intro c h1 h2 hc
  have := ha c h1 h2 ((hp c h1 h2).mpr hc)
  exact ⟨this.2, this.1⟩

lemma rel_forth {N r n n' : ℕ} {Z : ℕ → ℕ → Prop} (hN : 0 < N) (hn : 0 < n) (hn' : 0 < n')
    (hb : n' + r ≤ N)
    (hZeq : ∀ s t, Z s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (dig n s a = dig n s b ↔ dig n' t a = dig n' t b))
    (hZf : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n →
      ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    {s t : ℕ} (hst : Rel N r n n' Z s t) {a v : ℕ} (ha : 1 ≤ a) (har : a ≤ r) (hv : v < N) :
    ∃ w, w < N ∧ Rel N r n n' Z (setDig N s a v) (setDig N t a w) := by
  obtain ⟨hs, ht, hp, he, s0, t0, hz, hanc⟩ := hst
  by_cases hvn : v < n
  · obtain ⟨w, hw, hz'⟩ := hZf s0 t0 hz a v ha har hvn
    have hwN : w < N := by omega
    refine ⟨w, hwN, setDig_lt hN r s a v ha har hv hs, setDig_lt hN r t a w ha har hwN ht,
      ?_, ?_, _, _, hz', ?_⟩
    · intro c h1 h2
      rw [dig_setDig hN s a v c ha h1 hv, dig_setDig hN t a w c ha h1 hwN]
      split_ifs
      · simp [hvn, hw]
      · exact hp c h1 h2
    · have key : ∀ d, 1 ≤ d → d ≤ r → d ≠ a → (v = dig N s d ↔ w = dig N t d) := by
        intro d h3 h4 hda
        by_cases hd : dig N s d < n
        · obtain ⟨e1, e2⟩ := hanc d h3 h4 hd
          have := hZeq _ _ hz' a d ha har h3 h4
          have q1 : dig n (setDig n s0 a v) a = v := by
            rw [dig_setDig hn s0 a v a ha ha hvn, if_pos rfl]
          have q2 : dig n (setDig n s0 a v) d = dig n s0 d := by
            rw [dig_setDig hn s0 a v d ha h3 hvn, if_neg hda]
          have q3 : dig n' (setDig n' t0 a w) a = w := by
            rw [dig_setDig hn' t0 a w a ha ha hw, if_pos rfl]
          have q4 : dig n' (setDig n' t0 a w) d = dig n' t0 d := by
            rw [dig_setDig hn' t0 a w d ha h3 hw, if_neg hda]
          rw [q1, q2, q3, q4, e1, e2] at this
          exact this
        · have hd' : ¬ dig N t d < n' := fun h => hd ((hp d h3 h4).mpr h)
          constructor <;> intro h <;> omega
      intro c d h1 h2 h3 h4
      rw [dig_setDig hN s a v c ha h1 hv, dig_setDig hN t a w c ha h1 hwN,
        dig_setDig hN s a v d ha h3 hv, dig_setDig hN t a w d ha h3 hwN]
      split_ifs with hc hd hd
      · simp
      · exact key d h3 h4 hd
      · exact eq_comm.trans ((key c h1 h2 hc).trans eq_comm)
      · exact he c d h1 h2 h3 h4
    · intro c h1 h2 hc
      rw [dig_setDig hN s a v c ha h1 hv] at hc
      rw [dig_setDig hN s a v c ha h1 hv, dig_setDig hN t a w c ha h1 hwN,
        dig_setDig hn s0 a v c ha h1 hvn, dig_setDig hn' t0 a w c ha h1 hw]
      split_ifs with hca
      · exact ⟨rfl, rfl⟩
      · rw [if_neg hca] at hc; exact hanc c h1 h2 hc
  · push_neg at hvn
    have hchoose : ∃ w, w < N ∧ n' ≤ w ∧
        (∀ d, 1 ≤ d → d ≤ r → d ≠ a → (v = dig N s d ↔ w = dig N t d)) := by
      by_cases hex : ∃ d0, 1 ≤ d0 ∧ d0 ≤ r ∧ d0 ≠ a ∧ dig N s d0 = v
      · obtain ⟨d0, h1, h2, h3, h4⟩ := hex
        refine ⟨dig N t d0, dig_lt hN _ _, ?_, ?_⟩
        · by_contra hlt
          push_neg at hlt
          have := (hp d0 h1 h2).mpr hlt
          omega
        · intro d h5 h6 _
          rw [← h4]
          exact he d0 d h1 h2 h5 h6
      · push_neg at hex
        obtain ⟨w, hw1, hw2⟩ : ∃ w ∈ Finset.Ico n' N,
            w ∉ ((Finset.Icc 1 r).erase a).image (fun d => dig N t d) := by
          apply Finset.exists_mem_notMem_of_card_lt_card
          calc (((Finset.Icc 1 r).erase a).image (fun d => dig N t d)).card
              ≤ ((Finset.Icc 1 r).erase a).card := Finset.card_image_le
            _ = r - 1 := by
                rw [Finset.card_erase_of_mem (by simp; omega)]; simp
            _ < (Finset.Ico n' N).card := by simp; omega
        rw [Finset.mem_Ico] at hw1
        have hw2' : ∀ d, 1 ≤ d → d ≤ r → d ≠ a → dig N t d ≠ w := fun d h1 h2 h3 hd =>
          hw2 (Finset.mem_image.mpr ⟨d, by simp [h1, h2, h3], hd⟩)
        refine ⟨w, hw1.2, hw1.1, ?_⟩
        intro d h1 h2 h3
        constructor
        · intro h; exact absurd h.symm (hex d h1 h2 h3)
        · intro h; exact absurd h.symm (hw2' d h1 h2 h3)
    obtain ⟨w, hwN, hwn', key⟩ := hchoose
    refine ⟨w, hwN, setDig_lt hN r s a v ha har hv hs, setDig_lt hN r t a w ha har hwN ht,
      ?_, ?_, s0, t0, hz, ?_⟩
    · intro c h1 h2
      rw [dig_setDig hN s a v c ha h1 hv, dig_setDig hN t a w c ha h1 hwN]
      split_ifs
      · constructor <;> intro h <;> omega
      · exact hp c h1 h2
    · intro c d h1 h2 h3 h4
      rw [dig_setDig hN s a v c ha h1 hv, dig_setDig hN t a w c ha h1 hwN,
        dig_setDig hN s a v d ha h3 hv, dig_setDig hN t a w d ha h3 hwN]
      split_ifs with hc hd hd
      · simp
      · exact key d h3 h4 hd
      · exact eq_comm.trans ((key c h1 h2 hc).trans eq_comm)
      · exact he c d h1 h2 h3 h4
    · intro c h1 h2 hc
      rw [dig_setDig hN s a v c ha h1 hv] at hc
      rw [dig_setDig hN s a v c ha h1 hv, dig_setDig hN t a w c ha h1 hwN]
      split_ifs with hca
      · rw [if_pos hca] at hc; omega
      · rw [if_neg hca] at hc; exact hanc c h1 h2 hc

lemma rel_good {N r n n' m m' : ℕ} {Z : ℕ → ℕ → Prop} (hN : 0 < N) (hn : 0 < n) (hn' : 0 < n')
    (ha : n + r ≤ N) (hb : n' + r ≤ N) (hm : m < 2 ^ (n * (n - 1) / 2))
    (hm' : m' < 2 ^ (n' * (n' - 1) / 2))
    (hZloc : ∀ s t, Z s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((dig n s a = dig n s b ↔ dig n' t a = dig n' t b) ∧
        adj m (dig n s a) (dig n s b) = adj m' (dig n' t a) (dig n' t b)))
    (hZf : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n →
      ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    (hZb : ∀ s t, Z s t → ∀ a w, 1 ≤ a → a ≤ r → w < n' →
      ∃ v, v < n ∧ Z (setDig n s a v) (setDig n' t a w)) :
    Good N r m m' (Rel N r n n' Z) where
  lt := fun s t h => ⟨h.1, h.2.1⟩
  loc := by
    intro s t hst a b h1 h2 h3 h4
    obtain ⟨hs, ht, hp, he, s0, t0, hz, hanc⟩ := hst
    refine ⟨he a b h1 h2 h3 h4, ?_⟩
    by_cases hsa : dig N s a < n
    · by_cases hsb : dig N s b < n
      · obtain ⟨e1, e2⟩ := hanc a h1 h2 hsa
        obtain ⟨e3, e4⟩ := hanc b h3 h4 hsb
        rw [← e1, ← e2, ← e3, ← e4]
        exact (hZloc s0 t0 hz a b h1 h2 h3 h4).2
      · have htb : ¬ dig N t b < n' := fun h => hsb ((hp b h3 h4).mpr h)
        rw [adj_new hm (Or.inr (by omega)), adj_new hm' (Or.inr (by omega))]
    · have hta : ¬ dig N t a < n' := fun h => hsa ((hp a h1 h2).mpr h)
      rw [adj_new hm (Or.inl (by omega)), adj_new hm' (Or.inl (by omega))]
  forth := fun s t hst a v h1 h2 hv =>
    rel_forth hN hn hn' hb (fun s t h a b h1 h2 h3 h4 => (hZloc s t h a b h1 h2 h3 h4).1) hZf
      hst h1 h2 hv
  back := by
    intro s t hst a w h1 h2 hw
    obtain ⟨v, hv, h⟩ := rel_forth (Z := fun x y => Z y x) hN hn' hn ha
      (fun s t h a b h1 h2 h3 h4 => (hZloc t s h a b h1 h2 h3 h4).1.symm)
      (fun s t h a v h1 h2 hv => hZb t s h a v h1 h2 hv) (rel_swap hst) h1 h2 hw
    exact ⟨v, hv, rel_swap h⟩

lemma total {N r : ℕ} (hN : 0 < N) {R : ℕ → ℕ → Prop} (h0 : R (N ^ r - 1) (N ^ r - 1))
    (hf : ∀ s t, R s t → ∀ a v, 1 ≤ a → a ≤ r → v < N →
      ∃ w, w < N ∧ R (setDig N s a v) (setDig N t a w)) :
    ∀ s, s < N ^ r → ∃ t, R s t := by
  have hN1 : N - 1 < N := by omega
  have key : ∀ j, j ≤ r → ∀ s, s < N ^ r → (∀ c, j < c → c ≤ r → dig N s c = N - 1) →
      ∃ t, R s t := by
    intro j
    induction j with
    | zero =>
      intro _ s hs h
      have : s = N ^ r - 1 := ext_dig hN r s _ hs (by have := pow_pos hN r; omega)
        (fun c h1 h2 => by rw [h c (by omega) h2, dig_top hN c r h1 h2])
      exact ⟨N ^ r - 1, by rw [this]; exact h0⟩
    | succ j ih =>
      intro hj s hs h
      have hs1lt : setDig N s (j + 1) (N - 1) < N ^ r :=
        setDig_lt hN r s (j + 1) (N - 1) (by omega) hj hN1 hs
      obtain ⟨t1, ht1⟩ := ih (by omega) _ hs1lt (by
        intro c h1 h2
        rw [dig_setDig hN s (j + 1) (N - 1) c (by omega) (by omega) hN1]
        split_ifs with hc
        · rfl
        · exact h c (by omega) h2)
      obtain ⟨w, _, hR⟩ := hf _ t1 ht1 (j + 1) (dig N s (j + 1)) (by omega) hj (dig_lt hN _ _)
      have he : setDig N (setDig N s (j + 1) (N - 1)) (j + 1) (dig N s (j + 1)) = s := by
        apply ext_dig hN r _ _ (setDig_lt hN r _ (j + 1) _ (by omega) hj (dig_lt hN _ _) hs1lt) hs
        intro c h1 _
        rw [dig_setDig hN _ (j + 1) _ c (by omega) h1 (dig_lt hN _ _)]
        split_ifs with hc
        · rw [hc]
        · rw [dig_setDig hN s (j + 1) (N - 1) c (by omega) h1 hN1, if_neg hc]
      refine ⟨setDig N t1 (j + 1) w, ?_⟩
      rw [← he]; exact hR
  intro s hs
  exact key r le_rfl s hs (fun c h1 h2 => by omega)

theorem main : (
  ∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
    PEqualNP.UniformTemplate.WellFormed r false rules = true →
    1 ≤ n → 1 ≤ n' → m < 2 ^ (n * (n - 1) / 2) → m' < 2 ^ (n' * (n' - 1) / 2) →
    (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
    (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n' t a = PEqualNP.UniformTemplate.dig n' t b) ∧
       PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n' t a) (PEqualNP.UniformTemplate.dig n' t b))) →
    (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
    (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
    (∃ s t : ℕ, Z s t) →
    ∀ a b : ℕ, r ≤ a → r ≤ b → n + a = n' + b →
      PEqualNP.UniformTemplate.answer (n + a) r m rules = PEqualNP.UniformTemplate.answer (n' + b) r m' rules
  ) := by
  intro r n n' m m' rules Z hwf hn hn' hm hm' _ hZloc hZf hZb hZex a b hra hrb hsum
  rw [← hsum]
  have hv : ∀ rl ∈ rules, VarsOk r rl := by
    simp only [WellFormed, Bool.and_eq_true] at hwf
    exact wfAux_vars r rules.length rules 0 hwf.2
  have hN : 0 < n + a := by omega
  have hG : Good (n + a) r m m' (Rel (n + a) r n n' Z) :=
    rel_good hN (by omega) (by omega) (by omega) (by omega) hm hm' hZloc hZf hZb
  obtain ⟨s0, t0, hz⟩ := hZex
  have hpow := pow_pos hN r
  have h0 : Rel (n + a) r n n' Z ((n + a) ^ r - 1) ((n + a) ^ r - 1) := by
    refine ⟨by omega, by omega, ?_, ?_, s0, t0, hz, ?_⟩
    · intro c h1 h2
      rw [dig_top hN c r h1 h2]
      constructor <;> intro <;> omega
    · intro c d h1 h2 h3 h4
      rw [dig_top hN c r h1 h2, dig_top hN d r h3 h4]
    · intro c h1 h2 hc
      rw [dig_top hN c r h1 h2] at hc
      omega
  apply answer_eq hG hv
  · exact total hN h0 hG.forth
  · exact total (R := fun t s => Rel (n + a) r n n' Z s t) hN h0
      (fun t s h a w h1 h2 hw => hG.back s t h a w h1 h2 hw)

end PEqualNP.Outside.L_lib_24973

theorem PEqualNP.Outside.L_lib_24973 : (
  ∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
    PEqualNP.UniformTemplate.WellFormed r false rules = true →
    1 ≤ n → 1 ≤ n' → m < 2 ^ (n * (n - 1) / 2) → m' < 2 ^ (n' * (n' - 1) / 2) →
    (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
    (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n' t a = PEqualNP.UniformTemplate.dig n' t b) ∧
       PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n' t a) (PEqualNP.UniformTemplate.dig n' t b))) →
    (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
    (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
    (∃ s t : ℕ, Z s t) →
    ∀ a b : ℕ, r ≤ a → r ≤ b → n + a = n' + b →
      PEqualNP.UniformTemplate.answer (n + a) r m rules = PEqualNP.UniformTemplate.answer (n' + b) r m' rules
  ) :=
  PEqualNP.Outside.L_lib_24973.main
