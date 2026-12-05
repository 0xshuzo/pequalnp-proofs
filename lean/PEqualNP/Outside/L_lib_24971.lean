import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24971

open PEqualNP.UniformTemplate

theorem dig_lt' (n t a : Nat) (hn : 0 < n) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ hn

theorem digAt_lo (n k j L X : Nat) (hn : 0 < n) (hj : j < k) :
    ((L + n ^ k * X) / n ^ j) % n = (L / n ^ j) % n := by
  have e : n ^ k * X = n ^ j * (n * (n ^ (k - j - 1) * X)) := by
    obtain ⟨e, rfl⟩ : ∃ e, k = j + 1 + e := ⟨k - j - 1, by omega⟩
    have h3 : j + 1 + e - j - 1 = e := by omega
    rw [h3, Nat.pow_add, Nat.pow_succ]
    ring
  rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos hn), Nat.add_mul_mod_self_left]

theorem digAt_hi (n k j L X : Nat) (hn : 0 < n) (hL : L < n ^ k) (hj : k ≤ j) :
    ((L + n ^ k * X) / n ^ j) % n = (X / n ^ (j - k)) % n := by
  have e : n ^ j = n ^ k * n ^ (j - k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos hn), Nat.div_eq_of_lt hL,
    Nat.zero_add]

theorem setDig_eq (n t a v : Nat) :
    setDig n t a v = t % n ^ (a - 1) + n ^ (a - 1) * (n * (t / n ^ (a - 1) / n) + v) := by
  unfold setDig dig
  have h1 := Nat.mod_add_div t (n ^ (a - 1))
  have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
  generalize t % n ^ (a - 1) = L at h1 ⊢
  generalize t / n ^ (a - 1) = Y at h1 h2 ⊢
  generalize n ^ (a - 1) = P at h1 ⊢
  generalize Y % n = D at h2 ⊢
  generalize Y / n = Q at h2 ⊢
  subst h2
  subst h1
  have e1 : P * (D + n * Q) = D * P + P * (n * Q) := by ring
  have e2 : P * (n * Q + v) = P * (n * Q) + v * P := by ring
  rw [e1, e2]
  omega

theorem dig_setDig (n t a v b : Nat) (hn : 0 < n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : v < n) :
    dig n (setDig n t a v) b = if b = a then v else dig n t b := by
  have e1 : dig n t b = ((t % n ^ (a - 1) + n ^ (a - 1) * (t / n ^ (a - 1))) / n ^ (b - 1)) % n := by
    unfold dig
    rw [Nat.mod_add_div]
  have e2 : dig n (setDig n t a v) b =
      ((t % n ^ (a - 1) + n ^ (a - 1) * (n * (t / n ^ (a - 1) / n) + v)) / n ^ (b - 1)) % n := by
    rw [setDig_eq]
    rfl
  have hL : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ (Nat.pow_pos hn)
  rw [e2, e1]
  rcases Nat.lt_trichotomy (b - 1) (a - 1) with h | h | h
  · have hne : ¬ b = a := by omega
    simp only [hne, ↓reduceIte]
    rw [digAt_lo _ _ _ _ _ hn h, digAt_lo _ _ _ _ _ hn h]
  · have hba : b = a := by omega
    simp only [hba, ↓reduceIte]
    rw [digAt_hi _ _ _ _ _ hn hL (by omega), Nat.sub_self, Nat.pow_zero,
      Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  · have hne : ¬ b = a := by omega
    simp only [hne, ↓reduceIte]
    rw [digAt_hi _ _ _ _ _ hn hL (by omega), digAt_hi _ _ _ _ _ hn hL (by omega)]
    obtain ⟨e, he⟩ : ∃ e, b - 1 - (a - 1) = e + 1 := ⟨b - 1 - (a - 1) - 1, by omega⟩
    rw [he, Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]

theorem setDig_lt (n r t a v : Nat) (hn : 0 < n) (ht : t < n ^ r) (ha : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) : setDig n t a v < n ^ r := by
  rw [setDig_eq]
  obtain ⟨e, he⟩ : ∃ e, r = (a - 1) + e + 1 := ⟨r - a, by omega⟩
  have hL : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ (Nat.pow_pos hn)
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos hn
  have hr : n ^ r = n ^ (a - 1) * (n * n ^ e) := by
    rw [he, Nat.pow_add, Nat.pow_succ]
    ring
  have hY : t / n ^ (a - 1) < n * n ^ e := by
    rw [Nat.div_lt_iff_lt_mul hP]
    rw [hr] at ht
    calc t < n ^ (a - 1) * (n * n ^ e) := ht
      _ = n * n ^ e * n ^ (a - 1) := by ring
  have hQ : t / n ^ (a - 1) / n < n ^ e := by
    rw [Nat.div_lt_iff_lt_mul hn]
    rw [Nat.mul_comm]
    exact hY
  have hX : n * (t / n ^ (a - 1) / n) + v + 1 ≤ n * n ^ e := by
    have : n * (t / n ^ (a - 1) / n + 1) ≤ n * n ^ e := Nat.mul_le_mul_left n hQ
    rw [Nat.mul_succ] at this
    omega
  rw [hr]
  generalize t % n ^ (a - 1) = L at hL ⊢
  generalize n * (t / n ^ (a - 1) / n) + v = X at hX ⊢
  generalize n * n ^ e = M at hX ⊢
  generalize n ^ (a - 1) = P at hL hP ⊢
  have h4 : P * (X + 1) ≤ P * M := Nat.mul_le_mul_left P hX
  rw [Nat.mul_succ] at h4
  omega

def R (n r c c' t t' : Nat) : Prop :=
  (∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r → (dig n t a = dig n t b ↔ dig n t' a = dig n t' b)) ∧
  (∀ a, 1 ≤ a → a ≤ r → (dig n t a < c ↔ dig n t' a < c'))

theorem R_symm (n r c c' t t' : Nat) (h : R n r c c' t t') : R n r c' c t' t :=
  ⟨fun a b h1 h2 h3 h4 => (h.1 a b h1 h2 h3 h4).symm, fun a h1 h2 => (h.2 a h1 h2).symm⟩

theorem R_congr (n r c c' t x y : Nat) (h : R n r c c' t x)
    (hxy : ∀ b, 1 ≤ b → b ≤ r → dig n x b = dig n y b) : R n r c c' t y := by
  refine ⟨fun a b h1 h2 h3 h4 => ?_, fun a h1 h2 => ?_⟩
  · rw [← hxy a h1 h2, ← hxy b h3 h4]
    exact h.1 a b h1 h2 h3 h4
  · rw [← hxy a h1 h2]
    exact h.2 a h1 h2

theorem forth (n r c c' t t' : Nat) (hn : 0 < n) (hc' : r ≤ c') (hd' : r + c' ≤ n)
    (h : R n r c c' t t') (a : Nat) (ha1 : 1 ≤ a) (ha2 : a ≤ r) (v : Nat) (hv : v < n) :
    ∃ v', v' < n ∧ R n r c c' (setDig n t a v) (setDig n t' a v') := by
  by_cases hex : ∃ b, 1 ≤ b ∧ b ≤ r ∧ b ≠ a ∧ dig n t b = v
  · obtain ⟨b, hb1, hb2, hba, hbv⟩ := hex
    refine ⟨dig n t' b, dig_lt' _ _ _ hn, ?_, ?_⟩
    · intro x y hx1 hx2 hy1 hy2
      rw [dig_setDig _ _ _ _ _ hn ha1 hx1 hv, dig_setDig _ _ _ _ _ hn ha1 hy1 hv,
        dig_setDig _ _ _ _ _ hn ha1 hx1 (dig_lt' _ _ _ hn), dig_setDig _ _ _ _ _ hn ha1 hy1 (dig_lt' _ _ _ hn)]
      by_cases hxa : x = a <;> by_cases hya : y = a <;> simp only [hxa, hya, ↓reduceIte]
      · rw [← hbv]
        exact h.1 b y hb1 hb2 hy1 hy2
      · rw [← hbv]
        exact h.1 x b hx1 hx2 hb1 hb2
      · exact h.1 x y hx1 hx2 hy1 hy2
    · intro x hx1 hx2
      rw [dig_setDig _ _ _ _ _ hn ha1 hx1 hv, dig_setDig _ _ _ _ _ hn ha1 hx1 (dig_lt' _ _ _ hn)]
      by_cases hxa : x = a <;> simp only [hxa, ↓reduceIte]
      · rw [← hbv]
        exact h.2 b hb1 hb2
      · exact h.2 x hx1 hx2
  · have hnot : ∀ b, 1 ≤ b → b ≤ r → b ≠ a → dig n t b ≠ v := by
      intro b h1 h2 h3 h4
      exact hex ⟨b, h1, h2, h3, h4⟩
    let S : Finset Nat := ((Finset.Icc 1 r).erase a).image (fun b => dig n t' b)
    have hS : S.card < r := by
      have h1 : S.card ≤ ((Finset.Icc 1 r).erase a).card := Finset.card_image_le
      rw [Finset.card_erase_of_mem (by simp; omega), Nat.card_Icc] at h1
      omega
    have hpick : ∃ v', v' < n ∧ (v' < c' ↔ v < c) ∧ v' ∉ S := by
      by_cases hvc : v < c
      · have hcard : S.card < (Finset.range c').card := by
          rw [Finset.card_range]
          omega
        obtain ⟨w, hw1, hw2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        rw [Finset.mem_range] at hw1
        exact ⟨w, by omega, by simp [hw1, hvc], hw2⟩
      · have hcard : S.card < (Finset.Ico c' n).card := by
          rw [Nat.card_Ico]
          omega
        obtain ⟨w, hw1, hw2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        rw [Finset.mem_Ico] at hw1
        refine ⟨w, by omega, ?_, hw2⟩
        constructor
        · intro h5
          omega
        · intro h5
          exact absurd h5 hvc
    obtain ⟨w, hwn, hwc, hwS⟩ := hpick
    have hnot' : ∀ b, 1 ≤ b → b ≤ r → b ≠ a → dig n t' b ≠ w := by
      intro b h1 h2 h3 h4
      apply hwS
      rw [Finset.mem_image]
      exact ⟨b, by simp [h3]; omega, h4⟩
    refine ⟨w, hwn, ?_, ?_⟩
    · intro x y hx1 hx2 hy1 hy2
      rw [dig_setDig _ _ _ _ _ hn ha1 hx1 hv, dig_setDig _ _ _ _ _ hn ha1 hy1 hv,
        dig_setDig _ _ _ _ _ hn ha1 hx1 hwn, dig_setDig _ _ _ _ _ hn ha1 hy1 hwn]
      by_cases hxa : x = a <;> by_cases hya : y = a <;> simp only [hxa, hya, ↓reduceIte]
      · have p1 := hnot y hy1 hy2 hya
        have p2 := hnot' y hy1 hy2 hya
        constructor
        · intro h6
          exact absurd h6.symm p1
        · intro h6
          exact absurd h6.symm p2
      · have p1 := hnot x hx1 hx2 hxa
        have p2 := hnot' x hx1 hx2 hxa
        constructor
        · intro h6
          exact absurd h6 p1
        · intro h6
          exact absurd h6 p2
      · exact h.1 x y hx1 hx2 hy1 hy2
    · intro x hx1 hx2
      rw [dig_setDig _ _ _ _ _ hn ha1 hx1 hv, dig_setDig _ _ _ _ _ hn ha1 hx1 hwn]
      by_cases hxa : x = a <;> simp only [hxa, ↓reduceIte]
      · exact hwc.symm
      · exact h.2 x hx1 hx2

theorem testBit_diff (A B i : Nat) (h : B ≤ A) :
    Nat.testBit (2 ^ A - 2 ^ B) i = decide (B ≤ i ∧ i < A) := by
  have e : 2 ^ A - 2 ^ B = 2 ^ B * (2 ^ (A - B) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' h, Nat.mul_one]
  rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h1 : B ≤ i
  · have h2 : (i - B < A - B) ↔ i < A := by omega
    simp [h1, h2]
  · simp [h1]

theorem tri_mono (a b : Nat) (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem tri_succ (h : Nat) : h * (h - 1) / 2 + h = (h + 1) * (h + 1 - 1) / 2 := by
  have e : (h + 1) * (h + 1 - 1) = h * (h - 1) + 2 * h := by
    cases h with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [e, Nat.add_mul_div_left _ _ (by norm_num)]

theorem adj_mask (n c u v : Nat) (hc : c ≤ n) (hu : u < n) (hv : v < n) :
    adj (2 ^ (n * (n - 1) / 2) - 2 ^ (c * (c - 1) / 2)) u v =
      (decide (u ≠ v) && !(decide (u < c) && decide (v < c))) := by
  unfold adj
  by_cases huv : u = v
  · simp [huv]
  · have hne : (u != v) = true := by simp [huv]
    rw [hne, Bool.true_and, testBit_diff _ _ _ (tri_mono _ _ hc)]
    unfold pairIdx
    simp only []
    have hlo : min u v < max u v := by
      rcases Nat.lt_or_gt_of_ne huv with h | h
      · rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
        exact h
      · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
        exact h
    have hhi : max u v < n := max_lt hu hv
    have hlt : max u v * (max u v - 1) / 2 + min u v < n * (n - 1) / 2 := by
      have := tri_succ (max u v)
      have := tri_mono (max u v + 1) n (by omega)
      omega
    have hiff : c * (c - 1) / 2 ≤ max u v * (max u v - 1) / 2 + min u v ↔ c ≤ max u v := by
      constructor
      · intro h1
        by_contra h2
        have := tri_succ (max u v)
        have := tri_mono (max u v + 1) c (by omega)
        omega
      · intro h1
        have := tri_mono c (max u v) h1
        omega
    have hmax : c ≤ max u v ↔ ¬ (u < c ∧ v < c) := by
      rw [le_max_iff]
      omega
    rw [Bool.eq_iff_iff]
    simp only [hiff, hlt, hmax, decide_eq_true_eq, and_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and_or]
    exact ⟨fun h => ⟨huv, h⟩, fun h => h.2⟩

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

def ok (r : Nat) : Rule → Prop
  | .E a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
  | .eq a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
  | .lt _ _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | .and _ _ => True
  | .or _ _ => True
  | .not _ => True
  | .prev _ => True

theorem wf_ok (r d : Nat) : ∀ (rules : List Rule) (j : Nat),
    wfAux r d false j rules = true → ∀ rl ∈ rules, ok r rl := by
  intro rules
  induction rules with
  | nil => intro j _ rl h; simp at h
  | cons x rest ih =>
    intro j h rl hrl
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hrl with e | e
    · subst e
      have h1 := h.1
      cases rl <;> simp_all [ok]
    · exact ih (j + 1) h.2 rl e

theorem getRel_append (l : List Nat) (x i : Nat) :
    getRel (l ++ [x]) i = if i - 1 < l.length then getRel l i else if i - 1 = l.length then x else 0 := by
  unfold getRel
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · rw [List.getD_append_right _ _ _ _ (by omega), h2, Nat.sub_self]
    simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have : i - 1 - l.length ≠ 0 := by omega
    obtain ⟨q, hq⟩ : ∃ q, i - 1 - l.length = q + 1 := ⟨i - 1 - l.length - 1, by omega⟩
    rw [hq]
    simp

def LRel (n r c c' : Nat) (l l' : List Nat) : Prop :=
  ∀ i t t', t < n ^ r → t' < n ^ r → R n r c c' t t' →
    Nat.testBit (getRel l i) t = Nat.testBit (getRel l' i) t'

def M (n c : Nat) : Nat := 2 ^ (n * (n - 1) / 2) - 2 ^ (c * (c - 1) / 2)

theorem step (n r c c' : Nat) (hn : 0 < n) (hc : r ≤ c) (hd : r + c ≤ n) (hc' : r ≤ c')
    (hd' : r + c' ≤ n) (rl : Rule) (hok : ok r rl) (prv prv' cur cur' : List Nat)
    (hp : LRel n r c c' prv prv') (hcur : LRel n r c c' cur cur') (t t' : Nat)
    (ht : t < n ^ r) (ht' : t' < n ^ r) (h : R n r c c' t t') :
    Nat.testBit (evalRule n r (M n c) prv cur rl) t =
      Nat.testBit (evalRule n r (M n c') prv' cur' rl) t' := by
  cases rl with
  | E a b =>
    obtain ⟨a1, a2, b1, b2⟩ := hok
    simp only [evalRule]
    rw [testBit_maskOf, testBit_maskOf]
    simp only [ht, ht', decide_true, Bool.true_and]
    unfold M
    rw [adj_mask _ _ _ _ (by omega) (dig_lt' _ _ _ hn) (dig_lt' _ _ _ hn),
      adj_mask _ _ _ _ (by omega) (dig_lt' _ _ _ hn) (dig_lt' _ _ _ hn)]
    rw [decide_eq_decide.mpr (not_congr (h.1 a b a1 a2 b1 b2)), decide_eq_decide.mpr (h.2 a a1 a2),
      decide_eq_decide.mpr (h.2 b b1 b2)]
  | eq a b =>
    obtain ⟨a1, a2, b1, b2⟩ := hok
    simp only [evalRule]
    rw [testBit_maskOf, testBit_maskOf]
    simp only [ht, ht', decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact h.1 a b a1 a2 b1 b2
  | lt a b => exact hok.elim
  | and i k =>
    show Nat.testBit (getRel cur i &&& getRel cur k) t = Nat.testBit (getRel cur' i &&& getRel cur' k) t'
    rw [Nat.testBit_and, Nat.testBit_and, hcur i t t' ht ht' h, hcur k t t' ht ht' h]
  | or i k =>
    show Nat.testBit (getRel cur i ||| getRel cur k) t = Nat.testBit (getRel cur' i ||| getRel cur' k) t'
    rw [Nat.testBit_or, Nat.testBit_or, hcur i t t' ht ht' h, hcur k t t' ht ht' h]
  | not i =>
    show Nat.testBit ((2 ^ (n ^ r) - 1) ^^^ getRel cur i) t =
      Nat.testBit ((2 ^ (n ^ r) - 1) ^^^ getRel cur' i) t'
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
      hcur i t t' ht ht' h]
    simp [ht, ht']
  | ex a i =>
    obtain ⟨a1, a2⟩ := hok
    simp only [evalRule]
    rw [testBit_maskOf, testBit_maskOf]
    simp only [ht, ht', decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp only [List.mem_range]
    constructor
    · rintro ⟨v, hv, hw⟩
      obtain ⟨v', hv', hR⟩ := forth n r c c' t t' hn hc' hd' h a a1 a2 v hv
      refine ⟨v', hv', ?_⟩
      rw [← hcur i _ _ (setDig_lt n r t a v hn ht a1 a2 hv) (setDig_lt n r t' a v' hn ht' a1 a2 hv') hR]
      exact hw
    · rintro ⟨v', hv', hw⟩
      obtain ⟨v, hv, hR⟩ := forth n r c' c t' t hn hc hd (R_symm _ _ _ _ _ _ h) a a1 a2 v' hv'
      refine ⟨v, hv, ?_⟩
      rw [hcur i _ _ (setDig_lt n r t a v hn ht a1 a2 hv) (setDig_lt n r t' a v' hn ht' a1 a2 hv')
        (R_symm _ _ _ _ _ _ hR)]
      exact hw
  | prev i => exact hp i t t' ht ht' h

theorem run_rel (n r c c' : Nat) (hn : 0 < n) (hc : r ≤ c) (hd : r + c ≤ n) (hc' : r ≤ c')
    (hd' : r + c' ≤ n) (prv prv' : List Nat) (hp : LRel n r c c' prv prv') :
    ∀ (rs : List Rule), (∀ rl ∈ rs, ok r rl) → ∀ cur cur', LRel n r c c' cur cur' →
      cur.length = cur'.length →
      LRel n r c c' (rs.foldl (fun cur rl => cur ++ [evalRule n r (M n c) prv cur rl]) cur)
        (rs.foldl (fun cur rl => cur ++ [evalRule n r (M n c') prv' cur rl]) cur') := by
  intro rs
  induction rs with
  | nil => intro _ cur cur' h _; exact h
  | cons x rest ih =>
    intro hok cur cur' hcur hlen
    simp only [List.foldl_cons]
    apply ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl))
    · intro i t t' ht ht' h
      rw [getRel_append, getRel_append, hlen]
      split_ifs
      · exact hcur i t t' ht ht' h
      · exact step n r c c' hn hc hd hc' hd' x (hok x (List.mem_cons_self ..)) prv prv' cur cur' hp hcur
          t t' ht ht' h
      · rw [Nat.zero_testBit, Nat.zero_testBit]
    · simp [hlen]

theorem iter_rel (n r c c' : Nat) (hn : 0 < n) (hc : r ≤ c) (hd : r + c ≤ n) (hc' : r ≤ c')
    (hd' : r + c' ≤ n) (rules : List Rule) (hok : ∀ rl ∈ rules, ok r rl) :
    ∀ k s s', LRel n r c c' s s' →
      LRel n r c c' (iter n r (M n c) rules k s) (iter n r (M n c') rules k s') := by
  intro k
  induction k with
  | zero => intro s s' h; exact h
  | succ k ih =>
    intro s s' h
    exact ih _ _ (run_rel n r c c' hn hc hd hc' hd' s s' h rules hok [] [] (by
      intro i t t' _ _ _
      simp [getRel]) rfl)

def HB (N : Nat) (l : List Nat) : Prop := ∀ i t, N ≤ t → Nat.testBit (getRel l i) t = false

theorem step_hb (n r m : Nat) (rl : Rule) (prv cur : List Nat) (hp : HB (n ^ r) prv)
    (hcur : HB (n ^ r) cur) (t : Nat) (ht : n ^ r ≤ t) :
    Nat.testBit (evalRule n r m prv cur rl) t = false := by
  have hlt : decide (t < n ^ r) = false := by simp; omega
  cases rl with
  | E a b => simp only [evalRule]; rw [testBit_maskOf, hlt, Bool.false_and]
  | eq a b => simp only [evalRule]; rw [testBit_maskOf, hlt, Bool.false_and]
  | lt a b => simp only [evalRule]; rw [testBit_maskOf, hlt, Bool.false_and]
  | ex a i => simp only [evalRule]; rw [testBit_maskOf, hlt, Bool.false_and]
  | and i k =>
    show Nat.testBit (getRel cur i &&& getRel cur k) t = false
    rw [Nat.testBit_and, hcur i t ht, Bool.false_and]
  | or i k =>
    show Nat.testBit (getRel cur i ||| getRel cur k) t = false
    rw [Nat.testBit_or, hcur i t ht, hcur k t ht, Bool.false_or]
  | not i =>
    show Nat.testBit ((2 ^ (n ^ r) - 1) ^^^ getRel cur i) t = false
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hcur i t ht, hlt]
    rfl
  | prev i => exact hp i t ht

theorem run_hb (n r m : Nat) (prv : List Nat) (hp : HB (n ^ r) prv) :
    ∀ (rs : List Rule) cur, HB (n ^ r) cur →
      HB (n ^ r) (rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur) := by
  intro rs
  induction rs with
  | nil => intro cur h; exact h
  | cons x rest ih =>
    intro cur hcur
    simp only [List.foldl_cons]
    apply ih
    intro i t ht
    rw [getRel_append]
    split_ifs
    · exact hcur i t ht
    · exact step_hb n r m x prv cur hp hcur t ht
    · exact Nat.zero_testBit t

theorem iter_hb (n r m : Nat) (rules : List Rule) :
    ∀ k s, HB (n ^ r) s → HB (n ^ r) (iter n r m rules k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    exact ih _ (run_hb n r m s h rules [] (by intro i t _; simp [getRel]))

theorem answer_iff (n r m : Nat) (rules : List Rule) :
    answer n r m rules = true ↔ ∀ t, t < n ^ r →
      Nat.testBit (getRel (iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)) rules.length) t = true := by
  have hb := iter_hb n r m rules (rules.length * n ^ r) (rules.map fun _ => 0) (by
    intro i t _
    have : getRel (rules.map fun _ => 0) i = 0 := by
      unfold getRel
      rw [List.getD_eq_getElem?_getD]
      cases h : (rules.map fun _ => (0 : Nat))[i - 1]? with
      | none => rfl
      | some x =>
        simp only [Option.getD_some]
        rw [List.getElem?_map] at h
        cases h2 : rules[i - 1]? <;> simp_all
    rw [this, Nat.zero_testBit])
  unfold answer
  simp only []
  generalize iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0) = s at hb ⊢
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ r
    · rw [h t ht]
      simp [ht]
    · rw [hb _ t (by omega)]
      simp [ht]

theorem dig_zero (n a : Nat) : dig n 0 a = 0 := by
  unfold dig
  simp

theorem surj (n r c c' : Nat) (hn : 0 < n) (hc : r ≤ c) (hd : r + c ≤ n) (hc' : r ≤ c') :
    ∀ t', t' < n ^ r → ∃ t, t < n ^ r ∧ R n r c c' t t' := by
  have key : ∀ k, k ≤ r → ∀ t', t' < n ^ r → (∀ b, k < b → b ≤ r → dig n t' b = 0) →
      ∃ t, t < n ^ r ∧ R n r c c' t t' := by
    intro k
    induction k with
    | zero =>
      intro _ t' _ hz
      refine ⟨0, Nat.pow_pos hn, ?_, ?_⟩
      · intro a b a1 a2 b1 b2
        rw [hz a (by omega) a2, hz b (by omega) b2, dig_zero, dig_zero]
      · intro a a1 a2
        rw [hz a (by omega) a2, dig_zero]
        omega
    | succ k ih =>
      intro hk t' ht' hz
      have hs' : setDig n t' (k + 1) 0 < n ^ r := setDig_lt n r t' (k + 1) 0 hn ht' (by omega) hk hn
      have hz' : ∀ b, k < b → b ≤ r → dig n (setDig n t' (k + 1) 0) b = 0 := by
        intro b h1 h2
        rw [dig_setDig _ _ _ _ _ hn (by omega) (by omega) hn]
        split_ifs with h3
        · rfl
        · exact hz b (by omega) h2
      obtain ⟨t, ht, hR⟩ := ih (by omega) _ hs' hz'
      obtain ⟨v, hv, hR2⟩ := forth n r c' c _ t hn hc hd (R_symm _ _ _ _ _ _ hR) (k + 1) (by omega) hk
        (dig n t' (k + 1)) (dig_lt' _ _ _ hn)
      refine ⟨setDig n t (k + 1) v, setDig_lt n r t (k + 1) v hn ht (by omega) hk hv,
        R_congr _ _ _ _ _ _ _ (R_symm _ _ _ _ _ _ hR2) ?_⟩
      intro b b1 _
      rw [dig_setDig _ _ _ _ _ hn (by omega) b1 (dig_lt' _ _ _ hn)]
      split_ifs with h3
      · rw [h3]
      · rw [dig_setDig _ _ _ _ _ hn (by omega) b1 hn]
        simp [h3]
  intro t' ht'
  exact key r le_rfl t' ht' (fun b h1 h2 => absurd h2 (by omega))

theorem main (r c d c' d' : Nat) (rules : List Rule) (hwf : WellFormed r false rules = true)
    (hc : r ≤ c) (hd : r ≤ d) (hc' : r ≤ c') (hd' : r ≤ d') (hs : c + d = c' + d') (hn : 1 ≤ c + d) :
    answer (c + d) r (M (c + d) c) rules = answer (c + d) r (M (c + d) c') rules := by
  have hok : ∀ rl ∈ rules, ok r rl := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact wf_ok r rules.length rules 0 hwf.2
  have hrel := iter_rel (c + d) r c c' (by omega) hc (by omega) hc' (by omega) rules hok
    (rules.length * (c + d) ^ r) (rules.map fun _ => 0) (rules.map fun _ => 0) (by
      intro i t t' _ _ _
      have : getRel (rules.map fun _ => 0) i = 0 := by
        unfold getRel
        rw [List.getD_eq_getElem?_getD]
        cases h : (rules.map fun _ => (0 : Nat))[i - 1]? with
        | none => rfl
        | some x =>
          simp only [Option.getD_some]
          rw [List.getElem?_map] at h
          cases h2 : rules[i - 1]? <;> simp_all
      rw [this, Nat.zero_testBit, Nat.zero_testBit])
  rw [Bool.eq_iff_iff, answer_iff, answer_iff]
  constructor
  · intro h t' ht'
    obtain ⟨t, ht, hR⟩ := surj (c + d) r c c' (by omega) hc (by omega) hc' t' ht'
    rw [← hrel rules.length t t' ht ht' hR]
    exact h t ht
  · intro h t ht
    obtain ⟨t', ht', hR⟩ := surj (c + d) r c' c (by omega) hc' (by omega) hc t ht
    rw [hrel rules.length t t' ht ht' (R_symm _ _ _ _ _ _ hR)]
    exact h t' ht'

end PEqualNP.Outside.L_lib_24971

theorem PEqualNP.Outside.L_lib_24971 : (∀ (r c d c' d' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r false rules = true → r ≤ c → r ≤ d → r ≤ c' → r ≤ d' → c + d = c' + d' → 1 ≤ c + d →
  PEqualNP.UniformTemplate.answer (c + d) r (2 ^ ((c + d) * (c + d - 1) / 2) - 2 ^ (c * (c - 1) / 2)) rules =
    PEqualNP.UniformTemplate.answer (c + d) r (2 ^ ((c + d) * (c + d - 1) / 2) - 2 ^ (c' * (c' - 1) / 2)) rules) :=
  fun r c d c' d' rules hwf hc hd hc' hd' hs hn =>
    PEqualNP.Outside.L_lib_24971.main r c d c' d' rules hwf hc hd hc' hd' hs hn
