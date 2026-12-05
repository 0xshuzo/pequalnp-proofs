import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24759

open PEqualNP.UniformTemplate

private theorem dig_succ (n t k : ℕ) : dig n t (k + 2) = dig n (t / n) (k + 1) := by
  simp only [dig, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem dig_first (n t : ℕ) : dig n t 1 = t % n := by simp [dig]

private theorem digit_mul_le (n t k : ℕ) : dig n t (k + 1) * n ^ k ≤ t := by
  simp only [dig, Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)

private theorem set_first (n t v : ℕ) : setDig n t 1 v = v + n * (t / n) := by
  simp only [setDig, dig_first, Nat.sub_self, pow_zero, Nat.mul_one]
  have h := Nat.mod_add_div t n
  omega

private theorem set_succ (n t k v : ℕ) :
    setDig n t (k + 2) v = t % n + n * setDig n (t / n) (k + 1) v := by
  let x := dig n (t / n) (k + 1) * n ^ k
  have hx : x ≤ t / n := digit_mul_le n _ k
  simp only [setDig, dig_succ, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
    pow_succ', ← Nat.mul_left_comm]
  change t - n * x + n * (v * n ^ k) = t % n + n * (t / n - x + v * n ^ k)
  rw [Nat.mul_add, Nat.mul_sub_left_distrib]
  have h := Nat.mod_add_div t n
  have hmul := Nat.mul_le_mul_left n hx
  omega

private theorem join_div {n v q : ℕ} (hn : 0 < n) (hv : v < n) :
    (v + n * q) / n = q := by
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

private theorem join_mod {n v q : ℕ} (hv : v < n) : (v + n * q) % n = v := by
  simp [Nat.mod_eq_of_lt hv]

private theorem join_lt {n v q M : ℕ} (hv : v < n) (hq : q < M) :
    v + n * q < n * M := by
  calc
    v + n * q < n * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * M := Nat.mul_le_mul_left n hq

private theorem set_lt {n r t a v : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (ha : a < r) (hv : v < n) : setDig n t (a + 1) v < n ^ r := by
  induction a generalizing r t with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ'] at ht ⊢
    rw [set_first]
    exact join_lt hv ((Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using ht))
  | succ a ih =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ'] at ht ⊢
    rw [set_succ]
    exact join_lt (Nat.mod_lt _ hn)
      (ih ((Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using ht)) (by omega))

private theorem dig_set {n t a b v : ℕ} (hn : 0 < n) (hv : v < n) :
    dig n (setDig n t (a + 1) v) (b + 1) = if a = b then v else dig n t (b + 1) := by
  induction a generalizing b t with
  | zero =>
    cases b with
    | zero => simp [set_first, dig_first, join_mod hv]
    | succ b => simp [set_first, dig_succ, join_div hn hv]
  | succ a ih =>
    cases b with
    | zero => simp [set_succ, dig_first, join_mod (Nat.mod_lt t hn)]
    | succ b => simp [set_succ, dig_succ, join_div hn (Nat.mod_lt t hn), ih]

private theorem mask_bit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases he : N = t
        · subst t; simp_all
        · have : ¬ t < N + 1 := by omega
          simp_all [show ¬ t ≤ N by omega, show ¬ t < N by omega]
    · rw [ih]
      by_cases h : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases he : N = t
        · subst t; simp_all
        · have : ¬ t < N + 1 := by omega
          simp_all [show ¬ t ≤ N by omega, show ¬ t < N by omega]

private theorem mask_congr {N : ℕ} {p q : ℕ → Bool}
    (h : ∀ t, t < N → p t = q t) : maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < N
  · simp [mask_bit, ht, h t ht]
  · simp [mask_bit, ht]

private theorem mask_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, mask_bit, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

private theorem mask_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, mask_bit, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

private theorem mask_not (N : ℕ) (p : ℕ → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> rfl

private theorem mask_ex {n r a : ℕ} (hn : 0 < n) (ha : a < r) (p : ℕ → Bool) :
    maskOf (n ^ r) (fun t => (List.range n).any (fun v =>
      (maskOf (n ^ r) p).testBit (setDig n t (a + 1) v))) =
    maskOf (n ^ r) (fun t => (List.range n).any (fun v => p (setDig n t (a + 1) v))) := by
  apply mask_congr
  intro t ht
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, hp⟩ <;> refine ⟨v, hv, ?_⟩ <;>
    simpa [mask_bit, set_lt hn ht ha hv] using hp

private def grow (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule) : List ℕ :=
  rules.foldl (fun w rl => w ++ [evalRule n r m prv w rl]) cur

private theorem grow_length (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule) :
    (grow n r m prv cur rules).length = cur.length + rules.length := by
  induction rules generalizing cur with
  | nil => simp [grow]
  | cons rl rs ih =>
    change (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs).length = _
    rw [ih]
    simp
    omega

private theorem grow_get (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ cur.length) :
    getRel (grow n r m prv cur rules) i = getRel cur i := by
  induction rules generalizing cur with
  | nil => rfl
  | cons rl rs ih =>
    change getRel (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs) i = _
    rw [ih _ (by simp; omega)]
    simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega :
      i - 1 < cur.length)]

private theorem grow_append (n r m : ℕ) (prv cur : List ℕ) (A B : List Rule) :
    grow n r m prv cur (A ++ B) = grow n r m prv (grow n r m prv cur A) B := by
  simp only [grow, List.foldl_append]

private theorem grow_last (n r m : ℕ) (prv cur : List ℕ) (rl : Rule) :
    getRel (grow n r m prv cur [rl]) (cur.length + 1) = evalRule n r m prv cur rl := by
  simp [grow, getRel, List.getD_eq_getElem?_getD]

private theorem wf_append (r cap k : ℕ) (A B : List Rule) :
    wfAux r cap true k (A ++ B) =
      (wfAux r cap true k A && wfAux r cap true (k + A.length) B) := by
  induction A generalizing k with
  | nil => simp [wfAux]
  | cons rl rs ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show k + (rs.length + 1) = k + 1 + rs.length by omega]

private inductive Formula where
  | input
  | eq (a b : ℕ)
  | lt (a b : ℕ)
  | both (p q : Formula)
  | either (p q : Formula)
  | neg (p : Formula)
  | ex (a : ℕ) (p : Formula)

private def size : Formula → ℕ
  | .input => 0
  | .eq _ _ | .lt _ _ => 1
  | .both p q | .either p q => size p + size q + 1
  | .neg p | .ex _ p => size p + 1

private def slot (i k : ℕ) (f : Formula) : ℕ :=
  if size f = 0 then i else k + size f

private def rules (i k : ℕ) : Formula → List Rule
  | .input => []
  | .eq a b => [.eq (a + 1) (b + 1)]
  | .lt a b => [.lt (a + 1) (b + 1)]
  | .both p q =>
    rules i k p ++ rules i (k + size p) q ++ [.and (slot i k p) (slot i (k + size p) q)]
  | .either p q =>
    rules i k p ++ rules i (k + size p) q ++ [.or (slot i k p) (slot i (k + size p) q)]
  | .neg p => rules i k p ++ [.not (slot i k p)]
  | .ex a p => rules i k p ++ [.ex (a + 1) (slot i k p)]

private def valid (r : ℕ) : Formula → Prop
  | .input => True
  | .eq a b | .lt a b => a < r ∧ b < r
  | .both p q | .either p q => valid r p ∧ valid r q
  | .neg p => valid r p
  | .ex a p => a < r ∧ valid r p

private def truth (n : ℕ) (P : ℕ → Bool) : Formula → ℕ → Bool
  | .input, t => P t
  | .eq a b, t => decide (dig n t (a + 1) = dig n t (b + 1))
  | .lt a b, t => decide (dig n t (a + 1) < dig n t (b + 1))
  | .both p q, t => truth n P p t && truth n P q t
  | .either p q, t => truth n P p t || truth n P q t
  | .neg p, t => !truth n P p t
  | .ex a p, t => (List.range n).any (fun v => truth n P p (setDig n t (a + 1) v))

private theorem rules_length (f : Formula) (i k : ℕ) : (rules i k f).length = size f := by
  induction f generalizing k <;> simp_all [rules, size, Nat.add_assoc]

private theorem slot_pos (f : Formula) {i k : ℕ} (hi : 1 ≤ i) : 1 ≤ slot i k f := by
  unfold slot
  split <;> omega

private theorem slot_le (f : Formula) {i k : ℕ} (hi : i ≤ k) : slot i k f ≤ k + size f := by
  unfold slot
  split <;> omega

private theorem rules_wf (f : Formula) {r cap i k : ℕ} (hi : 1 ≤ i) (hk : i ≤ k)
    (h : valid r f) : wfAux r cap true k (rules i k f) = true := by
  induction f generalizing k with
  | input => rfl
  | eq a b | lt a b =>
    rcases h with ⟨ha, hb⟩
    simp [rules, wfAux, show a + 1 ≤ r by omega, show b + 1 ≤ r by omega]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    have hkp : i ≤ k + size p := by omega
    have hl := slot_le p hk
    have hr := slot_le q hkp
    simp [rules, wf_append, rules_length, hp hk vp, hq hkp vq, wfAux,
      Nat.add_assoc, slot_pos p (k := k) hi, slot_pos q (k := k + size p) hi,
      show slot i k p ≤ k + (size p + size q) by omega,
      show slot i (k + size p) q ≤ k + (size p + size q) by omega]
  | neg p hp =>
    simp [rules, wf_append, rules_length, hp hk h, wfAux, slot_pos p hi, slot_le p hk]
  | ex a p hp =>
    rcases h with ⟨ha, hp'⟩
    simp [rules, wf_append, rules_length, hp hk hp', wfAux, slot_pos p hi, slot_le p hk,
      show a + 1 ≤ r by omega]

private theorem rules_eval (f : Formula) {n r m i : ℕ} {prv cur : List ℕ} {P : ℕ → Bool}
    (hn : 0 < n) (hi : 1 ≤ i) (hk : i ≤ cur.length) (h : valid r f)
    (hP : getRel cur i = maskOf (n ^ r) P) :
    getRel (grow n r m prv cur (rules i cur.length f)) (slot i cur.length f) =
      maskOf (n ^ r) (truth n P f) := by
  induction f generalizing cur with
  | input => exact hP
  | eq a b =>
    simp only [rules, slot, size, one_ne_zero, ite_false, grow_last, evalRule, truth]
    apply mask_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    simp
  | lt a b =>
    simp only [rules, slot, size, one_ne_zero, ite_false, grow_last, evalRule, truth]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    let left := grow n r m prv cur (rules i cur.length p)
    have hlen : left.length = cur.length + size p := by simp [left, grow_length, rules_length]
    let right := grow n r m prv left (rules i left.length q)
    have hleft := hp hk vp hP
    have hqP : getRel left i = maskOf (n ^ r) P :=
      (grow_get n r m prv cur (rules i cur.length p) hi hk).trans hP
    have hright := hq (by omega : i ≤ left.length) vq hqP
    change getRel right (slot i left.length q) = _ at hright
    have preserve : getRel right (slot i cur.length p) = maskOf (n ^ r) (truth n P p) := by
      rw [grow_get n r m prv left (rules i left.length q) (slot_pos p hi)
        (by rw [hlen]; exact slot_le p hk)]
      exact hleft
    have hs (g : Formula) (hg : size g = size p + size q + 1) :
        slot i cur.length g = right.length + 1 := by
      simp [slot, hg, right, grow_length, rules_length, hlen, Nat.add_assoc]
    simp only [rules, grow_append, truth]
    rw [← hlen]
    change getRel (grow n r m prv right [_]) _ = _
    first | rw [hs (.both p q) rfl, grow_last] | rw [hs (.either p q) rfl, grow_last]
    simp only [evalRule, preserve, hright, mask_and, mask_or]
  | neg p hp | ex a p hp =>
    have vp : valid r p := by first | exact h | exact h.2
    let left := grow n r m prv cur (rules i cur.length p)
    have hs (g : Formula) (hg : size g = size p + 1) :
        slot i cur.length g = left.length + 1 := by
      simp [slot, hg, left, grow_length, rules_length, Nat.add_assoc]
    have hleft := hp hk vp hP
    change getRel left (slot i cur.length p) = _ at hleft
    simp only [rules, grow_append, truth]
    change getRel (grow n r m prv left [_]) _ = _
    first | rw [hs (.neg p) rfl, grow_last] | rw [hs (.ex a p) rfl, grow_last]
    simp only [evalRule, hleft]
    first | exact mask_not _ _ | exact mask_ex hn h.1 _

private def value (n : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  (List.range d).foldl (fun acc j => acc * n + (n - 1 - f j)) 0

private theorem value_succ (n : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    value n f (d + 1) = (n - 1 - f d) + n * value n f d := by
  rw [value, List.range_succ, List.foldl_append]
  simp [value, Nat.mul_comm, Nat.add_comm]

private theorem value_congr {n d : ℕ} {f g : ℕ → ℕ} (h : ∀ j < d, f j = g j) :
    value n f d = value n g d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [value_succ, value_succ, h d (by omega), ih (fun j hj => h j (by omega))]

private theorem value_lt {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (d : ℕ) :
    value n f d < n ^ d := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    rw [value_succ, pow_succ']
    exact join_lt (by omega) ih

private theorem value_exists {n : ℕ} (hn : 0 < n) (d k : ℕ) (hk : k < n ^ d) :
    ∃ f : ℕ → ℕ, (∀ j < d, f j < n) ∧ value n f d = k := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst k
    exact ⟨fun _ => 0, by omega, rfl⟩
  | succ d ih =>
    have hq : k / n < n ^ d := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using hk)
    obtain ⟨f, hf, hval⟩ := ih (k / n) hq
    let g (j : ℕ) := if j = d then n - 1 - k % n else f j
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      by_cases hjd : j = d
      · simp [g, hjd, show n - 1 - k % n < n by omega]
      · simpa [g, hjd] using hf j (by omega)
    · have hfg : value n g d = value n f d :=
        value_congr fun j hj => by simp [g, show j ≠ d by omega]
      have hmod := Nat.mod_lt k hn
      have hd : n - 1 - (n - 1 - k % n) = k % n := by omega
      rw [value_succ, hfg, hval, show g d = n - 1 - k % n by simp [g], hd, Nat.mod_add_div]

private theorem join_eq {n a b x y : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    a + n * x = b + n * y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa only [join_mod ha, join_mod hb] using congrArg (· % n) h,
      by simpa only [join_div hn ha, join_div hn hb] using congrArg (· / n) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem join_next {n a b x y : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    (a + n * x) + 1 = b + n * y ↔
      (x = y ∧ a + 1 = b) ∨ (x + 1 = y ∧ a + 1 = n ∧ b = 0) := by
  by_cases h : a + 1 < n
  · rw [show (a + n * x) + 1 = (a + 1) + n * x by omega, join_eq hn h hb]
    omega
  · have he : a + 1 = n := by omega
    have hj : (a + n * x) + 1 = 0 + n * (x + 1) := by rw [Nat.mul_succ]; omega
    rw [hj, join_eq hn hn hb]
    omega

private def numberAt (n t offset d : ℕ) : ℕ := value n (fun j => dig n t (offset + j + 1)) d

private theorem number_step (n t offset d : ℕ) :
    numberAt n t offset (d + 1) =
      (n - 1 - dig n t (offset + d + 1)) + n * numberAt n t offset d :=
  value_succ n _ d

private theorem digit_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n := Nat.mod_lt _ hn

private def same (offset : ℕ) : ℕ → Formula
  | 0 => .eq 0 0
  | 1 => .eq 0 offset
  | k + 2 => .both (same offset (k + 1)) (.eq (k + 1) (offset + k + 1))

private theorem same_size (offset d : ℕ) (hd : 1 ≤ d) : size (same offset d) = 2 * d - 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [same, size, ih (by omega), size]
      omega

private theorem same_valid {offset d r : ℕ} (hr : offset + d < r) : valid r (same offset d) := by
  induction d with
  | zero => exact ⟨by omega, by omega⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨by omega, by omega⟩
    | succ d => exact ⟨ih (by omega), by simp [valid]; omega⟩

private theorem same_truth {n : ℕ} (hn : 0 < n) (P : ℕ → Bool) (t offset d : ℕ) :
    truth n P (same offset d) t = true ↔ numberAt n t 0 d = numberAt n t offset d := by
  induction d with
  | zero => simp [same, truth, numberAt, value]
  | succ d ih =>
    have ha := digit_lt hn t (d + 1)
    have hb := digit_lt hn t (offset + d + 1)
    have he := @join_eq n (n - 1 - dig n t (d + 1))
      (n - 1 - dig n t (offset + d + 1)) (numberAt n t 0 d) (numberAt n t offset d)
      hn (by omega) (by omega)
    simp only [number_step, Nat.zero_add, he]
    have hbe : n - 1 - dig n t (d + 1) = n - 1 - dig n t (offset + d + 1) ↔
        dig n t (d + 1) = dig n t (offset + d + 1) := by omega
    rw [hbe, ← ih]
    cases d with
    | zero => simp [same, truth]
    | succ d => simp [same, truth, Nat.add_assoc, and_comm]

private def digitNext (a b z : ℕ) : Formula :=
  .both (.lt b a) (.neg (.ex z (.both (.lt b z) (.lt z a))))

private def digitWrap (a b z : ℕ) : Formula :=
  .both (.neg (.ex z (.lt z a))) (.neg (.ex z (.lt b z)))

private theorem not_true (b : Bool) : (!b) = true ↔ b ≠ true := by cases b <;> decide

private theorem digitNext_truth {n a b z : ℕ} (hn : 0 < n) (ha : z ≠ a) (hb : z ≠ b)
    (P : ℕ → Bool) (t : ℕ) :
    truth n P (digitNext a b z) t = true ↔ dig n t (b + 1) + 1 = dig n t (a + 1) := by
  have hm : truth n P (.ex z (.both (.lt b z) (.lt z a))) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha, hb] using h
  change (decide (dig n t (b + 1) < dig n t (a + 1)) &&
    !truth n P (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔ _
  have hno : (!truth n P (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔
      ¬ ∃ v, v < n ∧ dig n t (b + 1) < v ∧ v < dig n t (a + 1) := by
    rw [not_true]
    exact not_congr hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, hno]
  have hnA := digit_lt hn t (a + 1)
  constructor
  · rintro ⟨hlt, hnone⟩
    by_contra he
    exact hnone ⟨dig n t (b + 1) + 1, by omega, by omega, by omega⟩
  · intro he
    exact ⟨by omega, fun ⟨v, _, _, _⟩ => by omega⟩

private theorem digitWrap_truth {n a b z : ℕ} (hn : 0 < n) (ha : z ≠ a) (hb : z ≠ b)
    (P : ℕ → Bool) (t : ℕ) :
    truth n P (digitWrap a b z) t = true ↔ dig n t (a + 1) = 0 ∧ dig n t (b + 1) + 1 = n := by
  have hmin : truth n P (.ex z (.lt z a)) t = true ↔
      ∃ v, v < n ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha] using h
  have hmax : truth n P (.ex z (.lt b z)) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, hb] using h
  change (!truth n P (.ex z (.lt z a)) t && !truth n P (.ex z (.lt b z)) t) = true ↔ _
  have hlo' : (!truth n P (.ex z (.lt z a)) t) = true ↔
      ¬ ∃ v, v < n ∧ v < dig n t (a + 1) := by
    rw [not_true]
    exact not_congr hmin
  have hhi' : (!truth n P (.ex z (.lt b z)) t) = true ↔
      ¬ ∃ v, v < n ∧ dig n t (b + 1) < v := by
    rw [not_true]
    exact not_congr hmax
  simp only [Bool.and_eq_true, hlo', hhi']
  have hnB := digit_lt hn t (b + 1)
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by by_contra he; exact hlo ⟨0, hn, by omega⟩,
      by by_contra he; exact hhi ⟨dig n t (b + 1) + 1, by omega, by omega⟩⟩
  · rintro ⟨he, he'⟩
    exact ⟨fun ⟨v, _, _⟩ => by omega, fun ⟨v, _, _⟩ => by omega⟩

private def successor (offset : ℕ) : ℕ → Formula
  | 0 => digitNext 0 offset (2 * offset)
  | k + 1 => .either
    (.both (same offset (k + 1)) (digitNext (k + 1) (offset + k + 1) (2 * offset)))
    (.both (successor offset k) (digitWrap (k + 1) (offset + k + 1) (2 * offset)))

private theorem successor_size (offset k : ℕ) : size (successor offset k) = k * k + 17 * k + 7 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := same_size offset (k + 1) (by omega)
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    simp only [successor, size, digitNext, digitWrap, hs, ih, hsub]
    ring

private theorem successor_valid {offset k r : ℕ} (hk : k < offset) (hr : 2 * offset < r) :
    valid r (successor offset k) := by
  induction k with
  | zero => simp [successor, digitNext, valid]; omega
  | succ k ih =>
    have hs : valid r (same offset (k + 1)) := same_valid (by omega)
    simp [successor, digitNext, digitWrap, valid, hs, ih (by omega : k < offset)]
    omega

private theorem successor_truth {n offset k : ℕ} (hn : 0 < n) (hk : k < offset)
    (P : ℕ → Bool) (t : ℕ) :
    truth n P (successor offset k) t = true ↔ numberAt n t 0 (k + 1) + 1 =
      numberAt n t offset (k + 1) := by
  induction k with
  | zero =>
    rw [successor, digitNext_truth hn (by omega) (by omega)]
    have ha := digit_lt hn t 1
    have hb := digit_lt hn t (offset + 1)
    simp [numberAt, value, List.range_succ]
    omega
  | succ k ih =>
    have hi := ih (by omega : k < offset)
    have he := same_truth hn P t offset (k + 1)
    have ha := digit_lt hn t (k + 1 + 1)
    have hb := digit_lt hn t (offset + k + 1 + 1)
    have hs := digitNext_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) P t
    have hw := digitWrap_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) P t
    have hjoin := @join_next n (n - 1 - dig n t (k + 1 + 1))
      (n - 1 - dig n t (offset + k + 1 + 1)) (numberAt n t 0 (k + 1))
      (numberAt n t offset (k + 1)) hn (by omega) (by omega)
    simp only [successor, truth, Bool.or_eq_true, Bool.and_eq_true, he, hi, hs, hw]
    rw [number_step n t 0 (k + 1), number_step n t offset (k + 1)]
    simp only [Nat.zero_add, show offset + (k + 1) + 1 = offset + k + 1 + 1 by omega]
    rw [hjoin]
    omega

private def move (offset : ℕ) : ℕ → Formula
  | 0 => .input
  | k + 1 => .ex k (.both (.eq k (offset + k)) (move offset k))

private theorem move_size (offset k : ℕ) : size (move offset k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [move, size, ih]; omega

private theorem move_valid {offset k r : ℕ} (h : offset + k ≤ r) : valid r (move offset k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨by omega, ⟨by omega, by omega⟩, ih (by omega)⟩

private def mixed (n t offset k j : ℕ) : ℕ :=
  dig n t ((if j < k then offset + j else j) + 1)

private theorem mixed_set {n d k t : ℕ} (hn : 0 < n) (hk : k < d) :
    value n (mixed n (setDig n t (k + 1) (dig n t (d + k + 1))) d k) d =
      value n (mixed n t d (k + 1)) d := by
  apply value_congr
  intro j hj
  have hv := digit_lt hn t (d + k + 1)
  by_cases hjk : j < k
  · simp [mixed, hjk, show j < k + 1 by omega, dig_set hn hv, show k ≠ d + j by omega]
  · by_cases he : j = k
    · subst j
      simp [mixed, dig_set hn hv]
    · simp [mixed, hjk, show ¬ j < k + 1 by omega, dig_set hn hv, Ne.symm he]

private theorem move_truth {n d k : ℕ} (hn : 0 < n) (hk : k ≤ d) (p : ℕ → Bool) (t : ℕ) :
    truth n (fun u => p (numberAt n u 0 d)) (move d k) t = p (value n (mixed n t d k) d) := by
  induction k generalizing t with
  | zero =>
    change p (numberAt n t 0 d) = _
    congr 1
    exact value_congr fun j _ => by simp [mixed]
  | succ k ih =>
    have hkd : k < d := by omega
    have hread (v : ℕ) (hv : v < n) :
        dig n (setDig n t (k + 1) v) (k + 1) = v ∧
        dig n (setDig n t (k + 1) v) (d + k + 1) = dig n t (d + k + 1) := by
      simp [dig_set hn hv, show d ≠ 0 by omega]
    apply Bool.eq_iff_iff.mpr
    simp only [move, truth, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, he, hp⟩
      rw [(hread v hv).1, (hread v hv).2] at he
      subst v
      rw [ih (by omega), mixed_set hn hkd] at hp
      exact hp
    · intro hp
      let v := dig n t (d + k + 1)
      have hv : v < n := digit_lt hn t _
      refine ⟨v, hv, ?_, ?_⟩
      · rw [(hread v hv).1, (hread v hv).2]
      · rw [ih (by omega), mixed_set hn hkd]
        exact hp

private theorem move_all {n d : ℕ} (hn : 0 < n) (p : ℕ → Bool) (t : ℕ) :
    truth n (fun u => p (numberAt n u 0 d)) (move d d) t = p (numberAt n t d d) := by
  rw [move_truth hn (Nat.le_refl d)]
  congr 1
  exact value_congr fun j hj => by simp [mixed, hj]

private def close (offset : ℕ) (f : Formula) : ℕ → Formula
  | 0 => f
  | k + 1 => .ex (offset + k) (close offset f k)

private theorem close_size (offset k : ℕ) (f : Formula) : size (close offset f k) = size f + k := by
  induction k with
  | zero => simp [close]
  | succ k ih => simp [close, size, ih, Nat.add_assoc]

private theorem close_valid {offset k r : ℕ} {f : Formula} (h : offset + k ≤ r) (hf : valid r f) :
    valid r (close offset f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ⟨by omega, ih (by omega)⟩

private def preserves (n offset k s t : ℕ) : Prop :=
  ∀ j, j < offset ∨ offset + k ≤ j → dig n s (j + 1) = dig n t (j + 1)

private theorem digits_ext {n r s t : ℕ} (hn : 0 < n) (hs : s < n ^ r) (ht : t < n ^ r)
    (h : ∀ j < r, dig n s (j + 1) = dig n t (j + 1)) : s = t := by
  induction r generalizing s t with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hs ht; omega
  | succ r ih =>
    have hs' : s / n < n ^ r := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using hs)
    have ht' : t / n < n ^ r := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using ht)
    have hq : s / n = t / n := ih hs' ht' fun j hj => by
      rw [← dig_succ, ← dig_succ]
      exact h (j + 1) (by omega)
    have hm : s % n = t % n := by simpa [dig_first] using h 0 (by omega)
    calc
      s = s % n + n * (s / n) := (Nat.mod_add_div s n).symm
      _ = t % n + n * (t / n) := by rw [hm, hq]
      _ = t := Nat.mod_add_div t n

private theorem close_truth {n r t offset k : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (hr : offset + k ≤ r) (P : ℕ → Bool) (f : Formula) :
    truth n P (close offset f k) t = true ↔
      ∃ s, s < n ^ r ∧ preserves n offset k s t ∧ truth n P f s = true := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro h
      exact ⟨t, ht, fun _ _ => rfl, h⟩
    · rintro ⟨s, hs, h, htrue⟩
      have he := digits_ext hn hs ht (fun j _ => h j (by omega))
      simpa [close, he] using htrue
  | succ k ih =>
    have hk : offset + k < r := by omega
    simp only [close, truth, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, htrue⟩
      obtain ⟨s, hs, hsame, hf⟩ :=
        (ih (set_lt hn ht hk hv) (by omega)).mp htrue
      refine ⟨s, hs, ?_, hf⟩
      intro j hj
      rw [hsame j (by omega), dig_set hn hv, ite_eq_right (by omega)]
    · rintro ⟨s, hs, hsame, hf⟩
      let v := dig n s (offset + k + 1)
      have hv : v < n := digit_lt hn s _
      refine ⟨v, hv, (ih (set_lt hn ht hk hv) (by omega)).mpr ⟨s, hs, ?_, hf⟩⟩
      intro j hj
      rw [dig_set hn hv]
      split
      · rename_i h
        rw [← h]
      · exact hsame j (by omega)

private theorem fill_digits {n r t offset k : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (hr : offset + k ≤ r) (f : ℕ → ℕ) (hf : ∀ j < k, f j < n) :
    ∃ s, s < n ^ r ∧ preserves n offset k s t ∧ ∀ j < k, dig n s (offset + j + 1) = f j := by
  induction k with
  | zero => exact ⟨t, ht, fun _ _ => rfl, by omega⟩
  | succ k ih =>
    obtain ⟨s, hs, hsame, hsDigits⟩ := ih (by omega) (fun j hj => hf j (by omega))
    have hv := hf k (by omega)
    refine ⟨setDig n s (offset + k + 1) (f k), set_lt hn hs (by omega) hv, ?_, ?_⟩
    · intro j hj
      rw [dig_set hn hv, ite_eq_right (by omega), hsame j (by omega)]
    · intro j hj
      rw [dig_set hn hv]
      split
      · rename_i he
        rw [show j = k by omega]
      · exact hsDigits j (by omega)

private def lifted (d : ℕ) : Formula :=
  close d (.both (move d d) (successor d (d - 1))) d

private theorem lifted_size_pos (d : ℕ) : 0 < size (lifted d) := by
  simp [lifted, close_size, size]

private theorem lifted_size {d : ℕ} (hd : 1 ≤ d) : size (lifted d) ≤ 5 * d * d + 7 * d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [lifted, close_size, size, move_size, Nat.add_sub_cancel, successor_size]
  have hk : k ≤ k * k := by
    cases k with
    | zero => rfl
    | succ k => rw [Nat.mul_succ]; omega
  nlinarith

private theorem lifted_valid {d r : ℕ} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) :
    valid r (lifted d) :=
  close_valid (by omega) ⟨move_valid (by omega), successor_valid (by omega) (by omega)⟩

private theorem lifted_truth {n r t d : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (p : ℕ → Bool) :
    truth n (fun u => p (numberAt n u 0 d)) (lifted d) t =
      (decide (numberAt n t 0 d + 1 < n ^ d) && p (numberAt n t 0 d + 1)) := by
  have hsucc (s : ℕ) := successor_truth (offset := d) (k := d - 1) hn (by omega)
    (fun u => p (numberAt n u 0 d)) s
  have hstep : d - 1 + 1 = d := by omega
  simp only [hstep] at hsucc
  have hfirst (s : ℕ) (h : preserves n d d s t) : numberAt n s 0 d = numberAt n t 0 d :=
    value_congr fun j hj => by simpa using h j (Or.inl hj)
  apply Bool.eq_iff_iff.mpr
  unfold lifted
  rw [close_truth hn ht (by omega : d + d ≤ r)]
  simp only [truth, Bool.and_eq_true, move_all hn, hsucc, decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, h, hp, hnext⟩
    rw [hfirst s h] at hnext
    rw [hnext]
    exact ⟨value_lt hn _ _, hp⟩
  · rintro ⟨hbound, hp⟩
    obtain ⟨f, hf, he⟩ := value_exists hn d (numberAt n t 0 d + 1) hbound
    obtain ⟨s, hs, hsame, hfd⟩ := fill_digits (offset := d) hn ht (by omega) f hf
    have hvalue : numberAt n s d d = value n f d := value_congr hfd
    refine ⟨s, hs, hsame, ?_, ?_⟩
    · rw [hvalue, he]
      exact hp
    · rw [hfirst s hsame, hvalue, he]

private theorem build_successor (d r : ℕ) (A : List Rule) (i : ℕ) (hd : 1 ≤ d)
    (hr : 2 * d + 1 ≤ r) (hi : 1 ≤ i) (hA : i ≤ A.length) :
    ∃ Bk : List Rule, Bk ≠ [] ∧ Bk.length ≤ 5 * d * d + 7 * d ∧
      wfAux r (A ++ Bk).length true A.length Bk = true ∧
      ∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
        getRel (round n r m (A ++ Bk) prv) i = maskOf (n ^ r) (fun t => p (numberAt n t 0 d)) →
        getRel (round n r m (A ++ Bk) prv) (A ++ Bk).length = maskOf (n ^ r)
          (fun t => decide (numberAt n t 0 d + 1 < n ^ d) && p (numberAt n t 0 d + 1)) := by
  let Bk := rules i A.length (lifted d)
  have hlen : Bk.length = size (lifted d) := rules_length _ _ _
  have hv := lifted_valid hd hr
  have hslot : slot i A.length (lifted d) = (A ++ Bk).length := by
    simp [slot, (lifted_size_pos d).ne', hlen]
  refine ⟨Bk, ?_, by rw [hlen]; exact lifted_size hd, rules_wf _ hi hA hv, ?_⟩
  · intro he
    rw [he] at hlen
    have hp := lifted_size_pos d
    simp at hlen
    omega
  · intro n m prv p hn hp
    let cur := round n r m A prv
    have hc : cur.length = A.length := by
      change (grow n r m prv [] A).length = A.length
      simp [grow_length]
    have hround : round n r m (A ++ Bk) prv = grow n r m prv cur Bk :=
      grow_append n r m prv [] A Bk
    rw [hround, grow_get n r m prv cur Bk hi (hc.symm ▸ hA)] at hp
    have hsem := rules_eval (lifted d) (m := m) (prv := prv) hn hi (hc.symm ▸ hA) hv hp
    rw [hc] at hsem
    rw [hround, ← hslot, hsem]
    exact mask_congr fun _ ht => lifted_truth (by omega) ht hd hr p

end PEqualNP.Outside.L_lib_24759

theorem PEqualNP.Outside.L_lib_24759 : (∀ (d r : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (i : ℕ), 1 ≤ d → 2 * d + 1 ≤ r → 1 ≤ i → i ≤ A.length →
  ∃ Bk : List PEqualNP.UniformTemplate.Rule, Bk ≠ [] ∧ Bk.length ≤ 5 * d * d + 7 * d ∧
    PEqualNP.UniformTemplate.wfAux r (A ++ Bk).length true A.length Bk = true ∧
    ∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) i = PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => p ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0)) →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) (A ++ Bk).length =
        PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => decide ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 + 1 < n ^ d) && p ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 + 1))) := by
  intro d r A i hd hr hi hA
  simpa [PEqualNP.Outside.L_lib_24759.numberAt, PEqualNP.Outside.L_lib_24759.value] using
    PEqualNP.Outside.L_lib_24759.build_successor d r A i hd hr hi hA
