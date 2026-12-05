import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24718_aux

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

private inductive Fm where
  | rel (i : ℕ)
  | E (a b : ℕ)
  | eq (a b : ℕ)
  | lt (a b : ℕ)
  | both (p q : Fm)
  | either (p q : Fm)
  | neg (p : Fm)
  | ex (a : ℕ) (p : Fm)

private def size : Fm → ℕ
  | .rel _ | .E _ _ | .eq _ _ | .lt _ _ => 1
  | .both p q | .either p q => size p + size q + 1
  | .neg p | .ex _ p => size p + 1

private theorem size_pos (f : Fm) : 1 ≤ size f := by
  cases f <;> simp [size]

private def rules (k : ℕ) : Fm → List Rule
  | .rel i => [.and i i]
  | .E a b => [.E (a + 1) (b + 1)]
  | .eq a b => [.eq (a + 1) (b + 1)]
  | .lt a b => [.lt (a + 1) (b + 1)]
  | .both p q =>
    rules k p ++ rules (k + size p) q ++ [.and (k + size p) (k + size p + size q)]
  | .either p q =>
    rules k p ++ rules (k + size p) q ++ [.or (k + size p) (k + size p + size q)]
  | .neg p => rules k p ++ [.not (k + size p)]
  | .ex a p => rules k p ++ [.ex (a + 1) (k + size p)]

private def valid (r K : ℕ) : Fm → Prop
  | .rel i => 1 ≤ i ∧ i ≤ K
  | .E a b | .eq a b | .lt a b => a < r ∧ b < r
  | .both p q | .either p q => valid r K p ∧ valid r K q
  | .neg p => valid r K p
  | .ex a p => a < r ∧ valid r K p

private def truth (n m : ℕ) (σ : ℕ → ℕ → Bool) : Fm → ℕ → Bool
  | .rel i, t => σ i t
  | .E a b, t => adj m (dig n t (a + 1)) (dig n t (b + 1))
  | .eq a b, t => decide (dig n t (a + 1) = dig n t (b + 1))
  | .lt a b, t => decide (dig n t (a + 1) < dig n t (b + 1))
  | .both p q, t => truth n m σ p t && truth n m σ q t
  | .either p q, t => truth n m σ p t || truth n m σ q t
  | .neg p, t => !truth n m σ p t
  | .ex a p, t => (List.range n).any (fun v => truth n m σ p (setDig n t (a + 1) v))

private theorem rules_length (f : Fm) (k : ℕ) : (rules k f).length = size f := by
  induction f generalizing k <;> simp_all [rules, size, Nat.add_assoc]

private theorem rules_wf (f : Fm) {r D K k : ℕ} (hk : K ≤ k)
    (h : valid r K f) : wfAux r D true k (rules k f) = true := by
  induction f generalizing k with
  | rel i =>
    rcases h with ⟨h1, h2⟩
    simp [rules, wfAux, h1, show i ≤ k by omega]
  | E a b | eq a b | lt a b =>
    rcases h with ⟨ha, hb⟩
    simp [rules, wfAux, show a + 1 ≤ r by omega, show b + 1 ≤ r by omega]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    have h1 := size_pos p
    have h2 := size_pos q
    simp [rules, wf_append, rules_length, hp hk vp, hq (by omega : K ≤ k + size p) vq, wfAux,
      Nat.add_assoc]
    omega
  | neg p hp =>
    have h1 := size_pos p
    simp [rules, wf_append, rules_length, hp hk h, wfAux]
    omega
  | ex a p hp =>
    rcases h with ⟨ha, hp'⟩
    have h1 := size_pos p
    simp [rules, wf_append, rules_length, hp hk hp', wfAux, show a + 1 ≤ r by omega]
    omega

private theorem rules_eval (f : Fm) {n r m K : ℕ} {prv cur : List ℕ} {σ : ℕ → ℕ → Bool}
    (hn : 0 < n) (hK : K ≤ cur.length) (h : valid r K f)
    (hσ : ∀ i, 1 ≤ i → i ≤ K → getRel cur i = maskOf (n ^ r) (σ i)) :
    getRel (grow n r m prv cur (rules cur.length f)) (cur.length + size f) =
      maskOf (n ^ r) (truth n m σ f) := by
  induction f generalizing cur with
  | rel i =>
    rcases h with ⟨h1, h2⟩
    simp only [rules, size, grow_last, evalRule, truth]
    rw [hσ i h1 h2, mask_and]
    exact mask_congr fun t _ => Bool.and_self _
  | E a b =>
    simp only [rules, size, grow_last, evalRule, truth]
  | eq a b =>
    simp only [rules, size, grow_last, evalRule, truth]
    apply mask_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    simp
  | lt a b =>
    simp only [rules, size, grow_last, evalRule, truth]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    let left := grow n r m prv cur (rules cur.length p)
    have hlen : left.length = cur.length + size p := by simp [left, grow_length, rules_length]
    have hσ' : ∀ i, 1 ≤ i → i ≤ K → getRel left i = maskOf (n ^ r) (σ i) := fun i h1 h2 =>
      (grow_get n r m prv cur (rules cur.length p) h1 (by omega)).trans (hσ i h1 h2)
    have hleft := hp hK vp hσ
    have hright := hq (by omega : K ≤ left.length) vq hσ'
    let right := grow n r m prv left (rules left.length q)
    change getRel right (left.length + size q) = _ at hright
    have hrlen : right.length = cur.length + size p + size q := by
      simp [right, grow_length, rules_length, hlen]
    have preserve : getRel right (cur.length + size p) = maskOf (n ^ r) (truth n m σ p) := by
      rw [grow_get n r m prv left (rules left.length q) (by have := size_pos p; omega)
        (by omega)]
      exact hleft
    simp only [rules, grow_append, truth]
    rw [← hlen]
    change getRel (grow n r m prv right [_]) _ = _
    have hs : cur.length + (size p + size q + 1) = right.length + 1 := by omega
    first
      | (simp only [size]; rw [hs, grow_last])
    simp only [evalRule]
    rw [show left.length + size q = cur.length + size p + size q by omega] at hright
    rw [show cur.length + size p = left.length by omega] at preserve
    first
      | (rw [preserve, show left.length + size q = cur.length + size p + size q by omega,
          hright, mask_and])
      | (rw [preserve, show left.length + size q = cur.length + size p + size q by omega,
          hright, mask_or])
  | neg p hp | ex a p hp =>
    have vp : valid r K p := by first | exact h | exact h.2
    let left := grow n r m prv cur (rules cur.length p)
    have hlen : left.length = cur.length + size p := by simp [left, grow_length, rules_length]
    have hleft := hp hK vp hσ
    change getRel left (cur.length + size p) = _ at hleft
    simp only [rules, grow_append, truth]
    change getRel (grow n r m prv left [_]) _ = _
    have hs : cur.length + (size p + 1) = left.length + 1 := by omega
    simp only [size]
    rw [hs, grow_last]
    simp only [evalRule]
    rw [hleft]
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

private def same (offset : ℕ) : ℕ → Fm
  | 0 => .eq 0 0
  | 1 => .eq 0 offset
  | k + 2 => .both (same offset (k + 1)) (.eq (k + 1) (offset + k + 1))

private theorem same_valid {offset d r K : ℕ} (hr : offset + d < r) : valid r K (same offset d) := by
  induction d with
  | zero => exact ⟨by omega, by omega⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨by omega, by omega⟩
    | succ d => exact ⟨ih (by omega), by simp [valid]; omega⟩

private theorem same_truth {n : ℕ} (hn : 0 < n) (m : ℕ) (σ : ℕ → ℕ → Bool) (t offset d : ℕ) :
    truth n m σ (same offset d) t = true ↔ numberAt n t 0 d = numberAt n t offset d := by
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

private def digitNext (a b z : ℕ) : Fm :=
  .both (.lt b a) (.neg (.ex z (.both (.lt b z) (.lt z a))))

private def digitWrap (a b z : ℕ) : Fm :=
  .both (.neg (.ex z (.lt z a))) (.neg (.ex z (.lt b z)))

private theorem not_true (b : Bool) : (!b) = true ↔ b ≠ true := by cases b <;> decide

private theorem digitNext_truth {n a b z : ℕ} (hn : 0 < n) (ha : z ≠ a) (hb : z ≠ b)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (digitNext a b z) t = true ↔ dig n t (b + 1) + 1 = dig n t (a + 1) := by
  have hm : truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha, hb] using h
  change (decide (dig n t (b + 1) < dig n t (a + 1)) &&
    !truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔ _
  have hno : (!truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔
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
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (digitWrap a b z) t = true ↔ dig n t (a + 1) = 0 ∧ dig n t (b + 1) + 1 = n := by
  have hmin : truth n m σ (.ex z (.lt z a)) t = true ↔
      ∃ v, v < n ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha] using h
  have hmax : truth n m σ (.ex z (.lt b z)) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, hb] using h
  change (!truth n m σ (.ex z (.lt z a)) t && !truth n m σ (.ex z (.lt b z)) t) = true ↔ _
  have hlo' : (!truth n m σ (.ex z (.lt z a)) t) = true ↔
      ¬ ∃ v, v < n ∧ v < dig n t (a + 1) := by
    rw [not_true]
    exact not_congr hmin
  have hhi' : (!truth n m σ (.ex z (.lt b z)) t) = true ↔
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

private def successor (offset : ℕ) : ℕ → Fm
  | 0 => digitNext 0 offset (2 * offset)
  | k + 1 => .either
    (.both (same offset (k + 1)) (digitNext (k + 1) (offset + k + 1) (2 * offset)))
    (.both (successor offset k) (digitWrap (k + 1) (offset + k + 1) (2 * offset)))

private theorem successor_valid {offset k r K : ℕ} (hk : k < offset) (hr : 2 * offset < r) :
    valid r K (successor offset k) := by
  induction k with
  | zero => simp [successor, digitNext, valid]; omega
  | succ k ih =>
    have hs : valid r K (same offset (k + 1)) := same_valid (by omega)
    simp [successor, digitNext, digitWrap, valid, hs, ih (by omega : k < offset)]
    omega

private theorem successor_truth {n offset k : ℕ} (hn : 0 < n) (hk : k < offset)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (successor offset k) t = true ↔ numberAt n t 0 (k + 1) + 1 =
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
    have he := same_truth hn m σ t offset (k + 1)
    have ha := digit_lt hn t (k + 1 + 1)
    have hb := digit_lt hn t (offset + k + 1 + 1)
    have hs := digitNext_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) m σ t
    have hw := digitWrap_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) m σ t
    have hjoin := @join_next n (n - 1 - dig n t (k + 1 + 1))
      (n - 1 - dig n t (offset + k + 1 + 1)) (numberAt n t 0 (k + 1))
      (numberAt n t offset (k + 1)) hn (by omega) (by omega)
    simp only [successor, truth, Bool.or_eq_true, Bool.and_eq_true, he, hi, hs, hw]
    rw [number_step n t 0 (k + 1), number_step n t offset (k + 1)]
    simp only [Nat.zero_add, show offset + (k + 1) + 1 = offset + k + 1 + 1 by omega]
    rw [hjoin]
    omega

private def close (offset : ℕ) (f : Fm) : ℕ → Fm
  | 0 => f
  | k + 1 => .ex (offset + k) (close offset f k)

private theorem close_valid {offset k r K : ℕ} {f : Fm} (h : offset + k ≤ r) (hf : valid r K f) :
    valid r K (close offset f k) := by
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
    (hr : offset + k ≤ r) (m : ℕ) (σ : ℕ → ℕ → Bool) (f : Fm) :
    truth n m σ (close offset f k) t = true ↔
      ∃ s, s < n ^ r ∧ preserves n offset k s t ∧ truth n m σ f s = true := by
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

private theorem numberAt_lt {n : ℕ} (hn : 0 < n) (t offset d : ℕ) : numberAt n t offset d < n ^ d :=
  value_lt hn _ d

private theorem closeA_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (f : Fm) (g : ℕ → ℕ → Bool)
    (hf : ∀ s, s < n ^ r → truth n m σ f s = g (numberAt n s 0 d) (numberAt n s d d)) :
    truth n m σ (close 0 f d) t = true ↔ ∃ x, x < n ^ d ∧ g x (numberAt n t d d) = true := by
  rw [close_truth hn ht (by omega : 0 + d ≤ r)]
  constructor
  · rintro ⟨s, hs, hpre, htr⟩
    have hB : numberAt n s d d = numberAt n t d d :=
      value_congr fun j _ => hpre (d + j) (Or.inr (by omega))
    rw [hf s hs, hB] at htr
    exact ⟨_, value_lt hn _ _, htr⟩
  · rintro ⟨x, hx, hg⟩
    obtain ⟨f', hf', he⟩ := value_exists hn d x hx
    obtain ⟨s, hs, hpre, hdig⟩ := fill_digits (offset := 0) hn ht (by omega) f' hf'
    have hA : numberAt n s 0 d = x := by
      rw [← he]; exact value_congr fun j hj => hdig j hj
    have hB : numberAt n s d d = numberAt n t d d :=
      value_congr fun j _ => hpre (d + j) (Or.inr (by omega))
    exact ⟨s, hs, hpre, by rw [hf s hs, hA, hB]; exact hg⟩

private theorem closeB_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (f : Fm) (g : ℕ → ℕ → Bool)
    (hf : ∀ s, s < n ^ r → truth n m σ f s = g (numberAt n s 0 d) (numberAt n s d d)) :
    truth n m σ (close d f d) t = true ↔ ∃ y, y < n ^ d ∧ g (numberAt n t 0 d) y = true := by
  rw [close_truth hn ht (by omega : d + d ≤ r)]
  constructor
  · rintro ⟨s, hs, hpre, htr⟩
    have hA : numberAt n s 0 d = numberAt n t 0 d :=
      value_congr fun j hj => hpre (0 + j) (Or.inl (by omega))
    rw [hf s hs, hA] at htr
    exact ⟨_, value_lt hn _ _, htr⟩
  · rintro ⟨y, hy, hg⟩
    obtain ⟨f', hf', he⟩ := value_exists hn d y hy
    obtain ⟨s, hs, hpre, hdig⟩ := fill_digits (offset := d) hn ht (by omega) f' hf'
    have hB : numberAt n s d d = y := by
      rw [← he]; exact value_congr fun j hj => hdig j hj
    have hA : numberAt n s 0 d = numberAt n t 0 d :=
      value_congr fun j hj => hpre (0 + j) (Or.inl (by omega))
    exact ⟨s, hs, hpre, by rw [hf s hs, hA, hB]; exact hg⟩

private theorem same_dec {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (d s : ℕ) :
    truth n m σ (same d d) s = decide (numberAt n s 0 d = numberAt n s d d) := by
  apply Bool.eq_iff_iff.mpr
  rw [same_truth hn m σ s d d]
  simp

private theorem succ_dec {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    truth n m σ (successor d (d - 1)) s = decide (numberAt n s 0 d + 1 = numberAt n s d d) := by
  apply Bool.eq_iff_iff.mpr
  rw [successor_truth hn (by omega) m σ s, show d - 1 + 1 = d by omega]
  simp

private def copyAB (d : ℕ) (φ : Fm) : Fm := close 0 (.both φ (same d d)) d

private def shiftP (d : ℕ) (φ : Fm) : Fm := close d (.both (copyAB d φ) (successor d (d - 1))) d

private def shiftM (d : ℕ) (φ : Fm) : Fm :=
  close d (.both (same d d) (close 0 (.both φ (successor d (d - 1))) d)) d

private theorem copyAB_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (copyAB d φ) t = p (numberAt n t d d) := by
  apply Bool.eq_iff_iff.mpr
  unfold copyAB
  rw [closeA_truth hn ht hr _ (fun x y => p x && decide (x = y))
    (fun s hs => by simp only [truth, hφ s hs, same_dec hn])]
  constructor
  · rintro ⟨x, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.2]; exact h.1
  · intro h
    exact ⟨numberAt n t d d, numberAt_lt hn t d d, by simp [h]⟩

private theorem shiftP_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (shiftP d φ) t =
      (decide (numberAt n t 0 d + 1 < n ^ d) && p (numberAt n t 0 d + 1)) := by
  apply Bool.eq_iff_iff.mpr
  unfold shiftP
  rw [closeB_truth hn ht (by omega) _ (fun x y => p y && decide (x + 1 = y))
    (fun s hs => by simp only [truth, copyAB_truth hn hs (by omega) φ p hφ, succ_dec hn hd])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hp, he⟩
    subst he
    exact ⟨hy, hp⟩
  · rintro ⟨hy, hp⟩
    exact ⟨_, hy, hp, rfl⟩

private theorem predB_truth {n r s d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hs : s < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (close 0 (.both φ (successor d (d - 1))) d) s =
      (decide (1 ≤ numberAt n s d d) && p (numberAt n s d d - 1)) := by
  apply Bool.eq_iff_iff.mpr
  rw [closeA_truth hn hs (by omega) _ (fun x y => p x && decide (x + 1 = y))
    (fun u hu => by simp only [truth, hφ u hu, succ_dec hn hd])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, _, hp, he⟩
    refine ⟨by omega, ?_⟩
    rw [← he, Nat.add_sub_cancel]
    exact hp
  · rintro ⟨h1, hp⟩
    have hB := numberAt_lt hn s d d
    exact ⟨numberAt n s d d - 1, by omega, hp, by omega⟩

private theorem shiftM_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (shiftM d φ) t =
      (decide (1 ≤ numberAt n t 0 d) && p (numberAt n t 0 d - 1)) := by
  apply Bool.eq_iff_iff.mpr
  unfold shiftM
  rw [closeB_truth hn ht (by omega) _
    (fun x y => decide (x = y) && (decide (1 ≤ y) && p (y - 1)))
    (fun s hs => by simp only [truth, same_dec hn, predB_truth hn hs hd hr φ p hφ])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, _, he, h1, hp⟩
    subst he
    exact ⟨h1, hp⟩
  · rintro ⟨h1, hp⟩
    exact ⟨_, numberAt_lt hn _ _ _, rfl, h1, hp⟩

private def shiftPn (d : ℕ) (φ : Fm) : ℕ → Fm
  | 0 => φ
  | o + 1 => shiftP d (shiftPn d φ o)

private def shiftMn (d : ℕ) (φ : Fm) : ℕ → Fm
  | 0 => φ
  | o + 1 => shiftM d (shiftMn d φ o)

private theorem shiftPn_truth {n r d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    ∀ o s, s < n ^ r → truth n m σ (shiftPn d φ o) s =
      (decide (numberAt n s 0 d + o < n ^ d) && p (numberAt n s 0 d + o)) := by
  intro o
  induction o with
  | zero =>
    intro s hs
    simp [shiftPn, hφ s hs, numberAt_lt hn s 0 d]
  | succ o ih =>
    intro s hs
    rw [shiftPn, shiftP_truth hn hs hd hr _ (fun x => decide (x + o < n ^ d) && p (x + o)) ih]
    rw [show numberAt n s 0 d + 1 + o = numberAt n s 0 d + (o + 1) by omega]
    by_cases h : numberAt n s 0 d + (o + 1) < n ^ d
    · simp [h, show numberAt n s 0 d + 1 < n ^ d by omega]
    · simp [h]

private theorem shiftMn_truth {n r d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    ∀ o s, s < n ^ r → truth n m σ (shiftMn d φ o) s =
      (decide (o ≤ numberAt n s 0 d) && p (numberAt n s 0 d - o)) := by
  intro o
  induction o with
  | zero =>
    intro s hs
    simp [shiftMn, hφ s hs]
  | succ o ih =>
    intro s hs
    rw [shiftMn, shiftM_truth hn hs hd hr _ (fun x => decide (o ≤ x) && p (x - o)) ih]
    rw [show numberAt n s 0 d - 1 - o = numberAt n s 0 d - (o + 1) by omega]
    by_cases h : o + 1 ≤ numberAt n s 0 d
    · simp [h, show 1 ≤ numberAt n s 0 d by omega, show o ≤ numberAt n s 0 d - 1 by omega]
    · by_cases h1 : 1 ≤ numberAt n s 0 d
      · simp [h, h1, show ¬ o ≤ numberAt n s 0 d - 1 by omega]
      · simp [h, h1]

private theorem copyAB_valid {d r K : ℕ} {φ : Fm} (hr : 2 * d + 1 ≤ r) (h : valid r K φ) :
    valid r K (copyAB d φ) :=
  close_valid (by omega) ⟨h, same_valid (by omega)⟩

private theorem shiftP_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : valid r K (shiftP d φ) :=
  close_valid (by omega) ⟨copyAB_valid hr h, successor_valid (by omega) (by omega)⟩

private theorem shiftM_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : valid r K (shiftM d φ) :=
  close_valid (by omega) ⟨same_valid (by omega),
    close_valid (by omega) ⟨h, successor_valid (by omega) (by omega)⟩⟩

private theorem shiftPn_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : ∀ o, valid r K (shiftPn d φ o)
  | 0 => h
  | o + 1 => shiftP_valid hd hr (shiftPn_valid hd hr h o)

private theorem shiftMn_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : ∀ o, valid r K (shiftMn d φ o)
  | 0 => h
  | o + 1 => shiftM_valid hd hr (shiftMn_valid hd hr h o)

private def TT : Fm := .eq 0 0
private def FF : Fm := .neg (.eq 0 0)

private theorem TT_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (t : ℕ) : truth n m σ TT t = true := by
  simp [TT, truth]

private theorem FF_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (t : ℕ) : truth n m σ FF t = false := by
  simp [FF, truth]

private def boolFn : ℕ → ((ℕ → Bool) → Bool) → (ℕ → Fm) → Fm
  | 0, f, _ => if f (fun _ => false) then TT else FF
  | N + 1, f, x =>
    .either (.both (x N) (boolFn N (fun v => f (Function.update v N true)) x))
      (.both (.neg (x N)) (boolFn N (fun v => f (Function.update v N false)) x))

private theorem boolFn_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (x : ℕ → Fm) (t : ℕ) :
    ∀ (N : ℕ) (f : (ℕ → Bool) → Bool), truth n m σ (boolFn N f x) t =
      f (fun i => if i < N then truth n m σ (x i) t else false)
  | 0, f => by
    have h0 : (fun i : ℕ => if i < 0 then truth n m σ (x i) t else false) = fun _ => false := by
      funext i; simp
    rw [h0]
    unfold boolFn
    split
    · rename_i h; rw [TT_truth, h]
    · rename_i h; rw [FF_truth]; simpa using h
  | N + 1, f => by
    simp only [boolFn, truth, boolFn_truth x t N]
    have hupd (b : Bool) (hb : truth n m σ (x N) t = b) :
        Function.update (fun i => if i < N then truth n m σ (x i) t else false) N b =
          (fun i => if i < N + 1 then truth n m σ (x i) t else false) := by
      funext i
      rcases Nat.lt_trichotomy i N with h | h | h
      · simp [Function.update_of_ne (by omega : i ≠ N), h, show i < N + 1 by omega]
      · subst h; simp [hb]
      · simp [Function.update_of_ne (by omega : i ≠ N), show ¬ i < N by omega,
          show ¬ i < N + 1 by omega]
    cases hb : truth n m σ (x N) t
    · rw [← hupd false hb]; simp
    · rw [← hupd true hb]; simp

private theorem boolFn_valid {r K : ℕ} (hr : 1 ≤ r) (x : ℕ → Fm) :
    ∀ (N : ℕ) (f : (ℕ → Bool) → Bool), (∀ i, i < N → valid r K (x i)) → valid r K (boolFn N f x)
  | 0, f, _ => by
    unfold boolFn
    split <;> simp [TT, FF, valid] <;> omega
  | N + 1, f, h => by
    have hx := h N (by omega)
    have hr' : ∀ g, valid r K (boolFn N g x) := fun g =>
      boolFn_valid hr x N g (fun i hi => h i (by omega))
    exact ⟨⟨hx, hr' _⟩, ⟨hx, hr' _⟩⟩

private def sem (n d a : ℕ) (nf : Bool) (Fl : ℕ → Bool) (Cl : ℕ → ℕ → Bool) (i t : ℕ) : Bool :=
  if i = 1 then true else if i = 2 then nf else if i < 3 + a then Fl (i - 3)
  else Cl (numberAt n t 0 d) (i - 3 - a)

private def nbF (a d ρ j b : ℕ) : Fm :=
  if ρ ≤ j then shiftPn d (.rel (3 + a + b)) (j - ρ) else shiftMn d (.rel (3 + a + b)) (ρ - j)

private def nbT (N d ρ : ℕ) (Cl : ℕ → ℕ → Bool) (x j b : ℕ) : Bool :=
  decide (ρ ≤ x + j ∧ x + j < N ^ d + ρ) && Cl (x + j - ρ) b

private theorem nbF_truth {n r d a ρ m : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (j b t : ℕ) (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (nbF a d ρ j b) t = nbT n d ρ Cl (numberAt n t 0 d) j b := by
  have hφ : ∀ s, s < n ^ r → truth n m (sem n d a nf Fl Cl) (.rel (3 + a + b)) s =
      (fun x => Cl x b) (numberAt n s 0 d) := by
    intro s _
    simp only [truth, sem]
    rw [if_neg (show ¬ 3 + a + b = 1 by omega), if_neg (show ¬ 3 + a + b = 2 by omega), if_neg (show ¬ 3 + a + b < 3 + a by omega),
      show 3 + a + b - 3 - a = b by omega]
  have hlt := numberAt_lt hn t 0 d
  unfold nbF nbT
  split
  · rename_i h
    rw [shiftPn_truth hn hd hr _ (fun x => Cl x b) hφ _ t ht,
      show numberAt n t 0 d + (j - ρ) = numberAt n t 0 d + j - ρ by omega]
    congr 1
    exact decide_eq_decide.mpr (by constructor <;> intro <;> omega)
  · rename_i h
    rw [shiftMn_truth hn hd hr _ (fun x => Cl x b) hφ _ t ht,
      show numberAt n t 0 d - (ρ - j) = numberAt n t 0 d + j - ρ by omega]
    congr 1
    exact decide_eq_decide.mpr (by constructor <;> intro <;> omega)

private theorem nbF_valid {r d a c ρ : ℕ} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (j b : ℕ)
    (hb : b < c) : valid r (a + c + 2) (nbF a d ρ j b) := by
  have hφ : valid r (a + c + 2) (.rel (3 + a + b)) := ⟨by omega, by omega⟩
  unfold nbF
  split
  · exact shiftPn_valid hd hr hφ _
  · exact shiftMn_valid hd hr hφ _

private theorem divmod_pair {c j b : ℕ} (hb : b < c) : (j * c + b) / c = j ∧ (j * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < c), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem pair_lt {M c j b : ℕ} (hj : j < M) (hb : b < c) : j * c + b < M * c := by
  have : (j + 1) * c ≤ M * c := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private def probeF (a c d ρ : ℕ) (Pj : (ℕ → Bool) → Bool) : Fm :=
  close 0 (boolFn ((2 * ρ + 1) * c) Pj (fun x => nbF a d ρ (x / c) (x % c))) d

private theorem probeF_truth {n r d a c ρ m : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (Pj : (ℕ → Bool) → Bool) (t : ℕ)
    (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (probeF a c d ρ Pj) t =
      (List.range (n ^ d)).any (fun x => Pj (fun i => if i < (2 * ρ + 1) * c then
        nbT n d ρ Cl x (i / c) (i % c) else false)) := by
  apply Bool.eq_iff_iff.mpr
  unfold probeF
  rw [closeA_truth hn ht (by omega) _ (fun x _ => Pj (fun i => if i < (2 * ρ + 1) * c then
        nbT n d ρ Cl x (i / c) (i % c) else false))
    (fun s hs => by
      rw [boolFn_truth]
      congr 1
      funext i
      split
      · rw [nbF_truth hn hd hr _ _ s hs]
      · rfl)]
  simp only [List.any_eq_true, List.mem_range]

private theorem probeF_valid {r d a c ρ : ℕ} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (Pj : (ℕ → Bool) → Bool) : valid r (a + c + 2) (probeF a c d ρ Pj) := by
  unfold probeF
  refine close_valid (by omega) (boolFn_valid (by omega) _ _ _ fun i hi => ?_)
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hi
    · exact h
  exact nbF_valid hd hr _ _ (Nat.mod_lt _ hc)

private def inrF (z : ℕ) : ℕ → Fm
  | 0 => TT
  | k + 1 => .both (inrF z k) (.neg (.ex z (.lt k z)))

private theorem isMax_truth {n m z k : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hk : k < z) (t : ℕ) :
    truth n m σ (.neg (.ex z (.lt k z))) t = true ↔ dig n t (k + 1) = n - 1 := by
  have hd := digit_lt hn t (k + 1)
  have hset (v : ℕ) (hv : v < n) :
      decide (dig n (setDig n t (z + 1) v) (k + 1) < dig n (setDig n t (z + 1) v) (z + 1)) =
        decide (dig n t (k + 1) < v) := by
    rw [dig_set hn hv, dig_set hn hv, if_neg (show ¬ z = k by omega), if_pos rfl]
  simp only [truth, Bool.not_eq_true', List.any_eq_false, List.mem_range]
  constructor
  · intro h
    by_contra hne
    have := h (n - 1) (by omega)
    rw [hset (n - 1) (by omega)] at this
    simp at this
    omega
  · intro h v hv
    rw [hset v hv]
    simp
    omega

private theorem inrF_truth {n m z : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (t : ℕ) :
    ∀ k, k ≤ z → (truth n m σ (inrF z k) t = true ↔ ∀ j, j < k → dig n t (j + 1) = n - 1)
  | 0, _ => by simp [inrF, TT_truth]
  | k + 1, hk => by
    have ih := inrF_truth (σ := σ) (m := m) (z := z) hn t k (by omega)
    have hmax := isMax_truth (σ := σ) (m := m) hn (show k < z by omega) t
    change (truth n m σ (inrF z k) t && truth n m σ (.neg (.ex z (.lt k z))) t) = true ↔ _
    rw [Bool.and_eq_true, ih, hmax]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h1 j h
      · subst h; exact h2
    · intro h
      exact ⟨fun j hj => h j (by omega), h k (by omega)⟩

private theorem inrF_valid {r K z : ℕ} (hz : z < r) : ∀ k, k ≤ z → valid r K (inrF z k)
  | 0, _ => by simp [inrF, TT, valid]; omega
  | k + 1, hk => ⟨inrF_valid hz k (by omega), hz, by omega, hz⟩

private theorem value_zero_iff {n : ℕ} (f : ℕ → ℕ) (hf : ∀ j, f j < n) :
    ∀ e, value n f e = 0 ↔ ∀ j, j < e → f j = n - 1
  | 0 => by simp [value]
  | e + 1 => by
    rw [value_succ, Nat.add_eq_zero_iff, Nat.mul_eq_zero, value_zero_iff f hf e]
    have hfe := hf e
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h2 j h
        · subst h; omega
    · intro h
      exact ⟨by have := h e (by omega); omega, Or.inr fun j hj => h j (by omega)⟩

private theorem init_arith {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (hf : ∀ j, f j < n) (e : ℕ) :
    (value n f (e + 1 + 1) < n * n ↔ value n f e = 0) ∧
    (value n f e = 0 → (n * n - 1 - value n f (e + 1 + 1)) / n = f e ∧
      (n * n - 1 - value n f (e + 1 + 1)) % n = f (e + 1)) := by
  rw [value_succ, value_succ]
  have h0 := hf e
  have h1 := hf (e + 1)
  generalize value n f e = V
  generalize hA : n - 1 - f (e + 1) = A
  generalize hB : n - 1 - f e = B
  have hAn : A < n := by omega
  have hBn : B + 1 ≤ n := by omega
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hV
    have hV1 : 1 ≤ V := by omega
    have : n * n ≤ n * (B + n * V) := Nat.mul_le_mul_left n (by nlinarith)
    omega
  · subst h
    have : n * (B + 1) ≤ n * n := Nat.mul_le_mul_left n hBn
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only [Nat.mul_zero, Nat.add_zero]
    omega
  · subst h
    simp only [Nat.mul_zero, Nat.add_zero]
    have e1 : A + f (e + 1) + 1 = n := by omega
    have e2 : B + f e + 1 = n := by omega
    have e3 : n * B + n * f e + n = n * n := by
      rw [← Nat.mul_add, ← Nat.mul_succ, Nat.succ_eq_add_one, e2]
    have key : n * n - 1 - (A + n * B) = f (e + 1) + n * f e := by
      generalize n * B = X at e3 ⊢
      generalize n * f e = Y at e3 ⊢
      generalize n * n = Z at e3 ⊢
      omega
    rw [key]
    exact ⟨join_div hn h1, join_mod h1⟩

private def initF (d z : ℕ) (gb : Bool → Bool → Bool) : Fm :=
  boolFn 2 (fun v => gb (v 0) (v 1))
    (fun i => if i = 0 then .both (inrF z (d - 2)) (.E (d - 2) (d - 1)) else inrF z (d - 2))

private theorem initF_truth {n m d z : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hd : 2 ≤ d)
    (hz : d ≤ z) (gb : Bool → Bool → Bool) (t : ℕ) :
    truth n m σ (initF d z gb) t =
      gb (decide (numberAt n t 0 d < n * n) &&
          adj m ((n * n - 1 - numberAt n t 0 d) / n) ((n * n - 1 - numberAt n t 0 d) % n))
        (decide (numberAt n t 0 d < n * n)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 + 1 := ⟨d - 2, by omega⟩
  let f : ℕ → ℕ := fun j => dig n t (0 + j + 1)
  have hf : ∀ j, f j < n := fun j => digit_lt hn t _
  have hpos : numberAt n t 0 (e + 1 + 1) = value n f (e + 1 + 1) := rfl
  have hA := init_arith hn f hf e
  have hinr : truth n m σ (inrF z (e + 1 + 1 - 2)) t =
      decide (numberAt n t 0 (e + 1 + 1) < n * n) := by
    apply Bool.eq_iff_iff.mpr
    rw [show e + 1 + 1 - 2 = e by omega, inrF_truth hn t e (by omega), decide_eq_true_iff, hpos,
      hA.1, value_zero_iff f hf e]
    simp [f]
  unfold initF
  rw [boolFn_truth]
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, if_true, if_pos rfl,
    show ¬ (1 : ℕ) = 0 by omega, if_false, truth, hinr]
  congr 1
  by_cases hlt : numberAt n t 0 (e + 1 + 1) < n * n
  · have hz0 : value n f e = 0 := hA.1.mp (hpos ▸ hlt)
    obtain ⟨hq, hr⟩ := hA.2 hz0
    rw [hpos, hq, hr]
    simp [hpos ▸ hlt, f, show e + 1 + 1 - 2 = e by omega, show e + 1 + 1 - 1 = e + 1 by omega]
  · simp [hlt]

private theorem initF_valid {r K d : ℕ} (hd : 2 ≤ d) (hr : 2 * d + 1 ≤ r) (gb : Bool → Bool → Bool) :
    valid r K (initF d (2 * d) gb) := by
  unfold initF
  refine boolFn_valid (by omega) _ _ _ fun i _ => ?_
  have hi := inrF_valid (K := K) (show 2 * d < r by omega) (d - 2) (by omega)
  split
  · exact ⟨hi, by omega, by omega⟩
  · exact hi

private def blocks : ℕ → List Fm → List Rule
  | _, [] => []
  | k, f :: fs => rules k f ++ blocks (k + size f) fs

private def resPos (k : ℕ) (fs : List Fm) (j : ℕ) : ℕ := k + ((fs.take (j + 1)).map size).sum

private theorem blocks_length : ∀ (k : ℕ) (fs : List Fm), (blocks k fs).length = (fs.map size).sum
  | _, [] => rfl
  | k, f :: fs => by
    simp only [blocks, List.length_append, rules_length, blocks_length (k + size f) fs,
      List.map_cons, List.sum_cons]

private theorem blocks_wf {r D K : ℕ} : ∀ (k : ℕ) (fs : List Fm), K ≤ k →
    (∀ f ∈ fs, valid r K f) → wfAux r D true k (blocks k fs) = true
  | _, [], _, _ => by simp [blocks, wfAux]
  | k, f :: fs, hk, hv => by
    simp only [blocks, wf_append, rules_length, Bool.and_eq_true]
    exact ⟨rules_wf f hk (hv f (by simp)),
      blocks_wf (k + size f) fs (by omega) (fun g hg => hv g (by simp [hg]))⟩

private theorem blocks_eval {n r m K : ℕ} {prv : List ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) :
    ∀ (fs : List Fm) (cur : List ℕ), K ≤ cur.length → (∀ f ∈ fs, valid r K f) →
    (∀ i, 1 ≤ i → i ≤ K → getRel cur i = maskOf (n ^ r) (σ i)) →
    ∀ j, j < fs.length →
      getRel (grow n r m prv cur (blocks cur.length fs)) (resPos cur.length fs j) =
        maskOf (n ^ r) (truth n m σ (fs.getD j (.rel 0)))
  | [], _, _, _, _, j, hj => by simp at hj
  | f :: fs, cur, hK, hv, hσ, j, hj => by
    let cur' := grow n r m prv cur (rules cur.length f)
    have hlen : cur'.length = cur.length + size f := by simp [cur', grow_length, rules_length]
    have hf := rules_eval f (prv := prv) (m := m) hn hK (hv f (by simp)) hσ
    have hσ' : ∀ i, 1 ≤ i → i ≤ K → getRel cur' i = maskOf (n ^ r) (σ i) := fun i h1 h2 =>
      (grow_get n r m prv cur (rules cur.length f) h1 (by omega)).trans (hσ i h1 h2)
    simp only [blocks, grow_append]
    change getRel (grow n r m prv cur' (blocks (cur.length + size f) fs)) _ = _
    rw [← hlen]
    cases j with
    | zero =>
      have hp : resPos cur.length (f :: fs) 0 = cur'.length := by
        simp [resPos, hlen]
      have hsz := size_pos f
      rw [hp, grow_get n r m prv cur' _ (by omega) le_rfl, hlen, hf]
      rfl
    | succ j =>
      have hp : resPos cur.length (f :: fs) (j + 1) = resPos cur'.length fs j := by
        simp [resPos, hlen, List.take_succ_cons, Nat.add_assoc]
      rw [hp, blocks_eval hn fs cur' (by omega) (fun g hg => hv g (by simp [hg])) hσ' j
        (by simpa using hj)]
      rfl

private theorem sum_take_le (fs : List Fm) (k : ℕ) :
    ((fs.take k).map size).sum ≤ (fs.map size).sum := by
  calc ((fs.take k).map size).sum
      ≤ ((fs.take k).map size).sum + ((fs.drop k).map size).sum := Nat.le_add_right _ _
    _ = (fs.map size).sum := by rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem grow_prevs (n r m : ℕ) (prv : List ℕ) :
    ∀ (cur l : List ℕ), grow n r m prv cur (l.map Rule.prev) = cur ++ l.map (getRel prv)
  | cur, [] => by simp [grow]
  | cur, i :: l => by
    change grow n r m prv (cur ++ [evalRule n r m prv cur (.prev i)]) (l.map Rule.prev) = _
    rw [grow_prevs n r m prv _ l]
    simp [evalRule]

private theorem wf_prevs {r D : ℕ} (o : Bool) :
    ∀ (j : ℕ) (l : List ℕ), (∀ i ∈ l, 1 ≤ i ∧ i ≤ D) → wfAux r D o j (l.map Rule.prev) = true
  | _, [], _ => by simp [wfAux]
  | j, i :: l, h => by
    simp only [List.map_cons, wfAux, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h i (by simp), wf_prevs o (j + 1) l (fun x hx => h x (by simp [hx]))⟩

private def stIdx (fs : List Fm) : List ℕ := (List.range fs.length).map (resPos (fs.length + 2) fs)

private def tmpl (fs : List Fm) : List Rule :=
  .eq 1 1 :: .prev 1 :: ((stIdx fs).map Rule.prev ++ blocks (fs.length + 2) fs)

private theorem tmpl_length (fs : List Fm) :
    (tmpl fs).length = fs.length + 2 + (fs.map size).sum := by
  simp [tmpl, stIdx, blocks_length]
  omega

private theorem resPos_bounds (fs : List Fm) (j : ℕ) (hj : j < fs.length) :
    1 ≤ resPos (fs.length + 2) fs j ∧ resPos (fs.length + 2) fs j ≤ (tmpl fs).length := by
  have := sum_take_le fs (j + 1)
  rw [tmpl_length]
  simp only [resPos]
  omega

private theorem tmpl_wf {r : ℕ} (hr : 1 ≤ r) (fs : List Fm)
    (hv : ∀ f ∈ fs, valid r (fs.length + 2) f) : WellFormed r true (tmpl fs) = true := by
  unfold WellFormed
  simp only [tmpl, List.isEmpty_cons, Bool.not_false, Bool.true_and, wfAux, wf_append,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by simp⟩, ?_, ?_⟩
  · apply wf_prevs
    intro i hi
    simp only [stIdx, List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact resPos_bounds fs j hj
  · have hk : 0 + 1 + 1 + ((stIdx fs).map Rule.prev).length = fs.length + 2 := by
      simp [stIdx]; omega
    rw [hk]
    exact blocks_wf _ _ le_rfl hv

private theorem tmpl_round {n r m : ℕ} (hn : 0 < n) (fs : List Fm) (prv : List ℕ)
    (σ : ℕ → ℕ → Bool) (hv : ∀ f ∈ fs, valid r (fs.length + 2) f)
    (h1 : ∀ t, σ 1 t = true)
    (h2 : getRel prv 1 = maskOf (n ^ r) (σ 2))
    (hs : ∀ j, j < fs.length →
      getRel prv (resPos (fs.length + 2) fs j) = maskOf (n ^ r) (σ (3 + j))) :
    getRel (round n r m (tmpl fs) prv) 1 = maskOf (n ^ r) (fun _ => true) ∧
    ∀ j, j < fs.length → getRel (round n r m (tmpl fs) prv) (resPos (fs.length + 2) fs j) =
      maskOf (n ^ r) (truth n m σ (fs.getD j (.rel 0))) := by
  let cur0 : List ℕ := [evalRule n r m prv [] (.eq 1 1), evalRule n r m prv [evalRule n r m prv [] (.eq 1 1)] (.prev 1)] ++
    (stIdx fs).map (getRel prv)
  have hround : round n r m (tmpl fs) prv = grow n r m prv cur0 (blocks (fs.length + 2) fs) := by
    change grow n r m prv [] (tmpl fs) = _
    simp only [tmpl]
    change grow n r m prv [] ([.eq 1 1, .prev 1] ++ ((stIdx fs).map Rule.prev ++
      blocks (fs.length + 2) fs)) = _
    rw [grow_append, grow_append, grow_prevs]
    rfl
  have hlen : cur0.length = fs.length + 2 := by simp [cur0, stIdx]
  have hfull : evalRule n r m prv [] (.eq 1 1) = maskOf (n ^ r) (fun _ => true) := by
    simp only [evalRule]
    exact mask_congr fun t _ => by simp
  have hσ : ∀ i, 1 ≤ i → i ≤ fs.length + 2 → getRel cur0 i = maskOf (n ^ r) (σ i) := by
    intro i hi1 hi2
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h
    · subst h
      simp only [cur0, getRel]
      rw [show (1 : ℕ) - 1 = 0 by rfl]
      simp only [List.cons_append, List.getD_cons_zero]
      rw [hfull]
      exact mask_congr fun t _ => (h1 t).symm
    · subst h
      simp only [cur0, getRel]
      simp only [List.cons_append, show (2 : ℕ) - 1 = 0 + 1 by rfl, List.getD_cons_succ,
        List.getD_cons_zero, evalRule]
      exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
      have hj : j < fs.length := by omega
      simp only [cur0, getRel]
      simp only [List.cons_append, show 3 + j - 1 = j + 1 + 1 by omega, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD]
      simp [stIdx, hj]
      exact hs j hj
  rw [hround]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [grow_get n r m prv cur0 _ le_rfl (by omega)]
    simp [cur0, getRel, hfull]
  · have := blocks_eval (prv := prv) (m := m) (K := fs.length + 2) hn fs cur0 (by omega) hv hσ j hj
    rw [hlen] at this
    exact this

private theorem iter_succ' (n r m : ℕ) (T : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), iter n r m T (k + 1) s = round n r m T (iter n r m T k s)
  | 0, s => rfl
  | k + 1, s => by
    change iter n r m T (k + 1) (round n r m T s) = _
    rw [iter_succ' n r m T k]
    rfl

private def flagIn (a c d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (x : ℕ) : Fm :=
  if x < a then .rel (3 + x) else probeF a c d ρ (Pv (x - a))

private def cellIn (a c q d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (x : ℕ) : Fm :=
  if x < a + q then flagIn a c d ρ Pv x else nbF a d ρ ((x - a - q) / c) ((x - a - q) % c)

private def iteF (b x y : Fm) : Fm := .either (.both b x) (.both (.neg b) y)

private def stateF (a c q d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (FV GV : ℕ → (ℕ → Bool) → Bool)
    (f0v : ℕ → Bool) (g0v : ℕ → Bool → Bool → Bool) (j : ℕ) : Fm :=
  if j < a then
    iteF (.rel 2) (boolFn (a + q) (FV j) (flagIn a c d ρ Pv)) (if f0v j then TT else FF)
  else
    iteF (.rel 2) (boolFn (a + q + (2 * ρ + 1) * c) (GV (j - a)) (cellIn a c q d ρ Pv))
      (initF d (2 * d) (g0v (j - a)))

private def PvOf {q c ρ : ℕ} (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool) (j : ℕ)
    (v : ℕ → Bool) : Bool :=
  if h : j < q then P ⟨j, h⟩ (fun j' b' => v (j'.val * c + b'.val)) else false

private def FVOf {a q : ℕ} (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool) (i : ℕ)
    (v : ℕ → Bool) : Bool :=
  if h : i < a then F (fun i' => v i'.val) (fun j => v (a + j.val)) ⟨i, h⟩ else false

private def GVOf {a q c ρ : ℕ}
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (b : ℕ) (v : ℕ → Bool) : Bool :=
  if h : b < c then
    G (fun i => v i.val) (fun j => v (a + j.val)) (fun j' b' => v (a + q + (j'.val * c + b'.val)))
      ⟨b, h⟩
  else false

private def f0Of {a : ℕ} (f0 : Fin a → Bool) (i : ℕ) : Bool := if h : i < a then f0 ⟨i, h⟩ else false

private def g0Of {c : ℕ} (g0 : Bool → Bool → Fin c → Bool) (b : ℕ) (u w : Bool) : Bool :=
  if h : b < c then g0 u w ⟨b, h⟩ else false

private def fsOf (a c q d ρ : ℕ) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool) : List Fm :=
  (List.range (a + c)).map (stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0))

private theorem fsOf_length (a c q d ρ : ℕ) P F G f0 g0 :
    (fsOf a c q d ρ P F G f0 g0).length = a + c := by simp [fsOf]

private theorem fsOf_getD (a c q d ρ : ℕ) P F G f0 g0 (j : ℕ) (hj : j < a + c) :
    (fsOf a c q d ρ P F G f0 g0).getD j (.rel 0) =
      stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j := by
  simp [fsOf, List.getD_eq_getElem?_getD, hj]

private theorem fsOf_valid {a c q d ρ r : ℕ} (hd : 2 ≤ d) (hr : 2 * d + 1 ≤ r) P F G f0 g0 :
    ∀ f ∈ fsOf a c q d ρ P F G f0 g0, valid r ((fsOf a c q d ρ P F G f0 g0).length + 2) f := by
  rw [fsOf_length]
  intro f hf
  simp only [fsOf, List.mem_map, List.mem_range] at hf
  obtain ⟨j, hj, rfl⟩ := hf
  have h2 : valid r (a + c + 2) (.rel 2) := ⟨by omega, by omega⟩
  have hfl : ∀ x, x < a + q → valid r (a + c + 2) (flagIn a c d ρ (PvOf P) x) := by
    intro x _
    unfold flagIn
    split
    · exact ⟨by omega, by omega⟩
    · exact probeF_valid (by omega) hr _
  unfold stateF
  split
  · refine ⟨⟨h2, boolFn_valid (by omega) _ _ _ hfl⟩, ⟨h2, ?_⟩⟩
    split <;> simp [TT, FF, valid] <;> omega
  · refine ⟨⟨h2, boolFn_valid (by omega) _ _ _ fun x hx => ?_⟩, ⟨h2, initF_valid hd hr _⟩⟩
    unfold cellIn
    split
    · exact hfl x (by omega)
    · have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; simp at hx; omega
        · exact h
      exact nbF_valid (by omega) hr _ _ (Nat.mod_lt _ hc)

private theorem sem_one {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (t : ℕ) :
    sem n d a nf Fl Cl 1 t = true := by simp [sem]

private theorem sem_two {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (t : ℕ) :
    sem n d a nf Fl Cl 2 t = nf := by simp [sem]

private theorem sem_flag {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (i t : ℕ)
    (hi : i < a) : sem n d a nf Fl Cl (3 + i) t = Fl i := by
  simp only [sem]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 3 + i - 3 = i by omega]

private theorem sem_cell {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (b t : ℕ) :
    sem n d a nf Fl Cl (3 + (a + b)) t = Cl (numberAt n t 0 d) b := by
  simp only [sem]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + (a + b) - 3 - a = b by omega]

private theorem iteF_truth {n m d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (X Y : Fm) (t : ℕ) :
    truth n m (sem n d a nf Fl Cl) (iteF (.rel 2) X Y) t =
      if nf then truth n m (sem n d a nf Fl Cl) X t else truth n m (sem n d a nf Fl Cl) Y t := by
  simp only [iteF, truth, sem_two]
  cases nf <;> simp

private theorem flagIn_truth {n r m d a c ρ : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (Pv : ℕ → (ℕ → Bool) → Bool) (x t : ℕ)
    (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (flagIn a c d ρ Pv x) t =
      if x < a then Fl x else (List.range (n ^ d)).any (fun y => Pv (x - a) (fun i =>
        if i < (2 * ρ + 1) * c then nbT n d ρ Cl y (i / c) (i % c) else false)) := by
  unfold flagIn
  split
  · rename_i h; simp only [truth]; exact sem_flag x t h
  · exact probeF_truth hn hd hr _ t ht

private theorem probe_P {n d c q ρ : ℕ} (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (Cl : ℕ → ℕ → Bool) (j : Fin q) :
    (List.range (n ^ d)).any (fun y => PvOf P j.val (fun i =>
        if i < (2 * ρ + 1) * c then nbT n d ρ Cl y (i / c) (i % c) else false)) =
      (List.range (n ^ d)).any (fun p => P j (fun j' b =>
        decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && Cl (p + j'.val - ρ) b.val)) := by
  congr 1
  funext y
  unfold PvOf
  rw [dif_pos j.isLt]
  congr 1
  funext j' b
  dsimp only
  rw [if_pos (pair_lt j'.isLt b.isLt), (divmod_pair b.isLt).1, (divmod_pair b.isLt).2]
  rfl

private theorem mask_const (N : ℕ) (b : Bool) :
    maskOf N (fun _ => b) = if b = true then 2 ^ N - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [mask_bit]
  cases b
  · simp
  · simp [Nat.testBit_two_pow_sub_one]

private theorem mask_false (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  simpa using mask_const N false

private theorem getRel_zeros (T : List Rule) (i : ℕ) : getRel (T.map fun _ => 0) i = 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i - 1]? <;> rfl

private theorem pos_eq (n d t : ℕ) :
    numberAt n t 0 d = (List.range d).foldl (fun acc j => acc * n + (n - 1 - dig n t (j + 1))) 0 := by
  simp [numberAt, value]

private theorem main_aux (a c q ρ : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool)
    (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (d : ℕ) (hd : 2 ≤ d) (n m : ℕ) (fl : ℕ → Fin a → Bool) (ce : ℕ → ℕ → Fin c → Bool)
    (hn : 1 ≤ n) (h0 : fl 0 = f0)
    (hinit : ∀ p : ℕ, p < n ^ d → ce 0 p = g0 (decide (p < n * n) &&
      adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n)))
    (hF : ∀ k : ℕ, fl (k + 1) = F (fl k) (fun j => (List.range (n ^ d)).any (fun p =>
      P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b))))
    (hG : ∀ k p : ℕ, p < n ^ d → ce (k + 1) p = G (fl k) (fun j => (List.range (n ^ d)).any (fun p =>
      P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b)))
      (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b))
    (k : ℕ) :
    (∀ i : Fin a, getRel (iter n (2 * d + 1) m (tmpl (fsOf a c q d ρ P F G f0 g0)) (k + 1)
        ((tmpl (fsOf a c q d ρ P F G f0 g0)).map fun _ => 0))
        (resPos ((fsOf a c q d ρ P F G f0 g0).length + 2) (fsOf a c q d ρ P F G f0 g0) i.val) =
        (if fl k i = true then 2 ^ (n ^ (2 * d + 1)) - 1 else 0)) ∧
    (∀ b : Fin c, getRel (iter n (2 * d + 1) m (tmpl (fsOf a c q d ρ P F G f0 g0)) (k + 1)
        ((tmpl (fsOf a c q d ρ P F G f0 g0)).map fun _ => 0))
        (resPos ((fsOf a c q d ρ P F G f0 g0).length + 2) (fsOf a c q d ρ P F G f0 g0) (a + b.val)) =
        maskOf (n ^ (2 * d + 1)) (fun t => ce k ((List.range d).foldl
          (fun acc j => acc * n + (n - 1 - dig n t (j + 1))) 0) b)) := by
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ d := by omega
  have hr : 2 * d + 1 ≤ 2 * d + 1 := le_rfl
  set fs := fsOf a c q d ρ P F G f0 g0 with hfs
  set T := tmpl fs with hT
  have hlen : fs.length = a + c := fsOf_length a c q d ρ P F G f0 g0
  have hv := fsOf_valid (r := 2 * d + 1) hd hr P F G f0 g0
  let Flk : ℕ → ℕ → Bool := fun k i => if h : i < a then fl k ⟨i, h⟩ else false
  let Clk : ℕ → ℕ → ℕ → Bool := fun k p b => if h : b < c then ce k p ⟨b, h⟩ else false

  have hprobe : ∀ (nf : Bool) (k : ℕ) (j : Fin q) (t : ℕ), t < n ^ (2 * d + 1) →
      truth n m (sem n d a nf (Flk k) (Clk k)) (flagIn a c d ρ (PvOf P) (a + j.val)) t =
        (List.range (n ^ d)).any (fun p => P j (fun j' b =>
          decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b)) := by
    intro nf k j t ht
    rw [flagIn_truth hn0 hd1 hr _ _ t ht, if_neg (by omega), Nat.add_sub_cancel_left,
      probe_P P (Clk k) j]
    congr 1
    funext p
    congr 1
    funext j' b
    simp [Clk, b.isLt]
  have hflag : ∀ (nf : Bool) (k : ℕ) (i : Fin a) (t : ℕ), t < n ^ (2 * d + 1) →
      truth n m (sem n d a nf (Flk k) (Clk k)) (flagIn a c d ρ (PvOf P) i.val) t = fl k i := by
    intro nf k i t ht
    rw [flagIn_truth hn0 hd1 hr _ _ t ht, if_pos i.isLt]
    simp [Flk, i.isLt]
  have key : ∀ k, getRel (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0)) 1 =
        maskOf (n ^ (2 * d + 1)) (fun _ => true) ∧
      ∀ j, j < a + c → getRel (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0))
        (resPos (fs.length + 2) fs j) =
        maskOf (n ^ (2 * d + 1)) (sem n d a true (Flk k) (Clk k) (3 + j)) := by
    intro k
    induction k with
    | zero =>
      have hR := tmpl_round (m := m) hn0 fs (T.map fun _ => 0)
        (sem n d a false (fun _ => false) (fun _ _ => false)) hv sem_one
        (by rw [getRel_zeros]; rw [mask_congr (fun t _ => sem_two t)]; exact (mask_false _).symm)
        (fun j hj => by
          rw [getRel_zeros, mask_congr (q := fun _ => false) (fun t _ => by
            simp only [sem, if_neg (show ¬ 3 + j = 1 by omega), if_neg (show ¬ 3 + j = 2 by omega)]
            split <;> rfl)]
          exact (mask_false _).symm)
      refine ⟨hR.1, fun j hj => ?_⟩
      have hget : fs.getD j (.rel 0) =
          stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j :=
        fsOf_getD a c q d ρ P F G f0 g0 j hj
      have h2 := hR.2 j (by omega)
      rw [hget] at h2
      refine h2.trans (mask_congr fun t ht => ?_)
      unfold stateF
      split
      · rename_i hja
        rw [iteF_truth]
        simp only [Bool.false_eq_true, ite_false]
        rw [sem_flag j t hja]
        have hf0 : Flk 0 j = f0Of f0 j := by simp [Flk, f0Of, hja, h0]
        rw [hf0]
        cases h : f0Of f0 j <;> simp [TT_truth, FF_truth]
      · rename_i hja
        obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨j - a, by omega⟩
        have hb : b < c := by omega
        rw [iteF_truth]
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.add_sub_cancel_left, initF_truth hn0 hd (by omega), sem_cell]
        simp only [Clk, dif_pos hb, g0Of]
        rw [hinit _ (numberAt_lt hn0 t 0 d)]
    | succ k ih =>
      have hR := tmpl_round (m := m) hn0 fs (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0))
        (sem n d a true (Flk k) (Clk k)) hv sem_one
        (by rw [ih.1]; exact mask_congr fun t _ => (sem_two t).symm)
        (fun j hj => ih.2 j (by omega))
      rw [iter_succ' n (2 * d + 1) m T (k + 1)]
      refine ⟨hR.1, fun j hj => ?_⟩
      have hget : fs.getD j (.rel 0) =
          stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j :=
        fsOf_getD a c q d ρ P F G f0 g0 j hj
      have h2 := hR.2 j (by omega)
      rw [hget] at h2
      refine h2.trans (mask_congr fun t ht => ?_)
      unfold stateF
      split
      · rename_i hja
        rw [iteF_truth]
        simp only [ite_true]
        rw [boolFn_truth, sem_flag j t hja]
        simp only [FVOf, dif_pos hja, Flk]
        rw [hF k]
        congr 1
        · funext i
          rw [if_pos (by omega : i.val < a + q)]
          exact hflag true k i t ht
        · funext j'
          rw [if_pos (by omega : a + j'.val < a + q)]
          exact hprobe true k j' t ht
      · rename_i hja
        obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨j - a, by omega⟩
        have hb : b < c := by omega
        rw [iteF_truth]
        simp only [ite_true]
        rw [boolFn_truth, sem_cell, Nat.add_sub_cancel_left]
        simp only [GVOf, dif_pos hb, Clk]
        rw [hG k _ (numberAt_lt hn0 t 0 d)]
        congr 1
        · funext i
          rw [if_pos (by omega : i.val < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_pos (by omega : i.val < a + q)]
          exact hflag true k i t ht
        · funext j'
          rw [if_pos (by omega : a + j'.val < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_pos (by omega : a + j'.val < a + q)]
          exact hprobe true k j' t ht
        · funext j' b'
          have hpl := pair_lt (M := 2 * ρ + 1) j'.isLt b'.isLt
          rw [if_pos (by omega : a + q + (j'.val * c + b'.val) < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_neg (by omega : ¬ a + q + (j'.val * c + b'.val) < a + q),
            show a + q + (j'.val * c + b'.val) - a - q = j'.val * c + b'.val by omega,
            (divmod_pair b'.isLt).1, (divmod_pair b'.isLt).2, nbF_truth hn0 hd1 hr _ _ t ht]
          simp [nbT, Clk, b'.isLt]
  obtain ⟨_, h2⟩ := key k
  refine ⟨fun i => ?_, fun b => ?_⟩
  · rw [h2 i.val (by omega), mask_congr (q := fun _ => fl k i) (fun t _ => by
      rw [sem_flag i.val t i.isLt]; simp [Flk, i.isLt]), mask_const]
  · rw [h2 (a + b.val) (by omega)]
    apply mask_congr
    intro t _
    rw [sem_cell, ← pos_eq]
    simp [Clk, b.isLt]

end PEqualNP.Outside.L_lib_24718_aux

theorem PEqualNP.Outside.L_lib_24718 : ∀ (a c q ρ : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool) (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool) (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool) (d : ℕ), 2 ≤ d →
  ∃ (T : List PEqualNP.UniformTemplate.Rule) (fi : Fin a → ℕ) (ci : Fin c → ℕ), PEqualNP.UniformTemplate.WellFormed (2 * d + 1) true T = true ∧
  ∀ (n m : ℕ) (fl : ℕ → Fin a → Bool) (ce : ℕ → ℕ → Fin c → Bool), 1 ≤ n →
  let nb : ℕ → ℕ → Fin (2 * ρ + 1) → Fin c → Bool := fun k p j b => decide (ρ ≤ p + j.val ∧ p + j.val < n ^ d + ρ) && ce k (p + j.val - ρ) b;
  let pr : ℕ → Fin q → Bool := fun k j => (List.range (n ^ d)).any (fun p => P j (nb k p));
  fl 0 = f0 →
  (∀ p : ℕ, p < n ^ d → ce 0 p = g0 (decide (p < n * n) && PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n))) →
  (∀ k : ℕ, fl (k + 1) = F (fl k) (pr k)) →
  (∀ k p : ℕ, p < n ^ d → ce (k + 1) p = G (fl k) (pr k) (nb k p)) →
  ∀ k : ℕ,
    (∀ i : Fin a, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0)) (fi i) = (if fl k i = true then 2 ^ (n ^ (2 * d + 1)) - 1 else 0)) ∧
    (∀ b : Fin c, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0)) (ci b) = PEqualNP.UniformTemplate.maskOf (n ^ (2 * d + 1)) (fun t => ce k ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0) b)) := by
  intro a c q ρ f0 g0 P F G d hd
  refine ⟨PEqualNP.Outside.L_lib_24718_aux.tmpl (PEqualNP.Outside.L_lib_24718_aux.fsOf a c q d ρ P F G f0 g0),
    fun i => PEqualNP.Outside.L_lib_24718_aux.resPos ((PEqualNP.Outside.L_lib_24718_aux.fsOf a c q d ρ P F G f0 g0).length + 2)
      (PEqualNP.Outside.L_lib_24718_aux.fsOf a c q d ρ P F G f0 g0) i.val,
    fun b => PEqualNP.Outside.L_lib_24718_aux.resPos ((PEqualNP.Outside.L_lib_24718_aux.fsOf a c q d ρ P F G f0 g0).length + 2)
      (PEqualNP.Outside.L_lib_24718_aux.fsOf a c q d ρ P F G f0 g0) (a + b.val),
    PEqualNP.Outside.L_lib_24718_aux.tmpl_wf (by omega) _
      (PEqualNP.Outside.L_lib_24718_aux.fsOf_valid hd le_rfl P F G f0 g0), ?_⟩
  intro n m fl ce hn nb pr h0 hinit hF hG k
  exact PEqualNP.Outside.L_lib_24718_aux.main_aux a c q ρ f0 g0 P F G d hd n m fl ce hn h0 hinit hF hG k
