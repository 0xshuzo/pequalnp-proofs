import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24595

open PEqualNP.UniformTemplate

abbrev Pred := ℕ → ℕ → ℕ → Bool
def bot : Pred := fun _ _ _ => false
def pk (a x y z : ℕ) : ℕ := if a = 1 then x else if a = 2 then y else z
def andP (f g : Pred) : Pred := fun x y z => f x y z && g x y z
def orP (f g : Pred) : Pred := fun x y z => f x y z || g x y z
def notP (f : Pred) : Pred := fun x y z => !f x y z
def exP (n a : ℕ) (f : Pred) : Pred := fun x y z =>
  (List.range n).any fun v =>
    f (if a = 1 then v else x) (if a = 2 then v else y) (if a = 3 then v else z)
def EP (m a b : ℕ) : Pred := fun x y z => adj m (pk a x y z) (pk b x y z)
def eqP (a b : ℕ) : Pred := fun x y z => pk a x y z == pk b x y z
def ltP (a b : ℕ) : Pred := fun x y z => decide (pk a x y z < pk b x y z)

def semRule (n m : ℕ) (prv cur : List Pred) : Rule → Pred
  | .E a b => EP m a b
  | .eq a b => eqP a b
  | .lt a b => ltP a b
  | .and i k => andP (cur.getD (i-1) bot) (cur.getD (k-1) bot)
  | .or i k => orP (cur.getD (i-1) bot) (cur.getD (k-1) bot)
  | .not i => notP (cur.getD (i-1) bot)
  | .ex a i => exP n a (cur.getD (i-1) bot)
  | .prev i => prv.getD (i-1) bot

def semRound (n m : ℕ) (rules : List Rule) (prv : List Pred) : List Pred :=
  rules.foldl (fun cur rl => cur ++ [semRule n m prv cur rl]) []

def Rm (n : ℕ) (f : Pred) : ℕ := maskOf (n ^ 3) fun t => f (dig n t 1) (dig n t 2) (dig n t 3)

def varOK (a : ℕ) : Bool := a == 1 || a == 2 || a == 3
def ruleOK : Rule → Bool
  | .E a b => varOK a && varOK b
  | .eq a b => varOK a && varOK b
  | .lt a b => varOK a && varOK b
  | .ex a _ => varOK a
  | _ => true

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (j : ℕ) :
    (maskOf N p).testBit j = (decide (j < N) && p j) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [this]
    split_ifs with h
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hj : j = N
      · subst hj; simp [h]
      · by_cases hj2 : j < N
        · simp [hj2, show j < N + 1 by omega, Ne.symm hj]
        · simp [hj2, show ¬ j < N + 1 by omega, Ne.symm hj]
    · rw [ih]
      by_cases hj : j = N
      · subst hj; simp [h]
      · by_cases hj2 : j < N
        · simp [hj2, show j < N + 1 by omega]
        · simp [hj2, show ¬ j < N + 1 by omega]

lemma maskOf_congr (N : ℕ) (p q : ℕ → Bool) (h : ∀ t < N, p t = q t) : maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_maskOf, testBit_maskOf]
  by_cases hj : j < N
  · simp [hj, h j hj]
  · simp [hj]

def enc (n x y z : ℕ) : ℕ := x + n * (y + n * z)

lemma dig_enc (n x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 1 = x ∧ dig n (enc n x y z) 2 = y ∧ dig n (enc n x y z) 3 = z := by
  have hn : 0 < n := by omega
  unfold dig enc
  refine ⟨?_, ?_, ?_⟩
  · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · simp only [show 2 - 1 = 1 from rfl, pow_one]
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hy]
  · simp only [show 3 - 1 = 2 from rfl, pow_two, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, zero_add,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hy, zero_add, Nat.mod_eq_of_lt hz]

lemma enc_lt (n x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z + 1 ≤ n * n := by nlinarith
  calc x + n * (y + n * z) < n + n * (y + n * z) := by omega
    _ = n * (y + n * z + 1) := by ring
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ h1
    _ = n ^ 3 := by ring

lemma dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ (by omega)

lemma enc_of_lt (n t : ℕ) (hn : 1 ≤ n) (ht : t < n ^ 3) :
    t = enc n (dig n t 1) (dig n t 2) (dig n t 3) := by
  have hn0 : 0 < n := by omega
  unfold enc dig
  simp only [show 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
    pow_zero, pow_one, Nat.div_one, pow_two, ← Nat.div_div_eq_div_mul]
  have h3 : t / n / n < n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  rw [Nat.mod_eq_of_lt h3]
  have e1 := Nat.div_add_mod t n
  have e2 := Nat.div_add_mod (t / n) n
  nlinarith [e1, e2]

lemma setDig_enc (n x y z : ℕ) (v : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 1 v = enc n v y z ∧ setDig n (enc n x y z) 2 v = enc n x v z ∧
    setDig n (enc n x y z) 3 v = enc n x y v := by
  obtain ⟨d1, d2, d3⟩ := dig_enc n x y z hx hy hz
  unfold setDig
  rw [d1, d2, d3]
  unfold enc
  simp only [show 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
    pow_zero, pow_one, pow_two, mul_one]
  refine ⟨by omega, ?_, ?_⟩
  · have : x + n * (y + n * z) = x + n * z * n + y * n := by ring
    rw [this, Nat.add_sub_cancel]; ring
  · have : x + n * (y + n * z) = x + n * y + z * (n * n) := by ring
    rw [this, Nat.add_sub_cancel]; ring

lemma Rm_congr (n : ℕ) (hn : 1 ≤ n) (f g : Pred)
    (h : ∀ x y z, x < n → y < n → z < n → f x y z = g x y z) : Rm n f = Rm n g := by
  unfold Rm; apply maskOf_congr; intro t _
  exact h _ _ _ (dig_lt n t 1 hn) (dig_lt n t 2 hn) (dig_lt n t 3 hn)

lemma testBit_Rm (n : ℕ) (hn : 1 ≤ n) (f : Pred) (x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    (Rm n f).testBit (enc n x y z) = f x y z := by
  unfold Rm; rw [testBit_maskOf]
  obtain ⟨d1, d2, d3⟩ := dig_enc n x y z hx hy hz
  simp [enc_lt n x y z hx hy hz, d1, d2, d3]

lemma Rm_bot (n : ℕ) : Rm n bot = 0 := by
  apply Nat.eq_of_testBit_eq; intro j; simp [Rm, testBit_maskOf, bot]

lemma Rm_full (n : ℕ) (hn : 1 ≤ n) (f : Pred) :
    (Rm n f == 2 ^ (n ^ 3) - 1) = true ↔ ∀ x y z, x < n → y < n → z < n → f x y z = true := by
  rw [beq_iff_eq]
  constructor
  · intro h x y z hx hy hz
    have := testBit_Rm n hn f x y z hx hy hz
    rw [h, Nat.testBit_two_pow_sub_one] at this
    simpa [enc_lt n x y z hx hy hz] using this.symm
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow_sub_one]
    unfold Rm; rw [testBit_maskOf]
    by_cases hj : j < n ^ 3
    · simp [hj, h _ _ _ (dig_lt n j 1 hn) (dig_lt n j 2 hn) (dig_lt n j 3 hn)]
    · simp [hj]

lemma getRel_map (n : ℕ) (l : List Pred) (i : ℕ) : getRel (l.map (Rm n)) i = Rm n (l.getD (i-1) bot) := by
  unfold getRel
  rw [← Rm_bot n, List.getD_map]

lemma any_range_congr (n : ℕ) (p q : ℕ → Bool) (h : ∀ v < n, p v = q v) :
    (List.range n).any p = (List.range n).any q := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv) ▸ h'⟩
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv).symm ▸ h'⟩

lemma pk_dig (n t a : ℕ) (ha : varOK a = true) :
    pk a (dig n t 1) (dig n t 2) (dig n t 3) = dig n t a := by
  simp [varOK] at ha; rcases ha with (rfl | rfl) | rfl <;> simp [pk]

lemma evalRule_sem (n m : ℕ) (hn : 1 ≤ n) (prv cur : List Pred) (rl : Rule) (hok : ruleOK rl = true) :
    evalRule n 3 m (prv.map (Rm n)) (cur.map (Rm n)) rl = Rm n (semRule n m prv cur rl) := by
  cases rl with
  | E a b =>
    simp only [ruleOK, Bool.and_eq_true] at hok
    simp only [evalRule, semRule, Rm, EP, pk_dig n _ a hok.1, pk_dig n _ b hok.2]
  | eq a b =>
    simp only [ruleOK, Bool.and_eq_true] at hok
    simp only [evalRule, semRule, Rm, eqP, pk_dig n _ a hok.1, pk_dig n _ b hok.2]
  | lt a b =>
    simp only [ruleOK, Bool.and_eq_true] at hok
    simp only [evalRule, semRule, Rm, ltP, pk_dig n _ a hok.1, pk_dig n _ b hok.2]
  | and i k =>
    simp only [evalRule, semRule, getRel_map]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Rm, testBit_maskOf, andP]
    cases decide (j < n ^ 3) <;> simp
  | or i k =>
    simp only [evalRule, semRule, getRel_map]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_or, Rm, testBit_maskOf, orP]
    cases decide (j < n ^ 3) <;> simp
  | not i =>
    simp only [evalRule, semRule, getRel_map]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Rm, testBit_maskOf, notP]
    cases decide (j < n ^ 3) <;> simp
  | prev i =>
    simp only [evalRule, semRule, getRel_map]
  | ex a i =>
    simp only [evalRule, semRule, getRel_map]
    unfold Rm; apply maskOf_congr; intro t ht
    have e := enc_of_lt n t hn ht
    have hx := dig_lt n t 1 hn
    have hy := dig_lt n t 2 hn
    have hz := dig_lt n t 3 hn
    generalize dig n t 1 = x at e hx ⊢
    generalize dig n t 2 = y at e hy ⊢
    generalize dig n t 3 = z at e hz ⊢
    subst e
    simp only [ruleOK, varOK, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with (rfl | rfl) | rfl <;> apply any_range_congr <;> intro v hv <;> simp only [exP]
    · rw [(setDig_enc n x y z v hx hy hz).1]; exact (testBit_Rm n hn _ v y z hv hy hz).trans (by simp)
    · rw [(setDig_enc n x y z v hx hy hz).2.1]; exact (testBit_Rm n hn _ x v z hx hv hz).trans (by simp)
    · rw [(setDig_enc n x y z v hx hy hz).2.2]; exact (testBit_Rm n hn _ x y v hx hy hv).trans (by simp)

lemma foldl_build (f : List Pred → Rule → Pred) : ∀ (rules : List Rule) (acc W : List Pred),
    (∀ j < rules.length, f (acc ++ W.take j) (rules.getD j (Rule.prev 0)) = W.getD j bot) →
    W.length = rules.length → rules.foldl (fun cur rl => cur ++ [f cur rl]) acc = acc ++ W := by
  intro rules
  induction rules with
  | nil => intro acc W _ hl; simp at hl; subst hl; simp
  | cons r rs ih =>
    intro acc W h hl
    cases W with
    | nil => simp at hl
    | cons w ws =>
      simp only [List.length_cons, add_left_inj] at hl
      have h0 := h 0 (by simp)
      simp only [List.take_zero, List.append_nil, List.getD_cons_zero] at h0
      rw [List.foldl_cons, h0]
      have := ih (acc ++ [w]) ws (by
        intro j hj
        have := h (j+1) (by simp; omega)
        simpa using this) hl
      rw [this]; simp

def semIter (n m : ℕ) (rules : List Rule) : ℕ → List Pred
  | 0 => rules.map fun _ => bot
  | k+1 => semRound n m rules (semIter n m rules k)

def T : List Rule := [Rule.prev 73, Rule.prev 76, Rule.prev 82, Rule.prev 88, Rule.prev 91, Rule.lt 2 1, Rule.lt 2 3, Rule.lt 3 1, Rule.lt 3 2, Rule.lt 1 3, Rule.lt 1 2, Rule.eq 1 2, Rule.E 1 2, Rule.and 7 8, Rule.ex 3 14, Rule.not 15, Rule.and 6 16, Rule.and 6 10, Rule.ex 1 18, Rule.not 19, Rule.and 7 20, Rule.and 9 6, Rule.ex 2 22, Rule.not 23, Rule.and 8 24, Rule.and 21 25, Rule.ex 3 26, Rule.and 13 6, Rule.and 28 17, Rule.ex 2 29, Rule.and 28 27, Rule.ex 2 31, Rule.not 17, Rule.not 27, Rule.and 33 34, Rule.and 28 35, Rule.ex 2 36, Rule.not 30, Rule.not 32, Rule.not 37, Rule.ex 2 6, Rule.not 41, Rule.and 12 1, Rule.ex 1 43, Rule.and 17 44, Rule.ex 2 45, Rule.or 42 46, Rule.and 12 2, Rule.ex 1 48, Rule.and 17 49, Rule.ex 2 50, Rule.or 42 51, Rule.and 12 3, Rule.ex 1 53, Rule.and 17 54, Rule.ex 2 55, Rule.or 42 56, Rule.and 12 4, Rule.ex 1 58, Rule.and 17 59, Rule.ex 2 60, Rule.or 42 61, Rule.and 12 5, Rule.ex 1 63, Rule.and 17 64, Rule.ex 2 65, Rule.or 42 66, Rule.and 38 39, Rule.and 68 40, Rule.and 47 69, Rule.and 38 39, Rule.and 62 71, Rule.or 70 72, Rule.and 62 40, Rule.or 47 74, Rule.or 75 62, Rule.and 39 40, Rule.and 52 77, Rule.and 57 39, Rule.and 67 39, Rule.or 78 79, Rule.or 81 80, Rule.and 52 38, Rule.and 38 40, Rule.and 57 84, Rule.and 67 38, Rule.or 83 85, Rule.or 87 86, Rule.and 67 40, Rule.or 52 57, Rule.or 90 89, Rule.ex 2 11, Rule.not 92, Rule.or 73 76, Rule.or 94 82, Rule.or 95 88, Rule.or 96 91, Rule.and 93 97, Rule.ex 1 98]
def w1 (n m : ℕ) (P : List Pred) : Pred := P.getD 72 bot
def w2 (n m : ℕ) (P : List Pred) : Pred := P.getD 75 bot
def w3 (n m : ℕ) (P : List Pred) : Pred := P.getD 81 bot
def w4 (n m : ℕ) (P : List Pred) : Pred := P.getD 87 bot
def w5 (n m : ℕ) (P : List Pred) : Pred := P.getD 90 bot
def w6 (n m : ℕ) (P : List Pred) : Pred := ltP 2 1
def w7 (n m : ℕ) (P : List Pred) : Pred := ltP 2 3
def w8 (n m : ℕ) (P : List Pred) : Pred := ltP 3 1
def w9 (n m : ℕ) (P : List Pred) : Pred := ltP 3 2
def w10 (n m : ℕ) (P : List Pred) : Pred := ltP 1 3
def w11 (n m : ℕ) (P : List Pred) : Pred := ltP 1 2
def w12 (n m : ℕ) (P : List Pred) : Pred := eqP 1 2
def w13 (n m : ℕ) (P : List Pred) : Pred := EP m 1 2
def w14 (n m : ℕ) (P : List Pred) : Pred := andP (w7 n m P) (w8 n m P)
def w15 (n m : ℕ) (P : List Pred) : Pred := exP n 3 (w14 n m P)
def w16 (n m : ℕ) (P : List Pred) : Pred := notP (w15 n m P)
def w17 (n m : ℕ) (P : List Pred) : Pred := andP (w6 n m P) (w16 n m P)
def w18 (n m : ℕ) (P : List Pred) : Pred := andP (w6 n m P) (w10 n m P)
def w19 (n m : ℕ) (P : List Pred) : Pred := exP n 1 (w18 n m P)
def w20 (n m : ℕ) (P : List Pred) : Pred := notP (w19 n m P)
def w21 (n m : ℕ) (P : List Pred) : Pred := andP (w7 n m P) (w20 n m P)
def w22 (n m : ℕ) (P : List Pred) : Pred := andP (w9 n m P) (w6 n m P)
def w23 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w22 n m P)
def w24 (n m : ℕ) (P : List Pred) : Pred := notP (w23 n m P)
def w25 (n m : ℕ) (P : List Pred) : Pred := andP (w8 n m P) (w24 n m P)
def w26 (n m : ℕ) (P : List Pred) : Pred := andP (w21 n m P) (w25 n m P)
def w27 (n m : ℕ) (P : List Pred) : Pred := exP n 3 (w26 n m P)
def w28 (n m : ℕ) (P : List Pred) : Pred := andP (w13 n m P) (w6 n m P)
def w29 (n m : ℕ) (P : List Pred) : Pred := andP (w28 n m P) (w17 n m P)
def w30 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w29 n m P)
def w31 (n m : ℕ) (P : List Pred) : Pred := andP (w28 n m P) (w27 n m P)
def w32 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w31 n m P)
def w33 (n m : ℕ) (P : List Pred) : Pred := notP (w17 n m P)
def w34 (n m : ℕ) (P : List Pred) : Pred := notP (w27 n m P)
def w35 (n m : ℕ) (P : List Pred) : Pred := andP (w33 n m P) (w34 n m P)
def w36 (n m : ℕ) (P : List Pred) : Pred := andP (w28 n m P) (w35 n m P)
def w37 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w36 n m P)
def w38 (n m : ℕ) (P : List Pred) : Pred := notP (w30 n m P)
def w39 (n m : ℕ) (P : List Pred) : Pred := notP (w32 n m P)
def w40 (n m : ℕ) (P : List Pred) : Pred := notP (w37 n m P)
def w41 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w6 n m P)
def w42 (n m : ℕ) (P : List Pred) : Pred := notP (w41 n m P)
def w43 (n m : ℕ) (P : List Pred) : Pred := andP (w12 n m P) (w1 n m P)
def w44 (n m : ℕ) (P : List Pred) : Pred := exP n 1 (w43 n m P)
def w45 (n m : ℕ) (P : List Pred) : Pred := andP (w17 n m P) (w44 n m P)
def w46 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w45 n m P)
def w47 (n m : ℕ) (P : List Pred) : Pred := orP (w42 n m P) (w46 n m P)
def w48 (n m : ℕ) (P : List Pred) : Pred := andP (w12 n m P) (w2 n m P)
def w49 (n m : ℕ) (P : List Pred) : Pred := exP n 1 (w48 n m P)
def w50 (n m : ℕ) (P : List Pred) : Pred := andP (w17 n m P) (w49 n m P)
def w51 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w50 n m P)
def w52 (n m : ℕ) (P : List Pred) : Pred := orP (w42 n m P) (w51 n m P)
def w53 (n m : ℕ) (P : List Pred) : Pred := andP (w12 n m P) (w3 n m P)
def w54 (n m : ℕ) (P : List Pred) : Pred := exP n 1 (w53 n m P)
def w55 (n m : ℕ) (P : List Pred) : Pred := andP (w17 n m P) (w54 n m P)
def w56 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w55 n m P)
def w57 (n m : ℕ) (P : List Pred) : Pred := orP (w42 n m P) (w56 n m P)
def w58 (n m : ℕ) (P : List Pred) : Pred := andP (w12 n m P) (w4 n m P)
def w59 (n m : ℕ) (P : List Pred) : Pred := exP n 1 (w58 n m P)
def w60 (n m : ℕ) (P : List Pred) : Pred := andP (w17 n m P) (w59 n m P)
def w61 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w60 n m P)
def w62 (n m : ℕ) (P : List Pred) : Pred := orP (w42 n m P) (w61 n m P)
def w63 (n m : ℕ) (P : List Pred) : Pred := andP (w12 n m P) (w5 n m P)
def w64 (n m : ℕ) (P : List Pred) : Pred := exP n 1 (w63 n m P)
def w65 (n m : ℕ) (P : List Pred) : Pred := andP (w17 n m P) (w64 n m P)
def w66 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w65 n m P)
def w67 (n m : ℕ) (P : List Pred) : Pred := orP (w42 n m P) (w66 n m P)
def w68 (n m : ℕ) (P : List Pred) : Pred := andP (w38 n m P) (w39 n m P)
def w69 (n m : ℕ) (P : List Pred) : Pred := andP (w68 n m P) (w40 n m P)
def w70 (n m : ℕ) (P : List Pred) : Pred := andP (w47 n m P) (w69 n m P)
def w71 (n m : ℕ) (P : List Pred) : Pred := andP (w38 n m P) (w39 n m P)
def w72 (n m : ℕ) (P : List Pred) : Pred := andP (w62 n m P) (w71 n m P)
def w73 (n m : ℕ) (P : List Pred) : Pred := orP (w70 n m P) (w72 n m P)
def w74 (n m : ℕ) (P : List Pred) : Pred := andP (w62 n m P) (w40 n m P)
def w75 (n m : ℕ) (P : List Pred) : Pred := orP (w47 n m P) (w74 n m P)
def w76 (n m : ℕ) (P : List Pred) : Pred := orP (w75 n m P) (w62 n m P)
def w77 (n m : ℕ) (P : List Pred) : Pred := andP (w39 n m P) (w40 n m P)
def w78 (n m : ℕ) (P : List Pred) : Pred := andP (w52 n m P) (w77 n m P)
def w79 (n m : ℕ) (P : List Pred) : Pred := andP (w57 n m P) (w39 n m P)
def w80 (n m : ℕ) (P : List Pred) : Pred := andP (w67 n m P) (w39 n m P)
def w81 (n m : ℕ) (P : List Pred) : Pred := orP (w78 n m P) (w79 n m P)
def w82 (n m : ℕ) (P : List Pred) : Pred := orP (w81 n m P) (w80 n m P)
def w83 (n m : ℕ) (P : List Pred) : Pred := andP (w52 n m P) (w38 n m P)
def w84 (n m : ℕ) (P : List Pred) : Pred := andP (w38 n m P) (w40 n m P)
def w85 (n m : ℕ) (P : List Pred) : Pred := andP (w57 n m P) (w84 n m P)
def w86 (n m : ℕ) (P : List Pred) : Pred := andP (w67 n m P) (w38 n m P)
def w87 (n m : ℕ) (P : List Pred) : Pred := orP (w83 n m P) (w85 n m P)
def w88 (n m : ℕ) (P : List Pred) : Pred := orP (w87 n m P) (w86 n m P)
def w89 (n m : ℕ) (P : List Pred) : Pred := andP (w67 n m P) (w40 n m P)
def w90 (n m : ℕ) (P : List Pred) : Pred := orP (w52 n m P) (w57 n m P)
def w91 (n m : ℕ) (P : List Pred) : Pred := orP (w90 n m P) (w89 n m P)
def w92 (n m : ℕ) (P : List Pred) : Pred := exP n 2 (w11 n m P)
def w93 (n m : ℕ) (P : List Pred) : Pred := notP (w92 n m P)
def w94 (n m : ℕ) (P : List Pred) : Pred := orP (w73 n m P) (w76 n m P)
def w95 (n m : ℕ) (P : List Pred) : Pred := orP (w94 n m P) (w82 n m P)
def w96 (n m : ℕ) (P : List Pred) : Pred := orP (w95 n m P) (w88 n m P)
def w97 (n m : ℕ) (P : List Pred) : Pred := orP (w96 n m P) (w91 n m P)
def w98 (n m : ℕ) (P : List Pred) : Pred := andP (w93 n m P) (w97 n m P)
def w99 (n m : ℕ) (P : List Pred) : Pred := exP n 1 (w98 n m P)
def W (n m : ℕ) (P : List Pred) : List Pred := [w1 n m P, w2 n m P, w3 n m P, w4 n m P, w5 n m P, w6 n m P, w7 n m P, w8 n m P, w9 n m P, w10 n m P, w11 n m P, w12 n m P, w13 n m P, w14 n m P, w15 n m P, w16 n m P, w17 n m P, w18 n m P, w19 n m P, w20 n m P, w21 n m P, w22 n m P, w23 n m P, w24 n m P, w25 n m P, w26 n m P, w27 n m P, w28 n m P, w29 n m P, w30 n m P, w31 n m P, w32 n m P, w33 n m P, w34 n m P, w35 n m P, w36 n m P, w37 n m P, w38 n m P, w39 n m P, w40 n m P, w41 n m P, w42 n m P, w43 n m P, w44 n m P, w45 n m P, w46 n m P, w47 n m P, w48 n m P, w49 n m P, w50 n m P, w51 n m P, w52 n m P, w53 n m P, w54 n m P, w55 n m P, w56 n m P, w57 n m P, w58 n m P, w59 n m P, w60 n m P, w61 n m P, w62 n m P, w63 n m P, w64 n m P, w65 n m P, w66 n m P, w67 n m P, w68 n m P, w69 n m P, w70 n m P, w71 n m P, w72 n m P, w73 n m P, w74 n m P, w75 n m P, w76 n m P, w77 n m P, w78 n m P, w79 n m P, w80 n m P, w81 n m P, w82 n m P, w83 n m P, w84 n m P, w85 n m P, w86 n m P, w87 n m P, w88 n m P, w89 n m P, w90 n m P, w91 n m P, w92 n m P, w93 n m P, w94 n m P, w95 n m P, w96 n m P, w97 n m P, w98 n m P, w99 n m P]
lemma semRound_T (n m : ℕ) (P : List Pred) : semRound n m T P = W n m P := by
  unfold semRound
  have h := foldl_build (semRule n m P) T [] (W n m P) (by
    intro j hj
    simp only [List.nil_append]
    have hj' : j < 99 := hj
    interval_cases j <;> rfl) rfl
  simpa using h

lemma T_ok : ∀ rl ∈ T, ruleOK rl = true := by decide

lemma fold_sem (n m : ℕ) (hn : 1 ≤ n) (prv : List Pred) : ∀ (rules : List Rule),
    (∀ rl ∈ rules, ruleOK rl = true) → ∀ cur : List Pred,
    rules.foldl (fun c rl => c ++ [evalRule n 3 m (prv.map (Rm n)) c rl]) (cur.map (Rm n)) =
    (rules.foldl (fun c rl => c ++ [semRule n m prv c rl]) cur).map (Rm n) := by
  intro rules
  induction rules with
  | nil => intros; rfl
  | cons r rs ih =>
    intro hok cur
    simp only [List.foldl_cons]
    rw [evalRule_sem n m hn prv cur r (hok r (by simp))]
    rw [show cur.map (Rm n) ++ [Rm n (semRule n m prv cur r)] = (cur ++ [semRule n m prv cur r]).map (Rm n)
      by simp]
    exact ih (fun rl h => hok rl (by simp [h])) _

lemma round_sem (n m : ℕ) (hn : 1 ≤ n) (prv : List Pred) :
    UniformTemplate.round n 3 m T (prv.map (Rm n)) = (semRound n m T prv).map (Rm n) := by
  unfold UniformTemplate.round semRound
  have := fold_sem n m hn prv T T_ok []
  simpa using this

lemma iter_succ' (n r m : ℕ) (X : List Rule) : ∀ k s,
    iter n r m X (k+1) s = UniformTemplate.round n r m X (iter n r m X k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih]; rfl

lemma iter_sem (n m : ℕ) (hn : 1 ≤ n) : ∀ k,
    iter n 3 m T k (T.map fun _ => 0) = (semIter n m T k).map (Rm n) := by
  intro k
  induction k with
  | zero => simp [iter, semIter, Rm_bot]
  | succ k ih => rw [iter_succ', ih, round_sem n m hn]; rfl

lemma answer_eq (n m : ℕ) (hn : 1 ≤ n) : answer n 3 m T =
    (Rm n ((semIter n m T (T.length * n ^ 3)).getD 98 bot) == 2 ^ (n ^ 3) - 1) := by
  unfold answer; rw [iter_sem n m hn]
  show (getRel ((semIter n m T (T.length * n ^ 3)).map (Rm n)) T.length == 2 ^ (n ^ 3) - 1) = _
  rw [getRel_map]; rfl

lemma semIter_succ (n m k : ℕ) : semIter n m T (k+1) = W n m (semIter n m T k) := by
  rw [semIter, semRound_T]

section sem
variable (n m : ℕ) (P : List Pred)

lemma ex1_iff (f : Pred) (x y z : ℕ) : exP n 1 f x y z = true ↔ ∃ v < n, f v y z = true := by
  simp [exP, List.any_eq_true]
lemma ex2_iff (f : Pred) (x y z : ℕ) : exP n 2 f x y z = true ↔ ∃ v < n, f x v z = true := by
  simp [exP, List.any_eq_true]
lemma ex3_iff (f : Pred) (x y z : ℕ) : exP n 3 f x y z = true ↔ ∃ v < n, f x y v = true := by
  simp [exP, List.any_eq_true]
lemma and_iff (f g : Pred) (x y z : ℕ) : andP f g x y z = true ↔ f x y z = true ∧ g x y z = true := by
  simp [andP]
lemma or_iff (f g : Pred) (x y z : ℕ) : orP f g x y z = true ↔ f x y z = true ∨ g x y z = true := by
  simp [orP]
lemma not_iff (f : Pred) (x y z : ℕ) : notP f x y z = true ↔ ¬ f x y z = true := by
  simp [notP]

lemma s17 (x y z : ℕ) (hx : x < n) : w17 n m P x y z = true ↔ y + 1 = x := by
  simp [w17, w6, w16, w15, w14, w7, w8, andP, notP, exP, ltP, pk]
  constructor
  · rintro ⟨h1, h2⟩; have := h2 (y+1) (by omega) (by omega); omega
  · intro h; exact ⟨by omega, fun v _ h1 => by omega⟩

lemma s21 (x y z : ℕ) (hz : z < n) : w21 n m P x y z = true ↔ y + 1 = z := by
  simp [w21, w7, w20, w19, w18, w6, w10, andP, notP, exP, ltP, pk]
  constructor
  · rintro ⟨h1, h2⟩; have := h2 (y+1) (by omega) (by omega); omega
  · intro h; exact ⟨by omega, fun v _ h1 => by omega⟩

lemma s25 (x y z : ℕ) (hx : x < n) : w25 n m P x y z = true ↔ z + 1 = x := by
  simp [w25, w8, w24, w23, w22, w9, w6, andP, notP, exP, ltP, pk]
  constructor
  · rintro ⟨h1, h2⟩; have := h2 (z+1) (by omega) (by omega); omega
  · intro h; exact ⟨by omega, fun v _ h1 => by omega⟩

lemma s27 (x y z : ℕ) (hx : x < n) : w27 n m P x y z = true ↔ y + 2 = x := by
  rw [w27, ex3_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [w26, and_iff, s21 n m P x y v hv, s25 n m P x y v hx] at h; omega
  · intro h
    refine ⟨y+1, by omega, ?_⟩
    rw [w26, and_iff, s21 n m P x y (y+1) (by omega), s25 n m P x y (y+1) hx]; omega

lemma s28 (x y z : ℕ) : w28 n m P x y z = true ↔ adj m x y = true ∧ y < x := by
  simp [w28, w13, w6, andP, EP, ltP, pk]

lemma s30 (x y z : ℕ) (hx : x < n) : w30 n m P x y z = true ↔ ∃ v, v + 1 = x ∧ adj m x v = true := by
  rw [w30, ex2_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [w29, and_iff, s28, s17 n m P x v z hx] at h
    exact ⟨v, h.2, h.1.1⟩
  · rintro ⟨v, h1, h2⟩
    refine ⟨v, by omega, ?_⟩
    rw [w29, and_iff, s28, s17 n m P x v z hx]
    exact ⟨⟨h2, by omega⟩, h1⟩

lemma s32 (x y z : ℕ) (hx : x < n) : w32 n m P x y z = true ↔ ∃ v, v + 2 = x ∧ adj m x v = true := by
  rw [w32, ex2_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [w31, and_iff, s28, s27 n m P x v z hx] at h
    exact ⟨v, h.2, h.1.1⟩
  · rintro ⟨v, h1, h2⟩
    refine ⟨v, by omega, ?_⟩
    rw [w31, and_iff, s28, s27 n m P x v z hx]
    exact ⟨⟨h2, by omega⟩, h1⟩

lemma s37 (x y z : ℕ) (hx : x < n) : w37 n m P x y z = true ↔ ∃ v, v + 3 ≤ x ∧ adj m x v = true := by
  rw [w37, ex2_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [w36, and_iff, s28, w35, and_iff, w33, w34, not_iff, not_iff, s17 n m P x v z hx,
      s27 n m P x v z hx] at h
    exact ⟨v, by omega, h.1.1⟩
  · rintro ⟨v, h1, h2⟩
    refine ⟨v, by omega, ?_⟩
    rw [w36, and_iff, s28, w35, and_iff, w33, w34, not_iff, not_iff, s17 n m P x v z hx,
      s27 n m P x v z hx]
    exact ⟨⟨h2, by omega⟩, by omega, by omega⟩

lemma s42 (x y z : ℕ) (hx : x < n) : w42 n m P x y z = true ↔ x = 0 := by
  simp [w42, w41, w6, notP, exP, ltP, pk]
  constructor
  · intro h; by_contra h'; exact absurd (h 0 (by omega)) (by omega)
  · intro h v _; omega

lemma H_shape (f : Pred) (x y z : ℕ) (hx : x < n) :
    orP (w42 n m P) (exP n 2 (andP (w17 n m P) (exP n 1 (andP (w12 n m P) f)))) x y z = true ↔
      x = 0 ∨ ∃ v, v + 1 = x ∧ f v v z = true := by
  rw [or_iff, s42 n m P x y z hx, ex2_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨v, hv, h⟩
    rw [and_iff, s17 n m P x v z hx, ex1_iff] at h
    obtain ⟨h1, u, hu, h2⟩ := h
    rw [and_iff] at h2
    simp [w12, eqP, pk] at h2
    obtain ⟨rfl, h3⟩ := h2
    exact ⟨u, h1, h3⟩
  · rintro ⟨v, h1, h2⟩
    refine ⟨v, by omega, ?_⟩
    rw [and_iff, s17 n m P x v z hx, ex1_iff]
    refine ⟨h1, v, by omega, ?_⟩
    rw [and_iff]
    simp [w12, eqP, pk, h2]

lemma s93 (x y z : ℕ) (hx : x < n) : w93 n m P x y z = true ↔ x + 1 = n := by
  simp [w93, w92, w11, notP, exP, ltP, pk]
  constructor
  · intro h; by_contra h'; exact absurd (h (x+1) (by omega)) (by omega)
  · intro h v hv; omega

end sem

def pat3 (a b c : ℕ) : ℕ := if a = b then (if b = c then 0 else 1) else if a = c then 2 else if b = c then 3 else 4
def piT : List (List ℕ) := [[0,0,0,0], [0,0,0,1], [0,0,1,0], [0,0,1,1], [0,0,1,2], [0,1,0,0], [0,1,0,1], [0,1,0,2], [0,1,1,0], [0,1,1,1], [0,1,1,2], [0,1,2,0], [0,1,2,1], [0,1,2,2]]
def pv (i j : ℕ) : ℕ := (piT.getD i []).getD j 0
def abcI (i : ℕ) : ℕ := pat3 (pv i 0) (pv i 1) (pv i 2)
def bcdI (i : ℕ) : ℕ := pat3 (pv i 1) (pv i 2) (pv i 3)
def DCI (i : ℕ) : Bool := pv i 3 == pv i 2
def DBI (i : ℕ) : Bool := pv i 3 == pv i 1
def DAI (i : ℕ) : Bool := pv i 3 == pv i 0
def condB (i : ℕ) (a1 a2 a3 : Bool) : Bool := (!DCI i || !a1) && (!DBI i || !a2) && (!DAI i || !a3)
def U (p : ℕ) (hf : ℕ → Bool) (a1 a2 a3 : Bool) : Bool :=
  (List.range 14).any fun i => (bcdI i == p) && hf (abcI i) && condB i a1 a2 a3
def hv (h0 h1 h2 h3 h4 : Bool) (q : ℕ) : Bool := [h0, h1, h2, h3, h4].getD q false
def F0 (h0 h1 h2 h3 h4 a1 a2 a3 : Bool) : Bool := ((h0 && (((!a1) && (!a2)) && (!a3))) || (h3 && ((!a1) && (!a2))))
def F1 (h0 h1 h2 h3 h4 a1 a2 a3 : Bool) : Bool := ((h0 || (h3 && (!a3))) || h3)
def F2 (h0 h1 h2 h3 h4 a1 a2 a3 : Bool) : Bool := (((h1 && ((!a2) && (!a3))) || (h2 && (!a2))) || (h4 && (!a2)))
def F3 (h0 h1 h2 h3 h4 a1 a2 a3 : Bool) : Bool := (((h1 && (!a1)) || (h2 && ((!a1) && (!a3)))) || (h4 && (!a1)))
def F4 (h0 h1 h2 h3 h4 a1 a2 a3 : Bool) : Bool := ((h1 || h2) || (h4 && (!a3)))

lemma F_U : ∀ h0 h1 h2 h3 h4 a1 a2 a3 : Bool,
    F0 h0 h1 h2 h3 h4 a1 a2 a3 = U 0 (hv h0 h1 h2 h3 h4) a1 a2 a3 ∧
    F1 h0 h1 h2 h3 h4 a1 a2 a3 = U 1 (hv h0 h1 h2 h3 h4) a1 a2 a3 ∧
    F2 h0 h1 h2 h3 h4 a1 a2 a3 = U 2 (hv h0 h1 h2 h3 h4) a1 a2 a3 ∧
    F3 h0 h1 h2 h3 h4 a1 a2 a3 = U 3 (hv h0 h1 h2 h3 h4) a1 a2 a3 ∧
    F4 h0 h1 h2 h3 h4 a1 a2 a3 = U 4 (hv h0 h1 h2 h3 h4) a1 a2 a3 := by decide

lemma U_iff (p : ℕ) (hf : ℕ → Bool) (a1 a2 a3 : Bool) : U p hf a1 a2 a3 = true ↔
    ∃ i < 14, bcdI i = p ∧ hf (abcI i) = true ∧ condB i a1 a2 a3 = true := by
  simp [U, List.any_eq_true, and_assoc]

lemma condB_iff (i : ℕ) (a1 a2 a3 : Bool) : condB i a1 a2 a3 = true ↔
    (DCI i = true → a1 = false) ∧ (DBI i = true → a2 = false) ∧ (DAI i = true → a3 = false) := by
  unfold condB
  cases DCI i <;> cases DBI i <;> cases DAI i <;> cases a1 <;> cases a2 <;> cases a3 <;> simp

def match4 (i a b c d : ℕ) : Prop :=
  (a = b ↔ pv i 0 = pv i 1) ∧ (a = c ↔ pv i 0 = pv i 2) ∧ (a = d ↔ pv i 0 = pv i 3) ∧
  (b = c ↔ pv i 1 = pv i 2) ∧ (b = d ↔ pv i 1 = pv i 3) ∧ (c = d ↔ pv i 2 = pv i 3)

instance (i a b c d : ℕ) : Decidable (match4 i a b c d) := by unfold match4; infer_instance

lemma fin1 : ∀ a < 3, ∀ b < 3, ∀ c < 3, ∀ d < 3, ∃ i < 14, match4 i a b c d := by decide

lemma pat3_congr {a b c a' b' c' : ℕ} (h1 : a = b ↔ a' = b') (h2 : a = c ↔ a' = c') (h3 : b = c ↔ b' = c') :
    pat3 a b c = pat3 a' b' c' := by
  simp only [pat3, propext h1, propext h2, propext h3]

lemma fin2 : ∀ i, ∀ a b c d : ℕ, match4 i a b c d →
    pat3 a b c = abcI i ∧ pat3 b c d = bcdI i ∧ (d = c ↔ DCI i = true) ∧ (d = b ↔ DBI i = true) ∧
      (d = a ↔ DAI i = true) := by
  intro i a b c d hm
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  refine ⟨pat3_congr m1 m2 m4, pat3_congr m4 m5 m6, ?_, ?_, ?_⟩
  · simp only [DCI, beq_iff_eq]; rw [eq_comm, m6, eq_comm]
  · simp only [DBI, beq_iff_eq]; rw [eq_comm, m5, eq_comm]
  · simp only [DAI, beq_iff_eq]; rw [eq_comm, m3, eq_comm]

lemma fin3 : ∀ i < 14, ∀ a < 3, ∀ b < 3, ∀ c < 3, pat3 a b c = abcI i → ∃ d < 3, match4 i a b c d := by
  decide

lemma fin4 : ∀ p < 5, ∃ a < 3, ∃ b < 3, ∃ c < 3, pat3 a b c = p := by decide

lemma fin5 : ∀ p < 5, ∃ i < 14, bcdI i = p ∧ condB i false false false = true := by decide

lemma fin6 : ∀ i < 14, abcI i < 5 := by decide

lemma pat3_lt (a b c : ℕ) : pat3 a b c < 5 := by unfold pat3; split_ifs <;> omega

def Tm (m q x : ℕ) : Prop := ∃ c : ℕ → ℕ, (∀ j, c j < 3) ∧
  (∀ u v, u ≤ x → v ≤ x → adj m u v = true → c (u+2) ≠ c (v+2)) ∧ pat3 (c x) (c (x+1)) (c (x+2)) = q

lemma adj_irrefl (m u : ℕ) : adj m u u = false := by simp [adj]

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx; rw [min_comm, max_comm]
  by_cases h : u = v
  · subst h; rfl
  · rw [bne_comm]

lemma Tm_zero (m q : ℕ) (hq : q < 5) : Tm m q 0 := by
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := fin4 q hq
  refine ⟨fun j => if j = 0 then a else if j = 1 then b else if j = 2 then c else 0, ?_, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> omega
  · intro u v hu hv hadj
    have : u = 0 := by omega
    have : v = 0 := by omega
    subst u; subst v; rw [adj_irrefl] at hadj; exact absurd hadj (by simp)
  · simpa using h

lemma Tm_succ (n m x : ℕ) (hx : x + 1 < n)
    (hbw : ∀ u v : ℕ, u < n → v < n → adj m u v = true → u ≤ v + 3) (q : ℕ) (a1 a2 a3 : Bool)
    (h1 : a1 = true ↔ ∃ v, v + 1 = x + 1 ∧ adj m (x+1) v = true)
    (h2 : a2 = true ↔ ∃ v, v + 2 = x + 1 ∧ adj m (x+1) v = true)
    (h3 : a3 = true ↔ ∃ v, v + 3 ≤ x + 1 ∧ adj m (x+1) v = true) :
    Tm m q (x+1) ↔ ∃ i < 14, bcdI i = q ∧ Tm m (abcI i) x ∧ condB i a1 a2 a3 = true := by
  constructor
  · rintro ⟨c, hc3, hprop, hpat⟩
    obtain ⟨i, hi, hm⟩ := fin1 (c x) (hc3 _) (c (x+1)) (hc3 _) (c (x+2)) (hc3 _) (c (x+3)) (hc3 _)
    obtain ⟨f1, f2, fC, fB, fA⟩ := fin2 i _ _ _ _ hm
    refine ⟨i, hi, ?_, ⟨c, hc3, fun u v hu hv h => hprop u v (by omega) (by omega) h, f1⟩, ?_⟩
    · rw [← f2, ← hpat]
    · rw [condB_iff]
      refine ⟨fun hD => ?_, fun hD => ?_, fun hD => ?_⟩
      · cases ha : a1
        · rfl
        · obtain ⟨v, hv, hadj⟩ := h1.1 ha
          have : v = x := by omega
          subst this
          exact absurd (fC.2 hD) (hprop (v+1) v (le_refl _) (by omega) hadj)
      · cases ha : a2
        · rfl
        · obtain ⟨v, hv, hadj⟩ := h2.1 ha
          have : v + 1 = x := by omega
          subst this
          exact absurd (fB.2 hD) (hprop (v+1+1) v (le_refl _) (by omega) hadj)
      · cases ha : a3
        · rfl
        · obtain ⟨v, hv, hadj⟩ := h3.1 ha
          have hb := hbw (x+1) v hx (by omega) hadj
          have : v + 2 = x := by omega
          subst this
          exact absurd (fA.2 hD) (hprop (v+2+1) v (le_refl _) (by omega) hadj)
  · rintro ⟨i, hi, hq, ⟨c, hc3, hprop, hpat⟩, hcond⟩
    rw [condB_iff] at hcond
    obtain ⟨d, hd, hm⟩ := fin3 i hi _ (hc3 x) _ (hc3 (x+1)) _ (hc3 (x+2)) hpat
    obtain ⟨f1, f2, fC, fB, fA⟩ := fin2 i _ _ _ _ hm
    have key : ∀ v ≤ x, adj m (x+1) v = true → d ≠ c (v+2) := by
      intro v hv hadj
      have hb := hbw (x+1) v hx (by omega) hadj
      by_cases e1 : v = x
      · subst e1
        have : a1 = true := h1.2 ⟨v, rfl, hadj⟩
        intro hdc
        have := hcond.1 (fC.1 hdc); simp_all
      · by_cases e2 : v + 1 = x
        · subst e2
          have : a2 = true := h2.2 ⟨v, rfl, hadj⟩
          intro hdc
          have := hcond.2.1 (fB.1 hdc); simp_all
        · have e3 : v + 2 = x := by omega
          subst e3
          have : a3 = true := h3.2 ⟨v, by omega, hadj⟩
          intro hdc
          have := hcond.2.2 (fA.1 hdc); simp_all
    refine ⟨fun j => if j = x + 3 then d else c j, ?_, ?_, ?_⟩
    · intro j; dsimp only; split_ifs; exact hd; exact hc3 j
    · intro u v hu hv hadj
      simp only
      by_cases hux : u = x + 1
      · subst hux
        by_cases hvx : v = x + 1
        · subst hvx; rw [adj_irrefl] at hadj; exact absurd hadj (by simp)
        · rw [if_pos rfl, if_neg (by omega)]
          exact key v (by omega) hadj
      · by_cases hvx : v = x + 1
        · subst hvx
          rw [if_neg (by omega), if_pos rfl]
          rw [adj_symm] at hadj
          exact (key u (by omega) hadj).symm
        · rw [if_neg (by omega), if_neg (by omega)]
          exact hprop u v (by omega) (by omega) hadj
    · simp only [show x + 1 + 1 = x + 2 by omega, show x + 1 + 2 = x + 3 by omega,
        if_neg (show x + 1 ≠ x + 3 by omega), if_neg (show x + 2 ≠ x + 3 by omega), ↓reduceIte]
      rw [f2, hq]

def Gi (q : ℕ) : ℕ := [72, 75, 81, 87, 90].getD q 0

def Inv (n m k : ℕ) (P : List Pred) : Prop := ∀ q < 5, ∀ v y z, v < n → y < n → z < n →
  (P.getD (Gi q) bot v y z = true ↔ v < k ∧ Tm m q v)

section inv
variable (n m : ℕ) (P : List Pred)

lemma wG0_F (x y z : ℕ) : w73 n m P x y z = F0 (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z) (w67 n m P x y z) (w30 n m P x y z) (w32 n m P x y z) (w37 n m P x y z) := rfl
lemma wG1_F (x y z : ℕ) : w76 n m P x y z = F1 (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z) (w67 n m P x y z) (w30 n m P x y z) (w32 n m P x y z) (w37 n m P x y z) := rfl
lemma wG2_F (x y z : ℕ) : w82 n m P x y z = F2 (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z) (w67 n m P x y z) (w30 n m P x y z) (w32 n m P x y z) (w37 n m P x y z) := rfl
lemma wG3_F (x y z : ℕ) : w88 n m P x y z = F3 (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z) (w67 n m P x y z) (w30 n m P x y z) (w32 n m P x y z) (w37 n m P x y z) := rfl
lemma wG4_F (x y z : ℕ) : w91 n m P x y z = F4 (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z) (w67 n m P x y z) (w30 n m P x y z) (w32 n m P x y z) (w37 n m P x y z) := rfl

lemma Hq (q : ℕ) (hq : q < 5) (x y z : ℕ) (hx : x < n) :
    hv (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z) (w67 n m P x y z) q = true ↔
      x = 0 ∨ ∃ v, v + 1 = x ∧ P.getD (Gi q) bot v v z = true := by
  interval_cases q
  · exact H_shape n m P (P.getD 72 bot) x y z hx
  · exact H_shape n m P (P.getD 75 bot) x y z hx
  · exact H_shape n m P (P.getD 81 bot) x y z hx
  · exact H_shape n m P (P.getD 87 bot) x y z hx
  · exact H_shape n m P (P.getD 90 bot) x y z hx

lemma Gq_U (q : ℕ) (hq : q < 5) (x y z : ℕ) : (W n m P).getD (Gi q) bot x y z =
    U q (hv (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z) (w67 n m P x y z))
      (w30 n m P x y z) (w32 n m P x y z) (w37 n m P x y z) := by
  have hF := F_U (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z)
    (w67 n m P x y z) (w30 n m P x y z) (w32 n m P x y z) (w37 n m P x y z)
  interval_cases q
  · exact (wG0_F n m P x y z).trans hF.1
  · exact (wG1_F n m P x y z).trans hF.2.1
  · exact (wG2_F n m P x y z).trans hF.2.2.1
  · exact (wG3_F n m P x y z).trans hF.2.2.2.1
  · exact (wG4_F n m P x y z).trans hF.2.2.2.2

lemma Inv_succ (k : ℕ) (hbw : ∀ u v : ℕ, u < n → v < n → adj m u v = true → u ≤ v + 3)
    (hI : Inv n m k P) : Inv n m (k+1) (W n m P) := by
  intro q hq x y z hx hy hz
  rw [Gq_U n m P q hq x y z, U_iff]
  have hH : ∀ q' < 5, hv (w47 n m P x y z) (w52 n m P x y z) (w57 n m P x y z) (w62 n m P x y z)
      (w67 n m P x y z) q' = true ↔ x = 0 ∨ ∃ v, v + 1 = x ∧ v < k ∧ Tm m q' v := by
    intro q' hq'
    rw [Hq n m P q' hq' x y z hx]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨v, hv1, hv2⟩; exact ⟨v, hv1, (hI q' hq' v v z (by omega) (by omega) hz).1 hv2⟩
    · rintro ⟨v, hv1, hv2⟩; exact ⟨v, hv1, (hI q' hq' v v z (by omega) (by omega) hz).2 hv2⟩
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · have e1 : w30 n m P 0 y z = false := by
      cases h : w30 n m P 0 y z
      · rfl
      · obtain ⟨v, hv, _⟩ := (s30 n m P 0 y z hx).1 h; omega
    have e2 : w32 n m P 0 y z = false := by
      cases h : w32 n m P 0 y z
      · rfl
      · obtain ⟨v, hv, _⟩ := (s32 n m P 0 y z hx).1 h; omega
    have e3 : w37 n m P 0 y z = false := by
      cases h : w37 n m P 0 y z
      · rfl
      · obtain ⟨v, hv, _⟩ := (s37 n m P 0 y z hx).1 h; omega
    rw [e1, e2, e3]
    constructor
    · intro _; exact ⟨by omega, Tm_zero m q hq⟩
    · intro _
      obtain ⟨i, hi, hb, hc⟩ := fin5 q hq
      exact ⟨i, hi, hb, (hH _ (fin6 i hi)).2 (Or.inl rfl), hc⟩
  · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    have hT := Tm_succ n m x' hx hbw q (w30 n m P (x'+1) y z) (w32 n m P (x'+1) y z)
      (w37 n m P (x'+1) y z) (s30 n m P _ y z hx) (s32 n m P _ y z hx) (s37 n m P _ y z hx)
    rw [hT]
    constructor
    · rintro ⟨i, hi, hb, hh, hc⟩
      rw [hH _ (fin6 i hi)] at hh
      rcases hh with h | ⟨v, hv1, hv2, hv3⟩
      · omega
      · have : v = x' := by omega
        subst this
        exact ⟨by omega, i, hi, hb, hv3, hc⟩
    · rintro ⟨hk, i, hi, hb, hTm, hc⟩
      exact ⟨i, hi, hb, (hH _ (fin6 i hi)).2 (Or.inr ⟨x', rfl, by omega, hTm⟩), hc⟩

lemma s97 (x y z : ℕ) : w97 n m P x y z = true ↔ ∃ q < 5, (W n m P).getD (Gi q) bot x y z = true := by
  simp only [w97, w96, w95, w94, or_iff]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
    · exact ⟨3, by norm_num, h⟩
    · exact ⟨4, by norm_num, h⟩
  · rintro ⟨q, hq, h⟩
    interval_cases q
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end inv

lemma Inv_zero (n m : ℕ) : Inv n m 0 (semIter n m T 0) := by
  intro q hq v y z _ _ _
  have : (semIter n m T 0).getD (Gi q) bot = bot := by
    interval_cases q <;> rfl
  rw [this]; simp [bot]

lemma Inv_all (n m : ℕ) (hbw : ∀ u v : ℕ, u < n → v < n → adj m u v = true → u ≤ v + 3) :
    ∀ k, Inv n m k (semIter n m T k) := by
  intro k
  induction k with
  | zero => exact Inv_zero n m
  | succ k ih => rw [semIter_succ]; exact Inv_succ n m _ k hbw ih

def enc3 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + 3 * enc3 k (fun j => f (j+1))

lemma enc3_spec : ∀ k (f : ℕ → ℕ), (∀ j, f j < 3) →
    enc3 k f < 3 ^ k ∧ ∀ u < k, enc3 k f / 3 ^ u % 3 = f u := by
  intro k
  induction k with
  | zero => intro f _; simp [enc3]
  | succ k ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun j => f (j+1)) (fun j => hf _)
    have hf0 := hf 0
    simp only [enc3]
    generalize enc3 k (fun j => f (j+1)) = E at h1 h2
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; omega
    · intro u hu
      rcases u with _ | u
      · simp; omega
      · have hd : (f 0 + 3 * E) / 3 = E := by omega
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hd]
        exact h2 u (by omega)

lemma threeCol_iff (n m : ℕ) : threeCol n m = true ↔ ∃ c : ℕ → ℕ, (∀ j, c j < 3) ∧
    ∀ u v, u < n → v < n → adj m u v = true → c (u+2) ≠ c (v+2) := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_imp, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨c, _, hc⟩
    refine ⟨fun j => dig 3 c (j - 2 + 1), fun j => Nat.mod_lt _ (by norm_num), ?_⟩
    intro u v hu hv hadj
    simpa using hc u hu v hv hadj
  · rintro ⟨c, hc3, hc⟩
    obtain ⟨h1, h2⟩ := enc3_spec n (fun u => c (u+2)) (fun j => hc3 _)
    refine ⟨enc3 n (fun u => c (u+2)), h1, ?_⟩
    intro u hu v hv hadj
    have e1 := h2 u hu
    have e2 := h2 v hv
    simp only [dig, Nat.add_sub_cancel]
    rw [e1, e2]
    exact hc u v hu hv hadj

theorem main (n m : ℕ) (hn : 1 ≤ n)
    (hbw : ∀ u v : ℕ, u < n → v < n → adj m u v = true → u ≤ v + 3) :
    answer n 3 m T = threeCol n m := by
  apply Bool.eq_iff_iff.2
  rw [answer_eq n m hn, Rm_full n hn, threeCol_iff]
  have hTl : T.length = 99 := rfl
  have hK : n ≤ T.length * n ^ 3 := by
    rw [hTl]
    have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) n
    omega
  have hS : semIter n m T (T.length * n ^ 3) = W n m (semIter n m T (T.length * n ^ 3 - 1)) := by
    rw [← semIter_succ]; congr 1; omega
  have hI := Inv_all n m hbw (T.length * n ^ 3)
  rw [hS] at hI ⊢
  generalize semIter n m T (T.length * n ^ 3 - 1) = P at hI
  have h98 : (W n m P).getD 98 bot = w99 n m P := rfl
  rw [h98]
  have hans : ∀ x y z, x < n → y < n → z < n →
      (w99 n m P x y z = true ↔ ∃ q < 5, Tm m q (n - 1)) := by
    intro x y z hx hy hz
    rw [w99, ex1_iff]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [w98, and_iff, s93 n m P v y z hv, s97] at h
      obtain ⟨h1, q, hq, h2⟩ := h
      have := (hI q hq v y z hv hy hz).1 h2
      exact ⟨q, hq, by rw [show n - 1 = v by omega]; exact this.2⟩
    · rintro ⟨q, hq, hT⟩
      refine ⟨n - 1, by omega, ?_⟩
      rw [w98, and_iff, s93 n m P (n-1) y z (by omega), s97]
      exact ⟨by omega, q, hq, (hI q hq (n-1) y z (by omega) hy hz).2 ⟨by omega, hT⟩⟩
  constructor
  · intro h
    obtain ⟨q, _, c, hc3, hc, _⟩ := (hans 0 0 0 hn hn hn).1 (h 0 0 0 hn hn hn)
    exact ⟨c, hc3, fun u v hu hv hadj => hc u v (by omega) (by omega) hadj⟩
  · rintro ⟨c, hc3, hc⟩ x y z hx hy hz
    refine (hans x y z hx hy hz).2 ⟨pat3 (c (n-1)) (c (n-1+1)) (c (n-1+2)), pat3_lt _ _ _, c, hc3,
      fun u v hu hv hadj => hc u v (by omega) (by omega) hadj, rfl⟩

end PEqualNP.Outside.L_lib_24595

theorem PEqualNP.Outside.L_lib_24595 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 160 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → u ≤ v + 3) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m :=
  ⟨PEqualNP.Outside.L_lib_24595.T, by decide, by decide,
    fun n m hn hbw => PEqualNP.Outside.L_lib_24595.main n m hn hbw⟩
