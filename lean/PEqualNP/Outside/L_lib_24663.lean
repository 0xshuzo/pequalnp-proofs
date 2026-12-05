import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24663
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem or_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf]; simp

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t, t < N → p t = true := by
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [tb_maskOf, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

theorem setDig_enc1 {n x y z : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, show 1 - 1 = 0 from rfl, pow_zero, Nat.mul_one]
  omega

abbrev Pr := Nat → Nat → Nat → Bool

def ff : Pr := fun _ _ _ => false

def sel (a x y z : Nat) : Nat := if a = 1 then x else if a = 2 then y else z

def exv (n a : Nat) (P : Pr) : Pr := fun x y z =>
  (List.range n).any fun v => if a = 1 then P v y z else if a = 2 then P x v z else P x y v

def semR (n m : Nat) (Q : Nat → Pr) (cur : List Pr) : Rule → Pr
  | .E a b => fun x y z => adj m (sel a x y z) (sel b x y z)
  | .eq a b => fun x y z => (sel a x y z == sel b x y z)
  | .lt a b => fun x y z => decide (sel a x y z < sel b x y z)
  | .and i k => fun x y z => cur.getD (i - 1) ff x y z && cur.getD (k - 1) ff x y z
  | .or i k => fun x y z => cur.getD (i - 1) ff x y z || cur.getD (k - 1) ff x y z
  | .not i => fun x y z => !(cur.getD (i - 1) ff x y z)
  | .ex a i => exv n a (cur.getD (i - 1) ff)
  | .prev i => Q i

def semRound (n m : Nat) (Q : Nat → Pr) (rules : List Rule) (cur : List Pr) : List Pr :=
  rules.foldl (fun c rl => c ++ [semR n m Q c rl]) cur

def mk (n : Nat) (P : Pr) : Nat := maskOf (n ^ 3) (fun t => P (dig n t 1) (dig n t 2) (dig n t 3))

def good : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .lt a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | _ => true

theorem getRel_map (n : Nat) (cur : List Pr) (i : Nat) :
    getRel (cur.map (mk n)) i = mk n (cur.getD (i - 1) ff) := by
  unfold getRel
  have h0 : mk n ff = 0 := maskOf_false _
  rw [← h0, List.getD_map]

theorem dig_sel (n t a : Nat) (ha : 1 ≤ a ∧ a ≤ 3) :
    dig n t a = sel a (dig n t 1) (dig n t 2) (dig n t 3) := by
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl <;> simp [sel]

theorem tb_mk_enc {n x y z : Nat} (P : Pr) (hx : x < n) (hy : y < n) (hz : z < n) :
    (mk n P).testBit (enc n x y z) = P x y z := by
  unfold mk
  rw [tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
  simp [enc_lt hx hy hz]

theorem any_congr' {n : Nat} {f g : Nat → Bool} (h : ∀ v, v < n → f v = g v) :
    (List.range n).any f = (List.range n).any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv) ▸ h'⟩
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv).symm ▸ h'⟩

theorem eval_mk (n m : Nat) (prv : List Nat) (Q : Nat → Pr) (cur : List Pr) (rl : Rule)
    (hg : good rl = true) (hp : ∀ i, rl = .prev i → getRel prv i = mk n (Q i)) :
    evalRule n 3 m prv (cur.map (mk n)) rl = mk n (semR n m Q cur rl) := by
  cases rl with
  | E a b =>
    simp only [good, decide_eq_true_eq] at hg
    unfold evalRule semR mk; apply maskOf_ext; intro t _
    rw [dig_sel n t a ⟨hg.1, hg.2.1⟩, dig_sel n t b ⟨hg.2.2.1, hg.2.2.2⟩]
  | eq a b =>
    simp only [good, decide_eq_true_eq] at hg
    unfold evalRule semR mk; apply maskOf_ext; intro t _
    rw [dig_sel n t a ⟨hg.1, hg.2.1⟩, dig_sel n t b ⟨hg.2.2.1, hg.2.2.2⟩]
  | lt a b =>
    simp only [good, decide_eq_true_eq] at hg
    unfold evalRule semR mk; apply maskOf_ext; intro t _
    rw [dig_sel n t a ⟨hg.1, hg.2.1⟩, dig_sel n t b ⟨hg.2.2.1, hg.2.2.2⟩]
  | and i k =>
    simp only [evalRule, semR, getRel_map]; unfold mk; rw [and_maskOf]
  | or i k =>
    simp only [evalRule, semR, getRel_map]; unfold mk; rw [or_maskOf]
  | not i =>
    simp only [evalRule, semR, getRel_map]; unfold mk; rw [not_maskOf]
  | prev i => exact hp i rfl
  | ex a i =>
    simp only [good, decide_eq_true_eq] at hg
    simp only [evalRule, semR, getRel_map]
    conv => rhs; unfold mk
    apply maskOf_ext; intro t ht
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
    rw [dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
    unfold exv
    apply any_congr'
    intro v hv
    rcases (show a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl
    · rw [setDig_enc1 v hx, tb_mk_enc _ hv hy hz]; rfl
    · rw [setDig_enc2 v hx hy, tb_mk_enc _ hx hv hz]; rfl
    · rw [setDig_enc3 v hx hy hz, tb_mk_enc _ hx hy hv]; rfl

theorem round_mk (n m : Nat) (prv : List Nat) (Q : Nat → Pr) :
    ∀ (rules : List Rule) (cur : List Pr), (∀ rl ∈ rules, good rl = true) →
      (∀ i, Rule.prev i ∈ rules → getRel prv i = mk n (Q i)) →
      rules.foldl (fun c rl => c ++ [evalRule n 3 m prv c rl]) (cur.map (mk n)) =
        (semRound n m Q rules cur).map (mk n) := by
  intro rules
  induction rules with
  | nil => intro cur _ _; rfl
  | cons rl rest ih =>
    intro cur hg hp
    simp only [List.foldl_cons, semRound]
    rw [eval_mk n m prv Q cur rl (hg rl (by simp)) (fun i h => hp i (by simp [h]))]
    rw [show cur.map (mk n) ++ [mk n (semR n m Q cur rl)] = (cur ++ [semR n m Q cur rl]).map (mk n) by simp]
    exact ih _ (fun r h => hg r (by simp [h])) (fun i h => hp i (by simp [h]))
def s1 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 2 x y z)
def s2 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 2 x y z == sel 1 x y z)
def s3 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s2 n m Q x y z)
def s4 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 2 x y z) (sel 1 x y z)
def s5 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s4 n m Q x y z)
def s6 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s3 n m Q x y z && s5 n m Q x y z
def s7 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 2 x y z == sel 3 x y z)
def s8 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s7 n m Q x y z)
def s9 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 2 x y z) (sel 3 x y z)
def s10 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s9 n m Q x y z)
def s11 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s8 n m Q x y z && s10 n m Q x y z
def s12 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 3 x y z)
def s13 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s6 n m Q x y z && s11 n m Q x y z
def s14 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s12 n m Q x y z && s13 n m Q x y z
def s15 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (s14 n m Q)
def s16 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s15 n m Q)
def s17 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s16 n m Q x y z)
def s18 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => decide (sel 1 x y z < sel 2 x y z)
def s19 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 2 x y z)
def s20 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s19 n m Q x y z)
def s21 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s1 n m Q x y z)
def s22 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s20 n m Q x y z && s21 n m Q x y z
def s23 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 3 x y z)
def s24 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s23 n m Q x y z)
def s25 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s12 n m Q x y z)
def s26 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s24 n m Q x y z && s25 n m Q x y z
def s27 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s22 n m Q x y z && s26 n m Q x y z
def s28 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s9 n m Q x y z && s27 n m Q x y z
def s29 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (s28 n m Q)
def s30 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s29 n m Q)
def s31 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s30 n m Q x y z)
def s32 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s18 n m Q x y z && s31 n m Q x y z
def s33 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s32 n m Q)
def s34 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s33 n m Q x y z)
def s35 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s17 n m Q x y z && s34 n m Q x y z
def s36 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s4 n m Q x y z && s35 n m Q x y z
def s37 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s36 n m Q)
def s38 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => decide (sel 2 x y z < sel 1 x y z)
def s39 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s17 n m Q x y z && s38 n m Q x y z
def s40 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s39 n m Q)
def s41 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s40 n m Q x y z)
def s42 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s31 n m Q x y z && s41 n m Q x y z
def s43 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s1 n m Q x y z && s42 n m Q x y z
def s44 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s43 n m Q)
def s45 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s1 n m Q x y z && s37 n m Q x y z
def s46 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s44 n m Q x y z && s45 n m Q x y z
def s47 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 3 x y z) (sel 2 x y z)
def s48 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s12 n m Q x y z && s42 n m Q x y z
def s49 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s48 n m Q)
def s50 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s47 n m Q x y z && s49 n m Q x y z
def s51 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s44 n m Q x y z && s50 n m Q x y z
def s52 (n m : Nat) (Q : Nat → Pr) : Pr := Q 63
def s53 (n m : Nat) (Q : Nat → Pr) : Pr := Q 60
def s54 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s7 n m Q x y z && s52 n m Q x y z
def s55 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s54 n m Q)
def s56 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s7 n m Q x y z && s53 n m Q x y z
def s57 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s56 n m Q)
def s58 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s51 n m Q x y z && s55 n m Q x y z
def s59 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (s58 n m Q)
def s60 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s46 n m Q x y z || s59 n m Q x y z
def s61 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s51 n m Q x y z && s57 n m Q x y z
def s62 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (s61 n m Q)
def s63 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s19 n m Q x y z || s62 n m Q x y z
def s64 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s19 n m Q x y z && s60 n m Q x y z
def s65 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s64 n m Q x y z)
def S (n m : Nat) (Q : Nat → Pr) : List Pr := [s1 n m Q, s2 n m Q, s3 n m Q, s4 n m Q, s5 n m Q, s6 n m Q, s7 n m Q, s8 n m Q, s9 n m Q, s10 n m Q, s11 n m Q, s12 n m Q, s13 n m Q, s14 n m Q, s15 n m Q, s16 n m Q, s17 n m Q, s18 n m Q, s19 n m Q, s20 n m Q, s21 n m Q, s22 n m Q, s23 n m Q, s24 n m Q, s25 n m Q, s26 n m Q, s27 n m Q, s28 n m Q, s29 n m Q, s30 n m Q, s31 n m Q, s32 n m Q, s33 n m Q, s34 n m Q, s35 n m Q, s36 n m Q, s37 n m Q, s38 n m Q, s39 n m Q, s40 n m Q, s41 n m Q, s42 n m Q, s43 n m Q, s44 n m Q, s45 n m Q, s46 n m Q, s47 n m Q, s48 n m Q, s49 n m Q, s50 n m Q, s51 n m Q, s52 n m Q, s53 n m Q, s54 n m Q, s55 n m Q, s56 n m Q, s57 n m Q, s58 n m Q, s59 n m Q, s60 n m Q, s61 n m Q, s62 n m Q, s63 n m Q, s64 n m Q, s65 n m Q]
def T : List Rule := [Rule.E 1 2, Rule.eq 2 1, Rule.not 2, Rule.E 2 1, Rule.not 4, Rule.and 3 5, Rule.eq 2 3, Rule.not 7, Rule.E 2 3, Rule.not 9, Rule.and 8 10, Rule.E 1 3, Rule.and 6 11, Rule.and 12 13, Rule.ex 3 14, Rule.ex 1 15, Rule.not 16, Rule.lt 1 2, Rule.eq 1 2, Rule.not 19, Rule.not 1, Rule.and 20 21, Rule.eq 1 3, Rule.not 23, Rule.not 12, Rule.and 24 25, Rule.and 22 26, Rule.and 9 27, Rule.ex 3 28, Rule.ex 2 29, Rule.not 30, Rule.and 18 31, Rule.ex 1 32, Rule.not 33, Rule.and 17 34, Rule.and 4 35, Rule.ex 2 36, Rule.lt 2 1, Rule.and 17 38, Rule.ex 2 39, Rule.not 40, Rule.and 31 41, Rule.and 1 42, Rule.ex 1 43, Rule.and 1 37, Rule.and 44 45, Rule.E 3 2, Rule.and 12 42, Rule.ex 1 48, Rule.and 47 49, Rule.and 44 50, Rule.prev 63, Rule.prev 60, Rule.and 7 52, Rule.ex 2 54, Rule.and 7 53, Rule.ex 2 56, Rule.and 51 55, Rule.ex 3 58, Rule.or 46 59, Rule.and 51 57, Rule.ex 3 61, Rule.or 19 62, Rule.and 19 60, Rule.not 64]

theorem step {n m : Nat} {Q : Nat → Pr} {cur : List Pr} {rl : Rule} {rest : List Rule} {R : List Pr} {P : Pr}
    (h : semR n m Q cur rl = P) (h2 : semRound n m Q rest (cur ++ [P]) = R) : semRound n m Q (rl :: rest) cur = R := by
  subst h; exact h2

theorem S_eq (n m : Nat) (Q : Nat → Pr) : semRound n m Q T [] = S n m Q := by
  unfold T
  refine step (P := s1 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s2 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s3 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s4 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s5 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s6 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s7 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s8 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s9 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s10 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s11 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s12 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s13 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s14 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s15 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s16 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s17 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s18 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s19 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s20 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s21 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s22 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s23 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s24 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s25 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s26 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s27 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s28 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s29 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s30 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s31 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s32 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s33 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s34 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s35 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s36 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s37 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s38 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s39 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s40 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s41 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s42 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s43 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s44 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s45 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s46 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s47 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s48 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s49 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s50 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s51 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s52 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s53 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s54 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s55 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s56 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s57 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s58 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s59 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s60 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s61 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s62 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s63 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s64 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := s65 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  rfl

theorem T_good : ∀ rl ∈ T, good rl = true := by decide

def PP (n m x : Nat) : Prop := ∀ u v : Nat, u < n → v < n → u ≠ x → v ≠ x →
  adj m x u = false → adj m x v = false → adj m u v = false

def CH (n m a : Nat) : Prop := a < n ∧ PP n m a ∧ ∀ u : Nat, u < a → ¬ PP n m u

def NN (n m x : Nat) : Prop := ∃ a : Nat, CH n m a ∧ adj m a x = true

theorem l17 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) : s17 n m Q x y z = true ↔ PP n m y := by
  simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, exv, sel, PP]
  constructor
  · intro h u v hu hv h1 h2 h3 h4
    cases e : adj m u v
    · rfl
    · have := h u hu v hv e (Ne.symm h1) h3 (Ne.symm h2)
      rw [h4] at this; exact absurd this (by simp)
  · intro h u hu v hv e h1 h3 h2
    by_contra hc
    have := h u v hu hv (Ne.symm h1) (Ne.symm h2) h3 (by simpa using hc)
    rw [this] at e; exact absurd e (by simp)

theorem l31 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) : s31 n m Q x y z = true ↔ PP n m x := by
  simp [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s12, s9, s1, exv, sel, PP]
  constructor
  · intro h u v hu hv h1 h2 h3 h4
    cases e : adj m u v
    · rfl
    · have := h u hu v hv e (Ne.symm h1) h3 (Ne.symm h2)
      rw [h4] at this; exact absurd this (by simp)
  · intro h u hu v hv e h1 h3 h2
    by_contra hc
    have := h u v hu hv (Ne.symm h1) (Ne.symm h2) h3 (by simpa using hc)
    rw [this] at e; exact absurd e (by simp)

theorem l42 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) (hx : x < n) : s42 n m Q x y z = true ↔ CH n m x := by
  simp [s42, s41, s40, s39, s38, exv, sel, l31, l17, CH, hx]
  intro _
  constructor
  · intro h u hu hpu
    have := h u (by omega) hpu
    omega
  · intro h u hu hpu
    by_contra hc
    exact h u (by omega) hpu

theorem l35 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) (hy : y < n) : s35 n m Q x y z = true ↔ CH n m y := by
  simp [s35, s34, s33, s32, s18, exv, sel, l31, l17, CH, hy]
  intro _
  constructor
  · intro h u hu; exact h u (by omega) hu
  · intro h u _ hu; exact h u hu

theorem l37 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) : s37 n m Q x y z = true ↔ NN n m x := by
  simp [s37, s36, s4, exv, sel, NN]
  constructor
  · rintro ⟨a, ha, hadj, hs⟩; exact ⟨a, (l35 n m Q x a z ha).1 hs, hadj⟩
  · rintro ⟨a, hch, hadj⟩; exact ⟨a, hch.1, hadj, (l35 n m Q x a z hch.1).2 hch⟩

theorem l44 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) : s44 n m Q x y z = true ↔ NN n m y := by
  simp [s44, s43, s1, exv, sel, NN]
  constructor
  · rintro ⟨a, ha, hadj, hs⟩; exact ⟨a, (l42 n m Q a y z ha).1 hs, hadj⟩
  · rintro ⟨a, hch, hadj⟩; exact ⟨a, hch.1, hadj, (l42 n m Q a y z hch.1).2 hch⟩

theorem l49 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) : s49 n m Q x y z = true ↔ NN n m z := by
  simp [s49, s48, s12, exv, sel, NN]
  constructor
  · rintro ⟨a, ha, hadj, hs⟩; exact ⟨a, (l42 n m Q a y z ha).1 hs, hadj⟩
  · rintro ⟨a, hch, hadj⟩; exact ⟨a, hch.1, hadj, (l42 n m Q a y z hch.1).2 hch⟩

open Classical in
noncomputable def A (n m u v : Nat) : Bool := decide (adj m u v = true ∧ NN n m u ∧ NN n m v)

def QQ (O E : Nat → Nat → Bool) (i : Nat) : Pr := if i = 60 then fun x y _ => O x y else fun x y _ => E x y

def newO (n : Nat) (B E : Nat → Nat → Bool) (u v : Nat) : Bool := B u v || (List.range n).any fun w => E u w && B w v
def newE (n : Nat) (B O : Nat → Nat → Bool) (u v : Nat) : Bool := (u == v) || (List.range n).any fun w => O u w && B w v

theorem l60 (n m : Nat) (O E : Nat → Nat → Bool) (x y z : Nat) :
    s60 n m (QQ O E) x y z = newO n (A n m) E x y := by
  apply Bool.eq_iff_iff.mpr
  simp [s60, s46, s45, s1, s59, s58, s51, s50, s47, s55, s54, s52, s7, exv, sel, l44, l37, l49, newO, A, QQ]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨w, hw, ⟨h1, h2, h3⟩, -, h4⟩)
    · exact Or.inl ⟨h2, h3, h1⟩
    · exact Or.inr ⟨w, hw, h4, h2, h3, h1⟩
  · rintro (⟨h2, h3, h1⟩ | ⟨w, hw, h4, h2, h3, h1⟩)
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨w, hw, ⟨h1, h2, h3⟩, hw, h4⟩

theorem l63 (n m : Nat) (O E : Nat → Nat → Bool) (x y z : Nat) :
    s63 n m (QQ O E) x y z = newE n (A n m) O x y := by
  apply Bool.eq_iff_iff.mpr
  simp [s63, s19, s62, s61, s51, s50, s47, s57, s56, s53, s7, exv, sel, l44, l49, newE, A, QQ]
  constructor
  · rintro (h | ⟨w, hw, ⟨h1, h2, h3⟩, -, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, h4, h2, h3, h1⟩
  · rintro (h | ⟨w, hw, h4, h2, h3, h1⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, ⟨h1, h2, h3⟩, hw, h4⟩

theorem l65 (n m : Nat) (O E : Nat → Nat → Bool) (x y z : Nat) :
    s65 n m (QQ O E) x y z = !((x == y) && newO n (A n m) E x y) := by
  simp only [s65, s64, s19, sel, l60]
  rfl

noncomputable def OE (n m : Nat) : Nat → (Nat → Nat → Bool) × (Nat → Nat → Bool)
  | 0 => (fun _ _ => false, fun _ _ => false)
  | k + 1 => (newO n (A n m) (OE n m k).2, newE n (A n m) (OE n m k).1)

def Inv (n m k : Nat) (s : List Nat) : Prop :=
  ∀ i, Rule.prev i ∈ T → getRel s i = mk n (QQ (OE n m k).1 (OE n m k).2 i)

theorem prev_mem (i : Nat) (h : Rule.prev i ∈ T) : i = 63 ∨ i = 60 := by
  simp [T] at h
  exact h

theorem round_S (n m : Nat) (O E : Nat → Nat → Bool) (s : List Nat)
    (h : ∀ i, Rule.prev i ∈ T → getRel s i = mk n (QQ O E i)) :
    UniformTemplate.round n 3 m T s = (S n m (QQ O E)).map (mk n) := by
  rw [← S_eq]
  exact round_mk n m s (QQ O E) T [] T_good h

theorem inv_round (n m k : Nat) (s : List Nat) (h : Inv n m k s) :
    Inv n m (k + 1) (UniformTemplate.round n 3 m T s) := by
  rw [round_S n m _ _ s h]
  intro i hi
  rcases prev_mem i hi with rfl | rfl
  · rw [getRel_map]
    change mk n (s63 n m _) = _
    unfold mk; apply maskOf_ext; intro t _
    rw [l63]
    simp [QQ, OE]
  · rw [getRel_map]
    change mk n (s60 n m _) = _
    unfold mk; apply maskOf_ext; intro t _
    rw [l60]
    simp [QQ, OE]

theorem inv_iter (n m : Nat) : ∀ j k (s : List Nat), Inv n m k s →
    Inv n m (k + j) (iter n 3 m T j s) := by
  intro j
  induction j with
  | zero => intro k s h; simpa [iter] using h
  | succ j ih =>
    intro k s h
    have := ih (k + 1) _ (inv_round n m k s h)
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m rl s)

theorem inv_zero (n m : Nat) : Inv n m 0 (T.map fun _ => 0) := by
  intro i hi
  rcases prev_mem i hi with rfl | rfl
  · show 0 = _; exact (maskOf_false _).symm
  · show 0 = _; exact (maskOf_false _).symm

theorem answer_iff (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m T = true ↔ ∀ x, x < n → (OE n m (65 * n ^ 3)).1 x x = false := by
  obtain ⟨K, hK⟩ : ∃ K, 65 * n ^ 3 = K + 1 :=
    ⟨65 * n ^ 3 - 1, by have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn; omega⟩
  have hlen : T.length * n ^ 3 = 65 * n ^ 3 := rfl
  unfold answer
  simp only [hlen]
  rw [hK, iter_succ']
  have hI := inv_iter n m K 0 _ (inv_zero n m)
  rw [Nat.zero_add] at hI
  rw [round_S n m _ _ _ hI]
  have hrl : T.length = 65 := rfl
  simp only [hrl, beq_iff_eq]
  rw [getRel_map]
  change mk n (s65 n m _) = 2 ^ n ^ 3 - 1 ↔ _
  unfold mk
  rw [maskOf_full]
  constructor
  · intro h x hx
    have := h (enc n x x 0) (enc_lt hx hx (by omega))
    rw [dig_enc1 hx, dig_enc2 hx hx, l65] at this
    simpa [OE] using this
  · intro h t ht
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
    rw [dig_enc1 hx, dig_enc2 hx hy, l65]
    by_cases hxy : x = y
    · subst hxy
      have := h x hx
      simp only [OE] at this
      simp [this]
    · simp [hxy]

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem A_symm (n m u v : Nat) : A n m u v = A n m v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [A, decide_eq_true_eq, adj_symm m u v]
  tauto

theorem A_self (n m u : Nat) : A n m u u = false := by
  simp [A, adj]

theorem sound (n m : Nat) (c : Nat → Bool)
    (hc : ∀ u v : Nat, u < n → v < n → A n m u v = true → c u ≠ c v) :
    ∀ k u v, u < n → v < n →
      ((OE n m k).1 u v = true → c u ≠ c v) ∧ ((OE n m k).2 u v = true → c u = c v) := by
  intro k
  induction k with
  | zero => intro u v _ _; simp [OE]
  | succ k ih =>
    intro u v hu hv
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact hc u v hu hv h
      · have e1 := (ih u w hu hw).2 h1
        have e2 := hc w v hw hv h2
        rw [e1]; exact e2
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · rw [h]
      · have e1 := (ih u w hu hw).1 h1
        have e2 := hc w v hw hv h2
        revert e1 e2
        cases c u <;> cases c w <;> cases c v <;> simp

theorem mono (n m : Nat) : ∀ k u v,
    ((OE n m k).1 u v = true → (OE n m (k + 1)).1 u v = true) ∧
    ((OE n m k).2 u v = true → (OE n m (k + 1)).2 u v = true) := by
  intro k
  induction k with
  | zero => intro u v; simp [OE]
  | succ k ih =>
    intro u v
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at ih ⊢
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).2 h1, h2⟩
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).1 h1, h2⟩

theorem mono_le (n m : Nat) (k : Nat) : ∀ j u v, k ≤ j →
    ((OE n m k).1 u v = true → (OE n m j).1 u v = true) ∧
    ((OE n m k).2 u v = true → (OE n m j).2 u v = true) := by
  intro j
  induction j with
  | zero => intro u v h; rw [show k = 0 by omega]; exact ⟨id, id⟩
  | succ j ih =>
    intro u v h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact ⟨id, id⟩
    · have := ih u v (by omega)
      exact ⟨fun x => (mono n m j u v).1 (this.1 x), fun x => (mono n m j u v).2 (this.2 x)⟩

def agree (n m k j : Nat) : Prop :=
  ∀ u v, u < n → v < n → (OE n m k).1 u v = (OE n m j).1 u v ∧ (OE n m k).2 u v = (OE n m j).2 u v

theorem agree_step (n m k j : Nat) (h : agree n m k j) : agree n m (k + 1) (j + 1) := by
  intro u v hu hv
  simp only [OE, newO, newE]
  constructor
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩

theorem agree_forever (n m j : Nat) (h : agree n m j (j + 1)) : ∀ i, agree n m j (j + i) := by
  intro i
  induction i with
  | zero => intro u v _ _; exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h2 := agree_step n m j (j + i) ih
    intro u v hu hv
    have a := h u v hu hv
    have b := h2 u v hu hv
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

noncomputable def cnt (n m k : Nat) : Nat :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).1 p.1 p.2 = true)).card +
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).2 p.1 p.2 = true)).card

theorem cnt_le (n m k : Nat) : cnt n m k ≤ 2 * (n * n) := by
  unfold cnt
  have h1 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n m k).1 p.1 p.2 = true)
  have h2 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n m k).2 p.1 p.2 = true)
  rw [Finset.card_product, Finset.card_range] at h1 h2
  omega

theorem cnt_lt (n m k : Nat) (h : ¬ agree n m k (k + 1)) : cnt n m k < cnt n m (k + 1) := by
  unfold agree at h
  push Not at h
  obtain ⟨u, v, hu, hv, hne⟩ := h
  have s1 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).1 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).1 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n m k p.1 p.2).1 b⟩
  have s2 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).2 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).2 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n m k p.1 p.2).2 b⟩
  have hm : (u, v) ∈ Finset.range n ×ˢ Finset.range n := by simp [hu, hv]
  unfold cnt
  by_cases h1 : (OE n m k).1 u v = (OE n m (k + 1)).1 u v
  · have h2 := hne h1
    have hk : (OE n m k).2 u v = false := by
      cases e : (OE n m k).2 u v
      · rfl
      · exact absurd ((mono n m k u v).2 e) (by rw [← e]; exact Ne.symm h2 ∘ Eq.symm ∘ Eq.symm)
    have hk1 : (OE n m (k + 1)).2 u v = true := by
      cases e : (OE n m (k + 1)).2 u v
      · exact absurd (hk.trans e.symm) h2
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).2 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).2 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s2]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s1
    omega
  · have hk : (OE n m k).1 u v = false := by
      cases e : (OE n m k).1 u v
      · rfl
      · exact absurd (e.trans ((mono n m k u v).1 e).symm) h1
    have hk1 : (OE n m (k + 1)).1 u v = true := by
      cases e : (OE n m (k + 1)).1 u v
      · exact absurd (hk.trans e.symm) h1
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).1 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).1 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s1]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s2
    omega

theorem stab_exists (n m : Nat) : ∀ k, (∃ j, j ≤ k ∧ agree n m j (j + 1)) ∨ k ≤ cnt n m k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n m k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n m k ha; omega

theorem stab (n m : Nat) (hn : 1 ≤ n) : ∀ k u v, u < n → v < n →
    (OE n m k).1 u v = true → (OE n m (65 * n ^ 3)).1 u v = true := by
  intro k u v hu hv hk
  have hK : 2 * (n * n) + 1 ≤ 65 * n ^ 3 := by
    have : n * n ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n * n by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨j, hj, ha⟩ : ∃ j, j ≤ 2 * (n * n) + 1 ∧ agree n m j (j + 1) := by
    rcases stab_exists n m (2 * (n * n) + 1) with h | h
    · exact h
    · have := cnt_le n m (2 * (n * n) + 1); omega
  have hf := agree_forever n m j ha
  have h1 := (mono_le n m k (max k j) u v (le_max_left _ _)).1 hk
  have e1 := (hf (max k j - j) u v hu hv).1
  rw [show j + (max k j - j) = max k j by omega] at e1
  have e2 := (hf (65 * n ^ 3 - j) u v hu hv).1
  rw [show j + (65 * n ^ 3 - j) = 65 * n ^ 3 by omega] at e2
  rw [← e2, e1]; exact h1

def G (n m : Nat) : SimpleGraph (Fin n) where
  Adj i j := A n m i j = true
  symm := ⟨fun i j h => by simpa [A_symm] using h⟩
  loopless := ⟨fun i h => by simp [A_self] at h⟩

theorem walk_lemma (n m : Nat) : ∀ (a b : Fin n) (p : (G n m).Walk a b) (k : Nat), p.length < k →
    (Odd p.length → (OE n m k).1 b a = true) ∧ (Even p.length → (OE n m k).2 b a = true) := by
  intro a b p
  induction p with
  | nil =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp [OE, newE]
  | @cons a c b h q ih =>
    intro k hk
    simp only [SimpleGraph.Walk.length_cons] at hk ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hq := ih k (by omega)
    have hadj : A n m c a = true := by
      have : A n m a c = true := h
      rwa [A_symm] at this
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · intro ho
      have he : Even q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact e
        · exact absurd ho (Nat.not_odd_iff_even.mpr (Odd.add_one e))
      exact Or.inr ⟨c, c.isLt, hq.2 he, hadj⟩
    · intro he
      have ho : Odd q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact absurd he (Nat.not_even_iff_odd.mpr (Even.add_one e))
        · exact e
      exact Or.inr ⟨c, c.isLt, hq.1 ho, hadj⟩

theorem main (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m T = true ↔
      ∃ c : Nat → Bool, ∀ u v : Nat, u < n → v < n → A n m u v = true → c u ≠ c v := by
  rw [answer_iff n m hn]
  constructor
  · intro h
    have hb : (G n m).IsBipartite := by
      rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
      intro v p
      by_contra hne
      have ho : Odd p.length := Nat.not_even_iff_odd.mp hne
      have h1 := (walk_lemma n m v v p (p.length + 1) (by omega)).1 ho
      have h2 := stab n m hn _ v v v.isLt v.isLt h1
      rw [h v v.isLt] at h2
      exact Bool.false_ne_true h2
    obtain ⟨C⟩ := hb
    refine ⟨fun u => if hu : u < n then decide (C ⟨u, hu⟩ = 0) else false, ?_⟩
    intro u v hu hv huv
    have hne : C ⟨u, hu⟩ ≠ C ⟨v, hv⟩ := C.valid (show (G n m).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    simp only [hu, hv, dite_true]
    revert hne
    generalize C ⟨u, hu⟩ = a
    generalize C ⟨v, hv⟩ = b
    revert a b
    decide
  · rintro ⟨c, hc⟩ x hx
    cases e : (OE n m (65 * n ^ 3)).1 x x
    · rfl
    · exact absurd rfl ((sound n m c hc (65 * n ^ 3) x x hx hx).1 e)

theorem NN_iff (n m x : Nat) : NN n m x ↔
    ∃ a : Nat, a < n ∧ PP n m a ∧ (∀ u : Nat, u < a → ¬ PP n m u) ∧ adj m a x = true := by
  simp only [NN, CH, and_assoc]

theorem wf : WellFormed 3 true T = true := by decide

end PEqualNP.Outside.L_lib_24663

theorem PEqualNP.Outside.L_lib_24663 : (∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 3 5, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 8 10, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 6 11, PEqualNP.UniformTemplate.Rule.and 12 13, PEqualNP.UniformTemplate.Rule.ex 3 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 9 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 2 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 18 31, PEqualNP.UniformTemplate.Rule.ex 1 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 17 34, PEqualNP.UniformTemplate.Rule.and 4 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 17 38, PEqualNP.UniformTemplate.Rule.ex 2 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 1 42, PEqualNP.UniformTemplate.Rule.ex 1 43, PEqualNP.UniformTemplate.Rule.and 1 37, PEqualNP.UniformTemplate.Rule.and 44 45, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.and 12 42, PEqualNP.UniformTemplate.Rule.ex 1 48, PEqualNP.UniformTemplate.Rule.and 47 49, PEqualNP.UniformTemplate.Rule.and 44 50, PEqualNP.UniformTemplate.Rule.prev 63, PEqualNP.UniformTemplate.Rule.prev 60, PEqualNP.UniformTemplate.Rule.and 7 52, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.and 7 53, PEqualNP.UniformTemplate.Rule.ex 2 56, PEqualNP.UniformTemplate.Rule.and 51 55, PEqualNP.UniformTemplate.Rule.ex 3 58, PEqualNP.UniformTemplate.Rule.or 46 59, PEqualNP.UniformTemplate.Rule.and 51 57, PEqualNP.UniformTemplate.Rule.ex 3 61, PEqualNP.UniformTemplate.Rule.or 19 62, PEqualNP.UniformTemplate.Rule.and 19 60, PEqualNP.UniformTemplate.Rule.not 64]
  let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
  let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
  PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
    ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → N u → N v → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v)) := by
  intro n m hn
  refine ⟨PEqualNP.Outside.L_lib_24663.wf, ?_⟩
  change PEqualNP.UniformTemplate.answer n 3 m PEqualNP.Outside.L_lib_24663.T = true ↔ _
  rw [PEqualNP.Outside.L_lib_24663.main n m hn]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun u v hu hv hNu hNv he => hc u v hu hv ?_⟩
    simp only [PEqualNP.Outside.L_lib_24663.A, decide_eq_true_eq]
    exact ⟨he, (PEqualNP.Outside.L_lib_24663.NN_iff n m u).2 hNu,
      (PEqualNP.Outside.L_lib_24663.NN_iff n m v).2 hNv⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun u v hu hv he => ?_⟩
    simp only [PEqualNP.Outside.L_lib_24663.A, decide_eq_true_eq] at he
    exact hc u v hu hv ((PEqualNP.Outside.L_lib_24663.NN_iff n m u).1 he.2.1)
      ((PEqualNP.Outside.L_lib_24663.NN_iff n m v).1 he.2.2) he.1
