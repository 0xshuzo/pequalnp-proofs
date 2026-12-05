import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_25053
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
def s1 (n m : Nat) (Q : Nat → Pr) : Pr := Q 25
def s2 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 2 x y z)
def s3 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s1 n m Q x y z && s2 n m Q x y z
def s4 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s3 n m Q)
def s5 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 3 x y z)
def s6 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s1 n m Q x y z && s5 n m Q x y z
def s7 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s6 n m Q)
def s8 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 2 x y z)
def s9 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s4 n m Q x y z)
def s10 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => decide (sel 3 x y z < sel 2 x y z)
def s11 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 3 x y z)
def s12 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s7 n m Q x y z)
def s13 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => decide (sel 2 x y z < sel 3 x y z)
def s14 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s8 n m Q x y z && s13 n m Q x y z
def s15 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s9 n m Q x y z && s14 n m Q x y z
def s16 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s15 n m Q)
def s17 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s10 n m Q x y z && s11 n m Q x y z
def s18 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s12 n m Q x y z && s17 n m Q x y z
def s19 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s16 n m Q x y z && s18 n m Q x y z
def s20 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (s19 n m Q)
def s21 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s8 n m Q x y z && s9 n m Q x y z
def s22 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s20 n m Q x y z && s21 n m Q x y z
def s23 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s22 n m Q)
def s24 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s23 n m Q x y z)
def s25 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s1 n m Q x y z || s24 n m Q x y z
def s26 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s25 n m Q x y z)
def s27 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s2 n m Q x y z && s25 n m Q x y z
def s28 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s27 n m Q)
def s29 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s28 n m Q x y z)
def s30 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s5 n m Q x y z && s25 n m Q x y z
def s31 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s30 n m Q)
def s32 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s31 n m Q x y z)
def s33 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s2 n m Q x y z)
def s34 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s8 n m Q x y z)
def s35 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s33 n m Q x y z && s34 n m Q x y z
def s36 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s29 n m Q x y z && s35 n m Q x y z
def s37 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (s36 n m Q)
def s38 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(s37 n m Q x y z)
def s39 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => s26 n m Q x y z && s38 n m Q x y z
def s40 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (s39 n m Q)
def S (n m : Nat) (Q : Nat → Pr) : List Pr := [s1 n m Q, s2 n m Q, s3 n m Q, s4 n m Q, s5 n m Q, s6 n m Q, s7 n m Q, s8 n m Q, s9 n m Q, s10 n m Q, s11 n m Q, s12 n m Q, s13 n m Q, s14 n m Q, s15 n m Q, s16 n m Q, s17 n m Q, s18 n m Q, s19 n m Q, s20 n m Q, s21 n m Q, s22 n m Q, s23 n m Q, s24 n m Q, s25 n m Q, s26 n m Q, s27 n m Q, s28 n m Q, s29 n m Q, s30 n m Q, s31 n m Q, s32 n m Q, s33 n m Q, s34 n m Q, s35 n m Q, s36 n m Q, s37 n m Q, s38 n m Q, s39 n m Q, s40 n m Q]
def T : List Rule := [Rule.prev 25, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3, Rule.and 1 5, Rule.ex 1 6, Rule.E 1 2, Rule.not 4, Rule.lt 3 2, Rule.E 1 3, Rule.not 7, Rule.lt 2 3, Rule.and 8 13, Rule.and 9 14, Rule.ex 2 15, Rule.and 10 11, Rule.and 12 17, Rule.and 16 18, Rule.ex 3 19, Rule.and 8 9, Rule.and 20 21, Rule.ex 2 22, Rule.not 23, Rule.or 1 24, Rule.not 25, Rule.and 2 25, Rule.ex 1 27, Rule.not 28, Rule.and 5 25, Rule.ex 1 30, Rule.not 31, Rule.not 2, Rule.not 8, Rule.and 33 34, Rule.and 29 35, Rule.ex 2 36, Rule.not 37, Rule.and 26 38, Rule.ex 1 39]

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
  rfl

theorem T_good : ∀ rl ∈ T, good rl = true := by decide

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m rl s)

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]


def QU (U : Nat → Bool) : Nat → Pr := fun _ x _ _ => U x

theorem uni0 (n m : Nat) (U : Nat → Bool) (x y z : Nat) :
    s25 n m (QU U) x y z = s25 n m (QU U) x 0 0 := by
  rfl

def V (n m : Nat) (U : Nat → Bool) (x : Nat) : Bool := s25 n m (QU U) x 0 0

theorem uni (n m : Nat) (U : Nat → Bool) (x y z : Nat) :
    s25 n m (QU U) x y z = V n m U x := uni0 n m U x y z

theorem round_S (n m : Nat) (U : Nat → Bool) (s : List Nat)
    (h : getRel s 25 = mk n (fun x _ _ => U x)) :
    UniformTemplate.round n 3 m T s = (S n m (QU U)).map (mk n) := by
  rw [← S_eq]
  refine round_mk n m s (QU U) T [] T_good (fun i hi => ?_)
  have hi' : i = 25 := by simp [T] at hi; exact hi
  subst hi'
  exact h

theorem inv (n m : Nat) : ∀ k, ∃ U : Nat → Bool,
    getRel (iter n 3 m T k (T.map fun _ => 0)) 25 = mk n (fun x _ _ => U x) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => false, by show 0 = _; exact (maskOf_false _).symm⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    rw [iter_succ', round_S n m U _ hU, getRel_map]
    refine ⟨V n m U, ?_⟩
    change mk n (s25 n m (QU U)) = _
    unfold mk; apply maskOf_ext; intro t _
    exact uni n m U _ _ _

theorem l40 (n m : Nat) (U : Nat → Bool) (x y z : Nat) :
    s40 n m (QU U) x y z = true ↔ ∃ a : ℕ, a < n ∧ V n m U a = false ∧
      ∀ v : ℕ, v < n → v ≠ a → V n m U v = false → adj m a v = true := by
  simp [s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s2, s5, s8, exv, sel, uni]
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    exact ⟨a, ha, h1, fun v hv hva h3 => h2 v hv (fun w _ hw => hw ▸ h3) (Ne.symm hva)⟩
  · rintro ⟨a, ha, h1, h2⟩
    exact ⟨a, ha, h1, fun v hv h3 hva => h2 v hv (Ne.symm hva) (h3 v hv rfl)⟩

theorem main (n m k : Nat) (hn : 1 ≤ n) :
    (getRel (iter n 3 m T (k + 1) (T.map fun _ => 0)) 40 = 2 ^ (n ^ 3) - 1 ↔
      ∃ a : ℕ, a < n ∧ Nat.testBit (getRel (iter n 3 m T (k + 1) (T.map fun _ => 0)) 25) a = false ∧
        ∀ v : ℕ, v < n → v ≠ a → Nat.testBit (getRel (iter n 3 m T (k + 1) (T.map fun _ => 0)) 25) v = false →
          adj m a v = true) := by
  obtain ⟨U, hU⟩ := inv n m k
  rw [iter_succ', round_S n m U _ hU, getRel_map, getRel_map]
  change mk n (s40 n m (QU U)) = _ ↔ ∃ a : ℕ, a < n ∧ (mk n (s25 n m (QU U))).testBit a = false ∧
      ∀ v : ℕ, v < n → v ≠ a → (mk n (s25 n m (QU U))).testBit v = false → adj m a v = true
  have hb : ∀ a, a < n → (mk n (s25 n m (QU U))).testBit a = V n m U a := by
    intro a ha
    have h1 := tb_mk_enc (s25 n m (QU U)) ha (show 0 < n by omega) (show 0 < n by omega)
    have h2 : enc n a 0 0 = a := by simp [enc]
    rw [h2] at h1
    rw [h1]; rfl
  have e : (∃ a : ℕ, a < n ∧ (mk n (s25 n m (QU U))).testBit a = false ∧
      ∀ v : ℕ, v < n → v ≠ a → (mk n (s25 n m (QU U))).testBit v = false → adj m a v = true) ↔
      ∃ a : ℕ, a < n ∧ V n m U a = false ∧
      ∀ v : ℕ, v < n → v ≠ a → V n m U v = false → adj m a v = true := by
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨a, ha, (hb a ha) ▸ h1, fun v hv hva h3 => h2 v hv hva ((hb v hv).symm ▸ h3)⟩
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨a, ha, (hb a ha).symm ▸ h1, fun v hv hva h3 => h2 v hv hva ((hb v hv) ▸ h3)⟩
  rw [e]
  unfold mk; rw [maskOf_full]
  constructor
  · intro h
    have := h 0 (by positivity)
    exact (l40 n m U _ _ _).1 this
  · intro h t _
    exact (l40 n m U _ _ _).2 h

end PEqualNP.Outside.L_lib_25053


theorem PEqualNP.Outside.L_lib_25053 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 2 25, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.and 5 25, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.not 31, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 33 34, PEqualNP.UniformTemplate.Rule.and 29 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 26 38, PEqualNP.UniformTemplate.Rule.ex 1 39]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    (PEqualNP.UniformTemplate.getRel s 40 = 2 ^ (n ^ 3) - 1 ↔
      ∃ a : ℕ, a < n ∧ Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) a = false ∧
        ∀ v : ℕ, v < n → v ≠ a → Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) v = false → PEqualNP.UniformTemplate.adj m a v = true)
  ) := by
  intro n m k hn hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro T s
  exact PEqualNP.Outside.L_lib_25053.main n m k hn

