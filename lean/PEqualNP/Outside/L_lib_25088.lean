import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25088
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
  unfold setDig; rw [dig_enc1 hx]; unfold enc; simp; omega

theorem ex3 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => Q (dig n s 1) (dig n s 2) (dig n s 3))).testBit (setDig n t 3 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun v => Q (dig n t 1) (dig n t 2) v) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv]
    simp [enc_lt hx hy hv, h]

theorem ex2 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => Q (dig n s 1) (dig n s 2) (dig n s 3))).testBit (setDig n t 2 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun v => Q (dig n t 1) v (dig n t 3)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz]
    simp [enc_lt hx hv hz, h]

theorem ex1 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => Q (dig n s 1) (dig n s 2) (dig n s 3))).testBit (setDig n t 1 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun v => Q v (dig n t 2) (dig n t 3)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc2 hx hy, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc1 v hx, tb_maskOf, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc1 v hx, tb_maskOf, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz]
    simp [enc_lt hv hy hz, h]

def rules : List Rule :=
  [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4,
   Rule.eq 2 3, Rule.not 6, Rule.E 2 3, Rule.not 8, Rule.and 7 9,
   Rule.E 1 3, Rule.and 5 10, Rule.and 12 11, Rule.ex 3 13, Rule.ex 2 14, Rule.ex 1 15, Rule.not 16]

theorem rules_length : rules.length = 17 := rfl

def bad (m a b c : Nat) : Bool :=
  ((!(a == b) && !adj m a b) && (!(b == c) && !adj m b c)) && adj m a c

def EX (n m : Nat) : Bool :=
  (List.range n).any fun a => (List.range n).any fun b => (List.range n).any fun c => bad m a b c

theorem i14 (n m : Nat) : maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => ((!(dig n s 1 == dig n s 2) && !adj m (dig n s 1) (dig n s 2)) &&
        (!(dig n s 2 == dig n s 3) && !adj m (dig n s 2) (dig n s 3))) && adj m (dig n s 1) (dig n s 3))).testBit
        (setDig n t 3 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun c => bad m (dig n t 1) (dig n t 2) c) :=
  ex3 n (fun a b c => bad m a b c)

theorem i15 (n m : Nat) : maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => (List.range n).any fun c => bad m (dig n s 1) (dig n s 2) c)).testBit
        (setDig n t 2 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun b => (List.range n).any fun c => bad m (dig n t 1) b c) :=
  ex2 n (fun a b _ => (List.range n).any fun c => bad m a b c)

theorem i16 (n m : Nat) : maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => (List.range n).any fun b => (List.range n).any fun c =>
        bad m (dig n s 1) b c)).testBit (setDig n t 1 v))
    = maskOf (n ^ 3) (fun _ => EX n m) :=
  ex1 n (fun a _ _ => (List.range n).any fun b => (List.range n).any fun c => bad m a b c)

theorem i16n (n m : Nat) : (maskOf (n ^ 3) fun t =>
      !(List.range n).any fun v =>
          (maskOf (n ^ 3) fun t =>
                (List.range n).any fun b => (List.range n).any fun c => bad m (dig n t 1) b c).testBit
            (setDig n t 1 v)) = maskOf (n ^ 3) (fun _ => !EX n m) := by
  apply maskOf_ext; intro t ht
  have h := congrArg (fun x => Nat.testBit x t) (i16 n m)
  simp only [tb_maskOf, ht, decide_true, Bool.true_and] at h ⊢
  rw [h]

theorem round17 (n m : Nat) (prv : List Nat) :
    getRel (PEqualNP.UniformTemplate.round n 3 m rules prv) 17 = maskOf (n ^ 3) (fun _ => !EX n m) := by
  unfold PEqualNP.UniformTemplate.round rules
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one]
  simp only [and_maskOf, not_maskOf]
  simp only [i14, i15, i16n]

theorem iter_succ' (n r m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n r m rl (k + 1) s = PEqualNP.UniformTemplate.round n r m rl (iter n r m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih (PEqualNP.UniformTemplate.round n r m rl s)]; rfl

theorem key (n m : Nat) : ∀ k, 1 ≤ k →
    getRel (iter n 3 m rules k (rules.map fun _ => 0)) 17 = maskOf (n ^ 3) (fun _ => !EX n m) := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ', round17]

theorem adj_self (m u : Nat) : adj m u u = false := by simp [adj]

theorem EX_false_iff (n m : Nat) : EX n m = false ↔
    (∀ u v w : Nat, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
      adj m u v = false → adj m v w = false → adj m u w = false) := by
  unfold EX bad
  simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq, not_and, Bool.not_eq_true]
  constructor
  · intro h u v w hu hv hw huv hvw _ h1 h2
    exact h u hu v hv w hw ⟨⟨huv, h1⟩, ⟨hvw, h2⟩⟩
  · intro h u hu v hv w hw hb
    obtain ⟨⟨huv, h1⟩, ⟨hvw, h2⟩⟩ := hb
    by_cases huw : u = w
    · subst huw; exact adj_self m u
    · exact h u v w hu hv hw huv hvw huw h1 h2

end PEqualNP.Outside.L_lib_25088

theorem PEqualNP.Outside.L_lib_25088 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ rules.length ≤ 20 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
      (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
        PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false → PEqualNP.UniformTemplate.adj m u w = false))
  ) := by
  refine ⟨PEqualNP.Outside.L_lib_25088.rules, by decide, by decide, fun n m hn => ?_⟩
  have hlen := PEqualNP.Outside.L_lib_25088.rules_length
  have hpos : 1 ≤ PEqualNP.Outside.L_lib_25088.rules.length * n ^ 3 := by
    rw [hlen]; have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega); omega
  have hans : PEqualNP.UniformTemplate.answer n 3 m PEqualNP.Outside.L_lib_25088.rules =
      (PEqualNP.UniformTemplate.maskOf (n ^ 3) (fun _ => !PEqualNP.Outside.L_lib_25088.EX n m) ==
        2 ^ (n ^ 3) - 1) := by
    unfold PEqualNP.UniformTemplate.answer
    dsimp only
    rw [hlen, PEqualNP.Outside.L_lib_25088.key n m (17 * n ^ 3)
      (by have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega); omega)]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hans, hlen, PEqualNP.Outside.L_lib_25088.key n m k (by omega)]
  · rw [hans, ← PEqualNP.Outside.L_lib_25088.EX_false_iff]
    simp only [beq_iff_eq]
    rw [PEqualNP.Outside.L_lib_25088.maskOf_full]
    have h0 : 0 < n ^ 3 := pow_pos (by omega) 3
    constructor
    · intro h; have := h 0 h0; simpa using this
    · intro h t _; simp [h]

