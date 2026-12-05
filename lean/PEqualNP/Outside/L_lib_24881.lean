import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24881

open PEqualNP.UniformTemplate

theorem testBit_maskOf_aux (N : ℕ) (p : ℕ → Bool) (acc t : ℕ) :
    Nat.testBit ((List.range N).foldl
      (fun acc t => if p t then acc ||| (1 <<< t) else acc) acc) t =
      (Nat.testBit acc t || (decide (t < N) && p t)) := by
  induction N generalizing acc with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases htN : t = N
      · subst htN; simp [hp]
      · have : (N = t) = False := propext ⟨fun h => htN h.symm, False.elim⟩
        simp only [this, decide_false, Bool.or_false]
        have h2 : decide (t < N + 1) = decide (t < N) := by
          by_cases h : t < N
          · simp [h]; omega
          · simp [h]; omega
        rw [h2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ih]
      by_cases htN : t = N
      · subst htN; simp at hp; simp [hp]
      · have h2 : decide (t < N + 1) = decide (t < N) := by
          by_cases h : t < N
          · simp [h]; omega
          · simp [h]; omega
        rw [h2]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp

def enc (n a b c d e : ℕ) : ℕ := a + n * (b + n * (c + n * (d + n * e)))

theorem mod_enc (n a Y : ℕ) (ha : a < n) : (a + n * Y) % n = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem div_enc (n a Y : ℕ) (ha : a < n) : (a + n * Y) / n = Y := by
  have hn : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem dig_enc (n a b c d e : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (he : e < n) :
    dig n (enc n a b c d e) 1 = a ∧ dig n (enc n a b c d e) 2 = b ∧
    dig n (enc n a b c d e) 3 = c ∧ dig n (enc n a b c d e) 4 = d ∧
    dig n (enc n a b c d e) 5 = e := by
  have hp : ∀ x k, x / n ^ (k + 1) = x / n / n ^ k := by
    intro x k
    rw [pow_succ', Nat.div_div_eq_div_mul]
  unfold dig enc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1:ℕ) - 1 = 0 from rfl, pow_zero, Nat.div_one, mod_enc _ _ _ ha]
  · rw [show (2:ℕ) - 1 = 0 + 1 from rfl, hp, pow_zero, Nat.div_one, div_enc _ _ _ ha,
      mod_enc _ _ _ hb]
  · rw [show (3:ℕ) - 1 = 1 + 1 from rfl, hp, pow_succ', pow_zero, Nat.mul_one, div_enc _ _ _ ha,
      div_enc _ _ _ hb, mod_enc _ _ _ hc]
  · rw [show (4:ℕ) - 1 = 2 + 1 from rfl, hp, hp, pow_succ', pow_zero, Nat.mul_one,
      div_enc _ _ _ ha, div_enc _ _ _ hb, div_enc _ _ _ hc, mod_enc _ _ _ hd]
  · rw [show (5:ℕ) - 1 = 3 + 1 from rfl, hp, hp, hp, pow_succ', pow_zero, Nat.mul_one,
      div_enc _ _ _ ha, div_enc _ _ _ hb, div_enc _ _ _ hc, div_enc _ _ _ hd, Nat.mod_eq_of_lt he]

theorem enc_step (n a Y N : ℕ) (ha : a < n) (hY : Y < N) : a + n * Y < n * N := by
  have : n * (Y + 1) ≤ n * N := Nat.mul_le_mul_left n hY
  nlinarith

theorem enc_lt (n a b c d e : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (he : e < n) : enc n a b c d e < n ^ 5 := by
  unfold enc
  have h4 : d + n * e < n * n := enc_step n d e n hd he
  have h3 : c + n * (d + n * e) < n * (n * n) := enc_step n c _ _ hc h4
  have h2 : b + n * (c + n * (d + n * e)) < n * (n * (n * n)) := enc_step n b _ _ hb h3
  have h1 := enc_step n a _ _ ha h2
  have : n ^ 5 = n * (n * (n * (n * n))) := by ring
  rw [this]; exact h1

theorem decomp (n t : ℕ) (hn : 1 ≤ n) (ht : t < n ^ 5) :
    ∃ a b c d e, a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n ∧ t = enc n a b c d e := by
  have hn0 : 0 < n := by omega
  refine ⟨t % n, t / n % n, t / n / n % n, t / n / n / n % n, t / n / n / n / n,
    Nat.mod_lt _ hn0, Nat.mod_lt _ hn0, Nat.mod_lt _ hn0, Nat.mod_lt _ hn0, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_lt_iff_lt_mul (by positivity)]
    have : n * (n * (n * (n * n))) = n ^ 5 := by ring
    rw [this]; exact ht
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    have e3 := Nat.mod_add_div (t / n / n) n
    have e4 := Nat.mod_add_div (t / n / n / n) n
    rw [e4, e3, e2, e1]

theorem setDig_enc (n a b c d e v : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (he : e < n) : setDig n (enc n a b c d e) 5 v = enc n a b c d v := by
  have h5 := (dig_enc n a b c d e ha hb hc hd he).2.2.2.2
  unfold setDig
  rw [h5]
  have hR : enc n a b c d e = (a + n * (b + n * (c + n * d))) + e * n ^ (5 - 1) := by
    unfold enc; ring
  have hR' : enc n a b c d v = (a + n * (b + n * (c + n * d))) + v * n ^ (5 - 1) := by
    unfold enc; ring
  rw [hR, hR', Nat.add_sub_cancel]

end PEqualNP.Outside.L_lib_24881

theorem PEqualNP.Outside.L_lib_24881 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.lt 5 2, PEqualNP.UniformTemplate.Rule.lt 4 5, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.lt 4 2, PEqualNP.UniformTemplate.Rule.ex 5 4, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.and 5 7, PEqualNP.UniformTemplate.Rule.and 1 8]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 5 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 5 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 9) t = true ↔ (PEqualNP.UniformTemplate.dig n t 1 = PEqualNP.UniformTemplate.dig n t 3 ∧ PEqualNP.UniformTemplate.dig n t 2 = PEqualNP.UniformTemplate.dig n t 4 + 1))) := by
  intro n m k hn hk T s t ht
  have hconst : ∀ prv, PEqualNP.UniformTemplate.round n 5 m T prv =
      PEqualNP.UniformTemplate.round n 5 m T [] := by
    intro prv
    simp [T, PEqualNP.UniformTemplate.round, PEqualNP.UniformTemplate.evalRule]
  have hiter : ∀ j, PEqualNP.UniformTemplate.iter n 5 m T j
      (PEqualNP.UniformTemplate.round n 5 m T []) = PEqualNP.UniformTemplate.round n 5 m T [] := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [PEqualNP.UniformTemplate.iter]; rw [hconst]; exact ih
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hs : s = PEqualNP.UniformTemplate.round n 5 m T [] := by
    simp only [s, PEqualNP.UniformTemplate.iter]
    rw [hconst]; exact hiter k'
  rw [hs]
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, rfl⟩ :=
    PEqualNP.Outside.L_lib_24881.decomp n t hn ht
  simp [T, PEqualNP.UniformTemplate.round, PEqualNP.UniformTemplate.evalRule,
    PEqualNP.UniformTemplate.getRel, PEqualNP.Outside.L_lib_24881.testBit_maskOf,
    Nat.testBit_two_pow_sub_one, ht]
  obtain ⟨d1, d2, d3, d4, -⟩ := PEqualNP.Outside.L_lib_24881.dig_enc n a b c d e ha hb hc hd he
  rw [d1, d2, d3, d4]
  simp only [PEqualNP.Outside.L_lib_24881.setDig_enc n a b c d e _ ha hb hc hd he]
  intro _
  constructor
  · rintro ⟨hdb, hall⟩
    by_contra hne
    have hx : d + 1 < n := by omega
    obtain ⟨-, x2, -, x4, x5⟩ := PEqualNP.Outside.L_lib_24881.dig_enc n a b c d (d + 1) ha hb hc hd hx
    have hl := PEqualNP.Outside.L_lib_24881.enc_lt n a b c d (d + 1) ha hb hc hd hx
    have h := hall (d + 1) hx hl (by rw [x5, x2]; omega) hl
    rw [x5, x4] at h
    omega
  · intro hb'
    refine ⟨by omega, ?_⟩
    intro x hx _ h1 _
    obtain ⟨-, x2, -, x4, x5⟩ := PEqualNP.Outside.L_lib_24881.dig_enc n a b c d x ha hb hc hd hx
    rw [x5, x2] at h1
    rw [x5, x4]
    omega
