import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25100

open PEqualNP.UniformTemplate

theorem maskOf_succ (N : ℕ) (p : ℕ → Bool) :
    maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
  unfold maskOf
  rw [List.range_succ, List.foldl_append]
  rfl

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    rw [maskOf_succ]
    by_cases hp : p N
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases ht : t = N
      · subst ht; simp [hp]
      · have h1 : t < N + 1 ↔ t < N := by omega
        simp [h1, Ne.symm ht]
    · rw [if_neg hp, ih]
      by_cases ht : t = N
      · subst ht; simp [hp]
      · have h1 : t < N + 1 ↔ t < N := by omega
        simp [h1]

theorem iter_succ' (n r m : ℕ) (rules : List Rule) :
    ∀ k s, iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n r m rules (k + 1) (PEqualNP.UniformTemplate.round n r m rules s) = _
    rw [ih]
    rfl

theorem foldl_entries (n r m : ℕ) (prv : List ℕ) : ∀ (R : List Rule) (acc : List ℕ),
    ∃ X, R.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc = acc ++ X ∧
      X.length = R.length ∧
      ∀ p, p < R.length → getRel (acc ++ X) (acc.length + p + 1) =
        evalRule n r m prv ((acc ++ X).take (acc.length + p)) (R.getD p (.prev 1)) := by
  intro R
  induction R with
  | nil => intro acc; exact ⟨[], by simp, rfl, fun p hp => by simp at hp⟩
  | cons x R ih =>
    intro acc
    obtain ⟨X, hX, hl, hp⟩ := ih (acc ++ [evalRule n r m prv acc x])
    refine ⟨evalRule n r m prv acc x :: X, by simp [hX], by simp [hl], ?_⟩
    intro p hpl
    have e : acc ++ evalRule n r m prv acc x :: X = acc ++ [evalRule n r m prv acc x] ++ X := by simp
    rcases p with _ | p
    · have h1 : (acc ++ evalRule n r m prv acc x :: X).take (acc.length + 0) = acc :=
        List.take_left' (by simp)
      rw [h1]
      unfold getRel
      simp
    · have := hp p (by simpa using hpl)
      simp only [List.length_append, List.length_singleton] at this
      rw [e, show acc.length + (p + 1) + 1 = acc.length + 1 + p + 1 by omega,
        show acc.length + (p + 1) = acc.length + 1 + p by omega, this]
      simp

theorem round_entries (n r m : ℕ) (R : List Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m R prv).length = R.length ∧ ∀ p, p < R.length →
      getRel (PEqualNP.UniformTemplate.round n r m R prv) (p + 1) =
        evalRule n r m prv ((PEqualNP.UniformTemplate.round n r m R prv).take p) (R.getD p (.prev 1)) := by
  obtain ⟨X, hX, hl, hp⟩ := foldl_entries n r m prv R []
  unfold PEqualNP.UniformTemplate.round
  rw [hX]
  refine ⟨by simp [hl], fun p hpl => ?_⟩
  have := hp p hpl
  simpa using this

theorem getRel_take {L : List ℕ} {p i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ p) :
    getRel (L.take p) i = getRel L i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [show i - 1 < p by omega]

def enc (n a b c : ℕ) : ℕ := a + n * (b + n * c)

theorem dig_enc1 {n a b c : ℕ} (ha : a < n) : dig n (enc n a b c) 1 = a := by
  unfold dig enc
  simp only [Nat.reduceSub, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem dig_enc2 {n a b c : ℕ} (ha : a < n) (hb : b < n) : dig n (enc n a b c) 2 = b := by
  have hn : 0 < n := by omega
  unfold dig enc
  simp only [Nat.reduceSub, pow_one]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb]

theorem dig_enc3 {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) : dig n (enc n a b c) 3 = c := by
  have hn : 0 < n := by omega
  unfold dig enc
  rw [show 3 - 1 = 2 by rfl, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add,
    Nat.mod_eq_of_lt hc]

theorem enc_lt {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) : enc n a b c < n ^ 3 := by
  unfold enc
  have h1 : b + n * c + 1 ≤ n * n := by nlinarith
  have h2 : a + n * (b + n * c) < n * (b + n * c + 1) := by nlinarith
  calc a + n * (b + n * c) < n * (b + n * c + 1) := h2
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ h1
    _ = n ^ 3 := by ring

theorem enc_dig {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    enc n (dig n t 1) (dig n t 2) (dig n t 3) = t := by
  unfold enc dig
  simp only [Nat.reduceSub, pow_zero, Nat.div_one, pow_one, pow_two]
  have h3 : t / (n * n) < n := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = n * (n * n) := by ring
  rw [Nat.mod_eq_of_lt h3, ← Nat.div_div_eq_div_mul]
  have e1 := Nat.mod_add_div (t / n) n
  have e2 := Nat.mod_add_div t n
  rw [e1, e2]

theorem setDig_enc1 {n a b c v : ℕ} (ha : a < n) : setDig n (enc n a b c) 1 v = enc n v b c := by
  unfold setDig
  rw [dig_enc1 ha]
  unfold enc
  simp only [Nat.reduceSub, pow_zero, Nat.mul_one]
  omega

theorem setDig_enc2 {n a b c v : ℕ} (ha : a < n) (hb : b < n) :
    setDig n (enc n a b c) 2 v = enc n a v c := by
  unfold setDig
  rw [dig_enc2 ha hb]
  unfold enc
  simp only [Nat.reduceSub, pow_one]
  rw [mul_add, mul_add, mul_comm b n, mul_comm v n]
  omega

theorem setDig_enc3 {n a b c v : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    setDig n (enc n a b c) 3 v = enc n a b v := by
  unfold setDig
  rw [dig_enc3 ha hb hc]
  unfold enc
  rw [show 3 - 1 = 2 by rfl]
  have e1 : n * (b + n * c) = n * b + c * n ^ 2 := by ring
  have e2 : n * (b + n * v) = n * b + v * n ^ 2 := by ring
  rw [e1, e2]
  omega

def Rep (n w : ℕ) (φ : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, a < n → b < n → c < n → (w.testBit (enc n a b c) = true ↔ φ a b c)

theorem rep_mask {n : ℕ} {p : ℕ → Bool} {φ : ℕ → ℕ → ℕ → Prop}
    (h : ∀ a b c, a < n → b < n → c < n → (p (enc n a b c) = true ↔ φ a b c)) :
    Rep n (maskOf (n ^ 3) p) φ := by
  intro a b c ha hb hc
  rw [testBit_maskOf, Bool.and_eq_true, decide_eq_true_iff]
  exact ⟨fun h' => (h a b c ha hb hc).1 h'.2, fun h' => ⟨enc_lt ha hb hc, (h a b c ha hb hc).2 h'⟩⟩

theorem rep_and {n x y : ℕ} {φ ψ : ℕ → ℕ → ℕ → Prop} (hx : Rep n x φ) (hy : Rep n y ψ) :
    Rep n (x &&& y) (fun a b c => φ a b c ∧ ψ a b c) := by
  intro a b c ha hb hc
  rw [Nat.testBit_and, Bool.and_eq_true, hx a b c ha hb hc, hy a b c ha hb hc]

theorem rep_or {n x y : ℕ} {φ ψ : ℕ → ℕ → ℕ → Prop} (hx : Rep n x φ) (hy : Rep n y ψ) :
    Rep n (x ||| y) (fun a b c => φ a b c ∨ ψ a b c) := by
  intro a b c ha hb hc
  rw [Nat.testBit_or, Bool.or_eq_true, hx a b c ha hb hc, hy a b c ha hb hc]

theorem rep_not {n x : ℕ} {φ : ℕ → ℕ → ℕ → Prop} (hx : Rep n x φ) :
    Rep n ((2 ^ (n ^ 3) - 1) ^^^ x) (fun a b c => ¬ φ a b c) := by
  intro a b c ha hb hc
  show _ ↔ ¬ φ a b c
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (enc_lt ha hb hc),
    ← hx a b c ha hb hc]
  cases x.testBit (enc n a b c) <;> simp

theorem rep_ex1 {n w : ℕ} {φ : ℕ → ℕ → ℕ → Prop} (hw : Rep n w φ) :
    Rep n (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 1 v))
      (fun a b c => ∃ v, v < n ∧ φ v b c) := by
  apply rep_mask
  intro a b c ha hb hc
  simp only [List.any_eq_true, List.mem_range, setDig_enc1 ha]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (hw v b c hv hb hc).1 h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (hw v b c hv hb hc).2 h⟩

theorem rep_ex2 {n w : ℕ} {φ : ℕ → ℕ → ℕ → Prop} (hw : Rep n w φ) :
    Rep n (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 2 v))
      (fun a b c => ∃ v, v < n ∧ φ a v c) := by
  apply rep_mask
  intro a b c ha hb hc
  simp only [List.any_eq_true, List.mem_range, setDig_enc2 ha hb]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (hw a v c ha hv hc).1 h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (hw a v c ha hv hc).2 h⟩

theorem rep_ex3 {n w : ℕ} {φ : ℕ → ℕ → ℕ → Prop} (hw : Rep n w φ) :
    Rep n (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 3 v))
      (fun a b c => ∃ v, v < n ∧ φ a b v) := by
  apply rep_mask
  intro a b c ha hb hc
  simp only [List.any_eq_true, List.mem_range, setDig_enc3 ha hb hc]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (hw a b v ha hb hv).1 h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (hw a b v ha hb hv).2 h⟩

theorem rep_and' {n w x y : ℕ} {φ ψ : ℕ → ℕ → ℕ → Prop} (he : w = x &&& y) (hx : Rep n x φ) (hy : Rep n y ψ) :
    Rep n w (fun a b c => φ a b c ∧ ψ a b c) := he ▸ rep_and hx hy

theorem rep_or' {n w x y : ℕ} {φ ψ : ℕ → ℕ → ℕ → Prop} (he : w = x ||| y) (hx : Rep n x φ) (hy : Rep n y ψ) :
    Rep n w (fun a b c => φ a b c ∨ ψ a b c) := he ▸ rep_or hx hy

theorem rep_not' {n w x : ℕ} {φ : ℕ → ℕ → ℕ → Prop} (he : w = (2 ^ (n ^ 3) - 1) ^^^ x) (hx : Rep n x φ) :
    Rep n w (fun a b c => ¬ φ a b c) := he ▸ rep_not hx

theorem rep_ex1' {n w x : ℕ} {φ : ℕ → ℕ → ℕ → Prop}
    (he : w = maskOf (n ^ 3) fun t => (List.range n).any fun v => x.testBit (setDig n t 1 v)) (hx : Rep n x φ) :
    Rep n w (fun a b c => ∃ v, v < n ∧ φ v b c) := he ▸ rep_ex1 hx

theorem rep_ex2' {n w x : ℕ} {φ : ℕ → ℕ → ℕ → Prop}
    (he : w = maskOf (n ^ 3) fun t => (List.range n).any fun v => x.testBit (setDig n t 2 v)) (hx : Rep n x φ) :
    Rep n w (fun a b c => ∃ v, v < n ∧ φ a v c) := he ▸ rep_ex2 hx

theorem rep_ex3' {n w x : ℕ} {φ : ℕ → ℕ → ℕ → Prop}
    (he : w = maskOf (n ^ 3) fun t => (List.range n).any fun v => x.testBit (setDig n t 3 v)) (hx : Rep n x φ) :
    Rep n w (fun a b c => ∃ v, v < n ∧ φ a b v) := he ▸ rep_ex3 hx

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  have : ¬ i < N := by omega
  simp [this]

theorem eq_full_iff {N x : ℕ} (hx : x < 2 ^ N) : x = 2 ^ N - 1 ↔ ∀ i < N, x.testBit i = true := by
  constructor
  · rintro rfl i hi
    simp [Nat.testBit_two_pow_sub_one, hi]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · simp [hi, h i hi]
    · simp only [hi, decide_false]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))

def T17 : List Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.not 16]

def Q (n m : ℕ) : Prop :=
  ∃ a, a < n ∧ ∃ b, b < n ∧ ∃ c, c < n ∧
    adj m a c = true ∧ (¬a = b ∧ ¬adj m a b = true) ∧ (¬b = c ∧ ¬adj m b c = true)

theorem val (n m : ℕ) (hn : 1 ≤ n) (P : List ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n 3 m T17 P) 17 == 2 ^ (n ^ 3) - 1) = true ↔ ¬ Q n m := by
  set L := PEqualNP.UniformTemplate.round n 3 m T17 P with hL
  have E : ∀ p, p < 17 → ∀ q, q = p + 1 → getRel L q = evalRule n 3 m P (L.take p) (T17.getD p (.prev 1)) := by
    intro p hp q hq; subst hq; exact (round_entries n 3 m T17 P).2 p (by simpa [T17] using hp)
  have r1 : Rep n (getRel L 1) (fun a b c => a = b) := by
    rw [E 0 (by norm_num) 1 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T17, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have e2 : getRel L 2 = (2 ^ (n ^ 3) - 1) ^^^ getRel L 1 := by
    rw [E 1 (by norm_num) 2 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 1) 1 = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r2 := rep_not' e2 r1
  have r3 : Rep n (getRel L 3) (fun a b c => adj m a b = true) := by
    rw [E 2 (by norm_num) 3 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T17, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have e4 : getRel L 4 = (2 ^ (n ^ 3) - 1) ^^^ getRel L 3 := by
    rw [E 3 (by norm_num) 4 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 3) 3 = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r4 := rep_not' e4 r3
  have r5 := rep_and' (w := getRel L 5) (x := getRel L 2) (y := getRel L 4) (by
    rw [E 4 (by norm_num) 5 rfl]
    show getRel (L.take 4) 2 &&& getRel (L.take 4) 4 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r2 r4
  have r6 : Rep n (getRel L 6) (fun a b c => b = c) := by
    rw [E 5 (by norm_num) 6 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T17, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have e7 : getRel L 7 = (2 ^ (n ^ 3) - 1) ^^^ getRel L 6 := by
    rw [E 6 (by norm_num) 7 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 6) 6 = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r7 := rep_not' e7 r6
  have r8 : Rep n (getRel L 8) (fun a b c => adj m b c = true) := by
    rw [E 7 (by norm_num) 8 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T17, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have e9 : getRel L 9 = (2 ^ (n ^ 3) - 1) ^^^ getRel L 8 := by
    rw [E 8 (by norm_num) 9 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 8) 8 = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r9 := rep_not' e9 r8
  have r10 := rep_and' (w := getRel L 10) (x := getRel L 7) (y := getRel L 9) (by
    rw [E 9 (by norm_num) 10 rfl]
    show getRel (L.take 9) 7 &&& getRel (L.take 9) 9 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r7 r9
  have r11 : Rep n (getRel L 11) (fun a b c => adj m a c = true) := by
    rw [E 10 (by norm_num) 11 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T17, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r12 := rep_and' (w := getRel L 12) (x := getRel L 5) (y := getRel L 10) (by
    rw [E 11 (by norm_num) 12 rfl]
    show getRel (L.take 11) 5 &&& getRel (L.take 11) 10 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r5 r10
  have r13 := rep_and' (w := getRel L 13) (x := getRel L 11) (y := getRel L 12) (by
    rw [E 12 (by norm_num) 13 rfl]
    show getRel (L.take 12) 11 &&& getRel (L.take 12) 12 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r11 r12
  have e14 : getRel L 14 = maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel L 13).testBit (setDig n t 3 v) := by
    rw [E 13 (by norm_num) 14 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 13) 13).testBit (setDig n t 3 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r14 := rep_ex3' e14 r13
  have e15 : getRel L 15 = maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel L 14).testBit (setDig n t 2 v) := by
    rw [E 14 (by norm_num) 15 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 14) 14).testBit (setDig n t 2 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r15 := rep_ex2' e15 r14
  have e16 : getRel L 16 = maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel L 15).testBit (setDig n t 1 v) := by
    rw [E 15 (by norm_num) 16 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 15) 15).testBit (setDig n t 1 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r16 := rep_ex1' e16 r15
  have e17 : getRel L 17 = (2 ^ (n ^ 3) - 1) ^^^ getRel L 16 := by
    rw [E 16 (by norm_num) 17 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 16) 16 = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r17 := rep_not' e17 r16
  have hlt : getRel L 17 < 2 ^ (n ^ 3) := by
    rw [e17]
    exact Nat.xor_lt_two_pow (Nat.sub_lt (by positivity) one_pos) (by rw [e16]; exact maskOf_lt _ _)
  have hrep : Rep n (getRel L 17) (fun _ _ _ => ¬ Q n m) := r17
  have hiff : getRel L 17 = 2 ^ (n ^ 3) - 1 ↔ ¬ Q n m := by
    rw [eq_full_iff hlt]
    constructor
    · intro h
      exact (hrep 0 0 0 (by omega) (by omega) (by omega)).1 (h _ (enc_lt (by omega) (by omega) (by omega)))
    · intro hq i hi
      have hd1 : dig n i 1 < n := Nat.mod_lt _ (by omega)
      have hd2 : dig n i 2 < n := Nat.mod_lt _ (by omega)
      have hd3 : dig n i 3 < n := Nat.mod_lt _ (by omega)
      rw [← enc_dig (by omega) hi]
      exact (hrep _ _ _ hd1 hd2 hd3).2 hq
  rw [beq_iff_eq]
  exact hiff

theorem final (n m : ℕ) : ¬ Q n m ↔
    (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
      adj m u v = false → adj m v w = false → adj m u w = false) := by
  constructor
  · intro hq u v w hu hv hw huv hvw _ h1 h2
    by_contra h3
    rw [Bool.not_eq_false] at h3
    exact hq ⟨u, hu, v, hv, w, hw, h3, ⟨huv, by rw [h1]; simp⟩, ⟨hvw, by rw [h2]; simp⟩⟩
  · rintro h ⟨a, ha, b, hb, c, hc, hac, ⟨hab, hab'⟩, ⟨hbc, hbc'⟩⟩
    have hne : a ≠ c := by
      rintro rfl
      simp [adj] at hac
    have := h a b c ha hb hc hab hbc hne (by simpa using hab') (by simpa using hbc')
    rw [hac] at this
    exact Bool.noConfusion this

theorem main (n m : ℕ) (hn : 1 ≤ n) : WellFormed 3 false T17 = true ∧
    (answer n 3 m T17 = true ↔
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
        adj m u v = false → adj m v w = false → adj m u w = false)) := by
  refine ⟨by decide, ?_⟩
  have hR : T17.length = 17 := rfl
  have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  simp only [PEqualNP.UniformTemplate.answer]
  obtain ⟨k', hk'⟩ : ∃ k', T17.length * n ^ 3 = k' + 1 := ⟨T17.length * n ^ 3 - 1, by rw [hR]; omega⟩
  rw [hk', iter_succ', hR]
  exact (val n m hn _).trans (final n m)

end PEqualNP.Outside.L_lib_25100

theorem PEqualNP.Outside.L_lib_25100 : (
  ∀ n m : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.not 16]
    PEqualNP.UniformTemplate.WellFormed 3 false T = true ∧
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
        PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false → PEqualNP.UniformTemplate.adj m u w = false))
  ) := by
  intro n m hn
  exact PEqualNP.Outside.L_lib_25100.main n m hn
