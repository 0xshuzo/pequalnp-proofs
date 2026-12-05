import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25091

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

def R19 : List Rule := [Rule.eq 1 2, Rule.E 1 2, Rule.or 1 2, Rule.not 3, Rule.eq 1 3, Rule.E 1 3, Rule.or 5 6, Rule.not 7, Rule.lt 2 3, Rule.and 9 4, Rule.ex 2 10, Rule.and 8 11, Rule.lt 3 2, Rule.and 13 12, Rule.ex 3 14, Rule.and 4 15, Rule.ex 2 16, Rule.not 17, Rule.ex 1 18]

def NN3 (n m a : ℕ) : Prop :=
  ∃ u, u < n ∧ ¬(a = u ∨ adj m a u = true) ∧ ∃ w, w < n ∧ w < u ∧ ¬(a = w ∨ adj m a w = true) ∧
    ∃ v, v < n ∧ v < w ∧ ¬(a = v ∨ adj m a v = true)

theorem val (n m : ℕ) (hn : 1 ≤ n) (P : List ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n 3 m R19 P) 19 == 2 ^ (n ^ 3) - 1) = true ↔
      ∃ a, a < n ∧ ¬ NN3 n m a := by
  set L := PEqualNP.UniformTemplate.round n 3 m R19 P with hL
  have E : ∀ p, p < 19 → ∀ q, q = p + 1 → getRel L q = evalRule n 3 m P (L.take p) (R19.getD p (.prev 1)) := by
    intro p hp q hq; subst hq; exact (round_entries n 3 m R19 P).2 p (by simpa [R19] using hp)
  have r1 : Rep n (getRel L 1) (fun a b c => a = b) := by
    rw [E 0 (by norm_num) 1 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [R19, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r2 : Rep n (getRel L 2) (fun a b c => adj m a b = true) := by
    rw [E 1 (by norm_num) 2 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [R19, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r3 := rep_or' (w := getRel L 3) (x := getRel L 1) (y := getRel L 2) (by
    rw [E 2 (by norm_num) 3 rfl]
    show getRel (L.take 2) 1 ||| getRel (L.take 2) 2 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r1 r2
  have r4 := rep_not' (w := getRel L 4) (x := getRel L 3) (by
    rw [E 3 (by norm_num) 4 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 3) 3 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r3
  have r5 : Rep n (getRel L 5) (fun a b c => a = c) := by
    rw [E 4 (by norm_num) 5 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [R19, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r6 : Rep n (getRel L 6) (fun a b c => adj m a c = true) := by
    rw [E 5 (by norm_num) 6 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [R19, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r7 := rep_or' (w := getRel L 7) (x := getRel L 5) (y := getRel L 6) (by
    rw [E 6 (by norm_num) 7 rfl]
    show getRel (L.take 6) 5 ||| getRel (L.take 6) 6 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r5 r6
  have r8 := rep_not' (w := getRel L 8) (x := getRel L 7) (by
    rw [E 7 (by norm_num) 8 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 7) 7 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r7
  have r9 : Rep n (getRel L 9) (fun a b c => b < c) := by
    rw [E 8 (by norm_num) 9 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [R19, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r10 := rep_and' (w := getRel L 10) (x := getRel L 9) (y := getRel L 4) (by
    rw [E 9 (by norm_num) 10 rfl]
    show getRel (L.take 9) 9 &&& getRel (L.take 9) 4 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r9 r4
  have e11 : getRel L 11 = maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel L 10).testBit (setDig n t 2 v) := by
    rw [E 10 (by norm_num) 11 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 10) 10).testBit (setDig n t 2 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r11 := rep_ex2' e11 r10
  have r12 := rep_and' (w := getRel L 12) (x := getRel L 8) (y := getRel L 11) (by
    rw [E 11 (by norm_num) 12 rfl]
    show getRel (L.take 11) 8 &&& getRel (L.take 11) 11 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r8 r11
  have r13 : Rep n (getRel L 13) (fun a b c => c < b) := by
    rw [E 12 (by norm_num) 13 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [R19, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r14 := rep_and' (w := getRel L 14) (x := getRel L 13) (y := getRel L 12) (by
    rw [E 13 (by norm_num) 14 rfl]
    show getRel (L.take 13) 13 &&& getRel (L.take 13) 12 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r13 r12
  have e15 : getRel L 15 = maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel L 14).testBit (setDig n t 3 v) := by
    rw [E 14 (by norm_num) 15 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 14) 14).testBit (setDig n t 3 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r15 := rep_ex3' e15 r14
  have r16 := rep_and' (w := getRel L 16) (x := getRel L 4) (y := getRel L 15) (by
    rw [E 15 (by norm_num) 16 rfl]
    show getRel (L.take 15) 4 &&& getRel (L.take 15) 15 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r4 r15
  have e17 : getRel L 17 = maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel L 16).testBit (setDig n t 2 v) := by
    rw [E 16 (by norm_num) 17 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 16) 16).testBit (setDig n t 2 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r17 := rep_ex2' e17 r16
  have r18 := rep_not' (w := getRel L 18) (x := getRel L 17) (by
    rw [E 17 (by norm_num) 18 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 17) 17 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r17
  have e19 : getRel L 19 = maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel L 18).testBit (setDig n t 1 v) := by
    rw [E 18 (by norm_num) 19 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 18) 18).testBit (setDig n t 1 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]
  have r19 := rep_ex1' e19 r18
  have hlt : getRel L 19 < 2 ^ (n ^ 3) := by rw [e19]; exact maskOf_lt _ _
  have hrep : Rep n (getRel L 19) (fun _ _ _ => ∃ a, a < n ∧ ¬ NN3 n m a) := r19
  have hiff : getRel L 19 = 2 ^ (n ^ 3) - 1 ↔ ∃ a, a < n ∧ ¬ NN3 n m a := by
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

theorem final (n m : ℕ) : (∃ a, a < n ∧ ¬ NN3 n m a) ↔
    ∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → adj m a v = true := by
  constructor
  · rintro ⟨a, ha, hnn⟩
    refine ⟨a, ?_⟩
    by_contra hcon
    have pick : ∀ b c, ∃ v, v < n ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ adj m a v = false := by
      intro b c
      by_contra h
      apply hcon
      refine ⟨b, c, ha, fun v hv h1 h2 h3 => ?_⟩
      by_contra h4
      exact h ⟨v, hv, h1, h2, h3, by simpa using h4⟩
    have D : ∀ y, y ≠ a → adj m a y = false → ¬(a = y ∨ adj m a y = true) := by
      intro y hy hf h
      rcases h with h | h
      · exact hy h.symm
      · rw [hf] at h; exact Bool.noConfusion h
    obtain ⟨v1, hv1, a1, -, -, j1⟩ := pick a a
    obtain ⟨v2, hv2, a2, b2, -, j2⟩ := pick v1 v1
    obtain ⟨v3, hv3, a3, b3, c3, j3⟩ := pick v1 v2
    have d1 := D v1 a1 j1
    have d2 := D v2 a2 j2
    have d3 := D v3 a3 j3
    apply hnn
    rcases Nat.lt_or_gt_of_ne b2 with h21 | h21 <;> rcases Nat.lt_or_gt_of_ne b3 with h31 | h31 <;>
      rcases Nat.lt_or_gt_of_ne c3 with h32 | h32 <;>
      first | omega | (exact ⟨v1, hv1, d1, v2, hv2, by omega, d2, v3, hv3, by omega, d3⟩) | (exact ⟨v1, hv1, d1, v3, hv3, by omega, d3, v2, hv2, by omega, d2⟩) | (exact ⟨v2, hv2, d2, v1, hv1, by omega, d1, v3, hv3, by omega, d3⟩) | (exact ⟨v2, hv2, d2, v3, hv3, by omega, d3, v1, hv1, by omega, d1⟩) | (exact ⟨v3, hv3, d3, v1, hv1, by omega, d1, v2, hv2, by omega, d2⟩) | (exact ⟨v3, hv3, d3, v2, hv2, by omega, d2, v1, hv1, by omega, d1⟩)
  · rintro ⟨a, b, c, ha, h⟩
    refine ⟨a, ha, ?_⟩
    rintro ⟨u, hu, du, w, hw, hwu, dw, v, hv, hvw, dv⟩
    have mem : ∀ y, y < n → ¬(a = y ∨ adj m a y = true) → y = b ∨ y = c := by
      intro y hy hd
      by_contra hbc
      push Not at hbc
      exact hd (Or.inr (h y hy (fun e => hd (Or.inl e.symm)) hbc.1 hbc.2))
    have h1 := mem u hu du
    have h2 := mem w hw dw
    have h3 := mem v hv dv
    omega

theorem main :
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 24 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
      (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      (∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → PEqualNP.UniformTemplate.adj m a v = true)) := by
  refine ⟨R19, by decide, by decide, fun n m hn => ?_⟩
  have hR : R19.length = 19 := rfl
  have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have it : ∀ k, 1 ≤ k → ((getRel (iter n 3 m R19 k (R19.map fun _ => 0)) R19.length == 2 ^ (n ^ 3) - 1) = true ↔
      ∃ a, a < n ∧ ¬ NN3 n m a) := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [iter_succ', hR]
    exact val n m hn _
  have hans : answer n 3 m R19 = true ↔ ∃ a, a < n ∧ ¬ NN3 n m a := by
    simp only [PEqualNP.UniformTemplate.answer]
    exact it _ (by rw [hR]; omega)
  refine ⟨fun k hk => Bool.eq_iff_iff.2 ((it k (by rw [hR] at hk; omega)).trans hans.symm), ?_⟩
  exact hans.trans (final n m)

end PEqualNP.Outside.L_lib_25091

theorem PEqualNP.Outside.L_lib_25091 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 24 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
      (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      (∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → PEqualNP.UniformTemplate.adj m a v = true))
  ) := by
  exact PEqualNP.Outside.L_lib_25091.main
