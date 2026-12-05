import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24677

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

def T26 : List Rule := [PEqualNP.UniformTemplate.Rule.eq 3 1, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.E 3 1, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 3 5, PEqualNP.UniformTemplate.Rule.or 4 6, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 3 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.ex 2 12, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 3 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.ex 3 17, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.and 19 20, PEqualNP.UniformTemplate.Rule.ex 1 21, PEqualNP.UniformTemplate.Rule.and 14 22, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.and 13 25]

def dom' (n m a b : ℕ) : Prop := adj m a b = true ∧
  ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (adj m v a = true ∨ adj m v b = true)

def hd' (n m a : ℕ) : Prop := ∃ b : ℕ, b < n ∧ dom' n m a b

theorem hdA (n m u : ℕ) : hd' n m u ↔ ∃ v, v < n ∧
    (¬∃ w, w < n ∧ ¬(adj m w v = true ∨ adj m w u = true ∨ w = u ∨ w = v)) ∧ adj m u v = true := by
  unfold hd' dom'
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    refine ⟨v, hv, ?_, h1⟩
    rintro ⟨w, hw, hc⟩
    apply hc
    by_cases e1 : w = u
    · exact Or.inr (Or.inr (Or.inl e1))
    · by_cases e2 : w = v
      · exact Or.inr (Or.inr (Or.inr e2))
      · rcases h2 w hw e1 e2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
  · rintro ⟨v, hv, h1, h2⟩
    refine ⟨v, hv, h2, fun w hw e1 e2 => ?_⟩
    by_contra hc
    apply h1
    refine ⟨w, hw, ?_⟩
    rintro (h | h | h | h)
    · exact hc (Or.inr h)
    · exact hc (Or.inl h)
    · exact e1 h
    · exact e2 h

theorem hdB (n m u : ℕ) : hd' n m u ↔ ∃ x, x < n ∧
    (¬∃ w, w < n ∧ ¬(adj m w x = true ∨ adj m w u = true ∨ w = x ∨ w = u)) ∧ adj m u x = true := by
  unfold hd' dom'
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    refine ⟨x, hx, ?_, h1⟩
    rintro ⟨w, hw, hc⟩
    apply hc
    by_cases e1 : w = u
    · exact Or.inr (Or.inr (Or.inr e1))
    · by_cases e2 : w = x
      · exact Or.inr (Or.inr (Or.inl e2))
      · rcases h2 w hw e1 e2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
  · rintro ⟨x, hx, h1, h2⟩
    refine ⟨x, hx, h2, fun w hw e1 e2 => ?_⟩
    by_contra hc
    apply h1
    refine ⟨w, hw, ?_⟩
    rintro (h | h | h | h)
    · exact hc (Or.inr h)
    · exact hc (Or.inl h)
    · exact e2 h
    · exact e1 h

theorem main (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (t : ℕ) (ht : t < n ^ 3) :
    (getRel (iter n 3 m T26 k (T26.map fun _ => 0)) 26).testBit t = true ↔
      hd' n m (dig n t 1) ∧ ∀ u : ℕ, u < dig n t 1 → ¬ hd' n m u := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ']
  set P := iter n 3 m T26 k' (T26.map fun _ => 0) with hP
  set L := PEqualNP.UniformTemplate.round n 3 m T26 P with hL
  have E : ∀ p, p < 26 → ∀ q, q = p + 1 → getRel L q = evalRule n 3 m P (L.take p) (T26.getD p (.prev 1)) := by
    intro p hp q hq; subst hq; exact (round_entries n 3 m T26 P).2 p (by simpa [T26] using hp)
  have r1 : Rep n (getRel L 1) (fun a b c => c = a) := by
    rw [E 0 (by norm_num) 1 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T26, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r2 : Rep n (getRel L 2) (fun a b c => c = b) := by
    rw [E 1 (by norm_num) 2 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T26, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r3 : Rep n (getRel L 3) (fun a b c => adj m c a = true) := by
    rw [E 2 (by norm_num) 3 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T26, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r4 : Rep n (getRel L 4) (fun a b c => adj m c b = true) := by
    rw [E 3 (by norm_num) 4 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T26, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r5 := rep_or' (w := getRel L 5) (x := getRel L 1) (y := getRel L 2) (by
    rw [E 4 (by norm_num) 5 rfl]
    show getRel (L.take 4) 1 ||| getRel (L.take 4) 2 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r1 r2
  have r6 := rep_or' (w := getRel L 6) (x := getRel L 3) (y := getRel L 5) (by
    rw [E 5 (by norm_num) 6 rfl]
    show getRel (L.take 5) 3 ||| getRel (L.take 5) 5 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r3 r5
  have r7 := rep_or' (w := getRel L 7) (x := getRel L 4) (y := getRel L 6) (by
    rw [E 6 (by norm_num) 7 rfl]
    show getRel (L.take 6) 4 ||| getRel (L.take 6) 6 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r4 r6
  have r8 := rep_not' (w := getRel L 8) (x := getRel L 7) (by
    rw [E 7 (by norm_num) 8 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 7) 7 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r7
  have r9 := rep_ex3' (w := getRel L 9) (x := getRel L 8) (by
    rw [E 8 (by norm_num) 9 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 8) 8).testBit (setDig n t 3 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]) r8
  have r10 := rep_not' (w := getRel L 10) (x := getRel L 9) (by
    rw [E 9 (by norm_num) 10 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 9) 9 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r9
  have r11 : Rep n (getRel L 11) (fun a b c => adj m a b = true) := by
    rw [E 10 (by norm_num) 11 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T26, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r12 := rep_and' (w := getRel L 12) (x := getRel L 10) (y := getRel L 11) (by
    rw [E 11 (by norm_num) 12 rfl]
    show getRel (L.take 11) 10 &&& getRel (L.take 11) 11 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r10 r11
  have r13 := rep_ex2' (w := getRel L 13) (x := getRel L 12) (by
    rw [E 12 (by norm_num) 13 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 12) 12).testBit (setDig n t 2 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]) r12
  have r14 : Rep n (getRel L 14) (fun a b c => b < a) := by
    rw [E 13 (by norm_num) 14 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T26, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r15 := rep_or' (w := getRel L 15) (x := getRel L 4) (y := getRel L 5) (by
    rw [E 14 (by norm_num) 15 rfl]
    show getRel (L.take 14) 4 ||| getRel (L.take 14) 5 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r4 r5
  have r16 := rep_or' (w := getRel L 16) (x := getRel L 3) (y := getRel L 15) (by
    rw [E 15 (by norm_num) 16 rfl]
    show getRel (L.take 15) 3 ||| getRel (L.take 15) 15 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r3 r15
  have r17 := rep_not' (w := getRel L 17) (x := getRel L 16) (by
    rw [E 16 (by norm_num) 17 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 16) 16 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r16
  have r18 := rep_ex3' (w := getRel L 18) (x := getRel L 17) (by
    rw [E 17 (by norm_num) 18 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 17) 17).testBit (setDig n t 3 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]) r17
  have r19 := rep_not' (w := getRel L 19) (x := getRel L 18) (by
    rw [E 18 (by norm_num) 19 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 18) 18 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r18
  have r20 : Rep n (getRel L 20) (fun a b c => adj m b a = true) := by
    rw [E 19 (by norm_num) 20 rfl]
    apply rep_mask
    intro a b c ha hb hc
    simp only [T26, List.getD_cons_succ, List.getD_cons_zero, evalRule, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, beq_iff_eq, decide_eq_true_eq]
  have r21 := rep_and' (w := getRel L 21) (x := getRel L 19) (y := getRel L 20) (by
    rw [E 20 (by norm_num) 21 rfl]
    show getRel (L.take 20) 19 &&& getRel (L.take 20) 20 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r19 r20
  have r22 := rep_ex1' (w := getRel L 22) (x := getRel L 21) (by
    rw [E 21 (by norm_num) 22 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 21) 21).testBit (setDig n t 1 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]) r21
  have r23 := rep_and' (w := getRel L 23) (x := getRel L 14) (y := getRel L 22) (by
    rw [E 22 (by norm_num) 23 rfl]
    show getRel (L.take 22) 14 &&& getRel (L.take 22) 22 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r14 r22
  have r24 := rep_ex2' (w := getRel L 24) (x := getRel L 23) (by
    rw [E 23 (by norm_num) 24 rfl]
    show (maskOf (n ^ 3) fun t => (List.range n).any fun v => (getRel (L.take 23) 23).testBit (setDig n t 2 v)) = _
    rw [getRel_take (by norm_num) (by norm_num)]) r23
  have r25 := rep_not' (w := getRel L 25) (x := getRel L 24) (by
    rw [E 24 (by norm_num) 25 rfl]
    show (2 ^ (n ^ 3) - 1) ^^^ getRel (L.take 24) 24 = _
    rw [getRel_take (by norm_num) (by norm_num)]) r24
  have r26 := rep_and' (w := getRel L 26) (x := getRel L 13) (y := getRel L 25) (by
    rw [E 25 (by norm_num) 26 rfl]
    show getRel (L.take 25) 13 &&& getRel (L.take 25) 25 = _
    rw [getRel_take (by norm_num) (by norm_num), getRel_take (by norm_num) (by norm_num)]) r13 r25
  have hd1 : dig n t 1 < n := Nat.mod_lt _ (by omega)
  have hd2 : dig n t 2 < n := Nat.mod_lt _ (by omega)
  have hd3 : dig n t 3 < n := Nat.mod_lt _ (by omega)
  have key := r26 (dig n t 1) (dig n t 2) (dig n t 3) hd1 hd2 hd3
  rw [enc_dig (by omega) ht] at key
  rw [key]
  beta_reduce
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hdA n m _).2 h1, fun u hu hdu => h2 ⟨u, by omega, hu, (hdB n m u).1 hdu⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(hdA n m _).1 h1, ?_⟩
    rintro ⟨v, _, hva, hx⟩
    exact h2 v hva ((hdB n m v).2 hx)

end PEqualNP.Outside.L_lib_24677

theorem PEqualNP.Outside.L_lib_24677 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 3 1, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.E 3 1, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 3 5, PEqualNP.UniformTemplate.Rule.or 4 6, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 3 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.ex 2 12, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 3 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.ex 3 17, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.and 19 20, PEqualNP.UniformTemplate.Rule.ex 1 21, PEqualNP.UniformTemplate.Rule.and 14 22, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.and 13 25]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let dom : ℕ → ℕ → Prop := fun a b => PEqualNP.UniformTemplate.adj m a b = true ∧
      ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (PEqualNP.UniformTemplate.adj m v a = true ∨ PEqualNP.UniformTemplate.adj m v b = true)
    let hd : ℕ → Prop := fun a => ∃ b : ℕ, b < n ∧ dom a b
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 26) t = true ↔
        hd (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ hd u)
  ) := by
  intro n m k hn hk
  exact PEqualNP.Outside.L_lib_24677.main n m k hn hk
