import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24658

open PEqualNP.UniformTemplate

def TT : List Rule := [Rule.lt 1 2, Rule.E 1 2, Rule.not 2, Rule.and 1 3, Rule.ex 1 4, Rule.not 5, Rule.lt 2 1, Rule.and 3 7, Rule.ex 2 8, Rule.not 9, Rule.and 6 7, Rule.ex 2 11, Rule.and 10 12, Rule.and 1 13, Rule.ex 1 14, Rule.and 6 15, Rule.and 7 16, Rule.ex 2 17, Rule.and 10 18, Rule.ex 1 19, Rule.not 20]

lemma testBit_maskOf (p : ℕ → Bool) (N t : ℕ) :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have h : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [h]
    split
    · rename_i hp
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨by omega, h2⟩
        · subst h1; exact ⟨by omega, hp⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : N = t
        · exact Or.inr h3
        · exact Or.inl ⟨by omega, h2⟩
    · rename_i hp
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_cases h3 : t = N
        · subst h3; exact absurd h2 hp
        · omega

def Is (n W : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ t, W.testBit t = true ↔ t < n^2 ∧ P (t % n) (t / n)

lemma bounds {n t : ℕ} (h : t < n^2) : t % n < n ∧ t / n < n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at h
    · exact h0
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rw [Nat.div_lt_iff_lt_mul hn, ← sq]
  exact h

lemma dig1 (n t : ℕ) : dig n t 1 = t % n := by simp [dig]

lemma dig2 {n t : ℕ} (h : t < n^2) : dig n t 2 = t / n := by
  have := (bounds h).2
  simp [dig, Nat.mod_eq_of_lt this]

lemma is_congr {n W : ℕ} {P Q : ℕ → ℕ → Prop} (h : Is n W P)
    (e : ∀ x y, x < n → y < n → (P x y ↔ Q x y)) : Is n W Q := by
  intro t
  rw [h t]
  apply and_congr_right
  intro ht
  exact e _ _ (bounds ht).1 (bounds ht).2

lemma is_mask {n : ℕ} {p : ℕ → Bool} {P : ℕ → ℕ → Prop}
    (e : ∀ t, t < n^2 → (p t = true ↔ P (t % n) (t / n))) : Is n (maskOf (n^2) p) P := by
  intro t
  rw [testBit_maskOf]
  exact and_congr_right (e t)

lemma is_lt12 (n : ℕ) : Is n (maskOf (n^2) fun t => decide (dig n t 1 < dig n t 2)) (fun x y => x < y) := by
  apply is_mask
  intro t ht
  rw [dig1, dig2 ht, decide_eq_true_eq]

lemma is_lt21 (n : ℕ) : Is n (maskOf (n^2) fun t => decide (dig n t 2 < dig n t 1)) (fun x y => y < x) := by
  apply is_mask
  intro t ht
  rw [dig1, dig2 ht, decide_eq_true_eq]

lemma is_E (n m : ℕ) : Is n (maskOf (n^2) fun t => adj m (dig n t 1) (dig n t 2)) (fun x y => adj m x y = true) := by
  apply is_mask
  intro t ht
  rw [dig1, dig2 ht]

lemma is_not {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Is n W P) :
    Is n ((2 ^ (n ^ 2) - 1) ^^^ W) (fun x y => ¬ P x y) := by
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have := h t
  by_cases ht : t < n^2
  · simp only [ht, true_and] at this ⊢
    rw [← this]
    simp
  · simp only [ht, false_and] at this ⊢
    simp [this]

lemma is_and {n V W : ℕ} {P Q : ℕ → ℕ → Prop} (h : Is n V P) (h' : Is n W Q) :
    Is n (V &&& W) (fun x y => P x y ∧ Q x y) := by
  intro t
  rw [Nat.testBit_and, Bool.and_eq_true, h t, h' t]
  tauto

lemma is_ex1 {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Is n W P) :
    Is n (maskOf (n^2) fun t => (List.range n).any fun v => Nat.testBit W (setDig n t 1 v))
      (fun _ y => ∃ v < n, P v y) := by
  apply is_mask
  intro t ht
  rw [List.any_eq_true]
  have hb := bounds ht
  have hn : 0 < n := by omega
  have key : ∀ v < n, (Nat.testBit W (setDig n t 1 v) = true ↔ P v (t / n)) := by
    intro v hv
    have e : setDig n t 1 v = v + n * (t / n) := by
      have := Nat.mod_add_div t n
      simp only [setDig, dig1, Nat.sub_self, pow_zero, mul_one]
      omega
    have e1 : (v + n * (t / n)) % n = v := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    have e2 : (v + n * (t / n)) / n = t / n := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]
    have e3 : v + n * (t / n) < n^2 := by
      have : n * (t / n + 1) ≤ n * n := Nat.mul_le_mul_left _ hb.2
      rw [Nat.mul_add, mul_one] at this
      rw [sq]; omega
    rw [e, h, e1, e2]
    exact and_iff_right e3
  constructor
  · rintro ⟨v, hv, hw⟩
    rw [List.mem_range] at hv
    exact ⟨v, hv, (key v hv).1 hw⟩
  · rintro ⟨v, hv, hw⟩
    exact ⟨v, List.mem_range.2 hv, (key v hv).2 hw⟩

lemma is_ex2 {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Is n W P) :
    Is n (maskOf (n^2) fun t => (List.range n).any fun v => Nat.testBit W (setDig n t 2 v))
      (fun x _ => ∃ v < n, P x v) := by
  apply is_mask
  intro t ht
  rw [List.any_eq_true]
  have hb := bounds ht
  have hn : 0 < n := by omega
  have key : ∀ v < n, (Nat.testBit W (setDig n t 2 v) = true ↔ P (t % n) v) := by
    intro v hv
    have e : setDig n t 2 v = t % n + n * v := by
      have := Nat.mod_add_div t n
      simp only [setDig, dig2 ht, show 2 - 1 = 1 from rfl, pow_one]
      rw [Nat.mul_comm (t / n) n, Nat.mul_comm v n]
      omega
    have e1 : (t % n + n * v) % n = t % n := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have e2 : (t % n + n * v) / n = v := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb.1, Nat.zero_add]
    have e3 : t % n + n * v < n^2 := by
      have : n * (v + 1) ≤ n * n := Nat.mul_le_mul_left _ hv
      rw [Nat.mul_add, mul_one] at this
      rw [sq]; omega
    rw [e, h, e1, e2]
    exact and_iff_right e3
  constructor
  · rintro ⟨v, hv, hw⟩
    rw [List.mem_range] at hv
    exact ⟨v, hv, (key v hv).1 hw⟩
  · rintro ⟨v, hv, hw⟩
    exact ⟨v, List.mem_range.2 hv, (key v hv).2 hw⟩

lemma adj_comm' (m u v : ℕ) : adj m u v = adj m v u := by
  have h : pairIdx u v = pairIdx v u := by
    simp only [pairIdx, min_comm, max_comm]
  unfold adj
  rw [h, bne_comm]

def lead (m x : ℕ) : Prop := ∀ u : ℕ, u < x → adj m u x = true

def two (m x : ℕ) : Prop := lead m x ∧ ∃ v < x, lead m v
def three (m x : ℕ) : Prop := lead m x ∧ ∃ v < x, two m v
def four (m x : ℕ) : Prop := lead m x ∧ ∃ v < x, three m v

lemma bex {n x : ℕ} (hx : x < n) (P Q : ℕ → Prop) (h : ∀ v < x, (P v ↔ Q v)) :
    (∃ v < n, P v ∧ v < x) ↔ ∃ v < x, Q v := by
  constructor
  · rintro ⟨v, _, hp, hv⟩
    exact ⟨v, hv, (h v hv).1 hp⟩
  · rintro ⟨v, hv, hq⟩
    exact ⟨v, by omega, (h v hv).2 hq, hv⟩

lemma main_is (n m : ℕ) (prv : List ℕ) :
    Is n (getRel (round n 2 m TT prv) 21) (fun _ _ => ¬ ∃ a < n, four m a) := by
  have h1 := is_lt12 n
  have h2 := is_E n m
  have h3 := is_not h2
  have h4 := is_and h1 h3
  have h5 := is_ex1 h4
  have h6 := is_not h5
  have g6 := is_congr h6 (Q := fun _ y => lead m y) (by
    intro x y _ hy
    unfold lead
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, by omega, hu, hc⟩
    · rintro h ⟨u, _, hu, hc⟩
      exact hc (h u hu))
  have h7 := is_lt21 n
  have h8 := is_and h3 h7
  have h9 := is_ex2 h8
  have h10 := is_not h9
  have g10 := is_congr h10 (Q := fun x _ => lead m x) (by
    intro x y hx _
    unfold lead
    constructor
    · intro h u hu
      by_contra hc
      rw [adj_comm'] at hc
      exact h ⟨u, by omega, hc, hu⟩
    · rintro h ⟨u, _, hc, hu⟩
      rw [adj_comm'] at hc
      exact hc (h u hu))
  have h11 := is_and g6 h7
  have h12 := is_ex2 h11
  have g12 := is_congr h12 (Q := fun x _ => ∃ v < x, lead m v) (by
    intro x y hx _
    exact bex hx _ _ (fun _ _ => Iff.rfl))
  have h13 := is_and g10 g12
  have g13 := is_congr h13 (Q := fun x _ => two m x) (by
    intro x y _ _; exact Iff.rfl)
  have h14 := is_and h1 g13
  have h15 := is_ex1 h14
  have g15 := is_congr h15 (Q := fun _ y => ∃ v < y, two m v) (by
    intro x y _ hy
    constructor
    · rintro ⟨v, _, hv, hp⟩
      exact ⟨v, hv, hp⟩
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, by omega, hv, hp⟩)
  have h16 := is_and g6 g15
  have g16 := is_congr h16 (Q := fun _ y => three m y) (by
    intro x y _ _; exact Iff.rfl)
  have h17 := is_and h7 g16
  have h18 := is_ex2 h17
  have g18 := is_congr h18 (Q := fun x _ => ∃ v < x, three m v) (by
    intro x y hx _
    constructor
    · rintro ⟨v, _, hv, hp⟩
      exact ⟨v, hv, hp⟩
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, by omega, hv, hp⟩)
  have h19 := is_and g10 g18
  have g19 := is_congr h19 (Q := fun x _ => four m x) (by
    intro x y _ _; exact Iff.rfl)
  have h20 := is_ex1 g19
  have h21 := is_not h20
  unfold PEqualNP.UniformTemplate.round TT
  simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub]
  exact h21

lemma chain_iff (n m : ℕ) : (∃ a < n, four m a) ↔
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead m a ∧ lead m b ∧ lead m c ∧ lead m d := by
  constructor
  · rintro ⟨d, hd, ld, c, hc, lc, b, hb, lb, a, ha, la⟩
    exact ⟨a, b, c, d, ha, hb, hc, hd, la, lb, lc, ld⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, la, lb, lc, ld⟩
    exact ⟨d, hd, ld, c, hc, lc, b, hb, lb, a, ha, la⟩

lemma full_iff (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    getRel (round n 2 m TT prv) 21 = 2 ^ (n ^ 2) - 1 ↔
      ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead m a ∧ lead m b ∧ lead m c ∧ lead m d := by
  rw [← chain_iff]
  have h := main_is n m prv
  generalize getRel (round n 2 m TT prv) 21 = R at h ⊢
  constructor
  · intro e
    have h0 : 0 < n^2 := pow_pos (by omega) _
    have : R.testBit 0 = true := by
      rw [e, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h0
    exact ((h 0).1 this).2
  · intro hq
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, h t, decide_eq_true_eq]
    exact and_iff_left hq

lemma iter_eq (n m k : ℕ) (hk : 1 ≤ k) (s : List ℕ) :
    iter n 2 m TT k s = round n 2 m TT [] := by
  have hr : ∀ prv, round n 2 m TT prv = round n 2 m TT [] := fun _ => rfl
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      exact hr s
    · exact ih h0 _

end PEqualNP.Outside.L_lib_24658

open PEqualNP.Outside.L_lib_24658 in

theorem PEqualNP.Outside.L_lib_24658 : (∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.ex 2 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 2 11, PEqualNP.UniformTemplate.Rule.and 10 12, PEqualNP.UniformTemplate.Rule.and 1 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.and 6 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 10 18, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.not 20]
  let lead : ℕ → Prop := fun x => ∀ u : ℕ, u < x → PEqualNP.UniformTemplate.adj m u x = true
  PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  (∀ k : ℕ, 1 ≤ k → (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)) 21 = 2 ^ (n ^ 2) - 1 ↔ ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead a ∧ lead b ∧ lead c ∧ lead d)) ∧
  (PEqualNP.UniformTemplate.answer n 2 m T = true ↔ ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead a ∧ lead b ∧ lead c ∧ lead d)) := by
  intro n m hn T lead'
  have hT : T = TT := rfl
  have part : ∀ k : ℕ, 1 ≤ k → (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)) 21 = 2 ^ (n ^ 2) - 1 ↔ ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead' a ∧ lead' b ∧ lead' c ∧ lead' d) := by
    intro k hk
    rw [hT, iter_eq n m k hk]
    exact full_iff n m hn []
  refine ⟨?_, part, ?_⟩
  · rw [hT]
    decide
  · have hlen : T.length = 21 := rfl
    have hk : 1 ≤ T.length * n ^ 2 := by
      rw [hlen]
      have : 0 < n^2 := pow_pos (by omega) _
      omega
    have := part _ hk
    unfold PEqualNP.UniformTemplate.answer
    simp only [beq_iff_eq]
    rw [← this, hlen]
