import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24821

  def TT : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22]

  theorem hmask (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
      Nat.testBit (PEqualNP.UniformTemplate.maskOf N p) t = (decide (t < N) && p t) := by
    induction N generalizing t with
    | zero => simp [PEqualNP.UniformTemplate.maskOf]
    | succ N ih =>
      have e : PEqualNP.UniformTemplate.maskOf (N + 1) p = if p N = true then PEqualNP.UniformTemplate.maskOf N p ||| 1 <<< N else PEqualNP.UniformTemplate.maskOf N p := by
        simp only [PEqualNP.UniformTemplate.maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [e]
      by_cases hp : p N = true
      · rw [if_pos hp, Nat.testBit_or, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        rcases Nat.lt_trichotomy t N with h | h | h
        · simp [h, show N ≠ t by omega, show t < N + 1 by omega]
        · subst h; simp [hp]
        · simp [show ¬ t < N by omega, show ¬ t < N + 1 by omega, show N ≠ t by omega]
      · rw [if_neg hp, ih]
        rcases Nat.lt_trichotomy t N with h | h | h
        · simp [h, show t < N + 1 by omega]
        · subst h; simp at hp; simp [hp]
        · simp [show ¬ t < N by omega, show ¬ t < N + 1 by omega]

  theorem hstep (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (rl : PEqualNP.UniformTemplate.Rule) (prv : List ℕ) :
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ (rl :: B)) prv) (A.length + 1) =
        PEqualNP.UniformTemplate.evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl ∧
      (PEqualNP.UniformTemplate.round n r m (A ++ (rl :: B)) prv).take A.length = PEqualNP.UniformTemplate.round n r m A prv := by
    have hlen : ∀ (L : List PEqualNP.UniformTemplate.Rule) (X : List ℕ),
        (L.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) X).length = X.length + L.length := by
      intro L
      induction L with
      | nil => intro X; simp
      | cons x L ih => intro X; simp only [List.foldl_cons, ih]; simp; omega
    have hpre : ∀ (L : List PEqualNP.UniformTemplate.Rule) (X : List ℕ), ∃ Y,
        L.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) X = X ++ Y := by
      intro L
      induction L with
      | nil => intro X; exact ⟨[], by simp⟩
      | cons x L ih =>
        intro X
        obtain ⟨Y, hY⟩ := ih (X ++ [PEqualNP.UniformTemplate.evalRule n r m prv X x])
        exact ⟨[PEqualNP.UniformTemplate.evalRule n r m prv X x] ++ Y, by simp [List.foldl_cons, hY]⟩
    have hc := hlen A []
    obtain ⟨Y, hY⟩ := hpre B (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) [] ++ [PEqualNP.UniformTemplate.evalRule n r m prv (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) []) rl])
    simp only [PEqualNP.UniformTemplate.round, List.foldl_append, List.foldl_cons]
    rw [hY]
    generalize A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) [] = cur at hc hY ⊢
    simp only [List.length_nil, zero_add] at hc
    refine ⟨?_, ?_⟩
    · simp [PEqualNP.UniformTemplate.getRel, List.getD_eq_getElem?_getD, List.getElem?_append_right, hc]
    · rw [List.append_assoc, ← hc]
      exact List.take_left

  theorem hG (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (j : ℕ) (rl : PEqualNP.UniformTemplate.Rule)
      (h : rules[j]? = some rl) :
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv) (j + 1) =
        PEqualNP.UniformTemplate.evalRule n r m prv ((PEqualNP.UniformTemplate.round n r m rules prv).take j) rl := by
    have hj : j < rules.length := (List.getElem?_eq_some_iff.1 h).1
    have hrl : rules[j] = rl := by
      rw [List.getElem?_eq_getElem hj] at h
      exact Option.some.inj h
    have hsplit : rules = rules.take j ++ rl :: rules.drop (j + 1) := by
      rw [← hrl, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hlen : (rules.take j).length = j := by simp; omega
    obtain ⟨h1, h2⟩ := hstep n r m (rules.take j) (rules.drop (j + 1)) rl prv
    rw [hlen] at h1 h2
    rw [← hsplit] at h1 h2
    rw [h2]
    exact h1

  theorem hH (R : List ℕ) (j i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ j) :
      PEqualNP.UniformTemplate.getRel (R.take j) i = PEqualNP.UniformTemplate.getRel R i := by
    simp [PEqualNP.UniformTemplate.getRel, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i - 1 < j by omega)]

  theorem hiter (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (k : ℕ) :
      ∀ s : List ℕ, PEqualNP.UniformTemplate.iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (PEqualNP.UniformTemplate.iter n r m rules k s) := by
    induction k with
    | zero => intro s; simp [PEqualNP.UniformTemplate.iter]
    | succ k ih => intro s; rw [PEqualNP.UniformTemplate.iter, ih]; rfl

  theorem hdig (n a b : ℕ) (ha : a < n) (hb : b < n) :
      PEqualNP.UniformTemplate.dig n (a + b * n) 1 = a ∧ PEqualNP.UniformTemplate.dig n (a + b * n) 2 = b ∧ a + b * n < n ^ 2 := by
    have hn : 0 < n := by omega
    refine ⟨?_, ?_, ?_⟩
    · unfold PEqualNP.UniformTemplate.dig
      simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · unfold PEqualNP.UniformTemplate.dig
      have e : n ^ (2 - 1) = n := by simp
      rw [e, Nat.add_mul_div_right a b hn, Nat.div_eq_of_lt ha, zero_add]
      exact Nat.mod_eq_of_lt hb
    · have := Nat.mul_le_mul_right n (show b + 1 ≤ n from hb)
      rw [sq]; nlinarith

  theorem hset1 (n a b w : ℕ) (ha : a < n) (hb : b < n) :
      PEqualNP.UniformTemplate.setDig n (a + b * n) 1 w = w + b * n := by
    obtain ⟨h1, -, -⟩ := hdig n a b ha hb
    unfold PEqualNP.UniformTemplate.setDig
    rw [h1]
    simp <;> omega

  theorem hset2 (n a b w : ℕ) (ha : a < n) (hb : b < n) :
      PEqualNP.UniformTemplate.setDig n (a + b * n) 2 w = a + w * n := by
    obtain ⟨-, h2, -⟩ := hdig n a b ha hb
    unfold PEqualNP.UniformTemplate.setDig
    rw [h2]
    simp <;> omega

  theorem hmain (n m k : ℕ) (hn : 1 ≤ n) : ∀ S : ℕ → Bool,
      (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m TT k (TT.map fun _ => 0)) 23) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
      ∀ t : ℕ, t < n ^ 2 →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m TT (k + 1) (TT.map fun _ => 0)) 16) t = true ↔ ∀ u : ℕ, u < PEqualNP.UniformTemplate.dig n t 1 → S u = true) := by
    intro S hS t ht
    rw [hiter]
    generalize PEqualNP.UniformTemplate.iter n 2 m TT k (TT.map fun _ => 0) = s0 at hS ⊢
    obtain ⟨R, hR⟩ : ∃ R, R = PEqualNP.UniformTemplate.round n 2 m TT s0 := ⟨_, rfl⟩
    rw [← hR]
    have hRr : ∀ j rl, TT[j]? = some rl →
        PEqualNP.UniformTemplate.getRel R (j + 1) = PEqualNP.UniformTemplate.evalRule n 2 m s0 (R.take j) rl := by
      intro j rl h
      rw [hR]
      exact hG n 2 m TT s0 j rl h
    have e2 : PEqualNP.UniformTemplate.getRel R 2 = PEqualNP.UniformTemplate.maskOf (n ^ 2) (fun t => decide (PEqualNP.UniformTemplate.dig n t 2 < PEqualNP.UniformTemplate.dig n t 1)) :=
      hRr 1 (PEqualNP.UniformTemplate.Rule.lt 2 1) rfl
    have e6 : PEqualNP.UniformTemplate.getRel R 6 = PEqualNP.UniformTemplate.maskOf (n ^ 2) (fun t => PEqualNP.UniformTemplate.dig n t 1 == PEqualNP.UniformTemplate.dig n t 2) :=
      hRr 5 (PEqualNP.UniformTemplate.Rule.eq 1 2) rfl
    have e7 : PEqualNP.UniformTemplate.getRel R 7 = PEqualNP.UniformTemplate.getRel s0 23 := hRr 6 (PEqualNP.UniformTemplate.Rule.prev 23) rfl
    have e11 : PEqualNP.UniformTemplate.getRel R 11 = PEqualNP.UniformTemplate.getRel (R.take 10) 6 &&& PEqualNP.UniformTemplate.getRel (R.take 10) 7 :=
      hRr 10 (PEqualNP.UniformTemplate.Rule.and 6 7) rfl
    rw [hH R 10 6 (by omega) (by omega), hH R 10 7 (by omega) (by omega)] at e11
    have e12 : PEqualNP.UniformTemplate.getRel R 12 = PEqualNP.UniformTemplate.maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
        Nat.testBit (PEqualNP.UniformTemplate.getRel (R.take 11) 11) (PEqualNP.UniformTemplate.setDig n t 1 v)) :=
      hRr 11 (PEqualNP.UniformTemplate.Rule.ex 1 11) rfl
    rw [hH R 11 11 (by omega) (by omega)] at e12
    have e13 : PEqualNP.UniformTemplate.getRel R 13 = (2 ^ (n ^ 2) - 1) ^^^ PEqualNP.UniformTemplate.getRel (R.take 12) 12 :=
      hRr 12 (PEqualNP.UniformTemplate.Rule.not 12) rfl
    rw [hH R 12 12 (by omega) (by omega)] at e13
    have e14 : PEqualNP.UniformTemplate.getRel R 14 = PEqualNP.UniformTemplate.getRel (R.take 13) 2 &&& PEqualNP.UniformTemplate.getRel (R.take 13) 13 :=
      hRr 13 (PEqualNP.UniformTemplate.Rule.and 2 13) rfl
    rw [hH R 13 2 (by omega) (by omega), hH R 13 13 (by omega) (by omega)] at e14
    have e15 : PEqualNP.UniformTemplate.getRel R 15 = PEqualNP.UniformTemplate.maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
        Nat.testBit (PEqualNP.UniformTemplate.getRel (R.take 14) 14) (PEqualNP.UniformTemplate.setDig n t 2 v)) :=
      hRr 14 (PEqualNP.UniformTemplate.Rule.ex 2 14) rfl
    rw [hH R 14 14 (by omega) (by omega)] at e15
    have e16 : PEqualNP.UniformTemplate.getRel R 16 = (2 ^ (n ^ 2) - 1) ^^^ PEqualNP.UniformTemplate.getRel (R.take 15) 15 :=
      hRr 15 (PEqualNP.UniformTemplate.Rule.not 15) rfl
    rw [hH R 15 15 (by omega) (by omega)] at e16
    have b6 : ∀ a b, a < n → b < n → (Nat.testBit (PEqualNP.UniformTemplate.getRel R 6) (a + b * n) = true ↔ a = b) := by
      intro a b ha hb
      obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
      rw [e6, hmask]
      simp [hlt, h1, h2]
    have b7 : ∀ a b, a < n → b < n → (Nat.testBit (PEqualNP.UniformTemplate.getRel R 7) (a + b * n) = true ↔ S a = true) := by
      intro a b ha hb
      obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
      rw [e7, hS _ hlt, h1]
    have b11 : ∀ a b, a < n → b < n →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel R 11) (a + b * n) = true ↔ a = b ∧ S a = true) := by
      intro a b ha hb
      rw [e11, Nat.testBit_and, Bool.and_eq_true, b6 a b ha hb, b7 a b ha hb]
    have b12 : ∀ a b, a < n → b < n → (Nat.testBit (PEqualNP.UniformTemplate.getRel R 12) (a + b * n) = true ↔ S b = true) := by
      intro a b ha hb
      obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
      have hs1 : ∀ w, PEqualNP.UniformTemplate.setDig n (a + b * n) 1 w = w + b * n := fun w => hset1 n a b w ha hb
      rw [e12, hmask]
      simp only [hlt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range, hs1]
      constructor
      · rintro ⟨v, hv, h⟩
        obtain ⟨h3, h4⟩ := (b11 v b hv hb).1 h
        rw [← h3]; exact h4
      · intro h
        exact ⟨b, hb, (b11 b b hb hb).2 ⟨rfl, h⟩⟩
    have b13 : ∀ a b, a < n → b < n → (Nat.testBit (PEqualNP.UniformTemplate.getRel R 13) (a + b * n) = true ↔ ¬ S b = true) := by
      intro a b ha hb
      obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
      have h12 := b12 a b ha hb
      rw [e13, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      simp only [hlt, decide_true]
      cases hx : Nat.testBit (PEqualNP.UniformTemplate.getRel R 12) (a + b * n) <;> cases hy : S b <;> simp_all
    have b2 : ∀ a b, a < n → b < n → (Nat.testBit (PEqualNP.UniformTemplate.getRel R 2) (a + b * n) = true ↔ b < a) := by
      intro a b ha hb
      obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
      rw [e2, hmask]
      simp [hlt, h1, h2]
    have b14 : ∀ a b, a < n → b < n →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel R 14) (a + b * n) = true ↔ b < a ∧ ¬ S b = true) := by
      intro a b ha hb
      rw [e14, Nat.testBit_and, Bool.and_eq_true, b2 a b ha hb, b13 a b ha hb]
    have b15 : ∀ a b, a < n → b < n →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel R 15) (a + b * n) = true ↔ ∃ v, v < n ∧ v < a ∧ ¬ S v = true) := by
      intro a b ha hb
      obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
      have hs2 : ∀ w, PEqualNP.UniformTemplate.setDig n (a + b * n) 2 w = a + w * n := fun w => hset2 n a b w ha hb
      rw [e15, hmask]
      simp only [hlt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range, hs2]
      constructor
      · rintro ⟨v, hv, h⟩
        exact ⟨v, hv, (b14 a v ha hv).1 h⟩
      · rintro ⟨v, hv, h⟩
        exact ⟨v, hv, (b14 a v ha hv).2 h⟩
    have b16 : ∀ a b, a < n → b < n →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel R 16) (a + b * n) = true ↔ ¬ ∃ v, v < n ∧ v < a ∧ ¬ S v = true) := by
      intro a b ha hb
      obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
      have h15 := b15 a b ha hb
      rw [e16, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      simp only [hlt, decide_true]
      by_cases hex : ∃ v, v < n ∧ v < a ∧ ¬ S v = true
      · have hx := h15.2 hex
        rw [hx]; simp
        obtain ⟨v, hv, hva, hS'⟩ := hex
        exact ⟨v, hv, hva, by simpa using hS'⟩
      · have hx : Nat.testBit (PEqualNP.UniformTemplate.getRel R 15) (a + b * n) = false := by
          cases h : Nat.testBit (PEqualNP.UniformTemplate.getRel R 15) (a + b * n) with
          | false => rfl
          | true => exact absurd (h15.1 h) hex
        rw [hx]; simp
        intro x hx' hxa
        by_contra hc
        exact hex ⟨x, hx', hxa, hc⟩
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, a < n ∧ b < n ∧ t = a + b * n := by
      refine ⟨t % n, t / n, Nat.mod_lt _ (by omega), ?_, ?_⟩
      · apply Nat.div_lt_of_lt_mul
        rw [← sq]; exact ht
      · rw [Nat.mul_comm]; exact (Nat.mod_add_div t n).symm
    obtain ⟨h1, h2, hlt⟩ := hdig n a b ha hb
    rw [b16 a b ha hb, h1]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, by omega, hu, hc⟩
    · rintro h ⟨v, hv, hva, hvS⟩
      exact hvS (h v hva)

end PEqualNP.Outside.L_lib_24821

theorem PEqualNP.Outside.L_lib_24821 : (
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22]
    let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)
    ∀ S : ℕ → Bool,
      (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel s0 23) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
      ∀ t : ℕ, t < n ^ 2 →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 16) t = true ↔ ∀ u : ℕ, u < PEqualNP.UniformTemplate.dig n t 1 → S u = true)
  ) := by
  intro n m k hn
  exact PEqualNP.Outside.L_lib_24821.hmain n m k hn
