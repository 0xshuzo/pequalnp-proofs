
import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25333

  def TT : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30]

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

  open PEqualNP.UniformTemplate

  theorem d3 (n a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) :
      dig n (a + b * n + c * n ^ 2) 1 = a ∧ dig n (a + b * n + c * n ^ 2) 2 = b ∧
      dig n (a + b * n + c * n ^ 2) 3 = c ∧ a + b * n + c * n ^ 2 < n ^ 3 := by
    have hn : 0 < n := by omega
    have e : a + b * n + c * n ^ 2 = a + (b + c * n) * n := by ring
    have hab : a + b * n < n ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dig
      simp [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · unfold dig
      have e2 : n ^ (2 - 1) = n := by simp
      rw [e2, e, Nat.add_mul_div_right a (b + c * n) hn, Nat.div_eq_of_lt ha, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    · unfold dig
      have e3 : n ^ (3 - 1) = n ^ 2 := by norm_num
      rw [e3, Nat.add_mul_div_right _ _ (pow_pos hn 2), Nat.div_eq_of_lt hab, zero_add,
        Nat.mod_eq_of_lt hc]
    · have h2 : (c + 1) * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hc
      have e3 : n ^ 3 = n * n ^ 2 := by ring
      rw [e3]; nlinarith

  theorem s3 (n a b c w : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) :
      setDig n (a + b * n + c * n ^ 2) 1 w = w + b * n + c * n ^ 2 ∧
      setDig n (a + b * n + c * n ^ 2) 2 w = a + w * n + c * n ^ 2 ∧
      setDig n (a + b * n + c * n ^ 2) 3 w = a + b * n + w * n ^ 2 := by
    obtain ⟨h1, h2, h3, -⟩ := d3 n a b c ha hb hc
    refine ⟨?_, ?_, ?_⟩
    · unfold setDig; rw [h1]; norm_num <;> omega
    · unfold setDig; rw [h2]; norm_num <;> omega
    · unfold setDig; rw [h3]; norm_num <;> omega

  theorem gleaf (n Y : ℕ) (p : ℕ → Bool) (Q : ℕ → ℕ → ℕ → Prop)
      (hY : Y = maskOf (n ^ 3) p)
      (hp : ∀ a b c, a < n → b < n → c < n → (p (a + b * n + c * n ^ 2) = true ↔ Q a b c)) :
      ∀ a b c, a < n → b < n → c < n → (Nat.testBit Y (a + b * n + c * n ^ 2) = true ↔ Q a b c) := by
    intro a b c ha hb hc
    obtain ⟨-, -, -, hlt⟩ := d3 n a b c ha hb hc
    rw [hY, hmask]
    simp only [hlt, decide_true, Bool.true_and]
    exact hp a b c ha hb hc

  theorem gnot (n X Y : ℕ) (Q : ℕ → ℕ → ℕ → Prop)
      (hY : Y = (2 ^ (n ^ 3) - 1) ^^^ X)
      (hX : ∀ a b c, a < n → b < n → c < n → (Nat.testBit X (a + b * n + c * n ^ 2) = true ↔ Q a b c)) :
      ∀ a b c, a < n → b < n → c < n → (Nat.testBit Y (a + b * n + c * n ^ 2) = true ↔ ¬ Q a b c) := by
    intro a b c ha hb hc
    obtain ⟨-, -, -, hlt⟩ := d3 n a b c ha hb hc
    have h := hX a b c ha hb hc
    rw [hY, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp only [hlt, decide_true]
    cases hx : Nat.testBit X (a + b * n + c * n ^ 2) <;> simp_all

  theorem gand (n X1 X2 Y : ℕ) (Q1 Q2 : ℕ → ℕ → ℕ → Prop)
      (hY : Y = X1 &&& X2)
      (h1 : ∀ a b c, a < n → b < n → c < n → (Nat.testBit X1 (a + b * n + c * n ^ 2) = true ↔ Q1 a b c))
      (h2 : ∀ a b c, a < n → b < n → c < n → (Nat.testBit X2 (a + b * n + c * n ^ 2) = true ↔ Q2 a b c)) :
      ∀ a b c, a < n → b < n → c < n → (Nat.testBit Y (a + b * n + c * n ^ 2) = true ↔ Q1 a b c ∧ Q2 a b c) := by
    intro a b c ha hb hc
    rw [hY, Nat.testBit_and, Bool.and_eq_true, h1 a b c ha hb hc, h2 a b c ha hb hc]

  theorem gex3 (n X Y : ℕ) (Q : ℕ → ℕ → ℕ → Prop)
      (hY : Y = maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit X (setDig n t 3 v)))
      (hX : ∀ a b c, a < n → b < n → c < n → (Nat.testBit X (a + b * n + c * n ^ 2) = true ↔ Q a b c)) :
      ∀ a b c, a < n → b < n → c < n →
        (Nat.testBit Y (a + b * n + c * n ^ 2) = true ↔ ∃ w, w < n ∧ Q a b w) := by
    intro a b c ha hb hc
    obtain ⟨-, -, -, hlt⟩ := d3 n a b c ha hb hc
    have hs : ∀ w, setDig n (a + b * n + c * n ^ 2) 3 w = a + b * n + w * n ^ 2 :=
      fun w => (s3 n a b c w ha hb hc).2.2
    rw [hY, hmask]
    simp only [hlt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range, hs]
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, (hX a b v ha hb hv).1 h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, (hX a b v ha hb hv).2 h⟩

  theorem gex1 (n X Y : ℕ) (Q : ℕ → ℕ → ℕ → Prop)
      (hY : Y = maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit X (setDig n t 1 v)))
      (hX : ∀ a b c, a < n → b < n → c < n → (Nat.testBit X (a + b * n + c * n ^ 2) = true ↔ Q a b c)) :
      ∀ a b c, a < n → b < n → c < n →
        (Nat.testBit Y (a + b * n + c * n ^ 2) = true ↔ ∃ w, w < n ∧ Q w b c) := by
    intro a b c ha hb hc
    obtain ⟨-, -, -, hlt⟩ := d3 n a b c ha hb hc
    have hs : ∀ w, setDig n (a + b * n + c * n ^ 2) 1 w = w + b * n + c * n ^ 2 :=
      fun w => (s3 n a b c w ha hb hc).1
    rw [hY, hmask]
    simp only [hlt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range, hs]
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, (hX v b c hv hb hc).1 h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, (hX v b c hv hb hc).2 h⟩


  theorem hmain3 (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
      ∀ t : ℕ, t < n ^ 3 →
        (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 31) t = true ↔
          (∀ u v : ℕ, u < n → v < n → u ≠ dig n t 2 → v ≠ dig n t 2 →
            adj m (dig n t 2) u = false → adj m (dig n t 2) v = false → adj m u v = false)) := by
    intro t ht
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hiter]
    generalize iter n 3 m TT k' (TT.map fun _ => 0) = s0
    obtain ⟨R, hR⟩ : ∃ R, R = round n 3 m TT s0 := ⟨_, rfl⟩
    rw [← hR]
    have hRr : ∀ i j rl, i = j + 1 → TT[j]? = some rl →
        getRel R i = evalRule n 3 m s0 (R.take j) rl := by
      intro i j rl hij h
      subst hij
      rw [hR]
      exact hG n 3 m TT s0 j rl h
    have e8 := hRr 8 7 (Rule.E 1 3) rfl rfl
    have e11 := hRr 11 10 (Rule.E 2 3) rfl rfl
    have e18 := hRr 18 17 (Rule.eq 2 1) rfl rfl
    have e19 := hRr 19 18 (Rule.not 18) rfl rfl
    have e20 := hRr 20 19 (Rule.E 2 1) rfl rfl
    have e21 := hRr 21 20 (Rule.not 20) rfl rfl
    have e22 := hRr 22 21 (Rule.and 19 21) rfl rfl
    have e23 := hRr 23 22 (Rule.eq 2 3) rfl rfl
    have e24 := hRr 24 23 (Rule.not 23) rfl rfl
    have e25 := hRr 25 24 (Rule.not 11) rfl rfl
    have e26 := hRr 26 25 (Rule.and 24 25) rfl rfl
    have e27 := hRr 27 26 (Rule.and 22 26) rfl rfl
    have e28 := hRr 28 27 (Rule.and 8 27) rfl rfl
    have e29 := hRr 29 28 (Rule.ex 3 28) rfl rfl
    have e30 := hRr 30 29 (Rule.ex 1 29) rfl rfl
    have e31 := hRr 31 30 (Rule.not 30) rfl rfl
    simp only [evalRule] at e8 e11 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31
    rw [hH R 18 18 (by omega) (by omega)] at e19
    rw [hH R 20 20 (by omega) (by omega)] at e21
    rw [hH R 21 19 (by omega) (by omega), hH R 21 21 (by omega) (by omega)] at e22
    rw [hH R 23 23 (by omega) (by omega)] at e24
    rw [hH R 24 11 (by omega) (by omega)] at e25
    rw [hH R 25 24 (by omega) (by omega), hH R 25 25 (by omega) (by omega)] at e26
    rw [hH R 26 22 (by omega) (by omega), hH R 26 26 (by omega) (by omega)] at e27
    rw [hH R 27 8 (by omega) (by omega), hH R 27 27 (by omega) (by omega)] at e28
    rw [hH R 28 28 (by omega) (by omega)] at e29
    rw [hH R 29 29 (by omega) (by omega)] at e30
    rw [hH R 30 30 (by omega) (by omega)] at e31
    have b8 := gleaf n _ _ (fun a b c => adj m a c = true) e8
      (by intro a b c ha hb hc; obtain ⟨h1, h2, h3, -⟩ := d3 n a b c ha hb hc; simp [h1, h2, h3])
    have b11 := gleaf n _ _ (fun a b c => adj m b c = true) e11
      (by intro a b c ha hb hc; obtain ⟨h1, h2, h3, -⟩ := d3 n a b c ha hb hc; simp [h1, h2, h3])
    have b18 := gleaf n _ _ (fun a b c => b = a) e18
      (by intro a b c ha hb hc; obtain ⟨h1, h2, h3, -⟩ := d3 n a b c ha hb hc; simp [h1, h2, h3])
    have b20 := gleaf n _ _ (fun a b c => adj m b a = true) e20
      (by intro a b c ha hb hc; obtain ⟨h1, h2, h3, -⟩ := d3 n a b c ha hb hc; simp [h1, h2, h3])
    have b23 := gleaf n _ _ (fun a b c => b = c) e23
      (by intro a b c ha hb hc; obtain ⟨h1, h2, h3, -⟩ := d3 n a b c ha hb hc; simp [h1, h2, h3])
    have b19 := gnot n _ _ (fun a b c => b = a) e19 b18
    have b21 := gnot n _ _ (fun a b c => adj m b a = true) e21 b20
    have b24 := gnot n _ _ (fun a b c => b = c) e24 b23
    have b25 := gnot n _ _ (fun a b c => adj m b c = true) e25 b11
    have b22 := gand n _ _ _ (fun a b c => ¬ b = a) (fun a b c => ¬ adj m b a = true) e22 b19 b21
    have b26 := gand n _ _ _ (fun a b c => ¬ b = c) (fun a b c => ¬ adj m b c = true) e26 b24 b25
    have b27 := gand n _ _ _ (fun a b c => ¬ b = a ∧ ¬ adj m b a = true)
      (fun a b c => ¬ b = c ∧ ¬ adj m b c = true) e27 b22 b26
    have b28 := gand n _ _ _ (fun a b c => adj m a c = true)
      (fun a b c => (¬ b = a ∧ ¬ adj m b a = true) ∧ (¬ b = c ∧ ¬ adj m b c = true)) e28 b8 b27
    have b29 := gex3 n _ _ (fun a b c => adj m a c = true ∧
      ((¬ b = a ∧ ¬ adj m b a = true) ∧ (¬ b = c ∧ ¬ adj m b c = true))) e29 b28
    have b30 := gex1 n _ _ (fun a b c => ∃ w, w < n ∧ (adj m a w = true ∧
      ((¬ b = a ∧ ¬ adj m b a = true) ∧ (¬ b = w ∧ ¬ adj m b w = true)))) e30 b29
    have b31 := gnot n _ _ (fun a b c => ∃ v, v < n ∧ ∃ w, w < n ∧ (adj m v w = true ∧
      ((¬ b = v ∧ ¬ adj m b v = true) ∧ (¬ b = w ∧ ¬ adj m b w = true)))) e31 b30
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = a + b * n + c * n ^ 2 := by
      have hn2 : n ^ 3 = n * n ^ 2 := by ring
      have hq : t / n < n ^ 2 := Nat.div_lt_of_lt_mul (by rw [← hn2]; exact ht)
      have hq2 : t / n / n < n := Nat.div_lt_of_lt_mul (by rw [← sq]; exact hq)
      refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), hq2, ?_⟩
      have h1 := Nat.mod_add_div t n
      have h2 := Nat.mod_add_div (t / n) n
      have h3 : t = t % n + n * (t / n % n + n * (t / n / n)) := by rw [h2]; omega
      calc t = t % n + n * (t / n % n + n * (t / n / n)) := h3
        _ = t % n + t / n % n * n + t / n / n * n ^ 2 := by ring
    obtain ⟨h1, h2, h3, -⟩ := d3 n a b c ha hb hc
    rw [b31 a b c ha hb hc, h2]
    constructor
    · intro h u v hu hv hub hvb h1' h2'
      by_contra h3'
      apply h
      refine ⟨u, hu, v, hv, by simpa using h3', ⟨fun e => hub e.symm, by simp [h1']⟩,
        fun e => hvb e.symm, by simp [h2']⟩
    · rintro h ⟨v, hv, w, hw, h1', ⟨h2', h3'⟩, ⟨h4', h5'⟩⟩
      have := h v w hv hw (fun e => h2' e.symm) (fun e => h4' e.symm) (by simpa using h3')
        (by simpa using h5')
      simp [this] at h1'

end PEqualNP.Outside.L_lib_25333

theorem PEqualNP.Outside.L_lib_25333 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
      PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 31) t = true ↔ P (PEqualNP.UniformTemplate.dig n t 2))
  ) := by
  intro n m k hn hk T s P t ht
  exact PEqualNP.Outside.L_lib_25333.hmain3 n m k hn hk t ht
