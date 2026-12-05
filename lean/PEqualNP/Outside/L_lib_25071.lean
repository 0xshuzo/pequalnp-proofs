import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25071

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (Nat.testBit (maskOf N p) t = true ↔ t < N ∧ p t = true) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with hp
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨by omega, h2⟩
        · have h3 : N = t := by simpa using h
          subst h3
          exact ⟨by omega, hp⟩
      · rintro ⟨h1, h2⟩
        by_cases h : t = N
        · right
          simp [h]
        · left
          exact ⟨by omega, h2⟩
    · rw [ih]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc
        have h3 : t = N := by omega
        subst h3
        exact hp h2

def enc (n x y z : ℕ) : ℕ := x + n * y + n * n * z

theorem enc_lt {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : n * (y + 1) ≤ n * n := Nat.mul_le_mul_left n hy
  have h2 : n * n * (z + 1) ≤ n * n * n := Nat.mul_le_mul_left (n * n) hz
  have h3 : n ^ 3 = n * n * n := by ring
  rw [Nat.mul_add, Nat.mul_one] at h1 h2
  omega

theorem dig1_enc {n x y z : ℕ} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  unfold dig enc
  have h : x + n * y + n * n * z = x + n * (y + n * z) := by ring
  rw [h]
  show (x + n * (y + n * z)) / n ^ 0 % n = x
  rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem dig2_enc {n x y z : ℕ} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  unfold dig enc
  have hn : 0 < n := by omega
  have h : x + n * y + n * n * z = x + n * (y + n * z) := by ring
  rw [h]
  show (x + n * (y + n * z)) / n ^ 1 % n = y
  rw [pow_one, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig3_enc {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  unfold dig enc
  have hn : 0 < n := by omega
  have h1 : n * (y + 1) ≤ n * n := Nat.mul_le_mul_left n hy
  rw [Nat.mul_add, Nat.mul_one] at h1
  have hlt : x + n * y < n * n := by omega
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  show (x + n * y + n * n * z) / n ^ 2 % n = z
  rw [sq, Nat.add_mul_div_left _ _ hnn, Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig1_enc {n x y z : ℕ} (v : ℕ) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig
  rw [dig1_enc hx]
  unfold enc
  show x + n * y + n * n * z - x * n ^ 0 + v * n ^ 0 = v + n * y + n * n * z
  rw [pow_zero, Nat.mul_one, Nat.mul_one]
  omega

theorem setDig2_enc {n x y z : ℕ} (v : ℕ) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig2_enc hx hy]
  unfold enc
  show x + n * y + n * n * z - y * n ^ 1 + v * n ^ 1 = x + n * v + n * n * z
  rw [pow_one, Nat.mul_comm y n, Nat.mul_comm v n]
  omega

theorem setDig3_enc {n x y z : ℕ} (v : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig3_enc hx hy hz]
  unfold enc
  show x + n * y + n * n * z - z * n ^ 2 + v * n ^ 2 = x + n * y + n * n * v
  rw [sq, Nat.mul_comm z (n * n), Nat.mul_comm v (n * n)]
  omega

theorem enc_surj {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    calc t < n ^ 3 := ht
      _ = n * n * n := by ring
  · unfold enc
    have h1 := Nat.mod_add_div t n
    have h2 := Nat.mod_add_div (t / n) n
    calc t = t % n + n * (t / n) := h1.symm
      _ = t % n + n * (t / n % n + n * (t / n / n)) := by rw [h2]
      _ = t % n + n * (t / n % n) + n * n * (t / n / n) := by ring

def Sem (n W : ℕ) (Q : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ x y z, x < n → y < n → z < n → (Nat.testBit W (enc n x y z) = true ↔ Q x y z)

theorem sem_and {n W1 W2 : ℕ} {Q1 Q2 : ℕ → ℕ → ℕ → Prop} (h1 : Sem n W1 Q1) (h2 : Sem n W2 Q2) :
    Sem n (W1 &&& W2) (fun x y z => Q1 x y z ∧ Q2 x y z) := by
  intro x y z hx hy hz
  rw [Nat.testBit_and, Bool.and_eq_true, h1 x y z hx hy hz, h2 x y z hx hy hz]

theorem sem_or {n W1 W2 : ℕ} {Q1 Q2 : ℕ → ℕ → ℕ → Prop} (h1 : Sem n W1 Q1) (h2 : Sem n W2 Q2) :
    Sem n (W1 ||| W2) (fun x y z => Q1 x y z ∨ Q2 x y z) := by
  intro x y z hx hy hz
  rw [Nat.testBit_or, Bool.or_eq_true, h1 x y z hx hy hz, h2 x y z hx hy hz]

theorem sem_not {n W : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (h : Sem n W Q) :
    Sem n ((2 ^ (n ^ 3) - 1) ^^^ W) (fun x y z => ¬ Q x y z) := by
  intro x y z hx hy hz
  have hlt := enc_lt hx hy hz
  have hq := h x y z hx hy hz
  show Nat.testBit ((2 ^ (n ^ 3) - 1) ^^^ W) (enc n x y z) = true ↔ ¬ Q x y z
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ← hq]
  simp [hlt]

theorem sem_mask {n : ℕ} {p : ℕ → Bool} {Q : ℕ → ℕ → ℕ → Prop}
    (h : ∀ x y z, x < n → y < n → z < n → (p (enc n x y z) = true ↔ Q x y z)) :
    Sem n (maskOf (n ^ 3) p) Q := by
  intro x y z hx hy hz
  rw [testBit_maskOf, h x y z hx hy hz]
  exact ⟨fun h' => h'.2, fun h' => ⟨enc_lt hx hy hz, h'⟩⟩

theorem sem_ex1 {n W : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (h : Sem n W Q) :
    Sem n (maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit W (setDig n t 1 v))
      (fun _ y z => ∃ v, v < n ∧ Q v y z) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h'⟩
    rw [setDig1_enc v hx] at h'
    exact ⟨v, hv, (h v y z hv hy hz).1 h'⟩
  · rintro ⟨v, hv, h'⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig1_enc v hx]
    exact (h v y z hv hy hz).2 h'

theorem sem_ex2 {n W : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (h : Sem n W Q) :
    Sem n (maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit W (setDig n t 2 v))
      (fun x _ z => ∃ v, v < n ∧ Q x v z) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h'⟩
    rw [setDig2_enc v hx hy] at h'
    exact ⟨v, hv, (h x v z hx hv hz).1 h'⟩
  · rintro ⟨v, hv, h'⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig2_enc v hx hy]
    exact (h x v z hx hv hz).2 h'

theorem sem_ex3 {n W : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (h : Sem n W Q) :
    Sem n (maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit W (setDig n t 3 v))
      (fun x y _ => ∃ v, v < n ∧ Q x y v) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h'⟩
    rw [setDig3_enc v hx hy hz] at h'
    exact ⟨v, hv, (h x y v hx hy hv).1 h'⟩
  · rintro ⟨v, hv, h'⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig3_enc v hx hy hz]
    exact (h x y v hx hy hv).2 h'

theorem sem_E12 (n m : ℕ) :
    Sem n (maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 2))
      (fun x y _ => adj m x y = true) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [dig1_enc hx, dig2_enc hx hy]

theorem sem_E13 (n m : ℕ) :
    Sem n (maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 3))
      (fun x _ z => adj m x z = true) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [dig1_enc hx, dig3_enc hx hy hz]

theorem sem_eq12 (n : ℕ) :
    Sem n (maskOf (n ^ 3) fun t => dig n t 1 == dig n t 2) (fun x y _ => x = y) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [dig1_enc hx, dig2_enc hx hy, beq_iff_eq]

theorem sem_eq13 (n : ℕ) :
    Sem n (maskOf (n ^ 3) fun t => dig n t 1 == dig n t 3) (fun x _ z => x = z) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [dig1_enc hx, dig3_enc hx hy hz, beq_iff_eq]

theorem sem_lt32 (n : ℕ) :
    Sem n (maskOf (n ^ 3) fun t => decide (dig n t 3 < dig n t 2)) (fun _ y z => z < y) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [dig2_enc hx hy, dig3_enc hx hy hz, decide_eq_true_eq]

theorem sem_lt23 (n : ℕ) :
    Sem n (maskOf (n ^ 3) fun t => decide (dig n t 2 < dig n t 3)) (fun _ y z => y < z) := by
  apply sem_mask
  intro x y z hx hy hz
  simp only [dig2_enc hx hy, dig3_enc hx hy hz, decide_eq_true_eq]

def T : List Rule := [Rule.prev 25, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3, Rule.and 1 5, Rule.ex 1 6, Rule.E 1 2, Rule.not 4, Rule.lt 3 2, Rule.E 1 3, Rule.not 7, Rule.lt 2 3, Rule.and 8 13, Rule.and 9 14, Rule.ex 2 15, Rule.and 10 11, Rule.and 12 17, Rule.and 16 18, Rule.ex 3 19, Rule.and 8 9, Rule.and 20 21, Rule.ex 2 22, Rule.not 23, Rule.or 1 24]

def C (n m : ℕ) (P : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ a b c, c < b ∧ b < a ∧ a < n ∧ adj m x a = true ∧ adj m x b = true ∧ adj m x c = true ∧
    ¬ P a ∧ ¬ P b ∧ ¬ P c

def stage (n m : ℕ) : ℕ → ℕ → Prop
  | 0, _ => False
  | j + 1, x => stage n m j x ∨ ¬ C n m (stage n m j) x

theorem stage_succ (n m j x : ℕ) :
    stage n m (j + 1) x ↔ (stage n m j x ∨ ¬ C n m (stage n m j) x) := Iff.rfl

theorem step_sem {n m : ℕ} {prv cur : List ℕ} {rl : Rule} {rest : List Rule}
    {Qi Q : ℕ → ℕ → ℕ → Prop} (hi : Sem n (evalRule n 3 m prv cur rl) Qi)
    (H : ∀ w, Sem n w Qi →
      Sem n (getRel (List.foldl (fun cur rl => cur ++ [evalRule n 3 m prv cur rl]) (cur ++ [w]) rest) 25) Q) :
    Sem n (getRel (List.foldl (fun cur rl => cur ++ [evalRule n 3 m prv cur rl]) cur (rl :: rest)) 25) Q :=
  H _ hi

theorem round_sem (n m : ℕ) (prv : List ℕ) (P : ℕ → Prop)
    (h : Sem n (getRel prv 25) (fun x _ _ => P x)) :
    Sem n (getRel (round n 3 m T prv) 25) (fun x _ _ => P x ∨ ¬ C n m P x) := by
  unfold PEqualNP.UniformTemplate.round T
  refine step_sem h (fun W1 h1 => ?_)
  simp only [List.nil_append]
  refine step_sem (sem_eq12 n) (fun W2 h2 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h1 h2) (fun W3 h3 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_ex1 h3) (fun W4 h4 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_eq13 n) (fun W5 h5 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h1 h5) (fun W6 h6 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_ex1 h6) (fun W7 h7 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_E12 n m) (fun W8 h8 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_not h4) (fun W9 h9 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_lt32 n) (fun W10 h10 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_E13 n m) (fun W11 h11 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_not h7) (fun W12 h12 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_lt23 n) (fun W13 h13 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h8 h13) (fun W14 h14 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h9 h14) (fun W15 h15 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_ex2 h15) (fun W16 h16 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h10 h11) (fun W17 h17 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h12 h17) (fun W18 h18 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h16 h18) (fun W19 h19 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_ex3 h19) (fun W20 h20 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h8 h9) (fun W21 h21 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_and h20 h21) (fun W22 h22 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_ex2 h22) (fun W23 h23 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_not h23) (fun W24 h24 => ?_)
  simp only [List.nil_append, List.cons_append]
  refine step_sem (sem_or h1 h24) (fun W25 h25 => ?_)
  simp only [List.nil_append, List.cons_append]
  intro x y z hx hy hz
  refine (h25 x y z hx hy hz).trans ?_
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨a, ha, ⟨b, hb, ⟨c, hc, hRc, hxc, hcb⟩, hRb, hba, hxb⟩, hxa, hRa⟩
    exact ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, fun hP => hRa ⟨a, ha, hP, rfl⟩,
      fun hP => hRb ⟨b, hb, hP, rfl⟩, fun hP => hRc ⟨c, hc, hP, rfl⟩⟩
  · rintro ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, hPa, hPb, hPc⟩
    refine ⟨a, ha, ⟨b, by omega, ⟨c, by omega, ?_, hxc, hcb⟩, ?_, hba, hxb⟩, hxa, ?_⟩
    · rintro ⟨w, _, hPw, rfl⟩
      exact hPc hPw
    · rintro ⟨w, _, hPw, rfl⟩
      exact hPb hPw
    · rintro ⟨w, _, hPw, rfl⟩
      exact hPa hPw

theorem iter_sem (n m : ℕ) : ∀ (k : ℕ) (s : List ℕ) (j : ℕ),
    Sem n (getRel s 25) (fun x _ _ => stage n m j x) →
    Sem n (getRel (iter n 3 m T k s) 25) (fun x _ _ => stage n m (j + k) x) := by
  intro k
  induction k with
  | zero =>
    intro s j h
    exact h
  | succ k ih =>
    intro s j h
    have h1 : Sem n (getRel (round n 3 m T s) 25) (fun x _ _ => stage n m (j + 1) x) :=
      round_sem n m s (stage n m j) h
    have h2 := ih (round n 3 m T s) (j + 1) h1
    have e : j + 1 + k = j + (k + 1) := by omega
    rw [e] at h2
    exact h2

theorem stage_sub (n m : ℕ) (S : ℕ → Bool)
    (hS : ∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → adj m v a = true →
      adj m v b = true → adj m v c = true → (S a = true ∨ S b = true ∨ S c = true)) → S v = true) :
    ∀ j x, x < n → stage n m j x → S x = true := by
  intro j
  induction j with
  | zero =>
    intro x _ h
    exact h.elim
  | succ j ih =>
    intro x hx h
    rcases (stage_succ n m j x).1 h with h | h
    · exact ih x hx h
    · apply hS x hx
      intro a b c hcb hba han ha hb hc
      by_contra hcon
      apply h
      refine ⟨a, b, c, hcb, hba, han, ha, hb, hc, ?_, ?_, ?_⟩
      · intro hP
        exact hcon (Or.inl (ih a han hP))
      · intro hP
        exact hcon (Or.inr (Or.inl (ih b (by omega) hP)))
      · intro hP
        exact hcon (Or.inr (Or.inr (ih c (by omega) hP)))

theorem stage_mono {n m x : ℕ} {j k : ℕ} (hjk : j ≤ k) (h : stage n m j x) : stage n m k x := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact (stage_succ n m _ x).2 (Or.inl ih)

def Stable (n m j : ℕ) : Prop := ∀ x, x < n → stage n m (j + 1) x → stage n m j x

theorem C_congr {n m : ℕ} {P P' : ℕ → Prop} (h : ∀ a, a < n → (P' a → P a)) (x : ℕ) :
    C n m P x → C n m P' x := by
  rintro ⟨a, b, c, hcb, hba, han, ha, hb, hc, hPa, hPb, hPc⟩
  exact ⟨a, b, c, hcb, hba, han, ha, hb, hc, fun h' => hPa (h a han h'),
    fun h' => hPb (h b (by omega) h'), fun h' => hPc (h c (by omega) h')⟩

theorem stable_succ {n m j : ℕ} (h : Stable n m j) : Stable n m (j + 1) := by
  intro x hx hst
  rcases (stage_succ n m (j + 1) x).1 hst with hst | hst
  · exact hst
  · apply (stage_succ n m j x).2
    right
    intro hC
    exact hst (C_congr (fun a ha h1 => h a ha h1) x hC)

theorem not_stable_ex {n m j : ℕ} (hns : ¬ Stable n m j) :
    ∃ x, x < n ∧ stage n m (j + 1) x ∧ ¬ stage n m j x := by
  by_contra hcon
  apply hns
  intro x hx h1
  by_contra h3
  exact hcon ⟨x, hx, h1, h3⟩

open Classical in
theorem not_stable_card (n m : ℕ) : ∀ j, ¬ Stable n m j →
    j + 1 ≤ ((Finset.range n).filter (fun x => stage n m (j + 1) x)).card := by
  intro j
  induction j with
  | zero =>
    intro hns
    obtain ⟨x, hx, h1, _⟩ := not_stable_ex hns
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h1⟩⟩
  | succ j ih =>
    intro hns
    have hj : ¬ Stable n m j := fun hs => hns (stable_succ hs)
    have h1 := ih hj
    obtain ⟨x, hx, h2, h3⟩ := not_stable_ex hns
    have hlt : ((Finset.range n).filter (fun x => stage n m (j + 1) x)).card <
        ((Finset.range n).filter (fun x => stage n m (j + 1 + 1) x)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h2⟩,
          fun hmem => h3 (Finset.mem_filter.mp hmem).2⟩
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, (stage_succ n m (j + 1) w).2 (Or.inl hw.2)⟩
    omega

open Classical in
theorem stable_n (n m : ℕ) : Stable n m n := by
  by_contra hns
  have h1 := not_stable_card n m n hns
  have h2 : ((Finset.range n).filter (fun x => stage n m (n + 1) x)).card ≤ n := by
    calc ((Finset.range n).filter (fun x => stage n m (n + 1) x)).card
        ≤ (Finset.range n).card := Finset.card_filter_le _ _
      _ = n := Finset.card_range n
  omega

theorem main (n m k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) (t : ℕ) (ht : t < n ^ 3) :
    (Nat.testBit (getRel (iter n 3 m T k (T.map fun _ => 0)) 25) t = true ↔
      ∀ S : ℕ → Bool,
      (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → adj m v a = true →
        adj m v b = true → adj m v c = true → (S a = true ∨ S b = true ∨ S c = true)) →
        S v = true) → S (dig n t 1) = true) := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_surj hn ht
  rw [dig1_enc hx]
  have h0 : Sem n (getRel (T.map fun _ => 0) 25) (fun x _ _ => stage n m 0 x) := by
    intro x y z _ _ _
    have e : getRel (T.map fun _ => 0) 25 = 0 := rfl
    rw [e, Nat.zero_testBit]
    exact ⟨fun h => Bool.noConfusion h, fun h => False.elim h⟩
  have hs : Nat.testBit (getRel (iter n 3 m T k (T.map fun _ => 0)) 25) (enc n x y z) = true ↔
      stage n m (0 + k) x := iter_sem n m k _ 0 h0 x y z hx hy hz
  rw [hs]
  constructor
  · intro h S hS
    exact stage_sub n m S hS _ x hx h
  · intro h
    have hst := stable_n n m
    classical
    have h1 := h (fun v => decide (stage n m n v)) (by
      intro v hv hall
      simp only [decide_eq_true_eq] at hall ⊢
      apply hst v hv
      apply (stage_succ n m n v).2
      right
      rintro ⟨a, b, c, hcb, hba, han, ha, hb, hc, hPa, hPb, hPc⟩
      rcases hall a b c hcb hba han ha hb hc with h' | h' | h'
      · exact hPa h'
      · exact hPb h'
      · exact hPc h')
    simp only [decide_eq_true_eq] at h1
    exact stage_mono (by omega) h1

end PEqualNP.Outside.L_lib_25071

theorem PEqualNP.Outside.L_lib_25071 : (
  ∀ n m k : ℕ, 1 ≤ n → n ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let rem : ℕ → Prop := fun x => ∀ S : ℕ → Bool,
      (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v c = true →
        (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) t = true ↔
        rem (PEqualNP.UniformTemplate.dig n t 1))
  ) := by
  intro n m k hn hk T s rem t ht
  exact PEqualNP.Outside.L_lib_25071.main n m k hn hk t ht
