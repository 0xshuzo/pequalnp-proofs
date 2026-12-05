import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25300

open PEqualNP.UniformTemplate

lemma maskOf_bit (p : ℕ → Bool) (N t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have h : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [h]
    by_cases ht : t = N
    · subst ht
      cases hp : p t
      · simp [ih, hp]
      · simp [ih, hp, Nat.testBit_or, Nat.one_shiftLeft]
    · have h1 : (t ≤ N) = (t < N) := propext (by omega)
      have h2 : Nat.testBit (1 <<< N) t = false := by
        rw [Nat.one_shiftLeft]
        exact Nat.testBit_two_pow_of_ne (Ne.symm ht)
      cases hp : p N
      · simp [ih, Nat.lt_succ_iff, h1]
      · simp [ih, h2, Nat.testBit_or, Nat.lt_succ_iff, h1]

def refsOk (i : ℕ) : Rule → Bool
  | .and a b => decide (1 ≤ a ∧ a ≤ i ∧ 1 ≤ b ∧ b ≤ i)
  | .or a b => decide (1 ≤ a ∧ a ≤ i ∧ 1 ≤ b ∧ b ≤ i)
  | .ex _ b => decide (1 ≤ b ∧ b ≤ i)
  | .not b => decide (1 ≤ b ∧ b ≤ i)
  | _ => true

lemma fold_ext (n r m : ℕ) (prv : List ℕ) (l : List Rule) :
    ∀ cur : List ℕ, ∃ e : List ℕ,
      l.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur = cur ++ e ∧ e.length = l.length := by
  induction l with
  | nil => intro cur; exact ⟨[], by simp, rfl⟩
  | cons a l ih =>
    intro cur
    obtain ⟨e, he, hl⟩ := ih (cur ++ [evalRule n r m prv cur a])
    refine ⟨evalRule n r m prv cur a :: e, ?_, by simp [hl]⟩
    rw [List.foldl_cons, he]
    simp

lemma key (n r m : ℕ) (prv : List ℕ) (T : List Rule) (i : ℕ) (rl : Rule)
    (h : T[i]? = some rl) (hok : refsOk i rl = true) :
    getRel (PEqualNP.UniformTemplate.round n r m T prv) (i+1) = evalRule n r m prv (PEqualNP.UniformTemplate.round n r m T prv) rl := by
  obtain ⟨hi, hrl⟩ := List.getElem?_eq_some_iff.mp h
  have hT : T = T.take i ++ rl :: T.drop (i+1) := by
    rw [← hrl, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  obtain ⟨c, hc, hcl⟩ := fold_ext n r m prv (T.take i) []
  rw [List.nil_append] at hc
  have hclen : c.length = i := by
    rw [hcl, List.length_take]; omega
  obtain ⟨e, he, _⟩ := fold_ext n r m prv (T.drop (i+1)) (c ++ [evalRule n r m prv c rl])
  have hR : PEqualNP.UniformTemplate.round n r m T prv = c ++ (evalRule n r m prv c rl :: e) := by
    unfold PEqualNP.UniformTemplate.round
    conv_lhs => rw [hT]
    rw [List.foldl_append, List.foldl_cons, hc, he]
    simp
  have hget : ∀ a, 1 ≤ a → a ≤ i → getRel (PEqualNP.UniformTemplate.round n r m T prv) a = getRel c a := by
    intro a h1 h2
    rw [hR]
    unfold getRel
    rw [List.getD_append _ _ _ _ (by omega)]
  have h0 : getRel (PEqualNP.UniformTemplate.round n r m T prv) (i+1) = evalRule n r m prv c rl := by
    rw [hR]
    unfold getRel
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hclen]
  rw [h0]
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | prev a => rfl
  | and a b =>
    simp only [refsOk, decide_eq_true_eq] at hok
    simp only [evalRule]
    rw [hget a hok.1 hok.2.1, hget b hok.2.2.1 hok.2.2.2]
  | or a b =>
    simp only [refsOk, decide_eq_true_eq] at hok
    simp only [evalRule]
    rw [hget a hok.1 hok.2.1, hget b hok.2.2.1 hok.2.2.2]
  | not a =>
    simp only [refsOk, decide_eq_true_eq] at hok
    simp only [evalRule]
    rw [hget a hok.1 hok.2]
  | ex v a =>
    simp only [refsOk, decide_eq_true_eq] at hok
    simp only [evalRule]
    rw [hget a hok.1 hok.2]

def code (n x y z : ℕ) : ℕ := x + n * (y + n * z)

lemma code_lt (n x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) : code n x y z < n^3 := by
  have h1 : y + n * z + 1 ≤ n * n := by
    have : n * (z+1) ≤ n * n := Nat.mul_le_mul_left n hz
    rw [Nat.mul_add] at this
    omega
  have h2 : n * (y + n * z + 1) ≤ n * (n * n) := Nat.mul_le_mul_left n h1
  have h3 : n^3 = n * (n * n) := by ring
  rw [Nat.mul_add] at h2
  unfold code
  omega

lemma dig1 (n x y z : ℕ) (hx : x < n) : dig n (code n x y z) 1 = x := by
  unfold dig code
  simp [Nat.mod_eq_of_lt hx]

lemma code_div (n x y z : ℕ) (hx : x < n) : code n x y z / n = y + n * z := by
  unfold code
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hx, Nat.zero_add]

lemma dig2 (n x y z : ℕ) (hx : x < n) (hy : y < n) : dig n (code n x y z) 2 = y := by
  unfold dig
  rw [show 2 - 1 = 1 from rfl, pow_one, code_div n x y z hx, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hy]

lemma dig3 (n x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) : dig n (code n x y z) 3 = z := by
  unfold dig
  rw [show 3 - 1 = 2 from rfl, pow_two, ← Nat.div_div_eq_div_mul, code_div n x y z hx,
    Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hy, Nat.zero_add,
    Nat.mod_eq_of_lt hz]

lemma set1 (n x y z v : ℕ) (hx : x < n) : setDig n (code n x y z) 1 v = code n v y z := by
  unfold setDig
  rw [dig1 n x y z hx]
  unfold code
  simp only [Nat.sub_self, pow_zero, Nat.mul_one]
  omega

lemma set2 (n x y z v : ℕ) (hx : x < n) (hy : y < n) :
    setDig n (code n x y z) 2 v = code n x v z := by
  unfold setDig
  rw [dig2 n x y z hx hy, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : code n x y z = (x + n * (n * z)) + y * n := by unfold code; ring
  have h2 : code n x v z = (x + n * (n * z)) + v * n := by unfold code; ring
  rw [h1, h2, Nat.add_sub_cancel]

lemma set3 (n x y z v : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (code n x y z) 3 v = code n x y v := by
  unfold setDig
  rw [dig3 n x y z hx hy hz, show 3 - 1 = 2 from rfl]
  have h1 : code n x y z = (x + n * y) + z * n^2 := by unfold code; ring
  have h2 : code n x y v = (x + n * y) + v * n^2 := by unfold code; ring
  rw [h1, h2, Nat.add_sub_cancel]

lemma code_surj (n t : ℕ) (ht : t < n^3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = code n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    have : n^3 = n * n * n := by ring
    omega
  · unfold code
    rw [Nat.mod_add_div (t / n) n, Nat.mod_add_div t n]

def V (n : ℕ) (S : List ℕ) (i x y z : ℕ) : Prop := (getRel S i).testBit (code n x y z) = true

lemma vE {n m : ℕ} {prv S : List ℕ} {j a b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.E a b)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ adj m (dig n (code n x y z) a) (dig n (code n x y z) b) = true := by
  unfold V
  rw [h]
  simp [evalRule, maskOf_bit, code_lt n x y z hx hy hz]

lemma veq {n m : ℕ} {prv S : List ℕ} {j a b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.eq a b)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ dig n (code n x y z) a = dig n (code n x y z) b := by
  unfold V
  rw [h]
  simp [evalRule, maskOf_bit, code_lt n x y z hx hy hz]

lemma vlt {n m : ℕ} {prv S : List ℕ} {j a b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.lt a b)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ dig n (code n x y z) a < dig n (code n x y z) b := by
  unfold V
  rw [h]
  simp [evalRule, maskOf_bit, code_lt n x y z hx hy hz]

lemma vand {n m : ℕ} {prv S : List ℕ} {j a b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.and a b)) :
    V n S j x y z ↔ V n S a x y z ∧ V n S b x y z := by
  unfold V
  rw [h]
  simp [evalRule, Nat.testBit_and]

lemma vor {n m : ℕ} {prv S : List ℕ} {j a b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.or a b)) :
    V n S j x y z ↔ V n S a x y z ∨ V n S b x y z := by
  unfold V
  rw [h]
  simp [evalRule, Nat.testBit_or]

lemma vnot {n m : ℕ} {prv S : List ℕ} {j a x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.not a)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ ¬ V n S a x y z := by
  unfold V
  rw [h]
  simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    code_lt n x y z hx hy hz, decide_true]
  cases (getRel S a).testBit (code n x y z) <;> simp

lemma vprev {n m : ℕ} {prv S : List ℕ} {j a x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.prev a)) :
    V n S j x y z ↔ V n prv a x y z := by
  unfold V
  rw [h]
  simp [evalRule]

lemma vex {n m : ℕ} {prv S : List ℕ} {j a b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.ex a b)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ ∃ v, v < n ∧ (getRel S b).testBit (setDig n (code n x y z) a v) = true := by
  unfold V
  rw [h]
  simp [evalRule, maskOf_bit, code_lt n x y z hx hy hz, List.any_eq_true]

lemma vex1 {n m : ℕ} {prv S : List ℕ} {j b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.ex 1 b)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ ∃ v, v < n ∧ V n S b v y z := by
  rw [vex h hx hy hz]
  unfold V
  simp only [set1 n x y z _ hx]

lemma vex2 {n m : ℕ} {prv S : List ℕ} {j b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.ex 2 b)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ ∃ v, v < n ∧ V n S b x v z := by
  rw [vex h hx hy hz]
  unfold V
  simp only [set2 n x y z _ hx hy]

lemma vex3 {n m : ℕ} {prv S : List ℕ} {j b x y z : ℕ}
    (h : getRel S j = evalRule n 3 m prv S (.ex 3 b)) (hx : x < n) (hy : y < n) (hz : z < n) :
    V n S j x y z ↔ ∃ v, v < n ∧ V n S b x y v := by
  rw [vex h hx hy hz]
  unfold V
  simp only [set3 n x y z _ hx hy hz]

lemma adj_comm' (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

def TT : List Rule := [.eq 1 2, .not 1, .E 1 2, .not 3, .and 2 4, .eq 1 3, .not 6, .E 1 3, .not 8, .and 7 9,
  .E 2 3, .and 5 10, .and 11 12, .ex 3 13, .ex 2 14, .not 15, .lt 2 1, .eq 2 1, .not 18, .E 2 1,
  .not 20, .and 19 21, .eq 2 3, .not 23, .not 11, .and 24 25, .and 22 26, .and 8 27, .ex 3 28, .ex 1 29,
  .not 30, .and 17 31, .ex 2 32, .not 33, .and 16 34, .and 3 35, .ex 1 36, .lt 1 2, .and 16 38, .ex 1 39,
  .not 40, .and 31 41, .and 20 42, .ex 2 43, .and 8 35, .ex 1 45, .and 3 44, .and 37 47, .and 11 46, .and 37 49,
  .prev 62, .prev 59, .and 23 51, .ex 2 53, .and 23 52, .ex 2 55, .and 50 54, .ex 3 57, .or 48 58, .and 50 56,
  .ex 3 60, .or 1 61, .and 1 59, .not 63]

def PP (n m x : ℕ) : Prop := ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    adj m x u = false → adj m x v = false → adj m u v = false

def LL (n m a : ℕ) : Prop := PP n m a ∧ ∀ u : ℕ, u < a → ¬ PP n m u

def NN (n m x : ℕ) : Prop := ∃ a : ℕ, a < n ∧ PP n m a ∧ (∀ u : ℕ, u < a → ¬ PP n m u) ∧ adj m a x = true

def RR (n m u v : ℕ) : Prop := u < n ∧ v < n ∧ adj m u v = true ∧ NN n m u ∧ NN n m v

lemma PP_iff (n m x : ℕ) : PP n m x ↔ ¬ ∃ u, u < n ∧ ∃ v, v < n ∧
    (adj m u v = true ∧ ((¬ x = u ∧ ¬ adj m x u = true) ∧ (¬ x = v ∧ ¬ adj m x v = true))) := by
  constructor
  · rintro h ⟨u, hu, v, hv, huv, ⟨h1, h2⟩, h3, h4⟩
    have := h u v hu hv (Ne.symm h1) (Ne.symm h3) (by simpa using h2) (by simpa using h4)
    rw [this] at huv
    exact Bool.false_ne_true huv
  · intro h u v hu hv h1 h2 h3 h4
    by_contra hc
    exact h ⟨u, hu, v, hv, by simpa using hc, ⟨Ne.symm h1, by simp [h3]⟩, Ne.symm h2, by simp [h4]⟩

set_option maxHeartbeats 1000000 in
lemma step (n m : ℕ) (prv : List ℕ) (x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    (V n (PEqualNP.UniformTemplate.round n 3 m TT prv) 59 x y z ↔
      RR n m x y ∨ ∃ w, w < n ∧ RR n m y w ∧ V n prv 62 x w w) ∧
    (V n (PEqualNP.UniformTemplate.round n 3 m TT prv) 62 x y z ↔
      x = y ∨ ∃ w, w < n ∧ RR n m y w ∧ V n prv 59 x w w) := by
  generalize hS : PEqualNP.UniformTemplate.round n 3 m TT prv = S
  have k : ∀ (i : ℕ) (rl : Rule), TT[i]? = some rl → refsOk i rl = true →
      getRel S (i+1) = evalRule n 3 m prv S rl := by
    intro i rl h1 h2
    rw [← hS]
    exact key n 3 m prv TT i rl h1 h2
  have r1 : getRel S 1 = evalRule n 3 m prv S (.eq 1 2) := k 0 _ rfl rfl
  have r2 : getRel S 2 = evalRule n 3 m prv S (.not 1) := k 1 _ rfl rfl
  have r3 : getRel S 3 = evalRule n 3 m prv S (.E 1 2) := k 2 _ rfl rfl
  have r4 : getRel S 4 = evalRule n 3 m prv S (.not 3) := k 3 _ rfl rfl
  have r5 : getRel S 5 = evalRule n 3 m prv S (.and 2 4) := k 4 _ rfl rfl
  have r6 : getRel S 6 = evalRule n 3 m prv S (.eq 1 3) := k 5 _ rfl rfl
  have r7 : getRel S 7 = evalRule n 3 m prv S (.not 6) := k 6 _ rfl rfl
  have r8 : getRel S 8 = evalRule n 3 m prv S (.E 1 3) := k 7 _ rfl rfl
  have r9 : getRel S 9 = evalRule n 3 m prv S (.not 8) := k 8 _ rfl rfl
  have r10 : getRel S 10 = evalRule n 3 m prv S (.and 7 9) := k 9 _ rfl rfl
  have r11 : getRel S 11 = evalRule n 3 m prv S (.E 2 3) := k 10 _ rfl rfl
  have r12 : getRel S 12 = evalRule n 3 m prv S (.and 5 10) := k 11 _ rfl rfl
  have r13 : getRel S 13 = evalRule n 3 m prv S (.and 11 12) := k 12 _ rfl rfl
  have r14 : getRel S 14 = evalRule n 3 m prv S (.ex 3 13) := k 13 _ rfl rfl
  have r15 : getRel S 15 = evalRule n 3 m prv S (.ex 2 14) := k 14 _ rfl rfl
  have r16 : getRel S 16 = evalRule n 3 m prv S (.not 15) := k 15 _ rfl rfl
  have r17 : getRel S 17 = evalRule n 3 m prv S (.lt 2 1) := k 16 _ rfl rfl
  have r18 : getRel S 18 = evalRule n 3 m prv S (.eq 2 1) := k 17 _ rfl rfl
  have r19 : getRel S 19 = evalRule n 3 m prv S (.not 18) := k 18 _ rfl rfl
  have r20 : getRel S 20 = evalRule n 3 m prv S (.E 2 1) := k 19 _ rfl rfl
  have r21 : getRel S 21 = evalRule n 3 m prv S (.not 20) := k 20 _ rfl rfl
  have r22 : getRel S 22 = evalRule n 3 m prv S (.and 19 21) := k 21 _ rfl rfl
  have r23 : getRel S 23 = evalRule n 3 m prv S (.eq 2 3) := k 22 _ rfl rfl
  have r24 : getRel S 24 = evalRule n 3 m prv S (.not 23) := k 23 _ rfl rfl
  have r25 : getRel S 25 = evalRule n 3 m prv S (.not 11) := k 24 _ rfl rfl
  have r26 : getRel S 26 = evalRule n 3 m prv S (.and 24 25) := k 25 _ rfl rfl
  have r27 : getRel S 27 = evalRule n 3 m prv S (.and 22 26) := k 26 _ rfl rfl
  have r28 : getRel S 28 = evalRule n 3 m prv S (.and 8 27) := k 27 _ rfl rfl
  have r29 : getRel S 29 = evalRule n 3 m prv S (.ex 3 28) := k 28 _ rfl rfl
  have r30 : getRel S 30 = evalRule n 3 m prv S (.ex 1 29) := k 29 _ rfl rfl
  have r31 : getRel S 31 = evalRule n 3 m prv S (.not 30) := k 30 _ rfl rfl
  have r32 : getRel S 32 = evalRule n 3 m prv S (.and 17 31) := k 31 _ rfl rfl
  have r33 : getRel S 33 = evalRule n 3 m prv S (.ex 2 32) := k 32 _ rfl rfl
  have r34 : getRel S 34 = evalRule n 3 m prv S (.not 33) := k 33 _ rfl rfl
  have r35 : getRel S 35 = evalRule n 3 m prv S (.and 16 34) := k 34 _ rfl rfl
  have r36 : getRel S 36 = evalRule n 3 m prv S (.and 3 35) := k 35 _ rfl rfl
  have r37 : getRel S 37 = evalRule n 3 m prv S (.ex 1 36) := k 36 _ rfl rfl
  have r38 : getRel S 38 = evalRule n 3 m prv S (.lt 1 2) := k 37 _ rfl rfl
  have r39 : getRel S 39 = evalRule n 3 m prv S (.and 16 38) := k 38 _ rfl rfl
  have r40 : getRel S 40 = evalRule n 3 m prv S (.ex 1 39) := k 39 _ rfl rfl
  have r41 : getRel S 41 = evalRule n 3 m prv S (.not 40) := k 40 _ rfl rfl
  have r42 : getRel S 42 = evalRule n 3 m prv S (.and 31 41) := k 41 _ rfl rfl
  have r43 : getRel S 43 = evalRule n 3 m prv S (.and 20 42) := k 42 _ rfl rfl
  have r44 : getRel S 44 = evalRule n 3 m prv S (.ex 2 43) := k 43 _ rfl rfl
  have r45 : getRel S 45 = evalRule n 3 m prv S (.and 8 35) := k 44 _ rfl rfl
  have r46 : getRel S 46 = evalRule n 3 m prv S (.ex 1 45) := k 45 _ rfl rfl
  have r47 : getRel S 47 = evalRule n 3 m prv S (.and 3 44) := k 46 _ rfl rfl
  have r48 : getRel S 48 = evalRule n 3 m prv S (.and 37 47) := k 47 _ rfl rfl
  have r49 : getRel S 49 = evalRule n 3 m prv S (.and 11 46) := k 48 _ rfl rfl
  have r50 : getRel S 50 = evalRule n 3 m prv S (.and 37 49) := k 49 _ rfl rfl
  have r51 : getRel S 51 = evalRule n 3 m prv S (.prev 62) := k 50 _ rfl rfl
  have r52 : getRel S 52 = evalRule n 3 m prv S (.prev 59) := k 51 _ rfl rfl
  have r53 : getRel S 53 = evalRule n 3 m prv S (.and 23 51) := k 52 _ rfl rfl
  have r54 : getRel S 54 = evalRule n 3 m prv S (.ex 2 53) := k 53 _ rfl rfl
  have r55 : getRel S 55 = evalRule n 3 m prv S (.and 23 52) := k 54 _ rfl rfl
  have r56 : getRel S 56 = evalRule n 3 m prv S (.ex 2 55) := k 55 _ rfl rfl
  have r57 : getRel S 57 = evalRule n 3 m prv S (.and 50 54) := k 56 _ rfl rfl
  have r58 : getRel S 58 = evalRule n 3 m prv S (.ex 3 57) := k 57 _ rfl rfl
  have r59 : getRel S 59 = evalRule n 3 m prv S (.or 48 58) := k 58 _ rfl rfl
  have r60 : getRel S 60 = evalRule n 3 m prv S (.and 50 56) := k 59 _ rfl rfl
  have r61 : getRel S 61 = evalRule n 3 m prv S (.ex 3 60) := k 60 _ rfl rfl
  have r62 : getRel S 62 = evalRule n 3 m prv S (.or 1 61) := k 61 _ rfl rfl
  have d1 : ∀ x y z, x < n → y < n → z < n → dig n (code n x y z) 1 = x :=
    fun x y z hx _ _ => dig1 n x y z hx
  have d2 : ∀ x y z, x < n → y < n → z < n → dig n (code n x y z) 2 = y :=
    fun x y z hx hy _ => dig2 n x y z hx hy
  have d3 : ∀ x y z, x < n → y < n → z < n → dig n (code n x y z) 3 = z :=
    fun x y z hx hy hz => dig3 n x y z hx hy hz
  have a1 : ∀ x y z, x < n → y < n → z < n → (V n S 1 x y z ↔ x = y) := by
    intro x y z hx hy hz
    rw [veq r1 hx hy hz, d1 x y z hx hy hz, d2 x y z hx hy hz]
  have a3 : ∀ x y z, x < n → y < n → z < n → (V n S 3 x y z ↔ adj m x y = true) := by
    intro x y z hx hy hz
    rw [vE r3 hx hy hz, d1 x y z hx hy hz, d2 x y z hx hy hz]
  have a6 : ∀ x y z, x < n → y < n → z < n → (V n S 6 x y z ↔ x = z) := by
    intro x y z hx hy hz
    rw [veq r6 hx hy hz, d1 x y z hx hy hz, d3 x y z hx hy hz]
  have a8 : ∀ x y z, x < n → y < n → z < n → (V n S 8 x y z ↔ adj m x z = true) := by
    intro x y z hx hy hz
    rw [vE r8 hx hy hz, d1 x y z hx hy hz, d3 x y z hx hy hz]
  have a11 : ∀ x y z, x < n → y < n → z < n → (V n S 11 x y z ↔ adj m y z = true) := by
    intro x y z hx hy hz
    rw [vE r11 hx hy hz, d2 x y z hx hy hz, d3 x y z hx hy hz]
  have a17 : ∀ x y z, x < n → y < n → z < n → (V n S 17 x y z ↔ y < x) := by
    intro x y z hx hy hz
    rw [vlt r17 hx hy hz, d1 x y z hx hy hz, d2 x y z hx hy hz]
  have a18 : ∀ x y z, x < n → y < n → z < n → (V n S 18 x y z ↔ y = x) := by
    intro x y z hx hy hz
    rw [veq r18 hx hy hz, d1 x y z hx hy hz, d2 x y z hx hy hz]
  have a20 : ∀ x y z, x < n → y < n → z < n → (V n S 20 x y z ↔ adj m y x = true) := by
    intro x y z hx hy hz
    rw [vE r20 hx hy hz, d1 x y z hx hy hz, d2 x y z hx hy hz]
  have a23 : ∀ x y z, x < n → y < n → z < n → (V n S 23 x y z ↔ y = z) := by
    intro x y z hx hy hz
    rw [veq r23 hx hy hz, d2 x y z hx hy hz, d3 x y z hx hy hz]
  have a38 : ∀ x y z, x < n → y < n → z < n → (V n S 38 x y z ↔ x < y) := by
    intro x y z hx hy hz
    rw [vlt r38 hx hy hz, d1 x y z hx hy hz, d2 x y z hx hy hz]
  have a13 : ∀ x y z, x < n → y < n → z < n → (V n S 13 x y z ↔
      (adj m y z = true ∧ ((¬ x = y ∧ ¬ adj m x y = true) ∧ (¬ x = z ∧ ¬ adj m x z = true)))) := by
    intro x y z hx hy hz
    rw [vand r13, vand r12, vand r5, vand r10, vnot r2 hx hy hz, vnot r4 hx hy hz,
      vnot r7 hx hy hz, vnot r9 hx hy hz, a1 x y z hx hy hz, a3 x y z hx hy hz,
      a6 x y z hx hy hz, a8 x y z hx hy hz, a11 x y z hx hy hz]
  have a16 : ∀ x y z, x < n → y < n → z < n → (V n S 16 x y z ↔ PP n m x) := by
    intro x y z hx hy hz
    rw [vnot r16 hx hy hz, vex2 r15 hx hy hz, PP_iff]
    apply not_congr
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [vex3 r14 hx hu hz]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    exact a13 x u v hx hu hv
  have a28 : ∀ x y z, x < n → y < n → z < n → (V n S 28 x y z ↔
      (adj m x z = true ∧ ((¬ y = x ∧ ¬ adj m y x = true) ∧ (¬ y = z ∧ ¬ adj m y z = true)))) := by
    intro x y z hx hy hz
    rw [vand r28, vand r27, vand r22, vand r26, vnot r19 hx hy hz, vnot r21 hx hy hz,
      vnot r24 hx hy hz, vnot r25 hx hy hz, a8 x y z hx hy hz, a18 x y z hx hy hz,
      a20 x y z hx hy hz, a23 x y z hx hy hz, a11 x y z hx hy hz]
  have a31 : ∀ x y z, x < n → y < n → z < n → (V n S 31 x y z ↔ PP n m y) := by
    intro x y z hx hy hz
    rw [vnot r31 hx hy hz, vex1 r30 hx hy hz, PP_iff]
    apply not_congr
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [vex3 r29 hu hy hz]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    exact a28 u y v hu hy hv
  have a35 : ∀ x y z, x < n → y < n → z < n → (V n S 35 x y z ↔ LL n m x) := by
    intro x y z hx hy hz
    rw [vand r35, a16 x y z hx hy hz, vnot r34 hx hy hz, vex2 r33 hx hy hz]
    unfold LL
    apply and_congr_right
    intro _
    constructor
    · intro h u hu hp
      have hun : u < n := lt_trans hu hx
      apply h
      refine ⟨u, hun, ?_⟩
      rw [vand r32, a17 x u z hx hun hz, a31 x u z hx hun hz]
      exact ⟨hu, hp⟩
    · rintro h ⟨u, hun, hV⟩
      rw [vand r32, a17 x u z hx hun hz, a31 x u z hx hun hz] at hV
      exact h u hV.1 hV.2
  have a42 : ∀ x y z, x < n → y < n → z < n → (V n S 42 x y z ↔ LL n m y) := by
    intro x y z hx hy hz
    rw [vand r42, a31 x y z hx hy hz, vnot r41 hx hy hz, vex1 r40 hx hy hz]
    unfold LL
    apply and_congr_right
    intro _
    constructor
    · intro h u hu hp
      have hun : u < n := lt_trans hu hy
      apply h
      refine ⟨u, hun, ?_⟩
      rw [vand r39, a16 u y z hun hy hz, a38 u y z hun hy hz]
      exact ⟨hp, hu⟩
    · rintro h ⟨u, hun, hV⟩
      rw [vand r39, a16 u y z hun hy hz, a38 u y z hun hy hz] at hV
      exact h u hV.2 hV.1
  have NN_iff : ∀ w, NN n m w ↔ ∃ a, a < n ∧ (adj m a w = true ∧ LL n m a) := by
    intro w
    exact exists_congr fun a => and_congr_right fun _ =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
  have a37 : ∀ x y z, x < n → y < n → z < n → (V n S 37 x y z ↔ NN n m y) := by
    intro x y z hx hy hz
    rw [vex1 r37 hx hy hz, NN_iff]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [vand r36, a3 u y z hu hy hz, a35 u y z hu hy hz]
  have a44 : ∀ x y z, x < n → y < n → z < n → (V n S 44 x y z ↔ NN n m x) := by
    intro x y z hx hy hz
    rw [vex2 r44 hx hy hz, NN_iff]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [vand r43, a20 x u z hx hu hz, a42 x u z hx hu hz]
  have a46 : ∀ x y z, x < n → y < n → z < n → (V n S 46 x y z ↔ NN n m z) := by
    intro x y z hx hy hz
    rw [vex1 r46 hx hy hz, NN_iff]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [vand r45, a8 u y z hu hy hz, a35 u y z hu hy hz]
  have a48 : ∀ x y z, x < n → y < n → z < n → (V n S 48 x y z ↔ RR n m x y) := by
    intro x y z hx hy hz
    rw [vand r48, vand r47, a37 x y z hx hy hz, a3 x y z hx hy hz, a44 x y z hx hy hz]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hx, hy, h2, h3, h1⟩, fun ⟨_, _, h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩
  have a50 : ∀ x y z, x < n → y < n → z < n → (V n S 50 x y z ↔ RR n m y z) := by
    intro x y z hx hy hz
    rw [vand r50, vand r49, a37 x y z hx hy hz, a11 x y z hx hy hz, a46 x y z hx hy hz]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hy, hz, h2, h1, h3⟩, fun ⟨_, _, h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
  have a54 : ∀ x y z, x < n → y < n → z < n → (V n S 54 x y z ↔ V n prv 62 x z z) := by
    intro x y z hx hy hz
    rw [vex2 r54 hx hy hz]
    constructor
    · rintro ⟨u, hu, hV⟩
      rw [vand r53, a23 x u z hx hu hz, vprev r51] at hV
      obtain ⟨e, h⟩ := hV
      subst e
      exact h
    · intro h
      refine ⟨z, hz, ?_⟩
      rw [vand r53, a23 x z z hx hz hz, vprev r51]
      exact ⟨rfl, h⟩
  have a56 : ∀ x y z, x < n → y < n → z < n → (V n S 56 x y z ↔ V n prv 59 x z z) := by
    intro x y z hx hy hz
    rw [vex2 r56 hx hy hz]
    constructor
    · rintro ⟨u, hu, hV⟩
      rw [vand r55, a23 x u z hx hu hz, vprev r52] at hV
      obtain ⟨e, h⟩ := hV
      subst e
      exact h
    · intro h
      refine ⟨z, hz, ?_⟩
      rw [vand r55, a23 x z z hx hz hz, vprev r52]
      exact ⟨rfl, h⟩
  constructor
  · rw [vor r59, a48 x y z hx hy hz, vex3 r58 hx hy hz]
    apply or_congr_right
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [vand r57, a50 x y w hx hy hw, a54 x y w hx hy hw]
  · rw [vor r62, a1 x y z hx hy hz, vex3 r61 hx hy hz]
    apply or_congr_right
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [vand r60, a50 x y w hx hy hw, a56 x y w hx hy hw]

def WW (n m k par x y : ℕ) : Prop := ∃ l : ℕ, l ≤ k ∧ l % 2 = par ∧
    ∃ w : ℕ → ℕ, w 0 = x ∧ w l = y ∧ ∀ i : ℕ, i < l → RR n m (w i) (w (i + 1))

lemma RR_symm {n m u v : ℕ} (h : RR n m u v) : RR n m v u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h1, by rw [adj_comm']; exact h3, h5, h4⟩

lemma WW_one (n m k x y : ℕ) (hk : 1 ≤ k) (h : RR n m x y) : WW n m k 1 x y := by
  refine ⟨1, hk, rfl, fun i => if i = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  simpa using h

lemma WW_zero (n m k x : ℕ) : WW n m k 0 x x :=
  ⟨0, Nat.zero_le _, rfl, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

lemma WW_snoc (n m k p q x y z : ℕ) (hpq : ∀ l, l % 2 = p → (l+1) % 2 = q)
    (h : WW n m k p x z) (hr : RR n m z y) : WW n m (k+1) q x y := by
  obtain ⟨l, hl, hp, w, h0, he, hs⟩ := h
  refine ⟨l+1, by omega, hpq l hp, fun i => if i ≤ l then w i else y, by simp [h0], by simp, ?_⟩
  intro i hi
  by_cases h1 : i < l
  · have e1 : i ≤ l := by omega
    have e2 : i + 1 ≤ l := by omega
    simp only [if_pos e1, if_pos e2]
    exact hs i h1
  · have e : i = l := by omega
    subst e
    have e2 : ¬ i + 1 ≤ i := by omega
    simp only [if_pos (le_refl i), if_neg e2]
    rw [he]
    exact hr

lemma WW_odd (n m k x y : ℕ) :
    WW n m (k+1) 1 x y ↔ RR n m x y ∨ ∃ z, z < n ∧ RR n m y z ∧ WW n m k 0 x z := by
  constructor
  · rintro ⟨l, hl, hp, w, h0, he, hs⟩
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have hlast := hs j (by omega)
    rw [he] at hlast
    right
    refine ⟨w j, hlast.1, RR_symm hlast, j, by omega, by omega, w, h0, rfl, ?_⟩
    intro i hi
    exact hs i (by omega)
  · rintro (h | ⟨z, _, hr, hw⟩)
    · exact WW_one n m (k+1) x y (by omega) h
    · exact WW_snoc n m k 0 1 x y z (fun l hl => by omega) hw (RR_symm hr)

lemma WW_even (n m k x y : ℕ) :
    WW n m (k+1) 0 x y ↔ x = y ∨ ∃ z, z < n ∧ RR n m y z ∧ WW n m k 1 x z := by
  constructor
  · rintro ⟨l, hl, hp, w, h0, he, hs⟩
    rcases l with _ | j
    · left
      rw [← h0, ← he]
    · have hlast := hs j (by omega)
      rw [he] at hlast
      right
      refine ⟨w j, hlast.1, RR_symm hlast, j, by omega, by omega, w, h0, rfl, ?_⟩
      intro i hi
      exact hs i (by omega)
  · rintro (h | ⟨z, _, hr, hw⟩)
    · subst h
      exact WW_zero n m (k+1) x
    · exact WW_snoc n m k 1 0 x y z (fun l hl => by omega) hw (RR_symm hr)

lemma iter_succ' (n r m : ℕ) (T : List Rule) (k : ℕ) :
    ∀ s, iter n r m T (k+1) s = PEqualNP.UniformTemplate.round n r m T (iter n r m T k s) := by
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n r m T (k+1) (PEqualNP.UniformTemplate.round n r m T s) = _
    rw [ih]
    rfl

lemma zero_V (n i x y z : ℕ) (T : List Rule) : ¬ V n (T.map fun _ => 0) i x y z := by
  unfold V getRel
  have : (T.map fun _ => 0).getD (i-1) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T[i-1]? <;> rfl
  rw [this]
  simp

lemma main (n m k : ℕ) (hk : 1 ≤ k) :
    ∀ x y z, x < n → y < n → z < n →
      (V n (iter n 3 m TT k (TT.map fun _ => 0)) 59 x y z ↔ WW n m k 1 x y) ∧
      (V n (iter n 3 m TT k (TT.map fun _ => 0)) 62 x y z ↔ WW n m k 0 x y) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro x y z hx hy hz
    have e : iter n 3 m TT 1 (TT.map fun _ => 0) = PEqualNP.UniformTemplate.round n 3 m TT (TT.map fun _ => 0) := rfl
    rw [e]
    obtain ⟨s1, s2⟩ := step n m (TT.map fun _ => 0) x y z hx hy hz
    rw [s1, s2]
    constructor
    · constructor
      · rintro (h | ⟨w, _, _, h⟩)
        · exact WW_one n m 1 x y le_rfl h
        · exact absurd h (zero_V _ _ _ _ _ _)
      · rintro ⟨l, hl, hp, w, h0, he, hs⟩
        have : l = 1 := by omega
        subst this
        have := hs 0 (by omega)
        rw [h0, show 0 + 1 = 1 from rfl, he] at this
        exact Or.inl this
    · constructor
      · rintro (h | ⟨w, _, _, h⟩)
        · subst h
          exact WW_zero n m 1 x
        · exact absurd h (zero_V _ _ _ _ _ _)
      · rintro ⟨l, hl, hp, w, h0, he, _⟩
        have : l = 0 := by omega
        subst this
        exact Or.inl (h0.symm.trans he)
  | succ k hk ih =>
    intro x y z hx hy hz
    rw [iter_succ']
    obtain ⟨s1, s2⟩ := step n m (iter n 3 m TT k (TT.map fun _ => 0)) x y z hx hy hz
    rw [s1, s2, WW_odd n m k x y, WW_even n m k x y]
    constructor
    · apply or_congr_right
      refine exists_congr fun w => and_congr_right fun hw => and_congr_right fun _ => ?_
      exact (ih x w w hx hw hw).2
    · apply or_congr_right
      refine exists_congr fun w => and_congr_right fun hw => and_congr_right fun _ => ?_
      exact (ih x w w hx hw hw).1

end PEqualNP.Outside.L_lib_25300

theorem PEqualNP.Outside.L_lib_25300 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 16 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 20 42, PEqualNP.UniformTemplate.Rule.ex 2 43, PEqualNP.UniformTemplate.Rule.and 8 35, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 3 44, PEqualNP.UniformTemplate.Rule.and 37 47, PEqualNP.UniformTemplate.Rule.and 11 46, PEqualNP.UniformTemplate.Rule.and 37 49, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 59, PEqualNP.UniformTemplate.Rule.and 23 51, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.and 23 52, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.and 50 54, PEqualNP.UniformTemplate.Rule.ex 3 57, PEqualNP.UniformTemplate.Rule.or 48 58, PEqualNP.UniformTemplate.Rule.and 50 56, PEqualNP.UniformTemplate.Rule.ex 3 60, PEqualNP.UniformTemplate.Rule.or 1 61, PEqualNP.UniformTemplate.Rule.and 1 59, PEqualNP.UniformTemplate.Rule.not 63]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
  let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
  let R : ℕ → ℕ → Prop := fun u v => u < n ∧ v < n ∧ PEqualNP.UniformTemplate.adj m u v = true ∧ N u ∧ N v
  let W : ℕ → ℕ → ℕ → Prop := fun par x y => ∃ l : ℕ, l ≤ k ∧ l % 2 = par ∧
    ∃ w : ℕ → ℕ, w 0 = x ∧ w l = y ∧ ∀ i : ℕ, i < l → R (w i) (w (i + 1))
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 59) t = true ↔ W 1 (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2)) ∧
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 62) t = true ↔ W 0 (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2))) := by
  intro n m k _ hk T s P N R W t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := PEqualNP.Outside.L_lib_25300.code_surj n t ht
  rw [PEqualNP.Outside.L_lib_25300.dig1 n x y z hx, PEqualNP.Outside.L_lib_25300.dig2 n x y z hx hy]
  exact PEqualNP.Outside.L_lib_25300.main n m k hk x y z hx hy hz
