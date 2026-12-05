import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24589

open PEqualNP.UniformTemplate

abbrev P3 := ℕ → ℕ → ℕ → Bool

def M (n : ℕ) (P : P3) : ℕ := maskOf (n ^ 3) fun t => P (dig n t 1) (dig n t 2) (dig n t 3)

lemma foldl_mask (p : ℕ → Bool) (l : List ℕ) (acc t : ℕ) :
    Nat.testBit (l.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) acc) t
      = (Nat.testBit acc t || (decide (t ∈ l) && p t)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : t = a
    · subst h
      by_cases hp : p t = true
      · simp [hp, Nat.testBit_or, Nat.one_shiftLeft]
      · simp [hp]
    · have h' : a ≠ t := Ne.symm h
      by_cases hp : p a = true
      · simp [hp, h, h', Nat.testBit_or, Nat.one_shiftLeft]
      · simp [hp, h]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [foldl_mask]
  simp

lemma maskOf_congr (N : ℕ) (p q : ℕ → Bool) (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

def enc (n x y z : ℕ) : ℕ := x + y * n + z * n ^ 2

lemma enc_lt (n x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : x + y * n < n * n := by
    have : (y + 1) * n ≤ n * n := Nat.mul_le_mul_right n hy
    nlinarith
  have h2 : (z + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hz
  nlinarith

lemma dig_enc (n x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 1 = x ∧ dig n (enc n x y z) 2 = y ∧ dig n (enc n x y z) 3 = z := by
  have hn : 0 < n := by omega
  have e : enc n x y z = x + n * (y + n * z) := by unfold enc; ring
  have d1 : enc n x y z / n = y + n * z := by
    rw [e, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]
  have d2 : enc n x y z / n ^ 2 = z := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, d1, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hy, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold dig
    simp only [Nat.sub_self, pow_zero, Nat.div_one]
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · unfold dig
    have : n ^ (2 - 1) = n := by simp
    rw [this, d1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · unfold dig
    have : n ^ (3 - 1) = n ^ 2 := rfl
    rw [this, d2, Nat.mod_eq_of_lt hz]

lemma dig_lt (n t a : ℕ) (hn : 0 < n) : dig n t a < n := Nat.mod_lt _ hn

lemma enc_dig (n t : ℕ) (ht : t < n ^ 3) :
    enc n (dig n t 1) (dig n t 2) (dig n t 3) = t := by
  have h3 : t / n ^ 2 < n := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_succ]; exact ht
  unfold enc dig
  simp only [Nat.sub_self, pow_zero, Nat.div_one]
  have a : n ^ (2 - 1) = n := by simp
  have b : n ^ (3 - 1) = n ^ 2 := rfl
  rw [a, b, Nat.mod_eq_of_lt h3]
  have e1 := Nat.mod_add_div t n
  have e2 := Nat.mod_add_div (t / n) n
  have e3 : t / n / n = t / n ^ 2 := by rw [Nat.div_div_eq_div_mul, pow_two]
  rw [e3] at e2
  calc t % n + t / n % n * n + t / n ^ 2 * n ^ 2
      = t % n + n * (t / n % n + n * (t / n ^ 2)) := by ring
    _ = t := by rw [e2, e1]

def sel (a x y z : ℕ) : ℕ := if a = 1 then x else if a = 2 then y else z

def good : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .eq _ _ => false
  | .lt a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .and _ _ => true
  | .or _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | .not _ => true
  | .prev _ => false

def gp (c : List P3) (i : ℕ) : P3 := c.getD (i - 1) (fun _ _ _ => false)

def sem (n m : ℕ) (c : List P3) : Rule → P3
  | .E a b => fun x y z => adj m (sel a x y z) (sel b x y z)
  | .lt a b => fun x y z => decide (sel a x y z < sel b x y z)
  | .and i k => fun x y z => gp c i x y z && gp c k x y z
  | .ex a i => fun x y z => (List.range n).any fun v =>
      gp c i (if a = 1 then v else x) (if a = 2 then v else y) (if a = 3 then v else z)
  | .not i => fun x y z => !(gp c i x y z)
  | _ => fun _ _ _ => false

lemma M_false (n : ℕ) : M n (fun _ _ _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp [M, testBit_maskOf]

lemma getRel_map (n : ℕ) (c : List P3) (i : ℕ) : getRel (c.map (M n)) i = M n (gp c i) := by
  unfold getRel gp
  rw [← M_false n, List.getD_map]

lemma dig_sel (n t a : ℕ) (h1 : 1 ≤ a) (h3 : a ≤ 3) :
    dig n t a = sel a (dig n t 1) (dig n t 2) (dig n t 3) := by
  have : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases this with rfl | rfl | rfl <;> simp [sel]

lemma setDig_enc (n x y z v a : ℕ) (hx : x < n) (hy : y < n) (hz : z < n)
    (h1 : 1 ≤ a) (h3 : a ≤ 3) :
    setDig n (enc n x y z) a v =
      enc n (if a = 1 then v else x) (if a = 2 then v else y) (if a = 3 then v else z) := by
  obtain ⟨d1, d2, d3⟩ := dig_enc n x y z hx hy hz
  have : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  unfold setDig
  rcases this with rfl | rfl | rfl
  · rw [d1]
    simp [enc]
    omega
  · rw [d2]
    have a2 : n ^ (2 - 1) = n := by simp
    rw [a2]
    simp [enc]
    omega
  · rw [d3]
    have a3 : n ^ (3 - 1) = n ^ 2 := rfl
    rw [a3]
    simp [enc]

lemma eval_good (n m : ℕ) (hn : 0 < n) (prv : List ℕ) (c : List P3) (rl : Rule)
    (h : good rl = true) :
    evalRule n 3 m prv (c.map (M n)) rl = M n (sem n m c rl) := by
  cases rl with
  | E a b =>
    simp only [good, decide_eq_true_eq] at h
    apply maskOf_congr
    intro t _
    simp only [sem]
    rw [dig_sel n t a h.1 h.2.1, dig_sel n t b h.2.2.1 h.2.2.2]
  | eq a b => simp [good] at h
  | lt a b =>
    simp only [good, decide_eq_true_eq] at h
    apply maskOf_congr
    intro t _
    simp only [sem]
    rw [dig_sel n t a h.1 h.2.1, dig_sel n t b h.2.2.1 h.2.2.2]
  | and i k =>
    simp only [evalRule, getRel_map]
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [M, sem, Nat.testBit_and, testBit_maskOf]
    by_cases ht : t < n ^ 3 <;> simp [ht]
  | or i k => simp [good] at h
  | ex a i =>
    simp only [good, decide_eq_true_eq] at h
    simp only [evalRule, getRel_map]
    apply maskOf_congr
    intro t ht
    simp only [sem]
    have hx := dig_lt n t 1 hn
    have hy := dig_lt n t 2 hn
    have hz := dig_lt n t 3 hn
    have key : ∀ v, v < n →
        Nat.testBit (M n (gp c i)) (setDig n t a v) =
        gp c i (if a = 1 then v else dig n t 1) (if a = 2 then v else dig n t 2)
          (if a = 3 then v else dig n t 3) := by
      intro v hv
      have e := setDig_enc n _ _ _ v a hx hy hz h.1 h.2
      rw [enc_dig n t ht] at e
      rw [e]
      have b1 : (if a = 1 then v else dig n t 1) < n := by split <;> assumption
      have b2 : (if a = 2 then v else dig n t 2) < n := by split <;> assumption
      have b3 : (if a = 3 then v else dig n t 3) < n := by split <;> assumption
      obtain ⟨d1, d2, d3⟩ := dig_enc n _ _ _ b1 b2 b3
      unfold M
      rw [testBit_maskOf, d1, d2, d3]
      simp [enc_lt n _ _ _ b1 b2 b3]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    exact exists_congr fun v => and_congr_right fun hv => by rw [key v hv]
  | not i =>
    simp only [evalRule, getRel_map]
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [M, sem, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf]
    by_cases ht : t < n ^ 3 <;> simp [ht]
  | prev i => simp [good] at h

lemma fold_good (n m : ℕ) (hn : 0 < n) (prv : List ℕ) (rules : List Rule) (c : List P3)
    (h : rules.all good = true) :
    rules.foldl (fun cur rl => cur ++ [evalRule n 3 m prv cur rl]) (c.map (M n))
      = (rules.foldl (fun c rl => c ++ [sem n m c rl]) c).map (M n) := by
  induction rules generalizing c with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons]
    rw [eval_good n m hn prv c a h.1, ← ih (c ++ [sem n m c a]) h.2]
    simp

def phiR (a b c k : ℕ) : List Rule :=
  [.E a b, .lt b c, .and (k+2) (k+1), .ex b (k+3), .E a c, .and (k+5) (k+4), .lt c b,
   .and (k+7) (k+6), .ex c (k+8), .and (k+1) (k+9), .ex b (k+10)]

def theRules : List Rule :=
  phiR 1 2 3 0 ++ phiR 2 1 3 11 ++ phiR 3 1 2 22 ++
  [.lt 1 3, .and 34 11, .ex 1 35, .and 33 36, .lt 3 2, .and 38 37, .ex 3 39,
   .and 22 40, .lt 2 1, .and 42 41, .ex 2 43, .and 11 44, .ex 1 45, .not 46]

def phiB (n m x : ℕ) : Bool :=
  (List.range n).any fun y => adj m x y &&
    (List.range n).any fun z => decide (z < y) && (adj m x z &&
      (List.range n).any fun w => decide (w < z) && adj m x w)

def fourB (n m : ℕ) : Bool :=
  (List.range n).any fun a => phiB n m a &&
    (List.range n).any fun b => decide (b < a) && (phiB n m b &&
      (List.range n).any fun c => decide (c < b) && (phiB n m c &&
        (List.range n).any fun d => decide (d < c) && phiB n m d))

def okR (j : ℕ) : Rule → Bool
  | .and i k => decide (1 ≤ i ∧ i ≤ j ∧ 1 ≤ k ∧ k ≤ j)
  | .ex _ i => decide (1 ≤ i ∧ i ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | _ => true

def okAll : ℕ → List Rule → Bool
  | _, [] => true
  | j, rl :: l => okR j rl && okAll (j+1) l

lemma gp_append (c d : List P3) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c.length) :
    gp (c ++ d) i = gp c i := by
  unfold gp
  rw [List.getD_append]
  omega

lemma sem_append (n m : ℕ) (c d : List P3) (rl : Rule) (h : okR c.length rl = true) :
    sem n m (c ++ d) rl = sem n m c rl := by
  cases rl with
  | and i k =>
    simp only [okR, decide_eq_true_eq] at h
    simp only [sem, gp_append c d i h.1 h.2.1, gp_append c d k h.2.2.1 h.2.2.2]
  | ex a i =>
    simp only [okR, decide_eq_true_eq] at h
    simp only [sem, gp_append c d i h.1 h.2]
  | not i =>
    simp only [okR, decide_eq_true_eq] at h
    simp only [sem, gp_append c d i h.1 h.2]
  | _ => rfl

lemma run_spec (n m : ℕ) (l : List Rule) (c : List P3) (h : okAll c.length l = true) :
    ∃ d, l.foldl (fun c rl => c ++ [sem n m c rl]) c = c ++ d ∧
      ∀ j rl, l[j]? = some rl →
        gp (c ++ d) (c.length + j + 1) = sem n m (c ++ d) rl := by
  induction l generalizing c with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a l ih =>
    simp only [okAll, Bool.and_eq_true] at h
    obtain ⟨d, hd, hs⟩ := ih (c ++ [sem n m c a]) (by simpa using h.2)
    refine ⟨sem n m c a :: d, ?_, ?_⟩
    · rw [List.foldl_cons, hd]; simp
    · intro j rl hj
      have e : c ++ sem n m c a :: d = (c ++ [sem n m c a]) ++ d := by simp
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rw [sem_append n m c _ a h.1]
        simp [gp]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        have := hs j rl hj
        rw [e]
        have l1 : (c ++ [sem n m c a]).length + j + 1 = c.length + (j+1) + 1 := by
          simp; omega
        rw [l1] at this
        exact this

lemma last_sem (n m : ℕ) :
    gp (theRules.foldl (fun c rl => c ++ [sem n m c rl]) []) theRules.length
      = fun _ _ _ => !(fourB n m) := by
  obtain ⟨d, hd, hs⟩ := run_spec n m theRules [] (by decide)
  rw [hd]
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hs ⊢
  have hl : theRules.length = 47 := by decide
  rw [hl]
  have e1 : gp d 1 = sem n m d (.E 1 2) := hs 0 _ rfl
  have e2 : gp d 2 = sem n m d (.lt 2 3) := hs 1 _ rfl
  have e3 : gp d 3 = sem n m d (.and 2 1) := hs 2 _ rfl
  have e4 : gp d 4 = sem n m d (.ex 2 3) := hs 3 _ rfl
  have e5 : gp d 5 = sem n m d (.E 1 3) := hs 4 _ rfl
  have e6 : gp d 6 = sem n m d (.and 5 4) := hs 5 _ rfl
  have e7 : gp d 7 = sem n m d (.lt 3 2) := hs 6 _ rfl
  have e8 : gp d 8 = sem n m d (.and 7 6) := hs 7 _ rfl
  have e9 : gp d 9 = sem n m d (.ex 3 8) := hs 8 _ rfl
  have e10 : gp d 10 = sem n m d (.and 1 9) := hs 9 _ rfl
  have e11 : gp d 11 = sem n m d (.ex 2 10) := hs 10 _ rfl
  have e12 : gp d 12 = sem n m d (.E 2 1) := hs 11 _ rfl
  have e13 : gp d 13 = sem n m d (.lt 1 3) := hs 12 _ rfl
  have e14 : gp d 14 = sem n m d (.and 13 12) := hs 13 _ rfl
  have e15 : gp d 15 = sem n m d (.ex 1 14) := hs 14 _ rfl
  have e16 : gp d 16 = sem n m d (.E 2 3) := hs 15 _ rfl
  have e17 : gp d 17 = sem n m d (.and 16 15) := hs 16 _ rfl
  have e18 : gp d 18 = sem n m d (.lt 3 1) := hs 17 _ rfl
  have e19 : gp d 19 = sem n m d (.and 18 17) := hs 18 _ rfl
  have e20 : gp d 20 = sem n m d (.ex 3 19) := hs 19 _ rfl
  have e21 : gp d 21 = sem n m d (.and 12 20) := hs 20 _ rfl
  have e22 : gp d 22 = sem n m d (.ex 1 21) := hs 21 _ rfl
  have e23 : gp d 23 = sem n m d (.E 3 1) := hs 22 _ rfl
  have e24 : gp d 24 = sem n m d (.lt 1 2) := hs 23 _ rfl
  have e25 : gp d 25 = sem n m d (.and 24 23) := hs 24 _ rfl
  have e26 : gp d 26 = sem n m d (.ex 1 25) := hs 25 _ rfl
  have e27 : gp d 27 = sem n m d (.E 3 2) := hs 26 _ rfl
  have e28 : gp d 28 = sem n m d (.and 27 26) := hs 27 _ rfl
  have e29 : gp d 29 = sem n m d (.lt 2 1) := hs 28 _ rfl
  have e30 : gp d 30 = sem n m d (.and 29 28) := hs 29 _ rfl
  have e31 : gp d 31 = sem n m d (.ex 2 30) := hs 30 _ rfl
  have e32 : gp d 32 = sem n m d (.and 23 31) := hs 31 _ rfl
  have e33 : gp d 33 = sem n m d (.ex 1 32) := hs 32 _ rfl
  have f11 : gp d 11 = fun x _ _ => phiB n m x := by
    simp (config := {decide := true}) only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      sem, sel, if_true, if_false]
    rfl
  have f22 : gp d 22 = fun _ y _ => phiB n m y := by
    simp (config := {decide := true}) only [e12, e13, e14, e15, e16, e17, e18, e19, e20, e21,
      e22, sem, sel, if_true, if_false]
    rfl
  have f33 : gp d 33 = fun _ _ z => phiB n m z := by
    simp (config := {decide := true}) only [e23, e24, e25, e26, e27, e28, e29, e30, e31, e32,
      e33, sem, sel, if_true, if_false]
    rfl
  have e34 : gp d 34 = sem n m d (.lt 1 3) := hs 33 _ rfl
  have e35 : gp d 35 = sem n m d (.and 34 11) := hs 34 _ rfl
  have e36 : gp d 36 = sem n m d (.ex 1 35) := hs 35 _ rfl
  have e37 : gp d 37 = sem n m d (.and 33 36) := hs 36 _ rfl
  have e38 : gp d 38 = sem n m d (.lt 3 2) := hs 37 _ rfl
  have e39 : gp d 39 = sem n m d (.and 38 37) := hs 38 _ rfl
  have e40 : gp d 40 = sem n m d (.ex 3 39) := hs 39 _ rfl
  have e41 : gp d 41 = sem n m d (.and 22 40) := hs 40 _ rfl
  have e42 : gp d 42 = sem n m d (.lt 2 1) := hs 41 _ rfl
  have e43 : gp d 43 = sem n m d (.and 42 41) := hs 42 _ rfl
  have e44 : gp d 44 = sem n m d (.ex 2 43) := hs 43 _ rfl
  have e45 : gp d 45 = sem n m d (.and 11 44) := hs 44 _ rfl
  have e46 : gp d 46 = sem n m d (.ex 1 45) := hs 45 _ rfl
  have e47 : gp d 47 = sem n m d (.not 46) := hs 46 _ rfl
  simp (config := {decide := true}) only [e34, e35, e36, e37, e38, e39, e40, e41, e42, e43,
    e44, e45, e46, e47, f11, f22, f33, sem, sel, if_true, if_false]
  rfl

lemma answer_eq (n m : ℕ) (hn : 0 < n) : answer n 3 m theRules = !(fourB n m) := by
  have hr : ∀ prv, round n 3 m theRules prv
      = (theRules.foldl (fun c rl => c ++ [sem n m c rl]) []).map (M n) := by
    intro prv
    exact fold_good n m hn prv theRules [] (by decide)
  have hi : ∀ k s, iter n 3 m theRules (k+1) s
      = (theRules.foldl (fun c rl => c ++ [sem n m c rl]) []).map (M n) := by
    intro k
    induction k with
    | zero => intro s; simp only [iter]; exact hr s
    | succ k ih => intro s; rw [iter]; exact ih _
  unfold answer
  have hpos : 0 < theRules.length * n ^ 3 :=
    Nat.mul_pos (by decide) (pow_pos hn 3)
  obtain ⟨k, hk⟩ : ∃ k, theRules.length * n ^ 3 = k + 1 :=
    ⟨theRules.length * n ^ 3 - 1, by omega⟩
  simp only [hk, hi, getRel_map, last_sem]
  cases h : fourB n m
  · have : M n (fun _ _ _ => !false) = 2 ^ (n ^ 3) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro t
      simp [M, testBit_maskOf, Nat.testBit_two_pow_sub_one]
    rw [this]; simp
  · have : M n (fun _ _ _ => !true) = 0 := M_false n
    rw [this]
    have h2 : 1 < 2 ^ (n ^ 3) := Nat.one_lt_two_pow (pow_pos hn 3).ne'
    have h3 : 0 ≠ 2 ^ (n ^ 3) - 1 := by omega
    simpa using h3

def D (n m x : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = 3 ∧ ∀ y ∈ T, y < n ∧ adj m x y = true

def Four (n m : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = 4 ∧ ∀ x ∈ S, x < n ∧ D n m x

lemma phiB_iff (n m x : ℕ) : phiB n m x = true ↔ D n m x := by
  simp only [phiB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, ay, z, hz, hzy, az, w, hw, hwz, aw⟩
    refine ⟨{y, z, w}, ?_, ?_⟩
    · rw [Finset.card_eq_three]
      exact ⟨y, z, w, by omega, by omega, by omega, rfl⟩
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  · rintro ⟨T, hT, h⟩
    have h0 := h _ (T.orderEmbOfFin_mem hT 0)
    have h1 := h _ (T.orderEmbOfFin_mem hT 1)
    have h2 := h _ (T.orderEmbOfFin_mem hT 2)
    have l1 : T.orderEmbOfFin hT 0 < T.orderEmbOfFin hT 1 :=
      (T.orderEmbOfFin hT).strictMono (by decide)
    have l2 : T.orderEmbOfFin hT 1 < T.orderEmbOfFin hT 2 :=
      (T.orderEmbOfFin hT).strictMono (by decide)
    exact ⟨_, h2.1, h2.2, _, h1.1, l2, h1.2, _, h0.1, l1, h0.2⟩

lemma fourB_iff (n m : ℕ) : fourB n m = true ↔ Four n m := by
  simp only [fourB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    phiB_iff]
  constructor
  · rintro ⟨a, ha, da, b, hb, hba, db, c, hc, hcb, dc, d, hd, hdc, dd⟩
    refine ⟨{a, b, c, d}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
      · simp; omega
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  · rintro ⟨T, hT, h⟩
    have h0 := h _ (T.orderEmbOfFin_mem hT 0)
    have h1 := h _ (T.orderEmbOfFin_mem hT 1)
    have h2 := h _ (T.orderEmbOfFin_mem hT 2)
    have h3 := h _ (T.orderEmbOfFin_mem hT 3)
    have l1 : T.orderEmbOfFin hT 0 < T.orderEmbOfFin hT 1 :=
      (T.orderEmbOfFin hT).strictMono (by decide)
    have l2 : T.orderEmbOfFin hT 1 < T.orderEmbOfFin hT 2 :=
      (T.orderEmbOfFin hT).strictMono (by decide)
    have l3 : T.orderEmbOfFin hT 2 < T.orderEmbOfFin hT 3 :=
      (T.orderEmbOfFin hT).strictMono (by decide)
    exact ⟨_, h3.1, h3.2, _, h2.1, l3, h2.2, _, h1.1, l2, h1.2, _, h0.1, l1, h0.2⟩

def code (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + 3 * code (fun i => f (i+1)) n

lemma code_spec (n : ℕ) : ∀ f : ℕ → ℕ, (∀ u, u < n → f u < 3) →
    code f n < 3 ^ n ∧ ∀ u, u < n → dig 3 (code f n) (u+1) = f u := by
  induction n with
  | zero => intro f _; simp [code]
  | succ n ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun i => f (i+1)) (fun u hu => hf (u+1) (by omega))
    have h0 := hf 0 (by omega)
    constructor
    · simp only [code, pow_succ]; omega
    · intro u hu
      cases u with
      | zero => simp only [dig, code, Nat.zero_add, Nat.sub_self, pow_zero, Nat.div_one]; omega
      | succ u =>
        have := h2 u (by omega)
        simp only [dig, Nat.add_sub_cancel] at this ⊢
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have e : code f (n+1) / 3 = code (fun i => f (i+1)) n := by
          simp only [code]; omega
        rw [e]; exact this

def Col (n m : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ u, u < n → f u < 3) ∧
    ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v

lemma threeCol_iff (n m : ℕ) : threeCol n m = true ↔ Col n m := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, _, h⟩
    refine ⟨fun u => dig 3 c (u+1), fun u _ => Nat.mod_lt _ (by omega), ?_⟩
    intro u v hu hv a e
    have := h u hu v hv
    simp [a, e] at this
  · rintro ⟨f, hf, h⟩
    obtain ⟨h1, h2⟩ := code_spec n f hf
    refine ⟨code f n, h1, ?_⟩
    intro u hu v hv
    rw [h2 u hu, h2 v hv]
    cases a : adj m u v
    · simp
    · simp [h u v hu hv a]

lemma adj_comm' (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

lemma adj_ne (m u v : ℕ) (h : adj m u v = true) : u ≠ v := by
  intro e
  simp [adj, e] at h

lemma no_clique4 (n m : ℕ) (hc : Col n m) (S : Finset ℕ) (hS : S.card = 4)
    (hn : ∀ x ∈ S, x < n)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj m x y = true) : False := by
  obtain ⟨f, hf, h⟩ := hc
  have : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y := by
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 3)
    · simp [hS]
    · intro a haS
      exact Finset.mem_range.mpr (hf a (hn a haS))
  obtain ⟨x, hx, y, hy, hne, e⟩ := this
  exact h x y (hn x hx) (hn y hy) (ha x hx y hy hne) e

lemma main (n m : ℕ) (k : ℕ → Bool)
    (hk : ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → adj m u v = true) ∧
      (k u = false → k v = false → adj m u v = false)) :
    Col n m ↔ ¬ Four n m := by
  set K := (Finset.range n).filter (fun u => k u = true) with hK
  have memK : ∀ u, u ∈ K ↔ u < n ∧ k u = true := by
    intro u; simp [hK]
  have clK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj m x y = true := by
    intro x hx y hy hne
    rw [memK] at hx hy
    exact (hk x y hx.1 hy.1 hne).1 hx.2 hy.2
  have outN : ∀ v, v < n → k v = false → ∀ y, y < n → adj m v y = true → y ∈ K := by
    intro v hv kv y hy a
    rw [memK]
    refine ⟨hy, ?_⟩
    cases ky : k y
    · have := (hk v y hv hy (adj_ne m v y a)).2 kv ky
      rw [this] at a; exact absurd a (by simp)
    · rfl

  have big : ∀ v, v < n → k v = false → K.card = 3 → (∀ y ∈ K, adj m v y = true) →
      (insert v K).card = 4 ∧ (∀ x ∈ insert v K, x < n) ∧
      (∀ x ∈ insert v K, ∀ y ∈ insert v K, x ≠ y → adj m x y = true) := by
    intro v hv kv h3 hall
    have hvK : v ∉ K := by rw [memK, kv]; simp
    refine ⟨by rw [Finset.card_insert_of_notMem hvK, h3], ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact ((memK x).mp hx).1
    · intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with ex | hx' <;>
        rcases Finset.mem_insert.mp hy with ey | hy'
      · exact absurd (ex.trans ey.symm) hne
      · rw [ex]; exact hall y hy'
      · rw [ey, adj_comm']; exact hall x hx'
      · exact clK x hx' y hy' hne
  constructor
  · intro hc ⟨S, hS, hD⟩
    have hK3 : K.card ≤ 3 := by
      by_contra hlt
      obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq (s := K) (n := 4) (by omega)
      exact no_clique4 n m hc T hT4 (fun x hx => ((memK x).mp (hT hx)).1)
        (fun x hx y hy hne => clK x (hT hx) y (hT hy) hne)
    have sub : S ⊆ K := by
      intro v hvS
      obtain ⟨hv, T, hT3, hT⟩ := hD v hvS
      cases kv : k v
      · exfalso
        have hTK : T ⊆ K := fun y hy => outN v hv kv y (hT y hy).1 (hT y hy).2
        have e : T = K := Finset.eq_of_subset_of_card_le hTK (by omega)
        obtain ⟨c1, c2, c3⟩ := big v hv kv (by rw [← e]; exact hT3)
          (fun y hy => (hT y (e ▸ hy)).2)
        exact no_clique4 n m hc _ c1 c2 c3
      · exact (memK v).mpr ⟨hv, kv⟩
    have := Finset.card_le_card sub
    omega
  · intro hF
    have hK3 : K.card ≤ 3 := by
      by_contra hlt
      obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq (s := K) (n := 4) (by omega)
      apply hF
      refine ⟨T, hT4, fun x hx => ⟨((memK x).mp (hT hx)).1, T.erase x, ?_, ?_⟩⟩
      · rw [Finset.card_erase_of_mem hx, hT4]
      · intro y hy
        obtain ⟨hne, hyT⟩ := Finset.mem_erase.mp hy
        exact ⟨((memK y).mp (hT hyT)).1, clK x (hT hx) y (hT hyT) (Ne.symm hne)⟩
    set g : ℕ → ℕ := fun u => (K.filter (fun w => w < u)).card with hg
    have glt : ∀ u ∈ K, g u < K.card := by
      intro u hu
      apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      exact ⟨u, hu, lt_irrefl u⟩
    have gmono : ∀ u ∈ K, ∀ v, u < v → g u < g v := by
      intro u hu v huv
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩, by simp⟩
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, lt_trans hw.2 huv⟩
    have free : ∀ v, ∃ col, col < 3 ∧
        (v < n → k v = false → ∀ y ∈ K, adj m v y = true → g y ≠ col) := by
      intro v
      by_cases hv : v < n ∧ k v = false
      swap
      · exact ⟨0, by omega, fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
      set N := K.filter (fun y => adj m v y = true) with hN
      have hNK : N ⊆ K := Finset.filter_subset _ _
      have hN2 : N.card ≤ 2 := by
        by_contra hlt
        have hle := Finset.card_le_card hNK
        have e : N = K := Finset.eq_of_subset_of_card_le hNK (by omega)
        have h3 : K.card = 3 := by omega
        have hall : ∀ y ∈ K, adj m v y = true := by
          intro y hy
          rw [← e, hN, Finset.mem_filter] at hy
          exact hy.2
        obtain ⟨c1, c2, c3⟩ := big v hv.1 hv.2 h3 hall
        apply hF
        refine ⟨insert v K, c1, fun x hx => ⟨c2 x hx, (insert v K).erase x, ?_, ?_⟩⟩
        · rw [Finset.card_erase_of_mem hx, c1]
        · intro y hy
          obtain ⟨hne, hyT⟩ := Finset.mem_erase.mp hy
          exact ⟨c2 y hyT, c3 x hx y hyT (Ne.symm hne)⟩
      have : ¬ Finset.range 3 ⊆ N.image g := by
        intro h
        have h1 := Finset.card_le_card h
        have h2 := Finset.card_image_le (s := N) (f := g)
        rw [Finset.card_range] at h1
        omega
      obtain ⟨col, hc1, hc2⟩ := Finset.not_subset.mp this
      refine ⟨col, Finset.mem_range.mp hc1, fun _ _ y hy a e => hc2 ?_⟩
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, a⟩, e⟩
    choose h h3 hfree using free
    refine ⟨fun u => if k u = true then g u else h u, ?_, ?_⟩
    · intro u hu
      dsimp only
      split
      · rename_i ku
        have := glt u ((memK u).mpr ⟨hu, ku⟩)
        omega
      · exact h3 u
    · intro u v hu hv a
      have hne := adj_ne m u v a
      dsimp only
      cases ku : k u <;> cases kv : k v
      · rw [(hk u v hu hv hne).2 ku kv] at a
        exact absurd a (by simp)
      · simp only [Bool.false_eq_true, if_false, if_true]
        exact Ne.symm (hfree u hu ku v ((memK v).mpr ⟨hv, kv⟩) a)
      · simp only [Bool.false_eq_true, if_false, if_true]
        rw [adj_comm'] at a
        exact hfree v hv kv u ((memK u).mpr ⟨hu, ku⟩) a
      · simp only [if_true]
        have uK := (memK u).mpr ⟨hu, ku⟩
        have vK := (memK v).mpr ⟨hv, kv⟩
        rcases Nat.lt_or_gt_of_ne hne with l | l
        · exact Nat.ne_of_lt (gmono u uK v l)
        · exact Nat.ne_of_gt (gmono v vK u l)

end PEqualNP.Outside.L_lib_24589

open PEqualNP.Outside.L_lib_24589 in

theorem PEqualNP.Outside.L_lib_24589 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 64 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
      (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false)) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m) := by
  refine ⟨PEqualNP.Outside.L_lib_24589.theRules, by decide, by decide, ?_⟩
  intro n m hn ⟨k, hk⟩
  rw [PEqualNP.Outside.L_lib_24589.answer_eq n m hn, Bool.eq_iff_iff, PEqualNP.Outside.L_lib_24589.threeCol_iff,
    PEqualNP.Outside.L_lib_24589.main n m k hk, ← PEqualNP.Outside.L_lib_24589.fourB_iff]
  simp
