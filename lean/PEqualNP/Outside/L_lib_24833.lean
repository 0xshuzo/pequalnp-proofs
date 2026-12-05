import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24833_aux
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem or_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf]; simp

def enc (n x y : Nat) : Nat := x + n * y

theorem dig_enc1 {n x y : Nat} (hx : x < n) : dig n (enc n x y) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y : Nat} (hx : x < n) : enc n x y / n = y := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y) 2 = y := by
  have : dig n (enc n x y) 2 = (enc n x y / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.mod_eq_of_lt hy]

theorem setDig_enc1 {n x y : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y) 1 v = enc n v y := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, Nat.sub_self, pow_zero, Nat.mul_one]
  rw [Nat.add_sub_cancel_left, Nat.add_comm]

theorem setDig_enc2 {n x y : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y) 2 v = enc n x v := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * y = x + y * n := by ring
  have h2 : x + n * v = x + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y : Nat} (hx : x < n) (hy : y < n) : enc n x y < n ^ 2 := by
  unfold enc
  have h := Nat.mul_le_mul_left n (show y + 1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [sq]
  linarith

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 2) :
    ∃ x y, x < n ∧ y < n ∧ t = enc n x y := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hn]; rw [sq] at ht; exact ht
  · unfold enc; exact (Nat.mod_add_div t n).symm

abbrev Pred := Nat → Nat → Bool

def rel (n : Nat) (P : Pred) : Nat := maskOf (n ^ 2) fun t => P (dig n t 1) (dig n t 2)

def sel : Nat → Nat → Nat → Nat
  | 1, x, _ => x
  | _, _, y => y

def upd (P : Pred) : Nat → Nat → Nat → Nat → Bool
  | 1, v, _, y => P v y
  | _, v, x, _ => P x v

def gp (l : List Pred) (i : Nat) : Pred := l.getD (i - 1) fun _ _ => false

def semRule (n m : Nat) (prv cur : List Pred) : Rule → Pred
  | .E a b => fun x y => adj m (sel a x y) (sel b x y)
  | .eq a b => fun x y => sel a x y == sel b x y
  | .lt a b => fun x y => decide (sel a x y < sel b x y)
  | .and i k => fun x y => gp cur i x y && gp cur k x y
  | .or i k => fun x y => gp cur i x y || gp cur k x y
  | .not i => fun x y => !gp cur i x y
  | .ex a i => fun x y => (List.range n).any fun v => upd (gp cur i) a v x y
  | .prev i => gp prv i

def semRound (n m : Nat) (rules : List Rule) (prv : List Pred) : List Pred :=
  rules.foldl (fun cur rl => cur ++ [semRule n m prv cur rl]) []

def semIter (n m : Nat) (rules : List Rule) : Nat → List Pred → List Pred
  | 0, s => s
  | k + 1, s => semIter n m rules k (semRound n m rules s)

def okv (a : Nat) : Bool := a == 1 || a == 2

def vok : Rule → Bool
  | .E a b => okv a && okv b
  | .eq a b => okv a && okv b
  | .lt a b => okv a && okv b
  | .ex a _ => okv a
  | _ => true

theorem sel_dig (n t a : Nat) (ha : okv a = true) :
    sel a (dig n t 1) (dig n t 2) = dig n t a := by
  unfold okv at ha
  simp only [Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with rfl | rfl <;> rfl

theorem getD_map_rel (n : Nat) (l : List Pred) (j : Nat) :
    (l.map (rel n)).getD j 0 = rel n (l.getD j fun _ _ => false) := by
  induction l generalizing j with
  | nil => exact (maskOf_false _).symm
  | cons P l ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j

theorem getRel_map (n : Nat) (l : List Pred) (i : Nat) :
    getRel (l.map (rel n)) i = rel n (gp l i) := getD_map_rel n l (i - 1)

theorem tb_rel_enc {n x y : Nat} (P : Pred) (hx : x < n) (hy : y < n) :
    (rel n P).testBit (enc n x y) = P x y := by
  unfold rel
  rw [tb_maskOf, dig_enc1 hx, dig_enc2 hx hy]
  simp [enc_lt hx hy]

theorem tb_rel (n : Nat) (P : Pred) {t : Nat} (ht : t < n ^ 2) :
    (rel n P).testBit t = P (dig n t 1) (dig n t 2) := by
  unfold rel
  rw [tb_maskOf]
  simp [ht]

theorem any_congr' {l : List Nat} {f g : Nat → Bool} (h : ∀ v ∈ l, f v = g v) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun v hv => h v (by simp [hv]))]

theorem eval_rel (n m : Nat) (prv cur : List Pred) (rl : Rule) (h : vok rl = true) :
    evalRule n 2 m (prv.map (rel n)) (cur.map (rel n)) rl = rel n (semRule n m prv cur rl) := by
  cases rl with
  | E a b =>
    simp only [vok, Bool.and_eq_true] at h
    apply maskOf_ext; intro t _
    show adj m (dig n t a) (dig n t b) = adj m (sel a _ _) (sel b _ _)
    rw [sel_dig n t a h.1, sel_dig n t b h.2]
  | eq a b =>
    simp only [vok, Bool.and_eq_true] at h
    apply maskOf_ext; intro t _
    show (dig n t a == dig n t b) = (sel a _ _ == sel b _ _)
    rw [sel_dig n t a h.1, sel_dig n t b h.2]
  | lt a b =>
    simp only [vok, Bool.and_eq_true] at h
    apply maskOf_ext; intro t _
    show decide (dig n t a < dig n t b) = decide (sel a _ _ < sel b _ _)
    rw [sel_dig n t a h.1, sel_dig n t b h.2]
  | and i k =>
    show getRel _ i &&& getRel _ k = _
    rw [getRel_map, getRel_map]
    exact and_maskOf _ _ _
  | or i k =>
    show getRel _ i ||| getRel _ k = _
    rw [getRel_map, getRel_map]
    exact or_maskOf _ _ _
  | not i =>
    show (2 ^ (n ^ 2) - 1) ^^^ getRel _ i = _
    rw [getRel_map]
    exact not_maskOf _ _
  | ex a i =>
    simp only [vok] at h
    show maskOf (n ^ 2) (fun t => (List.range n).any fun v => Nat.testBit (getRel _ i) (setDig n t a v)) = _
    rw [getRel_map]
    apply maskOf_ext; intro t ht
    obtain ⟨x, y, hx, hy, rfl⟩ := enc_of_lt ht
    show _ = (List.range n).any fun v => upd (gp cur i) a v (dig n (enc n x y) 1) (dig n (enc n x y) 2)
    rw [dig_enc1 hx, dig_enc2 hx hy]
    apply any_congr'; intro v hv; rw [List.mem_range] at hv
    unfold okv at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · rw [setDig_enc1 v hx, tb_rel_enc _ hv hy]; rfl
    · rw [setDig_enc2 v hx hy, tb_rel_enc _ hx hv]; rfl
  | prev i =>
    show getRel _ i = _
    exact getRel_map n prv i

theorem fold_rel (n m : Nat) (prv : List Pred) : ∀ (rules : List Rule) (cur : List Pred),
    rules.all vok = true →
    rules.foldl (fun c rl => c ++ [evalRule n 2 m (prv.map (rel n)) c rl]) (cur.map (rel n)) =
    (rules.foldl (fun c rl => c ++ [semRule n m prv c rl]) cur).map (rel n)
  | [], _, _ => rfl
  | rl :: rest, cur, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons]
    rw [eval_rel n m prv cur rl h.1]
    rw [show cur.map (rel n) ++ [rel n (semRule n m prv cur rl)] =
      (cur ++ [semRule n m prv cur rl]).map (rel n) by simp]
    exact fold_rel n m prv rest _ h.2

theorem round_rel (n m : Nat) (rules : List Rule) (prv : List Pred) (h : rules.all vok = true) :
    UniformTemplate.round n 2 m rules (prv.map (rel n)) = (semRound n m rules prv).map (rel n) :=
  fold_rel n m prv rules [] h

theorem iter_rel (n m : Nat) (rules : List Rule) (h : rules.all vok = true) :
    ∀ k (P : List Pred), iter n 2 m rules k (P.map (rel n)) = (semIter n m rules k P).map (rel n)
  | 0, _ => rfl
  | k + 1, P => by
    show iter n 2 m rules k (UniformTemplate.round n 2 m rules (P.map (rel n))) = _
    rw [round_rel n m rules P h]
    exact iter_rel n m rules h k _

theorem semIter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Pred),
    semIter n m rl (k + 1) s = semRound n m rl (semIter n m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (semRound n m rl s)

theorem upd1 (P : Pred) (v x y : Nat) : upd P 1 v x y = P v y := rfl
theorem upd2 (P : Pred) (v x y : Nat) : upd P 2 v x y = P x v := rfl

theorem getD_mid (c t : List Pred) (s d : Pred) : (c ++ s :: t).getD c.length d = s := by
  induction c with
  | nil => rfl
  | cons a c ih => simp only [List.cons_append, List.length_cons, List.getD_cons_succ]; exact ih

theorem take_mid (c t : List Pred) : (c ++ t).take c.length = c := by
  induction c with
  | nil => rfl
  | cons a c ih => simp only [List.cons_append, List.length_cons, List.take_succ_cons, ih]

theorem fold_pre (n m : Nat) (P : List Pred) : ∀ (rs : List Rule) (c : List Pred),
    ∃ t, rs.foldl (fun cur rl => cur ++ [semRule n m P cur rl]) c = c ++ t
  | [], c => ⟨[], by simp⟩
  | r :: rest, c => by
    obtain ⟨t, ht⟩ := fold_pre n m P rest (c ++ [semRule n m P c r])
    exact ⟨semRule n m P c r :: t, by rw [List.foldl_cons, ht]; simp⟩

theorem fold_get (n m : Nat) (P : List Pred) : ∀ (rs : List Rule) (c : List Pred) (i : Nat),
    i < rs.length →
    (rs.foldl (fun cur rl => cur ++ [semRule n m P cur rl]) c).getD (c.length + i)
      (fun _ _ => false) =
    semRule n m P ((rs.foldl (fun cur rl => cur ++ [semRule n m P cur rl]) c).take (c.length + i))
      (rs.getD i (Rule.prev 0))
  | [], _, _, h => absurd h (by simp)
  | r :: rest, c, 0, _ => by
    obtain ⟨t, ht⟩ := fold_pre n m P rest (c ++ [semRule n m P c r])
    rw [List.foldl_cons, ht, List.append_assoc, List.singleton_append, Nat.add_zero, getD_mid,
      take_mid]
    rfl
  | r :: rest, c, i + 1, h => by
    rw [List.foldl_cons]
    have := fold_get n m P rest (c ++ [semRule n m P c r]) i (by simp at h; omega)
    simp only [List.length_append, List.length_singleton] at this
    rw [show c.length + (i + 1) = c.length + 1 + i by omega, this, List.getD_cons_succ]

theorem getD_take' (l : List Pred) (d : Pred) : ∀ k j, j < k → (l.take k).getD j d = l.getD j d := by
  induction l with
  | nil => intro k j _; simp
  | cons a l ih =>
    intro k j h
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.take_succ_cons, List.getD_cons_succ]
        exact ih k j (by omega)

theorem gp_take (l : List Pred) (k j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ k) :
    gp (l.take k) j = gp l j := getD_take' l _ k (j - 1) (by omega)

def rok (k i : Nat) : Bool := decide (1 ≤ i ∧ i ≤ k)

def refsOK (k : Nat) : Rule → Bool
  | .E _ _ => true
  | .eq _ _ => true
  | .lt _ _ => true
  | .and i j => rok k i && rok k j
  | .or i j => rok k i && rok k j
  | .not i => rok k i
  | .ex _ i => rok k i
  | .prev _ => true

theorem semRule_take (n m : Nat) (P l : List Pred) (k : Nat) (r : Rule) (h : refsOK k r = true) :
    semRule n m P (l.take k) r = semRule n m P l r := by
  cases r with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i j =>
    simp only [refsOK, rok, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [semRule, gp_take l k i h.1.1 h.1.2, gp_take l k j h.2.1 h.2.2]
  | or i j =>
    simp only [refsOK, rok, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [semRule, gp_take l k i h.1.1 h.1.2, gp_take l k j h.2.1 h.2.2]
  | not i =>
    simp only [refsOK, rok, decide_eq_true_eq] at h
    simp only [semRule, gp_take l k i h.1 h.2]
  | ex a i =>
    simp only [refsOK, rok, decide_eq_true_eq] at h
    simp only [semRule, gp_take l k i h.1 h.2]
  | prev i => rfl

theorem bnot_iff {b : Bool} {p : Prop} (h : b = true ↔ p) : ((!b) = true ↔ ¬ p) := by
  rw [← h]; cases b <;> simp

theorem band_iff {b c : Bool} {p q : Prop} (h1 : b = true ↔ p) (h2 : c = true ↔ q) :
    ((b && c) = true ↔ p ∧ q) := by
  rw [Bool.and_eq_true, h1, h2]

theorem bor_iff {b c : Bool} {p q : Prop} (h1 : b = true ↔ p) (h2 : c = true ↔ q) :
    ((b || c) = true ↔ p ∨ q) := by
  rw [Bool.or_eq_true, h1, h2]

theorem bany_iff {n : Nat} {f : Nat → Bool} {p : Nat → Prop} (h : ∀ v, v < n → (f v = true ↔ p v)) :
    ((List.range n).any f = true ↔ ∃ v, v < n ∧ p v) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h'⟩
    rw [List.mem_range] at hv
    exact ⟨v, hv, (h v hv).1 h'⟩
  · rintro ⟨v, hv, h'⟩
    exact ⟨v, List.mem_range.2 hv, (h v hv).2 h'⟩

def Seg (n : Nat) (F : Pred) (a : Nat) : Prop := ∀ x y, x < n → y < n → (F x y = true ↔ x < a)

theorem succ_mod {n : Nat} (hn : 0 < n) (j : Nat) :
    (j + 1) % n = (if j % n + 1 < n then j % n + 1 else 0) ∧
    (j + 1) / n = (if j % n + 1 < n then j / n else j / n + 1) := by
  have h := Nat.div_add_mod j n
  have hr := Nat.mod_lt j hn
  split_ifs with hlt
  · have e : j + 1 = (j % n + 1) + n * (j / n) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  · have e : j + 1 = n * (j / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hn]
    exact ⟨rfl, rfl⟩

def rules : List Rule :=
  [Rule.eq 1 1, Rule.lt 2 1, Rule.ex 2 2, Rule.not 3, Rule.prev 1, Rule.eq 1 2, Rule.prev 23, Rule.not 7, Rule.ex 1 8, Rule.not 9, Rule.and 6 7, Rule.ex 1 11, Rule.not 12, Rule.and 2 13, Rule.ex 2 14, Rule.not 15, Rule.or 7 16, Rule.and 17 9, Rule.not 1, Rule.and 7 19, Rule.and 18 1, Rule.or 20 21, Rule.or 4 22, Rule.prev 41, Rule.not 24, Rule.ex 1 25, Rule.not 26, Rule.and 6 24, Rule.ex 1 28, Rule.not 29, Rule.and 2 30, Rule.ex 2 31, Rule.not 32, Rule.or 24 33, Rule.and 34 26, Rule.and 1 10, Rule.not 36, Rule.and 24 37, Rule.and 35 36, Rule.or 38 39, Rule.or 4 40]

theorem rules_len : rules.length = 41 := rfl
theorem rules_vok : rules.all vok = true := by decide
theorem rules_refs : ∀ i, i < 41 → refsOK i (rules.getD i (Rule.prev 0)) = true := by decide

theorem gpT (n m : Nat) (P : List Pred) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 41) :
    gp (semRound n m rules P) i =
      semRule n m P (semRound n m rules P) (rules.getD (i - 1) (Rule.prev 0)) := by
  have hi : i - 1 < rules.length := by rw [rules_len]; omega
  have hg := fold_get n m P rules [] (i - 1) hi
  simp only [List.length_nil, Nat.zero_add] at hg
  unfold gp semRound
  rw [hg]
  exact semRule_take n m P _ (i - 1) _ (rules_refs (i - 1) (by omega))

theorem t1 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 1 x y = (x == x) := by
  rw [gpT n m P 1 (by omega) (by omega)]; rfl

theorem t2 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 2 x y = decide (y < x) := by
  rw [gpT n m P 2 (by omega) (by omega)]; rfl

theorem t3 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 3 x y = (List.range n).any fun v => gp (semRound n m rules P) 2 x v := by
  rw [gpT n m P 3 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y

theorem t4 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 4 x y = !gp (semRound n m rules P) 3 x y := by
  rw [gpT n m P 4 (by omega) (by omega)]; rfl

theorem t5 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 5 x y = gp P 1 x y := by
  rw [gpT n m P 5 (by omega) (by omega)]; rfl

theorem t6 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 6 x y = (x == y) := by
  rw [gpT n m P 6 (by omega) (by omega)]; rfl

theorem t7 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 7 x y = gp P 23 x y := by
  rw [gpT n m P 7 (by omega) (by omega)]; rfl

theorem t8 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 8 x y = !gp (semRound n m rules P) 7 x y := by
  rw [gpT n m P 8 (by omega) (by omega)]; rfl

theorem t9 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 9 x y = (List.range n).any fun v => gp (semRound n m rules P) 8 v y := by
  rw [gpT n m P 9 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t10 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 10 x y = !gp (semRound n m rules P) 9 x y := by
  rw [gpT n m P 10 (by omega) (by omega)]; rfl

theorem t11 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 11 x y = (gp (semRound n m rules P) 6 x y && gp (semRound n m rules P) 7 x y) := by
  rw [gpT n m P 11 (by omega) (by omega)]; rfl

theorem t12 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 12 x y = (List.range n).any fun v => gp (semRound n m rules P) 11 v y := by
  rw [gpT n m P 12 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t13 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 13 x y = !gp (semRound n m rules P) 12 x y := by
  rw [gpT n m P 13 (by omega) (by omega)]; rfl

theorem t14 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 14 x y = (gp (semRound n m rules P) 2 x y && gp (semRound n m rules P) 13 x y) := by
  rw [gpT n m P 14 (by omega) (by omega)]; rfl

theorem t15 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 15 x y = (List.range n).any fun v => gp (semRound n m rules P) 14 x v := by
  rw [gpT n m P 15 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y

theorem t16 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 16 x y = !gp (semRound n m rules P) 15 x y := by
  rw [gpT n m P 16 (by omega) (by omega)]; rfl

theorem t17 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 17 x y = (gp (semRound n m rules P) 7 x y || gp (semRound n m rules P) 16 x y) := by
  rw [gpT n m P 17 (by omega) (by omega)]; rfl

theorem t18 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 18 x y = (gp (semRound n m rules P) 17 x y && gp (semRound n m rules P) 9 x y) := by
  rw [gpT n m P 18 (by omega) (by omega)]; rfl

theorem t19 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 19 x y = !gp (semRound n m rules P) 1 x y := by
  rw [gpT n m P 19 (by omega) (by omega)]; rfl

theorem t20 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 20 x y = (gp (semRound n m rules P) 7 x y && gp (semRound n m rules P) 19 x y) := by
  rw [gpT n m P 20 (by omega) (by omega)]; rfl

theorem t21 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 21 x y = (gp (semRound n m rules P) 18 x y && gp (semRound n m rules P) 1 x y) := by
  rw [gpT n m P 21 (by omega) (by omega)]; rfl

theorem t22 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 22 x y = (gp (semRound n m rules P) 20 x y || gp (semRound n m rules P) 21 x y) := by
  rw [gpT n m P 22 (by omega) (by omega)]; rfl

theorem t23 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 23 x y = (gp (semRound n m rules P) 4 x y || gp (semRound n m rules P) 22 x y) := by
  rw [gpT n m P 23 (by omega) (by omega)]; rfl

theorem t24 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 24 x y = gp P 41 x y := by
  rw [gpT n m P 24 (by omega) (by omega)]; rfl

theorem t25 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 25 x y = !gp (semRound n m rules P) 24 x y := by
  rw [gpT n m P 25 (by omega) (by omega)]; rfl

theorem t26 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 26 x y = (List.range n).any fun v => gp (semRound n m rules P) 25 v y := by
  rw [gpT n m P 26 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t27 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 27 x y = !gp (semRound n m rules P) 26 x y := by
  rw [gpT n m P 27 (by omega) (by omega)]; rfl

theorem t28 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 28 x y = (gp (semRound n m rules P) 6 x y && gp (semRound n m rules P) 24 x y) := by
  rw [gpT n m P 28 (by omega) (by omega)]; rfl

theorem t29 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 29 x y = (List.range n).any fun v => gp (semRound n m rules P) 28 v y := by
  rw [gpT n m P 29 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t30 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 30 x y = !gp (semRound n m rules P) 29 x y := by
  rw [gpT n m P 30 (by omega) (by omega)]; rfl

theorem t31 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 31 x y = (gp (semRound n m rules P) 2 x y && gp (semRound n m rules P) 30 x y) := by
  rw [gpT n m P 31 (by omega) (by omega)]; rfl

theorem t32 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 32 x y = (List.range n).any fun v => gp (semRound n m rules P) 31 x v := by
  rw [gpT n m P 32 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y

theorem t33 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 33 x y = !gp (semRound n m rules P) 32 x y := by
  rw [gpT n m P 33 (by omega) (by omega)]; rfl

theorem t34 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 34 x y = (gp (semRound n m rules P) 24 x y || gp (semRound n m rules P) 33 x y) := by
  rw [gpT n m P 34 (by omega) (by omega)]; rfl

theorem t35 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 35 x y = (gp (semRound n m rules P) 34 x y && gp (semRound n m rules P) 26 x y) := by
  rw [gpT n m P 35 (by omega) (by omega)]; rfl

theorem t36 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 36 x y = (gp (semRound n m rules P) 1 x y && gp (semRound n m rules P) 10 x y) := by
  rw [gpT n m P 36 (by omega) (by omega)]; rfl

theorem t37 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 37 x y = !gp (semRound n m rules P) 36 x y := by
  rw [gpT n m P 37 (by omega) (by omega)]; rfl

theorem t38 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 38 x y = (gp (semRound n m rules P) 24 x y && gp (semRound n m rules P) 37 x y) := by
  rw [gpT n m P 38 (by omega) (by omega)]; rfl

theorem t39 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 39 x y = (gp (semRound n m rules P) 35 x y && gp (semRound n m rules P) 36 x y) := by
  rw [gpT n m P 39 (by omega) (by omega)]; rfl

theorem t40 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 40 x y = (gp (semRound n m rules P) 38 x y || gp (semRound n m rules P) 39 x y) := by
  rw [gpT n m P 40 (by omega) (by omega)]; rfl

theorem t41 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 41 x y = (gp (semRound n m rules P) 4 x y || gp (semRound n m rules P) 40 x y) := by
  rw [gpT n m P 41 (by omega) (by omega)]; rfl

theorem core (n m : Nat) (P : List Pred) (a b : Nat) (hA : Seg n (gp P 23) a) (hB : Seg n (gp P 41) b) :
    ∀ x y, x < n → y < n →
    (gp (semRound n m rules P) 23 x y = true ↔ x = 0 ∨ (x < a ∨ ¬ a < x) ∧ a < n) ∧
    (gp (semRound n m rules P) 41 x y = true ↔ x = 0 ∨ ((x < b ∧ ¬ ¬ a < n) ∨
      (((x < b ∨ ¬ b < x) ∧ b < n) ∧ ¬ a < n))) := by
  have f1 : ∀ x y, gp (semRound n m rules P) 1 x y = true := by
    intro x y; rw [t1]; simp
  have f2 : ∀ x y, (gp (semRound n m rules P) 2 x y = true ↔ y < x) := by
    intro x y; rw [t2]; simp
  have f3 : ∀ x y, x < n → (gp (semRound n m rules P) 3 x y = true ↔ 0 < x) := by
    intro x y hx
    rw [t3, bany_iff (fun v _ => f2 x v)]
    constructor
    · rintro ⟨v, _, h⟩; omega
    · intro h; exact ⟨0, by omega, h⟩
  have f4 : ∀ x y, x < n → (gp (semRound n m rules P) 4 x y = true ↔ x = 0) := by
    intro x y hx
    rw [t4, bnot_iff (f3 x y hx)]
    constructor <;> intro h <;> omega
  have f6 : ∀ x y, (gp (semRound n m rules P) 6 x y = true ↔ x = y) := by
    intro x y; rw [t6]; simp
  have f7 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 7 x y = true ↔ x < a) := by
    intro x y hx hy; rw [t7]; exact hA x y hx hy
  have f8 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 8 x y = true ↔ ¬ x < a) := by
    intro x y hx hy; rw [t8, bnot_iff (f7 x y hx hy)]
  have f9 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 9 x y = true ↔ a < n) := by
    intro x y hx hy
    rw [t9, bany_iff (fun v hv => f8 v y hv hy)]
    constructor
    · rintro ⟨v, hv, h⟩; omega
    · intro h; exact ⟨a, h, by omega⟩
  have f10 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 10 x y = true ↔ ¬ a < n) := by
    intro x y hx hy; rw [t10, bnot_iff (f9 x y hx hy)]
  have f11 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 11 x y = true ↔ x = y ∧ x < a) := by
    intro x y hx hy; rw [t11, band_iff (f6 x y) (f7 x y hx hy)]
  have f12 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 12 x y = true ↔ y < a) := by
    intro x y hx hy
    rw [t12, bany_iff (fun v hv => f11 v y hv hy)]
    constructor
    · rintro ⟨v, hv, h1, h2⟩; omega
    · intro h; exact ⟨y, hy, rfl, h⟩
  have f13 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 13 x y = true ↔ ¬ y < a) := by
    intro x y hx hy; rw [t13, bnot_iff (f12 x y hx hy)]
  have f14 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 14 x y = true ↔ y < x ∧ ¬ y < a) := by
    intro x y hx hy; rw [t14, band_iff (f2 x y) (f13 x y hx hy)]
  have f15 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 15 x y = true ↔ a < x) := by
    intro x y hx hy
    rw [t15, bany_iff (fun v hv => f14 x v hx hv)]
    constructor
    · rintro ⟨v, hv, h1, h2⟩; omega
    · intro h; exact ⟨a, by omega, h, by omega⟩
  have f16 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 16 x y = true ↔ ¬ a < x) := by
    intro x y hx hy; rw [t16, bnot_iff (f15 x y hx hy)]
  have f17 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 17 x y = true ↔ x < a ∨ ¬ a < x) := by
    intro x y hx hy; rw [t17, bor_iff (f7 x y hx hy) (f16 x y hx hy)]
  have f18 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 18 x y = true ↔ (x < a ∨ ¬ a < x) ∧ a < n) := by
    intro x y hx hy; rw [t18, band_iff (f17 x y hx hy) (f9 x y hx hy)]
  have f19 : ∀ x y, gp (semRound n m rules P) 19 x y = false := by
    intro x y; rw [t19]; simp [f1 x y]
  have f20 : ∀ x y, gp (semRound n m rules P) 20 x y = false := by
    intro x y; rw [t20]; simp [f19 x y]
  have f21 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 21 x y = true ↔ (x < a ∨ ¬ a < x) ∧ a < n) := by
    intro x y hx hy; rw [t21, f1 x y, Bool.and_true]; exact f18 x y hx hy
  have f22 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 22 x y = true ↔ (x < a ∨ ¬ a < x) ∧ a < n) := by
    intro x y hx hy; rw [t22, f20 x y, Bool.false_or]; exact f21 x y hx hy
  have f23 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 23 x y = true ↔ x = 0 ∨ (x < a ∨ ¬ a < x) ∧ a < n) := by
    intro x y hx hy; rw [t23, bor_iff (f4 x y hx) (f22 x y hx hy)]
  have f24 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 24 x y = true ↔ x < b) := by
    intro x y hx hy; rw [t24]; exact hB x y hx hy
  have f25 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 25 x y = true ↔ ¬ x < b) := by
    intro x y hx hy; rw [t25, bnot_iff (f24 x y hx hy)]
  have f26 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 26 x y = true ↔ b < n) := by
    intro x y hx hy
    rw [t26, bany_iff (fun v hv => f25 v y hv hy)]
    constructor
    · rintro ⟨v, hv, h⟩; omega
    · intro h; exact ⟨b, h, by omega⟩
  have f28 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 28 x y = true ↔ x = y ∧ x < b) := by
    intro x y hx hy; rw [t28, band_iff (f6 x y) (f24 x y hx hy)]
  have f29 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 29 x y = true ↔ y < b) := by
    intro x y hx hy
    rw [t29, bany_iff (fun v hv => f28 v y hv hy)]
    constructor
    · rintro ⟨v, hv, h1, h2⟩; omega
    · intro h; exact ⟨y, hy, rfl, h⟩
  have f30 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 30 x y = true ↔ ¬ y < b) := by
    intro x y hx hy; rw [t30, bnot_iff (f29 x y hx hy)]
  have f31 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 31 x y = true ↔ y < x ∧ ¬ y < b) := by
    intro x y hx hy; rw [t31, band_iff (f2 x y) (f30 x y hx hy)]
  have f32 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 32 x y = true ↔ b < x) := by
    intro x y hx hy
    rw [t32, bany_iff (fun v hv => f31 x v hx hv)]
    constructor
    · rintro ⟨v, hv, h1, h2⟩; omega
    · intro h; exact ⟨b, by omega, h, by omega⟩
  have f33 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 33 x y = true ↔ ¬ b < x) := by
    intro x y hx hy; rw [t33, bnot_iff (f32 x y hx hy)]
  have f34 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 34 x y = true ↔ x < b ∨ ¬ b < x) := by
    intro x y hx hy; rw [t34, bor_iff (f24 x y hx hy) (f33 x y hx hy)]
  have f35 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 35 x y = true ↔ (x < b ∨ ¬ b < x) ∧ b < n) := by
    intro x y hx hy; rw [t35, band_iff (f34 x y hx hy) (f26 x y hx hy)]
  have f36 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 36 x y = true ↔ ¬ a < n) := by
    intro x y hx hy; rw [t36, f1 x y, Bool.true_and]; exact f10 x y hx hy
  have f37 : ∀ x y, x < n → y < n → (gp (semRound n m rules P) 37 x y = true ↔ ¬ ¬ a < n) := by
    intro x y hx hy; rw [t37, bnot_iff (f36 x y hx hy)]
  have f38 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 38 x y = true ↔ x < b ∧ ¬ ¬ a < n) := by
    intro x y hx hy; rw [t38, band_iff (f24 x y hx hy) (f37 x y hx hy)]
  have f39 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 39 x y = true ↔ ((x < b ∨ ¬ b < x) ∧ b < n) ∧ ¬ a < n) := by
    intro x y hx hy; rw [t39, band_iff (f35 x y hx hy) (f36 x y hx hy)]
  have f40 : ∀ x y, x < n → y < n →
      (gp (semRound n m rules P) 40 x y = true ↔ (x < b ∧ ¬ ¬ a < n) ∨
        (((x < b ∨ ¬ b < x) ∧ b < n) ∧ ¬ a < n)) := by
    intro x y hx hy; rw [t40, bor_iff (f38 x y hx hy) (f39 x y hx hy)]
  intro x y hx hy
  refine ⟨f23 x y hx hy, ?_⟩
  rw [t41, bor_iff (f4 x y hx) (f40 x y hx hy)]

def P0 : List Pred := rules.map fun _ => fun _ _ => false

theorem init_eq (n : Nat) : (rules.map fun _ => (0 : Nat)) = P0.map (rel n) := by
  unfold P0
  rw [List.map_map]
  apply List.map_congr_left
  intro _ _
  exact (maskOf_false _).symm

theorem inv (n m : Nat) (hn : 1 ≤ n) : ∀ j : Nat,
    Seg n (gp (semIter n m rules (j + 1) P0) 23) (j % n + 1) ∧
    Seg n (gp (semIter n m rules (j + 1) P0) 41) (j / n % n + 1) := by
  intro j
  induction j with
  | zero =>
    have h0 : Seg n (gp P0 23) 0 := by
      intro x y _ _
      have : gp P0 23 x y = false := rfl
      rw [this]; simp
    have h0' : Seg n (gp P0 41) 0 := by
      intro x y _ _
      have : gp P0 41 x y = false := rfl
      rw [this]; simp
    have hc := core n m P0 0 0 h0 h0'
    rw [semIter_succ']
    show Seg n (gp (semRound n m rules P0) 23) (0 % n + 1) ∧ Seg n (gp (semRound n m rules P0) 41) (0 / n % n + 1)
    rw [Nat.zero_mod, Nat.zero_div, Nat.zero_mod]
    constructor
    · intro x y hx hy
      rw [(hc x y hx hy).1]
      constructor <;> intro h <;> omega
    · intro x y hx hy
      rw [(hc x y hx hy).2]
      constructor <;> intro h <;> omega
  | succ j ih =>
    have hc := core n m _ _ _ ih.1 ih.2
    rw [semIter_succ']
    obtain ⟨m1, d1⟩ := succ_mod (show 0 < n by omega) j
    obtain ⟨m2, _⟩ := succ_mod (show 0 < n by omega) (j / n)
    have hr := Nat.mod_lt j (show 0 < n by omega)
    have hq := Nat.mod_lt (j / n) (show 0 < n by omega)
    constructor
    · intro x y hx hy
      rw [(hc x y hx hy).1, m1]
      split_ifs with h1
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
    · intro x y hx hy
      rw [(hc x y hx hy).2, d1]
      split_ifs with h1
      · constructor <;> intro h <;> omega
      · rw [m2]
        split_ifs with h2
        · constructor <;> intro h <;> omega
        · constructor <;> intro h <;> omega

theorem main (n m k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) : ∀ t : Nat, t < n ^ 2 →
    (Nat.testBit (getRel (iter n 2 m rules k (rules.map fun _ => 0)) 23) t = true ↔ dig n t 1 ≤ (k - 1) % n) ∧
    (Nat.testBit (getRel (iter n 2 m rules k (rules.map fun _ => 0)) 41) t = true ↔ dig n t 1 ≤ ((k - 1) / n) % n) := by
  intro t ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, init_eq n, iter_rel n m rules rules_vok, getRel_map, getRel_map,
    tb_rel n _ ht, tb_rel n _ ht]
  have hx : dig n t 1 < n := Nat.mod_lt _ (by omega)
  have hy : dig n t 2 < n := Nat.mod_lt _ (by omega)
  obtain ⟨h1, h2⟩ := inv n m hn j
  rw [h1 _ _ hx hy, h2 _ _ hx hy]
  constructor
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

end PEqualNP.Outside.L_lib_24833_aux

theorem PEqualNP.Outside.L_lib_24833 : ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.and 6 24, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.or 24 33, PEqualNP.UniformTemplate.Rule.and 34 26, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 24 37, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.or 38 39, PEqualNP.UniformTemplate.Rule.or 4 40]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 23) t = true ↔ PEqualNP.UniformTemplate.dig n t 1 ≤ (k - 1) % n) ∧
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 41) t = true ↔ PEqualNP.UniformTemplate.dig n t 1 ≤ ((k - 1) / n) % n) := by
  intro n m k hn hk
  exact PEqualNP.Outside.L_lib_24833_aux.main n m k hn hk
