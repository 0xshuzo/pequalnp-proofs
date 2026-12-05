import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24841_aux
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
  have h1 : n * y ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  have h3 : n - 1 + n * (n - 1) + 1 = n ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 2) :
    ∃ x y, x < n ∧ y < n ∧ t = enc n x y := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hn]
    calc t < n ^ 2 := ht
      _ = n * n := by ring
  · unfold enc
    exact (Nat.mod_add_div t n).symm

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
    show _ = (List.range n).any fun v => upd (gp cur i) a v (dig n (enc n x y) 1)
      (dig n (enc n x y) 2)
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

def rules : List Rule :=
  [Rule.eq 1 1, Rule.lt 2 1, Rule.ex 2 2, Rule.not 3, Rule.prev 1, Rule.eq 1 2, Rule.prev 23,
   Rule.not 7, Rule.ex 1 8, Rule.not 9, Rule.and 6 7, Rule.ex 1 11, Rule.not 12, Rule.and 2 13,
   Rule.ex 2 14, Rule.not 15, Rule.or 7 16, Rule.and 17 9, Rule.not 1, Rule.and 7 19,
   Rule.and 18 1, Rule.or 20 21, Rule.or 4 22, Rule.and 1 10, Rule.and 24 5]

theorem rules_len : rules.length = 25 := rfl
theorem rules_vok : rules.all vok = true := by decide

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

theorem rules_refs : ∀ i, i < 25 → refsOK i (rules.getD i (Rule.prev 0)) = true := by decide

theorem gpT (n m : Nat) (P : List Pred) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 25) :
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
    gp (semRound n m rules P) 24 x y = (gp (semRound n m rules P) 1 x y && gp (semRound n m rules P) 10 x y) := by
  rw [gpT n m P 24 (by omega) (by omega)]; rfl

theorem t25 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 25 x y = (gp (semRound n m rules P) 24 x y && gp (semRound n m rules P) 5 x y) := by
  rw [gpT n m P 25 (by omega) (by omega)]; rfl

theorem H1 (n x : Nat) : ((List.range n).any fun v => decide (v < x)) = decide (0 < x ∧ 0 < n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, h⟩; omega
  · intro h; exact ⟨0, h.2, h.1⟩

theorem H2 (n c : Nat) : ((List.range n).any fun v => !decide (v < c)) = decide (c < n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨v, hv, h⟩; omega
  · intro h; exact ⟨c, h, by omega⟩

theorem H3 (n c v : Nat) : ((List.range n).any fun w => (w == v) && decide (w < c)) =
    (decide (v < n) && decide (v < c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨w, hw, h1, h2⟩; subst h1; exact ⟨hw, h2⟩
  · intro h; exact ⟨v, h.1, rfl, h.2⟩

theorem H4 (n c x : Nat) :
    ((List.range n).any fun v => decide (v < x) && !(decide (v < n) && decide (v < c))) =
      decide (c < x ∧ c < n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨v, hv, h1, h2⟩; omega
  · intro h; exact ⟨c, h.2, h.1, Or.inr (by omega)⟩

theorem step (n m : Nat) (hn : 1 ≤ n) (P : List Pred) (c : Nat)
    (hA : ∀ x y, gp P 23 x y = decide (x < c)) (x y : Nat) :
    gp (semRound n m rules P) 23 x y = decide (x < (if c < n then c + 1 else 1)) := by
  simp only [t23, t4, t3, t2, t22, t20, t19, t1, t21, t18, t17, t7, t16, t15, t14, t13, t12,
    t11, t6, t9, t8, hA, H1, H2, H3, H4, beq_self_eq_true, Bool.not_true, Bool.and_false,
    Bool.false_or, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  split <;> omega

def P0 : List Pred := rules.map fun _ => fun _ _ => false

def cc (n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if cc n j < n then cc n j + 1 else 1

theorem good (n m : Nat) (hn : 1 ≤ n) : ∀ j,
    (∀ x y, gp (semIter n m rules j P0) 23 x y = decide (x < cc n j)) ∧
    (∀ x y, gp (semIter n m rules j P0) 1 x y = decide (1 ≤ j)) := by
  intro j
  induction j with
  | zero =>
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · show gp P0 23 x y = decide (x < 0)
      rw [show gp P0 23 = fun _ _ => false from rfl]; simp
    · show gp P0 1 x y = decide (1 ≤ 0)
      rw [show gp P0 1 = fun _ _ => false from rfl]; simp
  | succ j ih =>
    rw [semIter_succ']
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · rw [step n m hn _ (cc n j) ih.1 x y]; rfl
    · rw [t1]; simp

theorem cc_le (n : Nat) (hn : 1 ≤ n) : ∀ j, cc n j ≤ n := by
  intro j
  induction j with
  | zero => show 0 ≤ n; omega
  | succ j ih =>
    show (if cc n j < n then cc n j + 1 else 1) ≤ n
    split <;> omega

theorem succ_mod (n i : Nat) (hn : 1 ≤ n) :
    (i + 1) % n = if i % n + 1 < n then i % n + 1 else 0 := by
  have h1 : i % n + n * (i / n) = i := Nat.mod_add_div i n
  have h2 : i % n < n := Nat.mod_lt i (by omega)
  split
  · rename_i h
    rw [show i + 1 = (i % n + 1) + n * (i / n) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h]
  · rename_i h
    rw [show i + 1 = n * (i / n + 1) by rw [Nat.mul_add, Nat.mul_one]; omega]
    exact Nat.mul_mod_right _ _

theorem cc_succ (n : Nat) (hn : 1 ≤ n) : ∀ i, cc n (i + 1) = i % n + 1 := by
  intro i
  induction i with
  | zero =>
    show (if cc n 0 < n then cc n 0 + 1 else 1) = 0 % n + 1
    simp [cc]
  | succ i ih =>
    show (if cc n (i + 1) < n then cc n (i + 1) + 1 else 1) = (i + 1) % n + 1
    rw [ih, succ_mod n i hn]
    by_cases h : i % n + 1 < n
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]

theorem cc_full (n : Nat) (hn : 1 ≤ n) (i : Nat) : cc n (i + 1) = n ↔ n ∣ i + 1 := by
  rw [cc_succ n hn i, Nat.dvd_iff_mod_eq_zero, succ_mod n i hn]
  have := Nat.mod_lt i (show 0 < n by omega)
  split <;> omega

theorem bit25 (n m k : Nat) (hn : 1 ≤ n) (x y : Nat) :
    gp (semIter n m rules k P0) 25 x y = decide (2 ≤ k ∧ n ∣ (k - 1)) := by
  cases k with
  | zero =>
    show gp P0 25 x y = _
    rw [show gp P0 25 = fun _ _ => false from rfl]; simp
  | succ j =>
    rw [semIter_succ']
    simp only [t25, t24, t1, t10, t9, t8, t5, t7, (good n m hn j).1, (good n m hn j).2, H2,
      beq_self_eq_true, Bool.true_and]
    have hle := cc_le n hn j
    cases j with
    | zero => simp [cc]
    | succ i =>
      have hf := cc_full n hn i
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        show i + 1 + 1 - 1 = i + 1 from rfl]
      constructor
      · rintro ⟨h1, _⟩; exact ⟨by omega, hf.mp (by omega)⟩
      · rintro ⟨_, h2⟩; have := hf.mpr h2; exact ⟨by omega, by omega⟩

theorem init_eq (n : Nat) : (rules.map fun _ => (0 : Nat)) = P0.map (rel n) := by
  unfold P0
  rw [List.map_map]
  congr 1
  funext _
  exact (maskOf_false _).symm

end PEqualNP.Outside.L_lib_24841_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24841_aux in
theorem PEqualNP.Outside.L_lib_24841 : ∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.and 24 5]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) t = true ↔ (2 ≤ k ∧ n ∣ (k - 1))) := by
  intro n m k hn T s t ht
  show Nat.testBit (getRel (iter n 2 m rules k (rules.map fun _ => 0)) 25) t = true ↔
    (2 ≤ k ∧ n ∣ (k - 1))
  rw [init_eq n, iter_rel n m rules rules_vok k, getRel_map]
  obtain ⟨x, y, hx, hy, rfl⟩ := enc_of_lt ht
  rw [tb_rel_enc _ hx hy, bit25 n m k hn]
  simp
