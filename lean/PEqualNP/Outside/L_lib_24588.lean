import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24588_aux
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

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t, t < N → p t = true := by
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [tb_maskOf, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

def enc (n x y : Nat) : Nat := x + n * y

theorem dig_enc1 {n x y : Nat} (hx : x < n) : dig n (enc n x y) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem dig_enc2 {n x y : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y) 2 = y := by
  have : dig n (enc n x y) 2 = (enc n x y / n) % n := by simp [dig]
  rw [this]
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_eq_of_lt hy]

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

def Lf (n m x : Nat) : Bool := !((List.range n).any fun v => (decide (v < x) && !adj m x v))

def Rn (f : Nat → Bool) (n y : Nat) : Bool := (List.range n).any fun v => ((v == y) && f v)

def Up (f : Nat → Bool) (n x : Nat) : Bool := (List.range n).any fun v => (decide (v < x) && Rn f n v)

def D1f (n m x : Nat) : Bool := Lf n m x && Up (Lf n m) n x
def D2f (n m x : Nat) : Bool := Lf n m x && Up (D1f n m) n x
def D3f (n m x : Nat) : Bool := Lf n m x && Up (D2f n m) n x
def Ans (n m : Nat) : Bool := !((List.range n).any fun v => D3f n m v)

def rules : List Rule :=
  [Rule.lt 2 1, Rule.E 1 2, Rule.not 2, Rule.and 1 3, Rule.ex 2 4, Rule.not 5,
   Rule.eq 1 2, Rule.and 7 6, Rule.ex 1 8, Rule.and 1 9, Rule.ex 2 10, Rule.and 6 11,
   Rule.and 7 12, Rule.ex 1 13, Rule.and 1 14, Rule.ex 2 15, Rule.and 6 16,
   Rule.and 7 17, Rule.ex 1 18, Rule.and 1 19, Rule.ex 2 20, Rule.and 6 21,
   Rule.ex 1 22, Rule.not 23]

theorem rules_wf : WellFormed 2 true rules = true := by decide
theorem rules_len : rules.length = 24 := rfl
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

theorem rules_refs : ∀ i, i < 24 → refsOK i (rules.getD i (Rule.prev 0)) = true := by decide

theorem gpT (n m : Nat) (P : List Pred) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 24) :
    gp (semRound n m rules P) i =
      semRule n m P (semRound n m rules P) (rules.getD (i - 1) (Rule.prev 0)) := by
  have hi : i - 1 < rules.length := by rw [rules_len]; omega
  have hg := fold_get n m P rules [] (i - 1) hi
  simp only [List.length_nil, Nat.zero_add] at hg
  unfold gp semRound
  rw [hg]
  exact semRule_take n m P _ (i - 1) _ (rules_refs (i - 1) (by omega))

theorem t1 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 1 x y = decide (y < x) := by
  rw [gpT n m P 1 (by omega) (by omega)]; rfl

theorem t2 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 2 x y = adj m x y := by
  rw [gpT n m P 2 (by omega) (by omega)]; rfl

theorem t3 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 3 x y = !gp (semRound n m rules P) 2 x y := by
  rw [gpT n m P 3 (by omega) (by omega)]; rfl

theorem t4 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 4 x y = (gp (semRound n m rules P) 1 x y && gp (semRound n m rules P) 3 x y) := by
  rw [gpT n m P 4 (by omega) (by omega)]; rfl

theorem t5 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 5 x y = (List.range n).any fun v => gp (semRound n m rules P) 4 x v := by
  rw [gpT n m P 5 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y

theorem t6 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 6 x y = !gp (semRound n m rules P) 5 x y := by
  rw [gpT n m P 6 (by omega) (by omega)]; rfl

theorem t7 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 7 x y = (x == y) := by
  rw [gpT n m P 7 (by omega) (by omega)]; rfl

theorem t8 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 8 x y = (gp (semRound n m rules P) 7 x y && gp (semRound n m rules P) 6 x y) := by
  rw [gpT n m P 8 (by omega) (by omega)]; rfl

theorem t9 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 9 x y = (List.range n).any fun v => gp (semRound n m rules P) 8 v y := by
  rw [gpT n m P 9 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t10 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 10 x y = (gp (semRound n m rules P) 1 x y && gp (semRound n m rules P) 9 x y) := by
  rw [gpT n m P 10 (by omega) (by omega)]; rfl

theorem t11 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 11 x y = (List.range n).any fun v => gp (semRound n m rules P) 10 x v := by
  rw [gpT n m P 11 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y

theorem t12 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 12 x y = (gp (semRound n m rules P) 6 x y && gp (semRound n m rules P) 11 x y) := by
  rw [gpT n m P 12 (by omega) (by omega)]; rfl

theorem t13 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 13 x y = (gp (semRound n m rules P) 7 x y && gp (semRound n m rules P) 12 x y) := by
  rw [gpT n m P 13 (by omega) (by omega)]; rfl

theorem t14 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 14 x y = (List.range n).any fun v => gp (semRound n m rules P) 13 v y := by
  rw [gpT n m P 14 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t15 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 15 x y = (gp (semRound n m rules P) 1 x y && gp (semRound n m rules P) 14 x y) := by
  rw [gpT n m P 15 (by omega) (by omega)]; rfl

theorem t16 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 16 x y = (List.range n).any fun v => gp (semRound n m rules P) 15 x v := by
  rw [gpT n m P 16 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y

theorem t17 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 17 x y = (gp (semRound n m rules P) 6 x y && gp (semRound n m rules P) 16 x y) := by
  rw [gpT n m P 17 (by omega) (by omega)]; rfl

theorem t18 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 18 x y = (gp (semRound n m rules P) 7 x y && gp (semRound n m rules P) 17 x y) := by
  rw [gpT n m P 18 (by omega) (by omega)]; rfl

theorem t19 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 19 x y = (List.range n).any fun v => gp (semRound n m rules P) 18 v y := by
  rw [gpT n m P 19 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t20 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 20 x y = (gp (semRound n m rules P) 1 x y && gp (semRound n m rules P) 19 x y) := by
  rw [gpT n m P 20 (by omega) (by omega)]; rfl

theorem t21 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 21 x y = (List.range n).any fun v => gp (semRound n m rules P) 20 x v := by
  rw [gpT n m P 21 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y

theorem t22 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 22 x y = (gp (semRound n m rules P) 6 x y && gp (semRound n m rules P) 21 x y) := by
  rw [gpT n m P 22 (by omega) (by omega)]; rfl

theorem t23 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 23 x y = (List.range n).any fun v => gp (semRound n m rules P) 22 v y := by
  rw [gpT n m P 23 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y

theorem t24 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 24 x y = !gp (semRound n m rules P) 23 x y := by
  rw [gpT n m P 24 (by omega) (by omega)]; rfl

theorem s6 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 6 x y = Lf n m x := by
  simp only [t6, t5, t4, t1, t3, t2]
  all_goals rfl

theorem s9 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 9 x y = Rn (Lf n m) n y := by
  simp only [t9, t8, t7, s6]
  all_goals rfl

theorem s12 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 12 x y = D1f n m x := by
  simp only [t12, t11, t10, t1, s9, s6]
  all_goals rfl

theorem s14 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 14 x y = Rn (D1f n m) n y := by
  simp only [t14, t13, t7, s12]
  all_goals rfl

theorem s17 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 17 x y = D2f n m x := by
  simp only [t17, t16, t15, t1, s14, s6]
  all_goals rfl

theorem s19 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 19 x y = Rn (D2f n m) n y := by
  simp only [t19, t18, t7, s17]
  all_goals rfl

theorem s22 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 22 x y = D3f n m x := by
  simp only [t22, t21, t20, t1, s19, s6]
  all_goals rfl

theorem s24 (n m : Nat) (P : List Pred) (x y : Nat) :
    gp (semRound n m rules P) 24 x y = Ans n m := by
  simp only [t24, t23, s22]
  all_goals rfl

def P0 : List Pred := rules.map fun _ => fun _ _ => false

theorem init_eq (n : Nat) : (rules.map fun _ => (0 : Nat)) = P0.map (rel n) := by
  unfold P0
  rw [List.map_map]
  apply List.map_congr_left
  intro _ _
  exact (maskOf_false _).symm

theorem answer_eq (n m : Nat) (hn : 1 ≤ n) : answer n 2 m rules = Ans n m := by
  have hK : 24 * n ^ 2 = (24 * n ^ 2 - 1) + 1 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  have hs : ∀ P, gp (semRound n m rules P) 24 = fun _ _ => Ans n m :=
    fun P => funext fun x => funext fun y => s24 n m P x y
  unfold answer
  simp only [rules_len]
  rw [init_eq n, iter_rel n m rules rules_vok, hK, semIter_succ', getRel_map, hs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  unfold rel
  rw [maskOf_full]
  constructor
  · intro h
    exact h 0 (by have := Nat.one_le_pow 2 n hn; omega)
  · intro h t _
    exact h

/-! semantics on the class -/

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self (m u : Nat) : adj m u u = false := by
  simp [adj]

theorem adj_ne (m u v : Nat) (h : adj m u v = true) : u ≠ v := by
  intro e; subst e; rw [adj_self] at h; exact Bool.false_ne_true h

theorem Lf_iff {n m x : Nat} (hx : x ≤ n) : Lf n m x = true ↔ ∀ y, y < x → adj m x y = true := by
  constructor
  · intro h y hy
    by_contra hne
    have hf : adj m x y = false := by simpa using hne
    have ha : ((List.range n).any fun v => (decide (v < x) && !adj m x v)) = true :=
      List.any_eq_true.2 ⟨y, List.mem_range.2 (by omega), by simp [hy, hf]⟩
    unfold Lf at h
    simp [ha] at h
  · intro h
    unfold Lf
    cases e : (List.range n).any fun v => (decide (v < x) && !adj m x v)
    · rfl
    · exfalso
      obtain ⟨v, _, hv⟩ := List.any_eq_true.1 e
      by_cases hvx : v < x
      · rw [h v hvx] at hv; simp at hv
      · simp [hvx] at hv

theorem Rn_eq {n y : Nat} (f : Nat → Bool) (hy : y < n) : Rn f n y = f y := by
  apply Bool.eq_iff_iff.mpr
  unfold Rn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, _, hv⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    rw [← hv.1]; exact hv.2
  · intro h
    exact ⟨y, List.mem_range.2 hy, by simp [h]⟩

theorem up_iff {n : Nat} (f : Nat → Bool) (x : Nat) (hx : x ≤ n) :
    Up f n x = true ↔ ∃ v, v < x ∧ f v = true := by
  unfold Up
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨v, h.1, ?_⟩
    rw [← Rn_eq f (List.mem_range.1 hv)]
    exact h.2
  · rintro ⟨v, hv, h⟩
    refine ⟨v, List.mem_range.2 (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hv, by rw [Rn_eq f (by omega)]; exact h⟩

def g (n m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => g n m k + if Lf n m k = true then 1 else 0

theorem cnt_iff (n m k : Nat) (f : Nat → Bool)
    (hf : ∀ v, v < n → (f v = true ↔ Lf n m v = true ∧ k ≤ g n m v)) :
    ∀ x, x ≤ n → ((∃ v, v < x ∧ f v = true) ↔ k + 1 ≤ g n m x) := by
  intro x
  induction x with
  | zero => intro _; simp [g]
  | succ x ih =>
    intro hx
    have ih' := ih (by omega)
    have hfx := hf x (by omega)
    constructor
    · rintro ⟨v, hv, h⟩
      by_cases hvx : v < x
      · have := ih'.1 ⟨v, hvx, h⟩
        simp only [g]
        split <;> omega
      · have hve : v = x := by omega
        subst hve
        have := hfx.1 h
        simp only [g]
        rw [if_pos this.1]
        omega
    · intro h
      simp only [g] at h
      by_cases hL : Lf n m x = true
      · rw [if_pos hL] at h
        by_cases hk : k + 1 ≤ g n m x
        · obtain ⟨v, hv, hfv⟩ := ih'.2 hk
          exact ⟨v, by omega, hfv⟩
        · exact ⟨x, by omega, hfx.2 ⟨hL, by omega⟩⟩
      · rw [if_neg hL] at h
        obtain ⟨v, hv, hfv⟩ := ih'.2 (by omega)
        exact ⟨v, by omega, hfv⟩

theorem D1_iff (n m : Nat) : ∀ v, v < n → (D1f n m v = true ↔ Lf n m v = true ∧ 1 ≤ g n m v) := by
  intro v hv
  unfold D1f
  rw [Bool.and_eq_true, up_iff _ v (by omega),
    cnt_iff n m 0 (Lf n m) (fun w _ => by simp) v (by omega)]

theorem D2_iff (n m : Nat) : ∀ v, v < n → (D2f n m v = true ↔ Lf n m v = true ∧ 2 ≤ g n m v) := by
  intro v hv
  unfold D2f
  rw [Bool.and_eq_true, up_iff _ v (by omega), cnt_iff n m 1 (D1f n m) (D1_iff n m) v (by omega)]

theorem D3_iff (n m : Nat) : ∀ v, v < n → (D3f n m v = true ↔ Lf n m v = true ∧ 3 ≤ g n m v) := by
  intro v hv
  unfold D3f
  rw [Bool.and_eq_true, up_iff _ v (by omega), cnt_iff n m 2 (D2f n m) (D2_iff n m) v (by omega)]

theorem Ans_iff (n m : Nat) : Ans n m = true ↔ ∀ v, v < n → ¬ (Lf n m v = true ∧ 3 ≤ g n m v) := by
  constructor
  · intro h v hv hc
    have ha : ((List.range n).any fun v => D3f n m v) = true :=
      List.any_eq_true.2 ⟨v, List.mem_range.2 hv, (D3_iff n m v hv).2 hc⟩
    unfold Ans at h
    simp [ha] at h
  · intro h
    unfold Ans
    cases e : (List.range n).any fun v => D3f n m v
    · rfl
    · exfalso
      obtain ⟨v, hv, h3⟩ := List.any_eq_true.1 e
      exact h v (List.mem_range.1 hv) ((D3_iff n m v (List.mem_range.1 hv)).1 h3)

theorem g_mono (n m a : Nat) : ∀ b, a ≤ b → g n m a ≤ g n m b
  | 0, h => by rw [show a = 0 by omega]
  | b + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · have := g_mono n m a b (by omega)
      simp only [g]
      omega

theorem g_lt (n m a b : Nat) (ha : Lf n m a = true) (h : a < b) : g n m a < g n m b := by
  have h1 := g_mono n m (a + 1) b h
  have e : g n m (a + 1) = g n m a + 1 := by simp only [g]; rw [if_pos ha]
  omega

theorem rep_ex (m u : Nat) : ∃ r, r ≤ u ∧ adj m u r = false := ⟨u, le_refl u, adj_self m u⟩

def rep (m u : Nat) : Nat := Nat.find (rep_ex m u)

theorem rep_le (m u : Nat) : rep m u ≤ u := (Nat.find_spec (rep_ex m u)).1

theorem rep_adj (m u : Nat) : adj m u (rep m u) = false := (Nat.find_spec (rep_ex m u)).2

def Cls (n m : Nat) : Prop :=
  ∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
    adj m u v = false → adj m v w = false → adj m u w = false

theorem rep_leader (n m u : Nat) (H : Cls n m) (hu : u < n) : Lf n m (rep m u) = true := by
  have hle := rep_le m u
  rw [Lf_iff (by omega)]
  intro y hy
  have hmin : ¬ (y ≤ u ∧ adj m u y = false) := Nat.find_min (rep_ex m u) hy
  by_contra hne
  have hf : adj m (rep m u) y = false := by simpa using hne
  apply hmin
  refine ⟨by omega, ?_⟩
  by_cases hru : rep m u = u
  · have := hf
    rwa [hru] at this
  · exact H u (rep m u) y hu (by omega) (by omega) (Ne.symm hru) (by omega) (by omega)
      (rep_adj m u) hf

theorem rep_ne (n m u v : Nat) (H : Cls n m) (hu : u < n) (hv : v < n) (huv : adj m u v = true) :
    rep m u ≠ rep m v := by
  intro e
  have hu' := rep_adj m u
  have hv' := rep_adj m v
  rw [← e] at hv'
  have hne : u ≠ v := adj_ne m u v huv
  have hr : rep m u < n := by have := rep_le m u; omega
  by_cases h1 : rep m u = u
  · rw [h1, adj_symm] at hv'
    rw [hv'] at huv
    exact absurd huv (by decide)
  · by_cases h2 : rep m u = v
    · rw [h2] at hu'
      rw [hu'] at huv
      exact absurd huv (by decide)
    · have := H u (rep m u) v hu hr hv (Ne.symm h1) h2 hne hu' (by rw [adj_symm]; exact hv')
      rw [this] at huv
      exact absurd huv (by decide)

def code (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f 0 % 3 + 3 * code (fun i => f (i + 1)) k

theorem code_lt : ∀ k (f : Nat → Nat), code f k < 3 ^ k
  | 0, _ => by simp [code]
  | k + 1, f => by
    have h := code_lt k (fun i => f (i + 1))
    have h2 : f 0 % 3 < 3 := Nat.mod_lt _ (by omega)
    show f 0 % 3 + 3 * code (fun i => f (i + 1)) k < 3 ^ (k + 1)
    rw [pow_succ]
    omega

theorem code_digit : ∀ k (f : Nat → Nat) u, u < k → code f k / 3 ^ u % 3 = f u % 3
  | 0, _, _, h => absurd h (by omega)
  | k + 1, f, u, h => by
    have h2 : f 0 % 3 < 3 := Nat.mod_lt _ (by omega)
    show (f 0 % 3 + 3 * code (fun i => f (i + 1)) k) / 3 ^ u % 3 = f u % 3
    cases u with
    | zero => simp only [pow_zero, Nat.div_one]; omega
    | succ u =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have e : (f 0 % 3 + 3 * code (fun i => f (i + 1)) k) / 3 = code (fun i => f (i + 1)) k := by
        omega
      rw [e]
      exact code_digit k (fun i => f (i + 1)) u (by omega)

theorem dig3_code (f : Nat → Nat) (k u : Nat) (h : u < k) : dig 3 (code f k) (u + 1) = f u % 3 := by
  unfold dig
  rw [Nat.add_sub_cancel]
  exact code_digit k f u h

theorem threeCol_iff (n m : Nat) : threeCol n m = true ↔
    ∃ c, c < 3 ^ n ∧ ∀ u v, u < n → v < n → adj m u v = true → dig 3 c (u + 1) ≠ dig 3 c (v + 1) := by
  unfold threeCol
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun u v hu hv huv => ?_⟩
    rcases h u hu v hv with h1 | h1
    · rw [h1] at huv; exact absurd huv (by simp)
    · exact h1
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun u hu v hv => ?_⟩
    cases e : adj m u v
    · left; rfl
    · right; exact h u v hu hv e

theorem final (n m : Nat) (hn : 1 ≤ n) (H : Cls n m) : answer n 2 m rules = threeCol n m := by
  rw [answer_eq n m hn]
  apply Bool.eq_iff_iff.mpr
  rw [Ans_iff, threeCol_iff]
  constructor
  · intro hA
    have hf3 : ∀ u, u < n → g n m (rep m u) < 3 := by
      intro u hu
      have hr : rep m u < n := by have := rep_le m u; omega
      have h1 := hA (rep m u) hr
      have hl := rep_leader n m u H hu
      by_contra hc
      exact h1 ⟨hl, by omega⟩
    refine ⟨code (fun u => g n m (rep m u)) n, code_lt n _, fun u v hu hv huv => ?_⟩
    rw [dig3_code _ n u hu, dig3_code _ n v hv]
    have a1 := hf3 u hu
    have a2 := hf3 v hv
    have hne := rep_ne n m u v H hu hv huv
    have lu := rep_leader n m u H hu
    have lv := rep_leader n m v H hv
    show g n m (rep m u) % 3 ≠ g n m (rep m v) % 3
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := g_lt n m _ _ lu h
      omega
    · have := g_lt n m _ _ lv h
      omega
  · rintro ⟨C, _, hC⟩ v hv ⟨hl, h3⟩
    have adjL : ∀ a b, a < n → Lf n m a = true → b < a → adj m a b = true :=
      fun a b ha hla hb => (Lf_iff (le_of_lt ha)).1 hla b hb
    obtain ⟨w2, hw2, hd2⟩ := (cnt_iff n m 2 (D2f n m) (D2_iff n m) v (le_of_lt hv)).2 h3
    obtain ⟨hl2, hg2⟩ := (D2_iff n m w2 (by omega)).1 hd2
    obtain ⟨w1, hw1, hd1⟩ := (cnt_iff n m 1 (D1f n m) (D1_iff n m) w2 (by omega)).2 hg2
    obtain ⟨hl1, hg1⟩ := (D1_iff n m w1 (by omega)).1 hd1
    obtain ⟨w0, hw0, hl0⟩ := (cnt_iff n m 0 (Lf n m) (fun w _ => by simp) w1 (by omega)).2 hg1
    have e1 := hC v w2 hv (by omega) (adjL v w2 hv hl hw2)
    have e2 := hC v w1 hv (by omega) (adjL v w1 hv hl (by omega))
    have e3 := hC v w0 hv (by omega) (adjL v w0 hv hl (by omega))
    have e4 := hC w2 w1 (by omega) (by omega) (adjL w2 w1 (by omega) hl2 hw1)
    have e5 := hC w2 w0 (by omega) (by omega) (adjL w2 w0 (by omega) hl2 (by omega))
    have e6 := hC w1 w0 (by omega) (by omega) (adjL w1 w0 (by omega) hl1 hw0)
    have b0 : dig 3 C (v + 1) < 3 := Nat.mod_lt _ (by omega)
    have b1 : dig 3 C (w2 + 1) < 3 := Nat.mod_lt _ (by omega)
    have b2 : dig 3 C (w1 + 1) < 3 := Nat.mod_lt _ (by omega)
    have b3 : dig 3 C (w0 + 1) < 3 := Nat.mod_lt _ (by omega)
    omega

end PEqualNP.Outside.L_lib_24588_aux

theorem PEqualNP.Outside.L_lib_24588 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧ rules.length ≤ 32 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
      PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false →
      PEqualNP.UniformTemplate.adj m u w = false) →
    PEqualNP.UniformTemplate.answer n 2 m rules = PEqualNP.UniformTemplate.threeCol n m :=
  ⟨PEqualNP.Outside.L_lib_24588_aux.rules, PEqualNP.Outside.L_lib_24588_aux.rules_wf,
    by rw [PEqualNP.Outside.L_lib_24588_aux.rules_len]; omega,
    fun n m hn H => PEqualNP.Outside.L_lib_24588_aux.final n m hn H⟩
