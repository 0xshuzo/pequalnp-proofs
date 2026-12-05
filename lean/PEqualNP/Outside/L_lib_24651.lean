import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24651_aux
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

def enc (n x y z w : Nat) : Nat := x + n * (y + n * (z + n * w))

theorem dig_enc1 {n x y z w : Nat} (hx : x < n) : dig n (enc n x y z w) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z w : Nat} (hx : x < n) : enc n x y z w / n = y + n * (z + n * w) := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z w : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z w) 2 = y := by
  have : dig n (enc n x y z w) 2 = (enc n x y z w / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z w : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z w) 3 = z := by
  have : dig n (enc n x y z w) 3 = (enc n x y z w / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

theorem setDig_enc1 {n x y z w : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z w) 1 v = enc n v y z w := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, Nat.sub_self, pow_zero, Nat.mul_one]
  rw [Nat.add_sub_cancel_left, Nat.add_comm]

theorem setDig_enc2 {n x y z w : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z w) 2 v = enc n x v z w := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * (z + n * w)) = (x + n * n * (z + n * w)) + y * n := by ring
  have h2 : x + n * (v + n * (z + n * w)) = (x + n * n * (z + n * w)) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z w : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z w) 3 v = enc n x y v w := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * (z + n * w)) = (x + n * y + n ^ 3 * w) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * (v + n * w)) = (x + n * y + n ^ 3 * w) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem pow_split {n r : Nat} (hr : 3 ≤ r) : n ^ r = n ^ 3 * n ^ (r - 3) := by
  rw [← pow_add]; congr 1; omega

theorem enc_lt {n r x y z w : Nat} (hr : 3 ≤ r) (hx : x < n) (hy : y < n) (hz : z < n)
    (hw : w < n ^ (r - 3)) : enc n x y z w < n ^ r := by
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have he : enc n x y z w = x + n * (y + n * z) + n ^ 3 * w := by unfold enc; ring
  have h4 := Nat.mul_le_mul_left (n ^ 3) (show w + 1 ≤ n ^ (r - 3) by omega)
  rw [Nat.mul_add, Nat.mul_one, ← pow_split hr] at h4
  rw [he]
  omega

theorem enc_of_lt {n r t : Nat} (hr : 3 ≤ r) (ht : t < n ^ r) :
    ∃ x y z w, x < n ∧ y < n ∧ z < n ∧ w < n ^ (r - 3) ∧ t = enc n x y z w := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [zero_pow (by omega)] at ht; omega
    · exact h
  refine ⟨t % n, t / n % n, t / n / n % n, t / n / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn,
    Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ r := ht
      _ = _ := by rw [pow_split hr]; ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    have e3 := Nat.mod_add_div (t / n / n) n
    rw [e3, e2]; exact e1.symm

abbrev Pred := Nat → Nat → Nat → Bool

def rel (n r : Nat) (P : Pred) : Nat :=
  maskOf (n ^ r) fun t => P (dig n t 1) (dig n t 2) (dig n t 3)

def sel : Nat → Nat → Nat → Nat → Nat
  | 1, x, _, _ => x
  | 2, _, y, _ => y
  | _, _, _, z => z

def upd (P : Pred) : Nat → Nat → Nat → Nat → Nat → Bool
  | 1, v, _, y, z => P v y z
  | 2, v, x, _, z => P x v z
  | _, v, x, y, _ => P x y v

def gp (l : List Pred) (i : Nat) : Pred := l.getD (i - 1) fun _ _ _ => false

def semRule (n m : Nat) (prv cur : List Pred) : Rule → Pred
  | .E a b => fun x y z => adj m (sel a x y z) (sel b x y z)
  | .eq a b => fun x y z => sel a x y z == sel b x y z
  | .lt a b => fun x y z => decide (sel a x y z < sel b x y z)
  | .and i k => fun x y z => gp cur i x y z && gp cur k x y z
  | .or i k => fun x y z => gp cur i x y z || gp cur k x y z
  | .not i => fun x y z => !gp cur i x y z
  | .ex a i => fun x y z => (List.range n).any fun v => upd (gp cur i) a v x y z
  | .prev i => gp prv i

def semRound (n m : Nat) (rules : List Rule) (prv : List Pred) : List Pred :=
  rules.foldl (fun cur rl => cur ++ [semRule n m prv cur rl]) []

def semIter (n m : Nat) (rules : List Rule) : Nat → List Pred → List Pred
  | 0, s => s
  | k + 1, s => semIter n m rules k (semRound n m rules s)

def okv (a : Nat) : Bool := a == 1 || a == 2 || a == 3

def vok : Rule → Bool
  | .E a b => okv a && okv b
  | .eq a b => okv a && okv b
  | .lt a b => okv a && okv b
  | .ex a _ => okv a
  | _ => true

theorem sel_dig (n t a : Nat) (ha : okv a = true) :
    sel a (dig n t 1) (dig n t 2) (dig n t 3) = dig n t a := by
  unfold okv at ha
  simp only [Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with (rfl | rfl) | rfl <;> rfl

theorem getD_map_rel (n r : Nat) (l : List Pred) (j : Nat) :
    (l.map (rel n r)).getD j 0 = rel n r (l.getD j fun _ _ _ => false) := by
  induction l generalizing j with
  | nil => exact (maskOf_false _).symm
  | cons P l ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j

theorem getRel_map (n r : Nat) (l : List Pred) (i : Nat) :
    getRel (l.map (rel n r)) i = rel n r (gp l i) := getD_map_rel n r l (i - 1)

theorem tb_rel_enc {n r x y z w : Nat} (hr : 3 ≤ r) (P : Pred) (hx : x < n) (hy : y < n)
    (hz : z < n) (hw : w < n ^ (r - 3)) :
    (rel n r P).testBit (enc n x y z w) = P x y z := by
  unfold rel
  rw [tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
  simp [enc_lt hr hx hy hz hw]

theorem any_congr' {l : List Nat} {f g : Nat → Bool} (h : ∀ v ∈ l, f v = g v) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun v hv => h v (by simp [hv]))]

theorem eval_rel (n r m : Nat) (hr : 3 ≤ r) (prv cur : List Pred) (rl : Rule) (h : vok rl = true) :
    evalRule n r m (prv.map (rel n r)) (cur.map (rel n r)) rl = rel n r (semRule n m prv cur rl) := by
  cases rl with
  | E a b =>
    simp only [vok, Bool.and_eq_true] at h
    apply maskOf_ext; intro t _
    show adj m (dig n t a) (dig n t b) = adj m (sel a _ _ _) (sel b _ _ _)
    rw [sel_dig n t a h.1, sel_dig n t b h.2]
  | eq a b =>
    simp only [vok, Bool.and_eq_true] at h
    apply maskOf_ext; intro t _
    show (dig n t a == dig n t b) = (sel a _ _ _ == sel b _ _ _)
    rw [sel_dig n t a h.1, sel_dig n t b h.2]
  | lt a b =>
    simp only [vok, Bool.and_eq_true] at h
    apply maskOf_ext; intro t _
    show decide (dig n t a < dig n t b) = decide (sel a _ _ _ < sel b _ _ _)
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
    show (2 ^ (n ^ r) - 1) ^^^ getRel _ i = _
    rw [getRel_map]
    exact not_maskOf _ _
  | ex a i =>
    simp only [vok] at h
    show maskOf (n ^ r) (fun t => (List.range n).any fun v =>
      Nat.testBit (getRel _ i) (setDig n t a v)) = _
    rw [getRel_map]
    apply maskOf_ext; intro t ht
    obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := enc_of_lt hr ht
    show _ = (List.range n).any fun v => upd (gp cur i) a v (dig n (enc n x y z w) 1)
      (dig n (enc n x y z w) 2) (dig n (enc n x y z w) 3)
    rw [dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
    apply any_congr'; intro v hv; rw [List.mem_range] at hv
    unfold okv at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    · rw [setDig_enc1 v hx, tb_rel_enc hr _ hv hy hz hw]; rfl
    · rw [setDig_enc2 v hx hy, tb_rel_enc hr _ hx hv hz hw]; rfl
    · rw [setDig_enc3 v hx hy hz, tb_rel_enc hr _ hx hy hv hw]; rfl
  | prev i =>
    show getRel _ i = _
    exact getRel_map n r prv i

theorem fold_rel (n r m : Nat) (hr : 3 ≤ r) (prv : List Pred) : ∀ (rules : List Rule) (cur : List Pred),
    rules.all vok = true →
    rules.foldl (fun c rl => c ++ [evalRule n r m (prv.map (rel n r)) c rl]) (cur.map (rel n r)) =
    (rules.foldl (fun c rl => c ++ [semRule n m prv c rl]) cur).map (rel n r)
  | [], _, _ => rfl
  | rl :: rest, cur, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons]
    rw [eval_rel n r m hr prv cur rl h.1]
    rw [show cur.map (rel n r) ++ [rel n r (semRule n m prv cur rl)] =
      (cur ++ [semRule n m prv cur rl]).map (rel n r) by simp]
    exact fold_rel n r m hr prv rest _ h.2

theorem round_rel (n r m : Nat) (hr : 3 ≤ r) (rules : List Rule) (prv : List Pred)
    (h : rules.all vok = true) :
    UniformTemplate.round n r m rules (prv.map (rel n r)) = (semRound n m rules prv).map (rel n r) :=
  fold_rel n r m hr prv rules [] h

theorem iter_rel (n r m : Nat) (hr : 3 ≤ r) (rules : List Rule) (h : rules.all vok = true) :
    ∀ k (P : List Pred), iter n r m rules k (P.map (rel n r)) = (semIter n m rules k P).map (rel n r)
  | 0, _ => rfl
  | k + 1, P => by
    show iter n r m rules k (UniformTemplate.round n r m rules (P.map (rel n r))) = _
    rw [round_rel n r m hr rules P h]
    exact iter_rel n r m hr rules h k _

def rules : List Rule :=
  [.prev 21, .eq 1 3, .and 1 2, .ex 1 3, .eq 1 2, .and 1 5, .ex 1 6, .E 2 3, .eq 2 3,
   .or 4 7, .or 8 9, .or 10 11, .not 12, .E 1 2, .E 1 3, .and 14 15, .and 16 13,
   .ex 3 17, .ex 2 18, .not 19, .or 1 20]

theorem rules_wf (r : Nat) (hr : 3 ≤ r) : WellFormed r false rules = true := by
  simp [WellFormed, wfAux, rules, show 1 ≤ r by omega, show 2 ≤ r by omega, hr]

theorem rules_len : rules.length = 21 := rfl
theorem rules_vok : rules.all vok = true := by decide

theorem upd1 (P : Pred) (v x y z : Nat) : upd P 1 v x y z = P v y z := rfl
theorem upd2 (P : Pred) (v x y z : Nat) : upd P 2 v x y z = P x v z := rfl
theorem upd3 (P : Pred) (v x y z : Nat) : upd P 3 v x y z = P x y v := rfl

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
      (fun _ _ _ => false) =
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

theorem rules_refs : ∀ i, i < 21 → refsOK i (rules.getD i (Rule.prev 0)) = true := by decide

theorem gpT (n m : Nat) (P : List Pred) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 21) :
    gp (semRound n m rules P) i =
      semRule n m P (semRound n m rules P) (rules.getD (i - 1) (Rule.prev 0)) := by
  have hi : i - 1 < rules.length := by rw [rules_len]; omega
  have hg := fold_get n m P rules [] (i - 1) hi
  simp only [List.length_nil, Nat.zero_add] at hg
  unfold gp semRound
  rw [hg]
  exact semRule_take n m P _ (i - 1) _ (rules_refs (i - 1) (by omega))

section T
variable (n m : Nat) (P : List Pred) (x y z : Nat)

theorem t1 : gp (semRound n m rules P) 1 x y z = gp P 21 x y z := by
  rw [gpT n m P 1 (by omega) (by omega)]; rfl
theorem t2 : gp (semRound n m rules P) 2 x y z = (x == z) := by
  rw [gpT n m P 2 (by omega) (by omega)]; rfl
theorem t3 : gp (semRound n m rules P) 3 x y z =
    (gp (semRound n m rules P) 1 x y z && gp (semRound n m rules P) 2 x y z) := by
  rw [gpT n m P 3 (by omega) (by omega)]; rfl
theorem t4 : gp (semRound n m rules P) 4 x y z =
    (List.range n).any fun v => gp (semRound n m rules P) 3 v y z := by
  rw [gpT n m P 4 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y z
theorem t5 : gp (semRound n m rules P) 5 x y z = (x == y) := by
  rw [gpT n m P 5 (by omega) (by omega)]; rfl
theorem t6 : gp (semRound n m rules P) 6 x y z =
    (gp (semRound n m rules P) 1 x y z && gp (semRound n m rules P) 5 x y z) := by
  rw [gpT n m P 6 (by omega) (by omega)]; rfl
theorem t7 : gp (semRound n m rules P) 7 x y z =
    (List.range n).any fun v => gp (semRound n m rules P) 6 v y z := by
  rw [gpT n m P 7 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y z
theorem t8 : gp (semRound n m rules P) 8 x y z = adj m y z := by
  rw [gpT n m P 8 (by omega) (by omega)]; rfl
theorem t9 : gp (semRound n m rules P) 9 x y z = (y == z) := by
  rw [gpT n m P 9 (by omega) (by omega)]; rfl
theorem t10 : gp (semRound n m rules P) 10 x y z =
    (gp (semRound n m rules P) 4 x y z || gp (semRound n m rules P) 7 x y z) := by
  rw [gpT n m P 10 (by omega) (by omega)]; rfl
theorem t11 : gp (semRound n m rules P) 11 x y z =
    (gp (semRound n m rules P) 8 x y z || gp (semRound n m rules P) 9 x y z) := by
  rw [gpT n m P 11 (by omega) (by omega)]; rfl
theorem t12 : gp (semRound n m rules P) 12 x y z =
    (gp (semRound n m rules P) 10 x y z || gp (semRound n m rules P) 11 x y z) := by
  rw [gpT n m P 12 (by omega) (by omega)]; rfl
theorem t13 : gp (semRound n m rules P) 13 x y z = !gp (semRound n m rules P) 12 x y z := by
  rw [gpT n m P 13 (by omega) (by omega)]; rfl
theorem t14 : gp (semRound n m rules P) 14 x y z = adj m x y := by
  rw [gpT n m P 14 (by omega) (by omega)]; rfl
theorem t15 : gp (semRound n m rules P) 15 x y z = adj m x z := by
  rw [gpT n m P 15 (by omega) (by omega)]; rfl
theorem t16 : gp (semRound n m rules P) 16 x y z =
    (gp (semRound n m rules P) 14 x y z && gp (semRound n m rules P) 15 x y z) := by
  rw [gpT n m P 16 (by omega) (by omega)]; rfl
theorem t17 : gp (semRound n m rules P) 17 x y z =
    (gp (semRound n m rules P) 16 x y z && gp (semRound n m rules P) 13 x y z) := by
  rw [gpT n m P 17 (by omega) (by omega)]; rfl
theorem t18 : gp (semRound n m rules P) 18 x y z =
    (List.range n).any fun v => gp (semRound n m rules P) 17 x y v := by
  rw [gpT n m P 18 (by omega) (by omega)]; exact any_congr' fun v _ => upd3 _ v x y z
theorem t19 : gp (semRound n m rules P) 19 x y z =
    (List.range n).any fun v => gp (semRound n m rules P) 18 x v z := by
  rw [gpT n m P 19 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y z
theorem t20 : gp (semRound n m rules P) 20 x y z = !gp (semRound n m rules P) 19 x y z := by
  rw [gpT n m P 20 (by omega) (by omega)]; rfl
theorem t21 : gp (semRound n m rules P) 21 x y z =
    (gp (semRound n m rules P) 1 x y z || gp (semRound n m rules P) 20 x y z) := by
  rw [gpT n m P 21 (by omega) (by omega)]; rfl

end T

theorem transfer (n y : Nat) (S : Nat → Bool) :
    (List.range n).any (fun v => S v && (v == y)) = (decide (y < n) && S y) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, h1, rfl⟩; exact ⟨hv, h1⟩
  · rintro ⟨hv, h1⟩; exact ⟨y, hv, h1, rfl⟩

def bad (n m : Nat) (S : Nat → Bool) (x y z : Nat) : Bool :=
  (adj m x y && adj m x z) &&
    !(((decide (z < n) && S z) || (decide (y < n) && S y)) || (adj m y z || (y == z)))

def stepAny (n m : Nat) (S : Nat → Bool) (x : Nat) : Bool :=
  (List.range n).any fun y => (List.range n).any fun z => bad n m S x y z

def rem (n m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, x => rem n m k x || !(stepAny n m (rem n m k) x)

theorem rem_succ (n m k x : Nat) :
    rem n m (k + 1) x = (rem n m k x || !(stepAny n m (rem n m k) x)) := rfl

theorem sem21 (n m : Nat) (P : List Pred) (S : Nat → Bool) (hP : gp P 21 = fun x _ _ => S x) :
    gp (semRound n m rules P) 21 = fun x _ _ => (S x || !(stepAny n m S x)) := by
  funext x y z
  simp only [t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5,
    t4, t3, t2, t1, hP, transfer]
  rfl

theorem inv_iter (n m : Nat) : ∀ j k (P : List Pred), gp P 21 = (fun x _ _ => rem n m k x) →
    gp (semIter n m rules j P) 21 = fun x _ _ => rem n m (k + j) x := by
  intro j
  induction j with
  | zero => intro k P h; simpa [semIter] using h
  | succ j ih =>
    intro k P h
    have h1 : gp (semRound n m rules P) 21 = fun x _ _ => rem n m (k + 1) x := by
      rw [sem21 n m P (rem n m k) h]; rfl
    have := ih (k + 1) _ h1
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

def P0 : List Pred := rules.map fun _ => fun _ _ _ => false

theorem init_eq (n r : Nat) : (rules.map fun _ => (0 : Nat)) = P0.map (rel n r) := by
  unfold P0
  rw [List.map_map]
  apply List.map_congr_left
  intro _ _
  exact (maskOf_false _).symm

theorem final_eq (n r m : Nat) (hn : 1 ≤ n) (hr : 3 ≤ r) (k : Nat) :
    (getRel (iter n r m rules k (rules.map fun _ => 0)) 21 == 2 ^ (n ^ r) - 1) =
      decide (∀ x, x < n → rem n m k x = true) := by
  have hI := inv_iter n m k 0 P0 rfl
  rw [Nat.zero_add] at hI
  rw [init_eq n r, iter_rel n r m hr rules rules_vok, getRel_map, hI]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  unfold rel
  rw [maskOf_full]
  constructor
  · intro h x hx
    have hp : 0 < n ^ (r - 3) := pow_pos (by omega) _
    have := h (enc n x 0 0 0) (enc_lt hr hx (by omega) (by omega) hp)
    rw [dig_enc1 hx] at this
    exact this
  · intro h t _
    exact h _ (Nat.mod_lt _ (by omega))

section stab
variable (n m : Nat)

theorem bad_congr {S S' : Nat → Bool} (h : ∀ x, x < n → S x = S' x) (x y z : Nat) :
    bad n m S x y z = bad n m S' x y z := by
  unfold bad
  by_cases hy : y < n <;> by_cases hz : z < n <;> simp [hy, hz, h y, h z]

theorem stepAny_congr {S S' : Nat → Bool} (h : ∀ x, x < n → S x = S' x) (x : Nat) :
    stepAny n m S x = stepAny n m S' x := by
  unfold stepAny
  simp only [bad_congr n m h]

theorem mono (k x : Nat) (h : rem n m k x = true) : rem n m (k + 1) x = true := by
  rw [rem_succ, h]; rfl

theorem mono_le (k : Nat) : ∀ j x, k ≤ j → rem n m k x = true → rem n m j x = true := by
  intro j
  induction j with
  | zero => intro x h hk; rw [show k = 0 by omega] at hk; exact hk
  | succ j ih =>
    intro x h hk
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [← h]; exact hk
    · exact mono n m j x (ih x (by omega) hk)

def agree (k j : Nat) : Prop := ∀ x, x < n → rem n m k x = rem n m j x

theorem agree_step (k j : Nat) (h : agree n m k j) : agree n m (k + 1) (j + 1) := by
  intro x hx
  rw [rem_succ, rem_succ, h x hx, stepAny_congr n m h]

theorem agree_forever (j : Nat) (h : agree n m j (j + 1)) : ∀ i, agree n m j (j + i) := by
  intro i
  induction i with
  | zero => intro x _; rfl
  | succ i ih =>
    have h2 := agree_step n m j (j + i) ih
    intro x hx
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact (h x hx).trans (h2 x hx)

def cnt (k : Nat) : Nat := ((Finset.range n).filter (fun x => rem n m k x = true)).card

theorem cnt_le (k : Nat) : cnt n m k ≤ n := by
  unfold cnt
  have := Finset.card_filter_le (Finset.range n) (fun x => rem n m k x = true)
  rw [Finset.card_range] at this
  exact this

theorem cnt_lt_of (k x : Nat) (hx : x < n) (h0 : rem n m k x = false) (h1 : rem n m (k + 1) x = true) :
    cnt n m k < cnt n m (k + 1) := by
  have s : (Finset.range n).filter (fun x => rem n m k x = true) ⊆
      (Finset.range n).filter (fun x => rem n m (k + 1) x = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, mono n m k p b⟩
  have : (Finset.range n).filter (fun x => rem n m k x = true) ⊂
      (Finset.range n).filter (fun x => rem n m (k + 1) x = true) := by
    rw [Finset.ssubset_iff_of_subset s]
    exact ⟨x, by simp [hx, h1], by simp [h0]⟩
  exact Finset.card_lt_card this

theorem cnt_lt (k : Nat) (h : ¬ agree n m k (k + 1)) : cnt n m k < cnt n m (k + 1) := by
  unfold agree at h
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  have h0 : rem n m k x = false := by
    cases e : rem n m k x
    · rfl
    · exact absurd (e.trans (mono n m k x e).symm) hne
  have h1 : rem n m (k + 1) x = true := by
    cases e : rem n m (k + 1) x
    · exact absurd (h0.trans e.symm) hne
    · rfl
  exact cnt_lt_of n m k x hx h0 h1

theorem stab_exists : ∀ k, (∃ j, j ≤ k ∧ agree n m j (j + 1)) ∨ k ≤ cnt n m k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n m k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n m k ha; omega

theorem all_of_cnt (k : Nat) (h : n ≤ cnt n m k) : ∀ x, x < n → rem n m k x = true := by
  intro x hx
  by_contra hc
  have s : (Finset.range n).filter (fun x => rem n m k x = true) ⊂ Finset.range n := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨x, by simp [hx], by simp [hc]⟩
  have := Finset.card_lt_card s
  rw [Finset.card_range] at this
  unfold cnt at h
  omega

theorem settle (j : Nat) (hj : n ≤ j) : ∀ x, x < n → rem n m j x = rem n m n x := by
  rcases stab_exists n m n with ⟨i, hi, ha⟩ | h
  · have hf := agree_forever n m i ha
    intro x hx
    have e1 := hf (j - i) x hx
    have e2 := hf (n - i) x hx
    rw [show i + (j - i) = j by omega] at e1
    rw [show i + (n - i) = n by omega] at e2
    rw [← e1, ← e2]
  · have hall := all_of_cnt n m n h
    intro x hx
    rw [hall x hx, mono_le n m n j x hj (hall x hx)]

theorem adj_symm (u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self (u : Nat) : adj m u u = false := by
  simp [adj]

theorem all_of_peo (p : Nat → Nat) (hp : ∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v)
    (hq : ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → adj m v u = true → adj m v w = true →
      p v < p u → p v < p w → adj m u w = true) :
    ∀ k, (∀ x, x < n → rem n m k x = true) ∨ k ≤ cnt n m k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    by_cases hall : ∀ x, x < n → rem n m k x = true
    · left; intro x hx; exact mono n m k x (hall x hx)
    · right
      rcases ih with h | h
      · exact absurd h hall
      have hne : ((Finset.range n).filter (fun x => rem n m k x = false)).Nonempty := by
        push Not at hall
        obtain ⟨x, hx, hr⟩ := hall
        exact ⟨x, by simp [hx, hr]⟩
      obtain ⟨x, hxs, hmin⟩ := Finset.exists_min_image _ p hne
      simp only [Finset.mem_filter, Finset.mem_range] at hxs
      have hsa : stepAny n m (rem n m k) x = false := by
        cases e : stepAny n m (rem n m k) x
        · rfl
        · exfalso
          unfold stepAny at e
          rw [List.any_eq_true] at e
          obtain ⟨y, hy, e⟩ := e
          rw [List.any_eq_true] at e
          obtain ⟨z, hz, e⟩ := e
          rw [List.mem_range] at hy hz
          unfold bad at e
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, hy, hz,
            decide_true, Bool.true_and, beq_eq_false_iff_ne] at e
          obtain ⟨⟨axy, axz⟩, ⟨rz, ry⟩, ayz, hyz⟩ := e
          have mx : p x ≤ p y := hmin y (by simp [hy, ry])
          have mz : p x ≤ p z := hmin z (by simp [hz, rz])
          have nxy : x ≠ y := by rintro rfl; rw [adj_self] at axy; exact absurd axy (by simp)
          have nxz : x ≠ z := by rintro rfl; rw [adj_self] at axz; exact absurd axz (by simp)
          have l1 : p x < p y := lt_of_le_of_ne mx (hp x y hxs.1 hy nxy)
          have l2 : p x < p z := lt_of_le_of_ne mz (hp x z hxs.1 hz nxz)
          have := hq x y z hxs.1 hy hz hyz axy axz l1 l2
          rw [this] at ayz; exact absurd ayz (by simp)
      have h1 : rem n m (k + 1) x = true := by rw [rem_succ, hsa]; simp
      have := cnt_lt_of n m k x hxs.1 hxs.2 h1
      omega

theorem lt_rank {x y a b : Nat} (hx : x < n) (hy : y < n) (h : x + n * a < y + n * b) : a ≤ b := by
  by_contra hc
  have h2 := Nat.mul_le_mul_left n (show b + 1 ≤ a by omega)
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

theorem peo_of_all (K : Nat) (hK : ∀ x, x < n → rem n m K x = true) :
    ∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
      ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → adj m v u = true → adj m v w = true →
        p v < p u → p v < p w → adj m u w = true := by
  classical
  have ex : ∀ x, x < n → ∃ k, rem n m k x = true := fun x hx => ⟨K, hK x hx⟩
  refine ⟨fun x => x + n * (if h : ∃ k, rem n m k x = true then Nat.find h else 0), ?_, ?_⟩
  · intro u v hu hv huv e
    apply huv
    have e2 := congrArg (fun t => t % n) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at e2
    exact e2
  · intro v u w hv hu hw huw avu avw l1 l2
    simp only [dif_pos (ex v hv), dif_pos (ex u hu), dif_pos (ex w hw)] at l1 l2
    have b1 := lt_rank n hv hu l1
    have b2 := lt_rank n hv hw l2
    have hfv := Nat.find_spec (ex v hv)
    obtain ⟨a, ha⟩ : ∃ a, Nat.find (ex v hv) = a + 1 := by
      cases e : Nat.find (ex v hv) with
      | zero => rw [e] at hfv; exact absurd hfv (by simp [rem])
      | succ a => exact ⟨a, rfl⟩
    rw [ha] at hfv b1 b2
    have ru : rem n m a u = false := by
      cases e : rem n m a u
      · rfl
      · exact absurd (Nat.find_min' (ex u hu) e) (by omega)
    have rw' : rem n m a w = false := by
      cases e : rem n m a w
      · rfl
      · exact absurd (Nat.find_min' (ex w hw) e) (by omega)
    by_contra hc
    have hc' : adj m u w = false := by simpa using hc
    have hb : bad n m (rem n m a) v u w = true := by
      unfold bad
      simp [avu, avw, hu, hw, ru, rw', hc', huw]
    have hs : stepAny n m (rem n m a) v = true := by
      unfold stepAny
      exact List.any_eq_true.2 ⟨u, List.mem_range.2 hu,
        List.any_eq_true.2 ⟨w, List.mem_range.2 hw, hb⟩⟩
    rw [rem_succ, hs] at hfv
    have hrv : rem n m a v = false := by
      cases e : rem n m a v
      · rfl
      · have := Nat.find_min (ex v hv) (show a < Nat.find (ex v hv) by omega)
        exact absurd e this
    rw [hrv] at hfv
    exact absurd hfv (by simp)

end stab

theorem main (r : Nat) (hr : 3 ≤ r) (n m : Nat) (hn : 1 ≤ n) :
    (∀ k : ℕ, rules.length * n ^ r ≤ k →
      (getRel (iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) =
        answer n r m rules) ∧
    (answer n r m rules = true ↔
      (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
        ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → adj m v u = true → adj m v w = true →
          p v < p u → p v < p w → adj m u w = true)) := by
  have hans : answer n r m rules = decide (∀ x, x < n → rem n m (21 * n ^ r) x = true) := by
    unfold answer
    rw [rules_len]
    exact final_eq n r m hn hr _
  have hnK : n ≤ 21 * n ^ r := by
    have := Nat.le_self_pow (show r ≠ 0 by omega) n
    omega
  constructor
  · intro k hk
    rw [rules_len] at hk ⊢
    rw [hans, final_eq n r m hn hr k]
    apply decide_eq_decide.mpr
    constructor
    · intro h x hx
      rw [settle n m _ hnK x hx, ← settle n m k (by omega) x hx]; exact h x hx
    · intro h x hx
      rw [settle n m k (by omega) x hx, ← settle n m _ hnK x hx]; exact h x hx
  · rw [hans, decide_eq_true_iff]
    constructor
    · intro h
      exact peo_of_all n m _ h
    · rintro ⟨p, hp, hq⟩
      intro x hx
      rcases all_of_peo n m p hp hq n with h | h
      · exact mono_le n m n _ x hnK (h x hx)
      · exact mono_le n m n _ x hnK (all_of_cnt n m n h x hx)

end PEqualNP.Outside.L_lib_24651_aux

theorem PEqualNP.Outside.L_lib_24651 : ∀ r : ℕ, 3 ≤ r →
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ rules.length ≤ 32 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m rules) ∧
      (PEqualNP.UniformTemplate.answer n r m rules = true ↔
        (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true)) :=
  fun r hr => ⟨PEqualNP.Outside.L_lib_24651_aux.rules,
    PEqualNP.Outside.L_lib_24651_aux.rules_wf r hr,
    by rw [PEqualNP.Outside.L_lib_24651_aux.rules_len]; omega,
    fun n m hn => PEqualNP.Outside.L_lib_24651_aux.main r hr n m hn⟩
