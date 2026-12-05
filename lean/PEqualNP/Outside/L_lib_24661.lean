import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24661_aux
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

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc1 {n x y z : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, Nat.sub_self, pow_zero, Nat.mul_one]
  rw [Nat.add_sub_cancel_left, Nat.add_comm]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

abbrev Pred := Nat → Nat → Nat → Bool

def rel (n : Nat) (P : Pred) : Nat := maskOf (n ^ 3) fun t => P (dig n t 1) (dig n t 2) (dig n t 3)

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

theorem getD_map_rel (n : Nat) (l : List Pred) (j : Nat) :
    (l.map (rel n)).getD j 0 = rel n (l.getD j fun _ _ _ => false) := by
  induction l generalizing j with
  | nil => exact (maskOf_false _).symm
  | cons P l ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j

theorem getRel_map (n : Nat) (l : List Pred) (i : Nat) :
    getRel (l.map (rel n)) i = rel n (gp l i) := getD_map_rel n l (i - 1)

theorem tb_rel_enc {n x y z : Nat} (P : Pred) (hx : x < n) (hy : y < n) (hz : z < n) :
    (rel n P).testBit (enc n x y z) = P x y z := by
  unfold rel
  rw [tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
  simp [enc_lt hx hy hz]

theorem any_congr' {l : List Nat} {f g : Nat → Bool} (h : ∀ v ∈ l, f v = g v) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun v hv => h v (by simp [hv]))]

theorem eval_rel (n m : Nat) (prv cur : List Pred) (rl : Rule) (h : vok rl = true) :
    evalRule n 3 m (prv.map (rel n)) (cur.map (rel n)) rl = rel n (semRule n m prv cur rl) := by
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
    show (2 ^ (n ^ 3) - 1) ^^^ getRel _ i = _
    rw [getRel_map]
    exact not_maskOf _ _
  | ex a i =>
    simp only [vok] at h
    show maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (getRel _ i) (setDig n t a v)) = _
    rw [getRel_map]
    apply maskOf_ext; intro t ht
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
    show _ = (List.range n).any fun v => upd (gp cur i) a v (dig n (enc n x y z) 1)
      (dig n (enc n x y z) 2) (dig n (enc n x y z) 3)
    rw [dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
    apply any_congr'; intro v hv; rw [List.mem_range] at hv
    unfold okv at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    · rw [setDig_enc1 v hx, tb_rel_enc _ hv hy hz]; rfl
    · rw [setDig_enc2 v hx hy, tb_rel_enc _ hx hv hz]; rfl
    · rw [setDig_enc3 v hx hy hz, tb_rel_enc _ hx hy hv]; rfl
  | prev i =>
    show getRel _ i = _
    exact getRel_map n prv i

theorem fold_rel (n m : Nat) (prv : List Pred) : ∀ (rules : List Rule) (cur : List Pred),
    rules.all vok = true →
    rules.foldl (fun c rl => c ++ [evalRule n 3 m (prv.map (rel n)) c rl]) (cur.map (rel n)) =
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
    UniformTemplate.round n 3 m rules (prv.map (rel n)) = (semRound n m rules prv).map (rel n) :=
  fold_rel n m prv rules [] h

theorem iter_rel (n m : Nat) (rules : List Rule) (h : rules.all vok = true) :
    ∀ k (P : List Pred), iter n 3 m rules k (P.map (rel n)) = (semIter n m rules k P).map (rel n)
  | 0, _ => rfl
  | k + 1, P => by
    show iter n 3 m rules k (UniformTemplate.round n 3 m rules (P.map (rel n))) = _
    rw [round_rel n m rules P h]
    exact iter_rel n m rules h k _

theorem semIter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Pred),
    semIter n m rl (k + 1) s = semRound n m rl (semIter n m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (semRound n m rl s)

def T : List Rule := [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4, Rule.eq 1 3,
  Rule.not 6, Rule.E 1 3, Rule.not 8, Rule.and 7 9, Rule.E 2 3, Rule.and 5 10, Rule.and 11 12,
  Rule.ex 3 13, Rule.ex 2 14, Rule.not 15, Rule.lt 2 1, Rule.eq 2 1, Rule.not 18, Rule.E 2 1,
  Rule.not 20, Rule.and 19 21, Rule.eq 2 3, Rule.not 23, Rule.not 11, Rule.and 24 25,
  Rule.and 22 26, Rule.and 8 27, Rule.ex 3 28, Rule.ex 1 29, Rule.not 30, Rule.and 17 31,
  Rule.ex 2 32, Rule.not 33, Rule.and 16 34]

theorem T_vok : T.all vok = true := by decide

def Q (n m : Nat) : Pred := fun x _ _ =>
  !((List.range n).any fun y => (List.range n).any fun z =>
    adj m y z && ((!(x == y) && !adj m x y) && (!(x == z) && !adj m x z)))

def R (n m : Nat) : Pred := fun x y z =>
  Q n m x y z && !((List.range n).any fun v => decide (v < x) && Q n m v x z)

def e1 (_ _ : Nat) : Pred := fun x y _ => x == y
def e2 (n m : Nat) : Pred := fun x y z => !e1 n m x y z
def e3 (_ m : Nat) : Pred := fun x y _ => adj m x y
def e4 (n m : Nat) : Pred := fun x y z => !e3 n m x y z
def e5 (n m : Nat) : Pred := fun x y z => e2 n m x y z && e4 n m x y z
def e6 (_ _ : Nat) : Pred := fun x _ z => x == z
def e7 (n m : Nat) : Pred := fun x y z => !e6 n m x y z
def e8 (_ m : Nat) : Pred := fun x _ z => adj m x z
def e9 (n m : Nat) : Pred := fun x y z => !e8 n m x y z
def e10 (n m : Nat) : Pred := fun x y z => e7 n m x y z && e9 n m x y z
def e11 (_ m : Nat) : Pred := fun _ y z => adj m y z
def e12 (n m : Nat) : Pred := fun x y z => e5 n m x y z && e10 n m x y z
def e13 (n m : Nat) : Pred := fun x y z => e11 n m x y z && e12 n m x y z
def e14 (n m : Nat) : Pred := fun x y _ => (List.range n).any fun v => e13 n m x y v
def e15 (n m : Nat) : Pred := fun x _ z => (List.range n).any fun v => e14 n m x v z
def e16 (n m : Nat) : Pred := fun x y z => !e15 n m x y z
def e17 (_ _ : Nat) : Pred := fun x y _ => decide (y < x)
def e18 (_ _ : Nat) : Pred := fun x y _ => y == x
def e19 (n m : Nat) : Pred := fun x y z => !e18 n m x y z
def e20 (_ m : Nat) : Pred := fun x y _ => adj m y x
def e21 (n m : Nat) : Pred := fun x y z => !e20 n m x y z
def e22 (n m : Nat) : Pred := fun x y z => e19 n m x y z && e21 n m x y z
def e23 (_ _ : Nat) : Pred := fun _ y z => y == z
def e24 (n m : Nat) : Pred := fun x y z => !e23 n m x y z
def e25 (n m : Nat) : Pred := fun x y z => !e11 n m x y z
def e26 (n m : Nat) : Pred := fun x y z => e24 n m x y z && e25 n m x y z
def e27 (n m : Nat) : Pred := fun x y z => e22 n m x y z && e26 n m x y z
def e28 (n m : Nat) : Pred := fun x y z => e8 n m x y z && e27 n m x y z
def e29 (n m : Nat) : Pred := fun x y _ => (List.range n).any fun v => e28 n m x y v
def e30 (n m : Nat) : Pred := fun _ y z => (List.range n).any fun v => e29 n m v y z
def e31 (n m : Nat) : Pred := fun x y z => !e30 n m x y z
def e32 (n m : Nat) : Pred := fun x y z => e17 n m x y z && e31 n m x y z
def e33 (n m : Nat) : Pred := fun x _ z => (List.range n).any fun v => e32 n m x v z
def e34 (n m : Nat) : Pred := fun x y z => !e33 n m x y z
def e35 (n m : Nat) : Pred := fun x y z => e16 n m x y z && e34 n m x y z

def ES (n m : Nat) : List Pred := [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m,
  e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m,
  e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m, e29 n m,
  e30 n m, e31 n m, e32 n m, e33 n m, e34 n m, e35 n m]

theorem o1 (n m : Nat) (P : List Pred) :
    semRule n m P [] (Rule.eq 1 2) = e1 n m := rfl

theorem o2 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m] (Rule.not 1) = e2 n m := rfl

theorem o3 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m] (Rule.E 1 2) = e3 n m := rfl

theorem o4 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m] (Rule.not 3) = e4 n m := rfl

theorem o5 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m] (Rule.and 2 4) = e5 n m := rfl

theorem o6 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m] (Rule.eq 1 3) = e6 n m := rfl

theorem o7 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m] (Rule.not 6) = e7 n m := rfl

theorem o8 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m] (Rule.E 1 3) = e8 n m := rfl

theorem o9 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m] (Rule.not 8) = e9 n m := rfl

theorem o10 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m] (Rule.and 7 9) = e10 n m := rfl

theorem o11 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m] (Rule.E 2 3) = e11 n m := rfl

theorem o12 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m] (Rule.and 5 10) = e12 n m := rfl

theorem o13 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m] (Rule.and 11 12) = e13 n m := rfl

theorem o14 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m] (Rule.ex 3 13) = e14 n m := rfl

theorem o15 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m] (Rule.ex 2 14) = e15 n m := rfl

theorem o16 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m] (Rule.not 15) = e16 n m := rfl

theorem o17 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m] (Rule.lt 2 1) = e17 n m := rfl

theorem o18 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m] (Rule.eq 2 1) = e18 n m := rfl

theorem o19 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m] (Rule.not 18) = e19 n m := rfl

theorem o20 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m] (Rule.E 2 1) = e20 n m := rfl

theorem o21 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m] (Rule.not 20) = e21 n m := rfl

theorem o22 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m] (Rule.and 19 21) = e22 n m := rfl

theorem o23 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m] (Rule.eq 2 3) = e23 n m := rfl

theorem o24 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m] (Rule.not 23) = e24 n m := rfl

theorem o25 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m] (Rule.not 11) = e25 n m := rfl

theorem o26 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m] (Rule.and 24 25) = e26 n m := rfl

theorem o27 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m] (Rule.and 22 26) = e27 n m := rfl

theorem o28 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m] (Rule.and 8 27) = e28 n m := rfl

theorem o29 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m] (Rule.ex 3 28) = e29 n m := rfl

theorem o30 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m, e29 n m] (Rule.ex 1 29) = e30 n m := rfl

theorem o31 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m, e29 n m, e30 n m] (Rule.not 30) = e31 n m := rfl

theorem o32 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m, e29 n m, e30 n m, e31 n m] (Rule.and 17 31) = e32 n m := rfl

theorem o33 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m, e29 n m, e30 n m, e31 n m, e32 n m] (Rule.ex 2 32) = e33 n m := rfl

theorem o34 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m, e29 n m, e30 n m, e31 n m, e32 n m, e33 n m] (Rule.not 33) = e34 n m := rfl

theorem o35 (n m : Nat) (P : List Pred) :
    semRule n m P [e1 n m, e2 n m, e3 n m, e4 n m, e5 n m, e6 n m, e7 n m, e8 n m, e9 n m, e10 n m, e11 n m, e12 n m, e13 n m, e14 n m, e15 n m, e16 n m, e17 n m, e18 n m, e19 n m, e20 n m, e21 n m, e22 n m, e23 n m, e24 n m, e25 n m, e26 n m, e27 n m, e28 n m, e29 n m, e30 n m, e31 n m, e32 n m, e33 n m, e34 n m] (Rule.and 16 34) = e35 n m := rfl

theorem semRound_T (n m : Nat) (P : List Pred) : semRound n m T P = ES n m := by
  unfold semRound T
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, o1 n m P, o2 n m P, o3 n m P, o4 n m P, o5 n m P, o6 n m P, o7 n m P, o8 n m P, o9 n m P, o10 n m P, o11 n m P, o12 n m P, o13 n m P, o14 n m P, o15 n m P, o16 n m P, o17 n m P, o18 n m P, o19 n m P, o20 n m P, o21 n m P, o22 n m P, o23 n m P, o24 n m P, o25 n m P, o26 n m P, o27 n m P, o28 n m P, o29 n m P, o30 n m P, o31 n m P, o32 n m P, o33 n m P, o34 n m P, o35 n m P]
  rfl

theorem e35_R (n m : Nat) : e35 n m = R n m := by
  funext x y z
  rfl

theorem sem35 (n m : Nat) (P : List Pred) : gp (semRound n m T P) 35 = R n m := by
  rw [semRound_T, ← e35_R]
  rfl

def P0 : List Pred := T.map fun _ => fun _ _ _ => false

theorem init_eq (n : Nat) : (T.map fun _ => (0 : Nat)) = P0.map (rel n) := by
  unfold P0
  rw [List.map_map]
  apply List.map_congr_left
  intro _ _
  exact (maskOf_false _).symm

theorem getRel35 (n m k : Nat) (hk : 1 ≤ k) :
    getRel (iter n 3 m T k (T.map fun _ => 0)) 35 = rel n (R n m) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [init_eq n, iter_rel n m T T_vok, semIter_succ', getRel_map, sem35]

theorem Q_iff (n m x : Nat) (y z : Nat) : Q n m x y z = true ↔
    ∀ u v : Nat, u < n → v < n → u ≠ x → v ≠ x →
      adj m x u = false → adj m x v = false → adj m u v = false := by
  unfold Q
  rw [Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro h u v hu hv hux hvx hxu hxv
    have h1 := h u (List.mem_range.mpr hu)
    rw [Bool.not_eq_true, List.any_eq_false] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    have e1 : (x == u) = false := by simpa using (Ne.symm hux)
    have e2 : (x == v) = false := by simpa using (Ne.symm hvx)
    rw [e1, e2, hxu, hxv] at h2
    simpa using h2
  · intro h u hu
    rw [List.mem_range] at hu
    rw [Bool.not_eq_true, List.any_eq_false]
    intro v hv
    rw [List.mem_range] at hv
    cases e1 : (x == u) <;> cases e2 : (x == v) <;> cases a1 : adj m x u <;>
      cases a2 : adj m x v <;> simp
    have hux : u ≠ x := fun h' => by subst h'; simp at e1
    have hvx : v ≠ x := fun h' => by subst h'; simp at e2
    exact h u v hu hv hux hvx a1 a2

def PP (n m x : Nat) : Prop := ∀ u v : Nat, u < n → v < n → u ≠ x → v ≠ x →
  adj m x u = false → adj m x v = false → adj m u v = false

theorem R_iff (n m x y z : Nat) (hx : x < n) :
    R n m x y z = true ↔ PP n m x ∧ ∀ u : Nat, u < x → ¬ PP n m u := by
  unfold R PP
  rw [Bool.and_eq_true, Q_iff, Bool.not_eq_true', List.any_eq_false]
  apply and_congr_right
  intro _
  constructor
  · intro h u hu hP
    have h1 := h u (List.mem_range.mpr (by omega))
    have h2 : Q n m u x z = true := (Q_iff n m u x z).mpr hP
    simp [hu, h2] at h1
  · intro h v _ hc
    rw [Bool.and_eq_true, decide_eq_true_iff] at hc
    exact h v hc.1 ((Q_iff n m v x z).mp hc.2)

theorem aux (n m k : Nat) (hk : 1 ≤ k) : ∀ t : Nat, t < n ^ 3 →
    (Nat.testBit (getRel (iter n 3 m T k (T.map fun _ => 0)) 35) t = true ↔
      PP n m (dig n t 1) ∧ ∀ u : Nat, u < (dig n t 1) → ¬ PP n m u) := by
  intro t ht
  rw [getRel35 n m k hk]
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [tb_rel_enc _ hx hy hz, dig_enc1 hx]
  exact R_iff n m x y z hx

end PEqualNP.Outside.L_lib_24661_aux

theorem PEqualNP.Outside.L_lib_24661 : ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 35) t = true ↔
      P (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ P u) := by
  intro n m k _ hk
  exact PEqualNP.Outside.L_lib_24661_aux.aux n m k hk
