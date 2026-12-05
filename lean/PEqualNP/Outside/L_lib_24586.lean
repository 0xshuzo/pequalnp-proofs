import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24586_aux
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

section generic
variable (n : Nat) (B : Nat → Nat → Bool)

def newO (E : Nat → Nat → Bool) (u v : Nat) : Bool :=
  B u v || (List.range n).any fun w => E u w && B w v
def newE (O : Nat → Nat → Bool) (u v : Nat) : Bool :=
  (u == v) || (List.range n).any fun w => O u w && B w v

def OE : Nat → (Nat → Nat → Bool) × (Nat → Nat → Bool)
  | 0 => (fun _ _ => false, fun _ _ => false)
  | k + 1 => (newO n B (OE k).2, newE n B (OE k).1)

theorem sound (c : Nat → Bool)
    (hc : ∀ u v : Nat, u < n → v < n → B u v = true → c u ≠ c v) :
    ∀ k u v, u < n → v < n →
      ((OE n B k).1 u v = true → c u ≠ c v) ∧ ((OE n B k).2 u v = true → c u = c v) := by
  intro k
  induction k with
  | zero => intro u v _ _; simp [OE]
  | succ k ih =>
    intro u v hu hv
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact hc u v hu hv h
      · have e1 := (ih u w hu hw).2 h1
        have e2 := hc w v hw hv h2
        rw [e1]; exact e2
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · rw [h]
      · have e1 := (ih u w hu hw).1 h1
        have e2 := hc w v hw hv h2
        revert e1 e2
        cases c u <;> cases c w <;> cases c v <;> simp

theorem mono : ∀ k u v,
    ((OE n B k).1 u v = true → (OE n B (k + 1)).1 u v = true) ∧
    ((OE n B k).2 u v = true → (OE n B (k + 1)).2 u v = true) := by
  intro k
  induction k with
  | zero => intro u v; simp [OE]
  | succ k ih =>
    intro u v
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at ih ⊢
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).2 h1, h2⟩
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).1 h1, h2⟩

theorem mono_le (k : Nat) : ∀ j u v, k ≤ j →
    ((OE n B k).1 u v = true → (OE n B j).1 u v = true) ∧
    ((OE n B k).2 u v = true → (OE n B j).2 u v = true) := by
  intro j
  induction j with
  | zero => intro u v h; rw [show k = 0 by omega]; exact ⟨id, id⟩
  | succ j ih =>
    intro u v h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact ⟨id, id⟩
    · have := ih u v (by omega)
      exact ⟨fun x => (mono n B j u v).1 (this.1 x), fun x => (mono n B j u v).2 (this.2 x)⟩

def agree (k j : Nat) : Prop :=
  ∀ u v, u < n → v < n → (OE n B k).1 u v = (OE n B j).1 u v ∧ (OE n B k).2 u v = (OE n B j).2 u v

theorem agree_step (k j : Nat) (h : agree n B k j) : agree n B (k + 1) (j + 1) := by
  intro u v hu hv
  simp only [OE, newO, newE]
  constructor
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩

theorem agree_forever (j : Nat) (h : agree n B j (j + 1)) : ∀ i, agree n B j (j + i) := by
  intro i
  induction i with
  | zero => intro u v _ _; exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h2 := agree_step n B j (j + i) ih
    intro u v hu hv
    have a := h u v hu hv
    have b := h2 u v hu hv
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

def cnt (k : Nat) : Nat :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).1 p.1 p.2 = true)).card +
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).2 p.1 p.2 = true)).card

theorem cnt_le (k : Nat) : cnt n B k ≤ 2 * (n * n) := by
  unfold cnt
  have h1 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n B k).1 p.1 p.2 = true)
  have h2 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n B k).2 p.1 p.2 = true)
  rw [Finset.card_product, Finset.card_range] at h1 h2
  omega

theorem cnt_lt (k : Nat) (h : ¬ agree n B k (k + 1)) : cnt n B k < cnt n B (k + 1) := by
  unfold agree at h
  push Not at h
  obtain ⟨u, v, hu, hv, hne⟩ := h
  have s1 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).1 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).1 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n B k p.1 p.2).1 b⟩
  have s2 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).2 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).2 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n B k p.1 p.2).2 b⟩
  unfold cnt
  by_cases h1 : (OE n B k).1 u v = (OE n B (k + 1)).1 u v
  · have h2 := hne h1
    have hk : (OE n B k).2 u v = false := by
      cases e : (OE n B k).2 u v
      · rfl
      · exact absurd ((mono n B k u v).2 e) (by rw [← e]; exact Ne.symm h2 ∘ Eq.symm ∘ Eq.symm)
    have hk1 : (OE n B (k + 1)).2 u v = true := by
      cases e : (OE n B (k + 1)).2 u v
      · exact absurd (hk.trans e.symm) h2
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).2 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).2 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s2]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s1
    omega
  · have hk : (OE n B k).1 u v = false := by
      cases e : (OE n B k).1 u v
      · rfl
      · exact absurd (e.trans ((mono n B k u v).1 e).symm) h1
    have hk1 : (OE n B (k + 1)).1 u v = true := by
      cases e : (OE n B (k + 1)).1 u v
      · exact absurd (hk.trans e.symm) h1
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).1 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).1 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s1]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s2
    omega

theorem stab_exists : ∀ k, (∃ j, j ≤ k ∧ agree n B j (j + 1)) ∨ k ≤ cnt n B k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n B k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n B k ha; omega

theorem stab (hn : 1 ≤ n) : ∀ k u v, u < n → v < n →
    (OE n B k).1 u v = true → (OE n B (55 * n ^ 3)).1 u v = true := by
  intro k u v hu hv hk
  have hK : 2 * (n * n) + 1 ≤ 55 * n ^ 3 := by
    have : n * n ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n * n by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨j, hj, ha⟩ : ∃ j, j ≤ 2 * (n * n) + 1 ∧ agree n B j (j + 1) := by
    rcases stab_exists n B (2 * (n * n) + 1) with h | h
    · exact h
    · have := cnt_le n B (2 * (n * n) + 1); omega
  have hf := agree_forever n B j ha
  have h1 := (mono_le n B k (max k j) u v (le_max_left _ _)).1 hk
  have e1 := (hf (max k j - j) u v hu hv).1
  rw [show j + (max k j - j) = max k j by omega] at e1
  have e2 := (hf (55 * n ^ 3 - j) u v hu hv).1
  rw [show j + (55 * n ^ 3 - j) = 55 * n ^ 3 by omega] at e2
  rw [← e2, e1]; exact h1

def G (hs : ∀ u v, B u v = B v u) (hl : ∀ u, B u u = false) : SimpleGraph (Fin n) where
  Adj i j := B i j = true
  symm := ⟨fun i j h => by simpa [hs] using h⟩
  loopless := ⟨fun i h => by simp [hl] at h⟩

theorem walk_lemma (hs : ∀ u v, B u v = B v u) (hl : ∀ u, B u u = false) :
    ∀ (a b : Fin n) (p : (G n B hs hl).Walk a b) (k : Nat), p.length < k →
    (Odd p.length → (OE n B k).1 b a = true) ∧ (Even p.length → (OE n B k).2 b a = true) := by
  intro a b p
  induction p with
  | nil =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp [OE, newE]
  | @cons a c b h q ih =>
    intro k hk
    simp only [SimpleGraph.Walk.length_cons] at hk ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hq := ih k (by omega)
    have hadj : B c a = true := by
      have : B a c = true := h
      rwa [hs] at this
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · intro ho
      have he : Even q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact e
        · exact absurd ho (Nat.not_odd_iff_even.mpr (Odd.add_one e))
      exact Or.inr ⟨c, c.isLt, hq.2 he, hadj⟩
    · intro he
      have ho : Odd q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact absurd he (Nat.not_even_iff_odd.mpr (Even.add_one e))
        · exact e
      exact Or.inr ⟨c, c.isLt, hq.1 ho, hadj⟩

theorem mainB (hn : 1 ≤ n) (hs : ∀ u v, B u v = B v u) (hl : ∀ u, B u u = false) :
    (∀ x, x < n → (OE n B (55 * n ^ 3)).1 x x = false) ↔
      ∃ c : Nat → Bool, ∀ u v : Nat, u < n → v < n → B u v = true → c u ≠ c v := by
  constructor
  · intro h
    have hb : (G n B hs hl).IsBipartite := by
      rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
      intro v p
      by_contra hne
      have ho : Odd p.length := Nat.not_even_iff_odd.mp hne
      have h1 := (walk_lemma n B hs hl v v p (p.length + 1) (by omega)).1 ho
      have h2 := stab n B hn _ v v v.isLt v.isLt h1
      rw [h v v.isLt] at h2
      exact Bool.false_ne_true h2
    obtain ⟨C⟩ := hb
    refine ⟨fun u => if hu : u < n then decide (C ⟨u, hu⟩ = 0) else false, ?_⟩
    intro u v hu hv huv
    have hne : C ⟨u, hu⟩ ≠ C ⟨v, hv⟩ := C.valid (show (G n B hs hl).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    simp only [hu, hv, dite_true]
    revert hne
    generalize C ⟨u, hu⟩ = a
    generalize C ⟨v, hv⟩ = b
    revert a b
    decide
  · rintro ⟨c, hc⟩ x hx
    cases e : (OE n B (55 * n ^ 3)).1 x x
    · rfl
    · exact absurd rfl ((sound n B c hc (55 * n ^ 3) x x hx hx).1 e)

end generic

def Af (n m x : Nat) : Bool := !((List.range n).any fun v => !(adj m x v || x == v))

def Lf (n m x : Nat) : Bool := Af n m x && !((List.range n).any fun v => decide (v < x) && Af n m v)

def Bf (n m u v : Nat) : Bool := (adj m u v && !Lf n m u) && !Lf n m v

def rules : List Rule :=
  [Rule.E 1 2, Rule.eq 1 2, Rule.or 1 2, Rule.not 3, Rule.ex 2 4, Rule.not 5,
   Rule.E 2 3, Rule.eq 2 3, Rule.or 7 8, Rule.not 9, Rule.ex 3 10, Rule.not 11,
   Rule.E 3 1, Rule.eq 3 1, Rule.or 13 14, Rule.not 15, Rule.ex 1 16, Rule.not 17,
   Rule.lt 2 1, Rule.and 19 12, Rule.ex 2 20, Rule.not 21, Rule.and 6 22,
   Rule.lt 3 2, Rule.and 24 18, Rule.ex 3 25, Rule.not 26, Rule.and 12 27,
   Rule.lt 1 3, Rule.and 29 6, Rule.ex 1 30, Rule.not 31, Rule.and 18 32,
   Rule.not 23, Rule.not 28, Rule.not 33,
   Rule.E 1 3, Rule.and 37 34, Rule.and 38 36,
   Rule.and 7 35, Rule.and 40 36,
   Rule.E 3 2, Rule.and 42 36, Rule.and 43 35,
   Rule.prev 52, Rule.prev 49,
   Rule.and 45 41, Rule.ex 2 47, Rule.or 39 48,
   Rule.and 46 44, Rule.ex 3 50, Rule.or 2 51,
   Rule.eq 1 3, Rule.and 49 53, Rule.not 54]

theorem rules_wf : WellFormed 3 true rules = true := by decide
theorem rules_len : rules.length = 55 := rfl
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

theorem rules_refs : ∀ i, i < 55 → refsOK i (rules.getD i (Rule.prev 0)) = true := by decide

theorem gpT (n m : Nat) (P : List Pred) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 55) :
    gp (semRound n m rules P) i =
      semRule n m P (semRound n m rules P) (rules.getD (i - 1) (Rule.prev 0)) := by
  have hi : i - 1 < rules.length := by rw [rules_len]; omega
  have hg := fold_get n m P rules [] (i - 1) hi
  simp only [List.length_nil, Nat.zero_add] at hg
  unfold gp semRound
  rw [hg]
  exact semRule_take n m P _ (i - 1) _ (rules_refs (i - 1) (by omega))


theorem t1 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 1 x y z = adj m x y := by
  rw [gpT n m P 1 (by omega) (by omega)]; rfl

theorem t2 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 2 x y z = (x == y) := by
  rw [gpT n m P 2 (by omega) (by omega)]; rfl

theorem t3 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 3 x y z = (gp (semRound n m rules P) 1 x y z || gp (semRound n m rules P) 2 x y z) := by
  rw [gpT n m P 3 (by omega) (by omega)]; rfl

theorem t4 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 4 x y z = !gp (semRound n m rules P) 3 x y z := by
  rw [gpT n m P 4 (by omega) (by omega)]; rfl

theorem t5 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 5 x y z = (List.range n).any fun v => gp (semRound n m rules P) 4 x v z := by
  rw [gpT n m P 5 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y z

theorem t6 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 6 x y z = !gp (semRound n m rules P) 5 x y z := by
  rw [gpT n m P 6 (by omega) (by omega)]; rfl

theorem t7 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 7 x y z = adj m y z := by
  rw [gpT n m P 7 (by omega) (by omega)]; rfl

theorem t8 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 8 x y z = (y == z) := by
  rw [gpT n m P 8 (by omega) (by omega)]; rfl

theorem t9 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 9 x y z = (gp (semRound n m rules P) 7 x y z || gp (semRound n m rules P) 8 x y z) := by
  rw [gpT n m P 9 (by omega) (by omega)]; rfl

theorem t10 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 10 x y z = !gp (semRound n m rules P) 9 x y z := by
  rw [gpT n m P 10 (by omega) (by omega)]; rfl

theorem t11 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 11 x y z = (List.range n).any fun v => gp (semRound n m rules P) 10 x y v := by
  rw [gpT n m P 11 (by omega) (by omega)]; exact any_congr' fun v _ => upd3 _ v x y z

theorem t12 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 12 x y z = !gp (semRound n m rules P) 11 x y z := by
  rw [gpT n m P 12 (by omega) (by omega)]; rfl

theorem t13 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 13 x y z = adj m z x := by
  rw [gpT n m P 13 (by omega) (by omega)]; rfl

theorem t14 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 14 x y z = (z == x) := by
  rw [gpT n m P 14 (by omega) (by omega)]; rfl

theorem t15 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 15 x y z = (gp (semRound n m rules P) 13 x y z || gp (semRound n m rules P) 14 x y z) := by
  rw [gpT n m P 15 (by omega) (by omega)]; rfl

theorem t16 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 16 x y z = !gp (semRound n m rules P) 15 x y z := by
  rw [gpT n m P 16 (by omega) (by omega)]; rfl

theorem t17 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 17 x y z = (List.range n).any fun v => gp (semRound n m rules P) 16 v y z := by
  rw [gpT n m P 17 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y z

theorem t18 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 18 x y z = !gp (semRound n m rules P) 17 x y z := by
  rw [gpT n m P 18 (by omega) (by omega)]; rfl

theorem t19 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 19 x y z = decide (y < x) := by
  rw [gpT n m P 19 (by omega) (by omega)]; rfl

theorem t20 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 20 x y z = (gp (semRound n m rules P) 19 x y z && gp (semRound n m rules P) 12 x y z) := by
  rw [gpT n m P 20 (by omega) (by omega)]; rfl

theorem t21 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 21 x y z = (List.range n).any fun v => gp (semRound n m rules P) 20 x v z := by
  rw [gpT n m P 21 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y z

theorem t22 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 22 x y z = !gp (semRound n m rules P) 21 x y z := by
  rw [gpT n m P 22 (by omega) (by omega)]; rfl

theorem t23 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 23 x y z = (gp (semRound n m rules P) 6 x y z && gp (semRound n m rules P) 22 x y z) := by
  rw [gpT n m P 23 (by omega) (by omega)]; rfl

theorem t24 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 24 x y z = decide (z < y) := by
  rw [gpT n m P 24 (by omega) (by omega)]; rfl

theorem t25 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 25 x y z = (gp (semRound n m rules P) 24 x y z && gp (semRound n m rules P) 18 x y z) := by
  rw [gpT n m P 25 (by omega) (by omega)]; rfl

theorem t26 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 26 x y z = (List.range n).any fun v => gp (semRound n m rules P) 25 x y v := by
  rw [gpT n m P 26 (by omega) (by omega)]; exact any_congr' fun v _ => upd3 _ v x y z

theorem t27 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 27 x y z = !gp (semRound n m rules P) 26 x y z := by
  rw [gpT n m P 27 (by omega) (by omega)]; rfl

theorem t28 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 28 x y z = (gp (semRound n m rules P) 12 x y z && gp (semRound n m rules P) 27 x y z) := by
  rw [gpT n m P 28 (by omega) (by omega)]; rfl

theorem t29 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 29 x y z = decide (x < z) := by
  rw [gpT n m P 29 (by omega) (by omega)]; rfl

theorem t30 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 30 x y z = (gp (semRound n m rules P) 29 x y z && gp (semRound n m rules P) 6 x y z) := by
  rw [gpT n m P 30 (by omega) (by omega)]; rfl

theorem t31 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 31 x y z = (List.range n).any fun v => gp (semRound n m rules P) 30 v y z := by
  rw [gpT n m P 31 (by omega) (by omega)]; exact any_congr' fun v _ => upd1 _ v x y z

theorem t32 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 32 x y z = !gp (semRound n m rules P) 31 x y z := by
  rw [gpT n m P 32 (by omega) (by omega)]; rfl

theorem t33 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 33 x y z = (gp (semRound n m rules P) 18 x y z && gp (semRound n m rules P) 32 x y z) := by
  rw [gpT n m P 33 (by omega) (by omega)]; rfl

theorem t34 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 34 x y z = !gp (semRound n m rules P) 23 x y z := by
  rw [gpT n m P 34 (by omega) (by omega)]; rfl

theorem t35 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 35 x y z = !gp (semRound n m rules P) 28 x y z := by
  rw [gpT n m P 35 (by omega) (by omega)]; rfl

theorem t36 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 36 x y z = !gp (semRound n m rules P) 33 x y z := by
  rw [gpT n m P 36 (by omega) (by omega)]; rfl

theorem t37 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 37 x y z = adj m x z := by
  rw [gpT n m P 37 (by omega) (by omega)]; rfl

theorem t38 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 38 x y z = (gp (semRound n m rules P) 37 x y z && gp (semRound n m rules P) 34 x y z) := by
  rw [gpT n m P 38 (by omega) (by omega)]; rfl

theorem t39 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 39 x y z = (gp (semRound n m rules P) 38 x y z && gp (semRound n m rules P) 36 x y z) := by
  rw [gpT n m P 39 (by omega) (by omega)]; rfl

theorem t40 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 40 x y z = (gp (semRound n m rules P) 7 x y z && gp (semRound n m rules P) 35 x y z) := by
  rw [gpT n m P 40 (by omega) (by omega)]; rfl

theorem t41 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 41 x y z = (gp (semRound n m rules P) 40 x y z && gp (semRound n m rules P) 36 x y z) := by
  rw [gpT n m P 41 (by omega) (by omega)]; rfl

theorem t42 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 42 x y z = adj m z y := by
  rw [gpT n m P 42 (by omega) (by omega)]; rfl

theorem t43 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 43 x y z = (gp (semRound n m rules P) 42 x y z && gp (semRound n m rules P) 36 x y z) := by
  rw [gpT n m P 43 (by omega) (by omega)]; rfl

theorem t44 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 44 x y z = (gp (semRound n m rules P) 43 x y z && gp (semRound n m rules P) 35 x y z) := by
  rw [gpT n m P 44 (by omega) (by omega)]; rfl

theorem t45 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 45 x y z = gp P 52 x y z := by
  rw [gpT n m P 45 (by omega) (by omega)]; rfl

theorem t46 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 46 x y z = gp P 49 x y z := by
  rw [gpT n m P 46 (by omega) (by omega)]; rfl

theorem t47 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 47 x y z = (gp (semRound n m rules P) 45 x y z && gp (semRound n m rules P) 41 x y z) := by
  rw [gpT n m P 47 (by omega) (by omega)]; rfl

theorem t48 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 48 x y z = (List.range n).any fun v => gp (semRound n m rules P) 47 x v z := by
  rw [gpT n m P 48 (by omega) (by omega)]; exact any_congr' fun v _ => upd2 _ v x y z

theorem t49 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 49 x y z = (gp (semRound n m rules P) 39 x y z || gp (semRound n m rules P) 48 x y z) := by
  rw [gpT n m P 49 (by omega) (by omega)]; rfl

theorem t50 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 50 x y z = (gp (semRound n m rules P) 46 x y z && gp (semRound n m rules P) 44 x y z) := by
  rw [gpT n m P 50 (by omega) (by omega)]; rfl

theorem t51 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 51 x y z = (List.range n).any fun v => gp (semRound n m rules P) 50 x y v := by
  rw [gpT n m P 51 (by omega) (by omega)]; exact any_congr' fun v _ => upd3 _ v x y z

theorem t52 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 52 x y z = (gp (semRound n m rules P) 2 x y z || gp (semRound n m rules P) 51 x y z) := by
  rw [gpT n m P 52 (by omega) (by omega)]; rfl

theorem t53 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 53 x y z = (x == z) := by
  rw [gpT n m P 53 (by omega) (by omega)]; rfl

theorem t54 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 54 x y z = (gp (semRound n m rules P) 49 x y z && gp (semRound n m rules P) 53 x y z) := by
  rw [gpT n m P 54 (by omega) (by omega)]; rfl

theorem t55 (n m : Nat) (P : List Pred) (x y z : Nat) :
    gp (semRound n m rules P) 55 x y z = !gp (semRound n m rules P) 54 x y z := by
  rw [gpT n m P 55 (by omega) (by omega)]; rfl


theorem sem49 (n m : Nat) (P : List Pred) : gp (semRound n m rules P) 49 =
    fun x _ z => Bf n m x z || (List.range n).any fun v => gp P 52 x v z && Bf n m v z := by
  funext x y z
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t47, t48, t49, t50, t51, t52, t53, t54, t55, t45, t46]
  all_goals rfl

theorem sem52 (n m : Nat) (P : List Pred) : gp (semRound n m rules P) 52 =
    fun x y _ => (x == y) || (List.range n).any fun v => gp P 49 x y v && Bf n m v y := by
  funext x y z
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t47, t48, t49, t50, t51, t52, t53, t54, t55, t45, t46]
  all_goals rfl

theorem sem55 (n m : Nat) (P : List Pred) : gp (semRound n m rules P) 55 =
    fun x y z => !(gp (semRound n m rules P) 49 x y z && (x == z)) := by
  funext x y z
  simp only [t55, t54, t53]
  all_goals rfl

def Inv (n m k : Nat) (P : List Pred) : Prop :=
  gp P 49 = (fun x _ z => (OE n (Bf n m) k).1 x z) ∧
  gp P 52 = (fun x y _ => (OE n (Bf n m) k).2 x y)

theorem inv_round (n m k : Nat) (P : List Pred) (h : Inv n m k P) :
    Inv n m (k + 1) (semRound n m rules P) := by
  constructor
  · rw [sem49, h.2]; rfl
  · rw [sem52, h.1]; rfl

theorem inv_iter (n m : Nat) : ∀ j k (P : List Pred), Inv n m k P →
    Inv n m (k + j) (semIter n m rules j P) := by
  intro j
  induction j with
  | zero => intro k P h; simpa [semIter] using h
  | succ j ih =>
    intro k P h
    have := ih (k + 1) _ (inv_round n m k P h)
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

def P0 : List Pred := rules.map fun _ => fun _ _ _ => false

theorem inv_zero (n m : Nat) : Inv n m 0 P0 := ⟨rfl, rfl⟩

theorem init_eq (n : Nat) : (rules.map fun _ => (0 : Nat)) = P0.map (rel n) := by
  unfold P0
  rw [List.map_map]
  apply List.map_congr_left
  intro _ _
  exact (maskOf_false _).symm

theorem answer_iff (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m rules = true ↔ ∀ x, x < n → (OE n (Bf n m) (55 * n ^ 3)).1 x x = false := by
  have hK : 55 * n ^ 3 = (55 * n ^ 3 - 1) + 1 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    omega
  unfold answer
  simp only [rules_len]
  rw [init_eq n, iter_rel n m rules rules_vok, hK, semIter_succ', getRel_map, sem55]
  have hI := inv_round n m _ _ (inv_iter n m (55 * n ^ 3 - 1) 0 P0 (inv_zero n m))
  rw [Nat.zero_add] at hI
  rw [hI.1]
  simp only [beq_iff_eq]
  unfold rel
  rw [maskOf_full]
  constructor
  · intro h x hx
    have := h (enc n x 0 x) (enc_lt hx (by omega) hx)
    rw [dig_enc1 hx, dig_enc3 hx (by omega) hx] at this
    simpa using this
  · intro h t ht
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
    rw [dig_enc1 hx, dig_enc3 hx hy hz]
    by_cases hxz : x = z
    · subst hxz
      have := h x hx
      simp [this]
    · simp [hxz]

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self (m u : Nat) : adj m u u = false := by
  simp [adj]

theorem Bf_symm (n m : Nat) : ∀ u v, Bf n m u v = Bf n m v u := by
  intro u v
  unfold Bf
  rw [adj_symm m u v]
  cases Lf n m u <;> cases Lf n m v <;> simp

theorem Bf_self (n m : Nat) : ∀ u, Bf n m u u = false := by
  intro u
  simp [Bf, adj_self]

theorem answer_two (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m rules = true ↔
      ∃ c : Nat → Bool, ∀ u v : Nat, u < n → v < n → Bf n m u v = true → c u ≠ c v := by
  rw [answer_iff n m hn]
  exact mainB n (Bf n m) hn (Bf_symm n m) (Bf_self n m)

end PEqualNP.Outside.L_lib_24586_aux

namespace PEqualNP.Outside.L_lib_24586_aux
open PEqualNP.UniformTemplate

theorem Af_iff (n m x : Nat) : Af n m x = true ↔ ∀ v, v < n → v ≠ x → adj m x v = true := by
  unfold Af
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.not_eq_false,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h v hv hne
    rcases h v hv with h1 | h1
    · exact h1
    · exact absurd h1.symm hne
  · intro h v hv
    by_cases hvx : v = x
    · right; exact hvx.symm
    · left; exact h v hv hvx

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

theorem adj_ne (m u v : Nat) (h : adj m u v = true) : u ≠ v := by
  intro e; subst e; rw [adj_self] at h; exact Bool.false_ne_true h

theorem final (n m : Nat) (hn : 1 ≤ n)
    (ha : ∃ a, a < n ∧ ∀ v, v < n → v ≠ a → adj m a v = true) :
    answer n 3 m rules = threeCol n m := by
  have hex : ∃ x, x < n ∧ Af n m x = true := by
    obtain ⟨a, han, hav⟩ := ha
    exact ⟨a, han, (Af_iff n m a).2 hav⟩
  classical
  let l := Nat.find hex
  have hl : l < n ∧ Af n m l = true := Nat.find_spec hex
  have hmin : ∀ y, y < l → ¬ (y < n ∧ Af n m y = true) := fun y hy => Nat.find_min hex hy
  have hLf : ∀ x, x < n → (Lf n m x = true ↔ x = l) := by
    intro x hx
    unfold Lf
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
      Bool.not_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hle : l ≤ x := Nat.find_min' hex ⟨hx, h1⟩
      by_contra hne
      have hlt : l < x := lt_of_le_of_ne hle (Ne.symm hne)
      have := h2 l hl.1
      rw [hl.2] at this
      simp [hlt] at this
    · rintro rfl
      refine ⟨hl.2, fun v hv => ?_⟩
      by_cases hvl : v < l
      · have : ¬ Af n m v = true := fun h => hmin v hvl ⟨hv, h⟩
        simp only [Bool.not_eq_true] at this
        simp [this]
      · simp [hvl]
  have hBf : ∀ u v, u < n → v < n → (Bf n m u v = true ↔ adj m u v = true ∧ u ≠ l ∧ v ≠ l) := by
    intro u v hu hv
    unfold Bf
    have e1 := hLf u hu
    have e2 := hLf v hv
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun h => ?_, fun h => ?_⟩
      · rw [e1.2 h] at h2; exact absurd h2 (by simp)
      · rw [e2.2 h] at h3; exact absurd h3 (by simp)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · cases e : Lf n m u
        · rfl
        · exact absurd (e1.1 e) h2
      · cases e : Lf n m v
        · rfl
        · exact absurd (e2.1 e) h3
  have huniv : ∀ v, v < n → v ≠ l → adj m l v = true := (Af_iff n m l).1 hl.2
  apply Bool.eq_iff_iff.mpr
  rw [answer_two n m hn, threeCol_iff]
  constructor
  · rintro ⟨c, hc⟩
    let f : Nat → Nat := fun u => if u = l then 2 else if c u then 1 else 0
    refine ⟨code f n, code_lt n f, fun u v hu hv huv => ?_⟩
    rw [dig3_code f n u hu, dig3_code f n v hv]
    have huv' := adj_ne m u v huv
    by_cases hul : u = l
    · have hvl : v ≠ l := by rw [← hul]; exact Ne.symm huv'
      simp only [f, hul, hvl, ite_true, ite_false]
      cases c v <;> simp
    · by_cases hvl : v = l
      · simp only [f, hul, hvl, ite_true, ite_false]
        cases c u <;> simp
      · have hne := hc u v hu hv ((hBf u v hu hv).2 ⟨huv, hul, hvl⟩)
        simp only [f, hul, hvl, ite_false]
        revert hne
        cases c u <;> cases c v <;> simp
  · rintro ⟨C, _, hC⟩
    let k := dig 3 C (l + 1)
    refine ⟨fun u => decide (dig 3 C (u + 1) = (k + 1) % 3), fun u v hu hv huv => ?_⟩
    obtain ⟨h1, hul, hvl⟩ := (hBf u v hu hv).1 huv
    have hu3 : dig 3 C (u + 1) < 3 := Nat.mod_lt _ (by omega)
    have hv3 : dig 3 C (v + 1) < 3 := Nat.mod_lt _ (by omega)
    have hk3 : k < 3 := Nat.mod_lt _ (by omega)
    have hku : dig 3 C (u + 1) ≠ k := fun e => hC l u hl.1 hu (huniv u hu hul) e.symm
    have hkv : dig 3 C (v + 1) ≠ k := fun e => hC l v hl.1 hv (huniv v hv hvl) e.symm
    have huv2 := hC u v hu hv h1
    intro e
    have hiff : (dig 3 C (u + 1) = (k + 1) % 3) ↔ (dig 3 C (v + 1) = (k + 1) % 3) := by
      simpa using e
    by_cases p : dig 3 C (u + 1) = (k + 1) % 3
    · have q := hiff.1 p
      omega
    · have q : ¬ dig 3 C (v + 1) = (k + 1) % 3 := fun q => p (hiff.2 q)
      omega

end PEqualNP.Outside.L_lib_24586_aux

theorem PEqualNP.Outside.L_lib_24586 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 256 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ a, a < n ∧ ∀ v, v < n → v ≠ a → PEqualNP.UniformTemplate.adj m a v = true) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m) :=
  ⟨PEqualNP.Outside.L_lib_24586_aux.rules, PEqualNP.Outside.L_lib_24586_aux.rules_wf,
    by rw [PEqualNP.Outside.L_lib_24586_aux.rules_len]; omega,
    fun n m hn ha => PEqualNP.Outside.L_lib_24586_aux.final n m hn ha⟩
