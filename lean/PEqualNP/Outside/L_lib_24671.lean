import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24671
open PEqualNP.UniformTemplate

lemma testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have hstep : maskOf (N + 1) p
        = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [hstep]
    by_cases h : t = N
    · subst h
      cases hp : p t
      · simp [ih, hp]
      · simp [Nat.testBit_or, Nat.one_shiftLeft, ih, hp]
    · have h1 : decide (t ≤ N) = decide (t < N) := by
        apply decide_eq_decide.mpr; omega
      have h2 : ¬ N = t := fun e => h e.symm
      cases hp : p N
      · simp [ih, h1]
      · simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, ih, h1, h2]

def enc (n a b c : Nat) : Nat := a + n * (b + n * c)

lemma enc_lt {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : enc n a b c < n ^ 3 := by
  have h1 : b + n * c < n * n := by
    have : n * (c + 1) ≤ n * n := Nat.mul_le_mul_left n hc
    rw [Nat.mul_add] at this; omega
  have h2 : n * (b + n * c + 1) ≤ n * (n * n) := Nat.mul_le_mul_left n h1
  rw [Nat.mul_add] at h2
  have h3 : n ^ 3 = n * (n * n) := by ring
  unfold enc; omega

lemma dig1 {n a b c : Nat} (ha : a < n) : dig n (enc n a b c) 1 = a := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

lemma enc_div {n a b c : Nat} (ha : a < n) : enc n a b c / n = b + n * c := by
  have hn : 0 < n := by omega
  unfold enc
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]

lemma dig2 {n a b c : Nat} (ha : a < n) (hb : b < n) : dig n (enc n a b c) 2 = b := by
  have : n ^ (2 - 1) = n := by simp
  unfold dig
  rw [this, enc_div ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

lemma dig3 {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n) :
    dig n (enc n a b c) 3 = c := by
  have hn : 0 < n := by omega
  have : n ^ (3 - 1) = n * n := by
    show n ^ 2 = n * n
    ring
  unfold dig
  rw [this, ← Nat.div_div_eq_div_mul, enc_div ha, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt hb, Nat.zero_add, Nat.mod_eq_of_lt hc]

lemma set1 {n a b c v : Nat} (ha : a < n) : setDig n (enc n a b c) 1 v = enc n v b c := by
  unfold setDig
  rw [dig1 ha]
  simp only [enc, Nat.sub_self, pow_zero, Nat.mul_one]
  omega

lemma set2 {n a b c v : Nat} (ha : a < n) (hb : b < n) :
    setDig n (enc n a b c) 2 v = enc n a v c := by
  unfold setDig
  rw [dig2 ha hb]
  have : n ^ (2 - 1) = n := by simp
  rw [this]
  have e : ∀ x, enc n a x c = (a + n * (n * c)) + x * n := by
    intro x; unfold enc; ring
  rw [e b, e v, Nat.add_sub_cancel]

lemma set3 {n a b c v : Nat} (ha : a < n) (hb : b < n) (hc : c < n) :
    setDig n (enc n a b c) 3 v = enc n a b v := by
  unfold setDig
  rw [dig3 ha hb hc]
  have : n ^ (3 - 1) = n * n := by
    show n ^ 2 = n * n
    ring
  rw [this]
  have e : ∀ x, enc n a b x = (a + n * b) + x * (n * n) := by
    intro x; unfold enc; ring
  rw [e c, e v, Nat.add_sub_cancel]

lemma decomp {n t : Nat} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = enc n a b c := by
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · apply Nat.div_lt_of_lt_mul
    apply Nat.div_lt_of_lt_mul
    have : n * (n * n) = n ^ 3 := by ring
    omega
  · unfold enc
    rw [Nat.mod_add_div (t / n) n, Nat.mod_add_div t n]

def B (n w a b c : Nat) : Bool := Nat.testBit w (enc n a b c)

variable {n m a b c : Nat}

lemma B_and (x y : Nat) : B n (x &&& y) a b c = (B n x a b c && B n y a b c) := by
  simp [B, Nat.testBit_and]

lemma B_or (x y : Nat) : B n (x ||| y) a b c = (B n x a b c || B n y a b c) := by
  simp [B, Nat.testBit_or]

lemma B_not (x : Nat) (ha : a < n) (hb : b < n) (hc : c < n) :
    B n ((2 ^ (n ^ 3) - 1) ^^^ x) a b c = !(B n x a b c) := by
  have h := enc_lt ha hb hc
  simp [B, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, h]

lemma B_mask (p : Nat → Bool) (ha : a < n) (hb : b < n) (hc : c < n) :
    B n (maskOf (n ^ 3) p) a b c = p (enc n a b c) := by
  have h := enc_lt ha hb hc
  simp [B, testBit_maskOf, h]

lemma B_ex1 (w : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (prv cur : List Nat) (i : Nat)
    (hw : getRel cur i = w) :
    B n (evalRule n 3 m prv cur (.ex 1 i)) a b c = true ↔ ∃ v < n, B n w v b c = true := by
  simp only [evalRule, hw]
  rw [B_mask _ ha hb hc]
  simp only [List.any_eq_true, List.mem_range, set1 ha]
  rfl

lemma B_ex2 (w : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (prv cur : List Nat) (i : Nat)
    (hw : getRel cur i = w) :
    B n (evalRule n 3 m prv cur (.ex 2 i)) a b c = true ↔ ∃ v < n, B n w a v c = true := by
  simp only [evalRule, hw]
  rw [B_mask _ ha hb hc]
  simp only [List.any_eq_true, List.mem_range, set2 ha hb]
  rfl

lemma B_ex3 (w : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (prv cur : List Nat) (i : Nat)
    (hw : getRel cur i = w) :
    B n (evalRule n 3 m prv cur (.ex 3 i)) a b c = true ↔ ∃ v < n, B n w a b v = true := by
  simp only [evalRule, hw]
  rw [B_mask _ ha hb hc]
  simp only [List.any_eq_true, List.mem_range, set3 ha hb hc]
  rfl

def T : List Rule := [Rule.prev 26, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3, Rule.and 1 5, Rule.ex 1 6, Rule.not 1, Rule.E 1 2, Rule.E 1 3, Rule.not 4, Rule.not 7, Rule.eq 2 3, Rule.not 13, Rule.E 2 3, Rule.not 15, Rule.and 14 16, Rule.and 9 10, Rule.and 11 18, Rule.and 12 19, Rule.and 17 20, Rule.ex 3 21, Rule.ex 2 22, Rule.not 23, Rule.and 8 24, Rule.or 1 25, Rule.lt 3 2, Rule.lt 2 3, Rule.and 9 28, Rule.and 11 29, Rule.ex 2 30, Rule.and 10 27, Rule.and 12 32, Rule.and 31 33, Rule.ex 3 34, Rule.and 9 11, Rule.and 35 36, Rule.ex 2 37, Rule.prev 44, Rule.and 25 38, Rule.ex 3 40, Rule.ex 2 41, Rule.ex 1 42, Rule.or 39 43, Rule.not 44]

def Clique (n m : Nat) : Prop :=
  ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ adj m a b = true ∧ adj m a c = true ∧ adj m a d = true ∧ adj m b c = true ∧ adj m b d = true ∧ adj m c d = true

def Inv (n m : Nat) (s : List Nat) : Prop :=
  (∀ a b c b' c', a < n → b < n → c < n → b' < n → c' < n →
      B n (getRel s 26) a b c = B n (getRel s 26) a b' c') ∧
  (getRel s 44 ≠ 0 → Clique n m)

lemma or_ne_zero {x y : Nat} (h : x ||| y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [hc.1, hc.2]
  rfl

lemma maskOf_ne_zero {N : Nat} {p : Nat → Bool} (h : maskOf N p ≠ 0) :
    ∃ t < N, p t = true := by
  by_contra hc
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_maskOf, Nat.zero_testBit]
  by_cases hi : i < N
  · cases hp : p i
    · simp
    · exact absurd ⟨i, hi, hp⟩ hc
  · simp [hi]

lemma round_snoc (n r m : Nat) (l : List Rule) (x : Rule) (prv : List Nat) :
    round n r m (l ++ [x]) prv = round n r m l prv ++ [evalRule n r m prv (round n r m l prv) x] := by
  simp only [PEqualNP.UniformTemplate.round, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma round_length (n r m : Nat) (prv : List Nat) (l : List Rule) :
    (round n r m l prv).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [round_snoc]; simp [ih]

lemma round_prefix (n r m : Nat) (prv : List Nat) (l l' : List Rule) :
    ∃ e, round n r m (l ++ l') prv = round n r m l prv ++ e := by
  induction l' using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton l' x ih =>
    obtain ⟨e, he⟩ := ih
    rw [← List.append_assoc, round_snoc, he, List.append_assoc]
    exact ⟨_, rfl⟩

lemma round_pre (n r m : Nat) (prv : List Nat) (l : List Rule) (j i : Nat)
    (hi : i - 1 < j) (hj : j ≤ l.length) :
    getRel (round n r m (l.take j) prv) i = getRel (round n r m l prv) i := by
  obtain ⟨e, he⟩ := round_prefix n r m prv (l.take j) (l.drop j)
  rw [List.take_append_drop] at he
  have hlen : i - 1 < (round n r m (l.take j) prv).length := by
    rw [round_length, List.length_take]; omega
  unfold getRel
  rw [he, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

lemma round_get (n r m : Nat) (prv : List Nat) (l : List Rule) (i : Nat) (x : Rule)
    (h : l[i]? = some x) :
    getRel (round n r m l prv) (i + 1) = evalRule n r m prv (round n r m (l.take i) prv) x := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  have ht : l.take (i + 1) = l.take i ++ [x] := by
    rw [List.take_succ_eq_append_getElem hi, hx]
  rw [← round_pre n r m prv l (i + 1) (i + 1) (by omega) (by omega), ht, round_snoc]
  have hlen : (round n r m (l.take i) prv).length = i := by
    rw [round_length, List.length_take]; omega
  unfold getRel
  rw [List.getD_eq_getElem?_getD, Nat.add_sub_cancel, List.getElem?_append_right (by omega), hlen]
  simp

lemma get_le {l : List Rule} {i : Nat} {x : Rule} (h : l[i]? = some x) : i ≤ l.length := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  omega

lemma get_and (n r m : Nat) (prv : List Nat) (l : List Rule) (i a b : Nat)
    (h : l[i]? = some (.and a b)) (ha : a - 1 < i) (hb : b - 1 < i) :
    getRel (round n r m l prv) (i + 1)
      = getRel (round n r m l prv) a &&& getRel (round n r m l prv) b := by
  rw [round_get n r m prv l i _ h]
  simp only [evalRule]
  rw [round_pre n r m prv l i a ha (get_le h), round_pre n r m prv l i b hb (get_le h)]

lemma get_or (n r m : Nat) (prv : List Nat) (l : List Rule) (i a b : Nat)
    (h : l[i]? = some (.or a b)) (ha : a - 1 < i) (hb : b - 1 < i) :
    getRel (round n r m l prv) (i + 1)
      = getRel (round n r m l prv) a ||| getRel (round n r m l prv) b := by
  rw [round_get n r m prv l i _ h]
  simp only [evalRule]
  rw [round_pre n r m prv l i a ha (get_le h), round_pre n r m prv l i b hb (get_le h)]

lemma get_not (n r m : Nat) (prv : List Nat) (l : List Rule) (i a : Nat)
    (h : l[i]? = some (.not a)) (ha : a - 1 < i) :
    getRel (round n r m l prv) (i + 1)
      = (2 ^ (n ^ r) - 1) ^^^ getRel (round n r m l prv) a := by
  rw [round_get n r m prv l i _ h]
  simp only [evalRule]
  rw [round_pre n r m prv l i a ha (get_le h)]

lemma get_ex (n r m : Nat) (prv : List Nat) (l : List Rule) (i a b : Nat)
    (h : l[i]? = some (.ex a b)) (hb : b - 1 < i) :
    getRel (round n r m l prv) (i + 1)
      = evalRule n r m prv (round n r m l prv) (.ex a b) := by
  rw [round_get n r m prv l i _ h]
  simp only [evalRule]
  rw [round_pre n r m prv l i b hb (get_le h)]

lemma get_atom (n r m : Nat) (prv cur : List Nat) (l : List Rule) (i : Nat) (x : Rule)
    (h : l[i]? = some x)
    (hx : ∀ c c', evalRule n r m prv c x = evalRule n r m prv c' x) :
    getRel (round n r m l prv) (i + 1) = evalRule n r m prv cur x := by
  rw [round_get n r m prv l i _ h]
  exact hx _ _

lemma step (hn : 0 < n) (prv : List Nat) (h : Inv n m prv) : Inv n m (round n 3 m T prv) := by
  obtain ⟨hR, hL⟩ := h
  generalize hs : round n 3 m T prv = s
  have At : ∀ (i : Nat) (x : Rule), T[i]? = some x →
      (∀ c c', evalRule n 3 m prv c x = evalRule n 3 m prv c' x) →
      getRel s (i + 1) = evalRule n 3 m prv [] x := by
    intro i x hi hx; rw [← hs]; exact get_atom n 3 m prv [] T i x hi hx
  have An : ∀ i a b : Nat, T[i]? = some (.and a b) → a - 1 < i → b - 1 < i →
      getRel s (i + 1) = getRel s a &&& getRel s b := by
    intro i a b hi ha hb; rw [← hs]; exact get_and n 3 m prv T i a b hi ha hb
  have Or' : ∀ i a b : Nat, T[i]? = some (.or a b) → a - 1 < i → b - 1 < i →
      getRel s (i + 1) = getRel s a ||| getRel s b := by
    intro i a b hi ha hb; rw [← hs]; exact get_or n 3 m prv T i a b hi ha hb
  have No : ∀ i a : Nat, T[i]? = some (.not a) → a - 1 < i →
      getRel s (i + 1) = (2 ^ (n ^ 3) - 1) ^^^ getRel s a := by
    intro i a hi ha; rw [← hs]; exact get_not n 3 m prv T i a hi ha
  have Ex : ∀ i a b : Nat, T[i]? = some (.ex a b) → b - 1 < i →
      getRel s (i + 1) = evalRule n 3 m prv s (.ex a b) := by
    intro i a b hi hb; rw [← hs]; exact get_ex n 3 m prv T i a b hi hb
  have h1 : getRel s 1 = getRel prv 26 :=
    (At 0 (.prev 26) rfl (fun _ _ => by simp only [evalRule])).trans (by simp only [evalRule])
  have h2 : getRel s 2 = evalRule n 3 m prv [] (.eq 1 2) :=
    At 1 _ rfl (fun _ _ => by simp only [evalRule])
  have h3 : getRel s 3 = getRel s 1 &&& getRel s 2 := An 2 1 2 rfl (by omega) (by omega)
  have h4 : getRel s 4 = evalRule n 3 m prv s (.ex 1 3) := Ex 3 1 3 rfl (by omega)
  have h5 : getRel s 5 = evalRule n 3 m prv [] (.eq 1 3) :=
    At 4 _ rfl (fun _ _ => by simp only [evalRule])
  have h6 : getRel s 6 = getRel s 1 &&& getRel s 5 := An 5 1 5 rfl (by omega) (by omega)
  have h7 : getRel s 7 = evalRule n 3 m prv s (.ex 1 6) := Ex 6 1 6 rfl (by omega)
  have h8 : getRel s 8 = (2 ^ (n ^ 3) - 1) ^^^ getRel s 1 := No 7 1 rfl (by omega)
  have h9 : getRel s 9 = evalRule n 3 m prv [] (.E 1 2) :=
    At 8 _ rfl (fun _ _ => by simp only [evalRule])
  have h10 : getRel s 10 = evalRule n 3 m prv [] (.E 1 3) :=
    At 9 _ rfl (fun _ _ => by simp only [evalRule])
  have h11 : getRel s 11 = (2 ^ (n ^ 3) - 1) ^^^ getRel s 4 := No 10 4 rfl (by omega)
  have h12 : getRel s 12 = (2 ^ (n ^ 3) - 1) ^^^ getRel s 7 := No 11 7 rfl (by omega)
  have h13 : getRel s 13 = evalRule n 3 m prv [] (.eq 2 3) :=
    At 12 _ rfl (fun _ _ => by simp only [evalRule])
  have h14 : getRel s 14 = (2 ^ (n ^ 3) - 1) ^^^ getRel s 13 := No 13 13 rfl (by omega)
  have h15 : getRel s 15 = evalRule n 3 m prv [] (.E 2 3) :=
    At 14 _ rfl (fun _ _ => by simp only [evalRule])
  have h16 : getRel s 16 = (2 ^ (n ^ 3) - 1) ^^^ getRel s 15 := No 15 15 rfl (by omega)
  have h17 : getRel s 17 = getRel s 14 &&& getRel s 16 := An 16 14 16 rfl (by omega) (by omega)
  have h18 : getRel s 18 = getRel s 9 &&& getRel s 10 := An 17 9 10 rfl (by omega) (by omega)
  have h19 : getRel s 19 = getRel s 11 &&& getRel s 18 := An 18 11 18 rfl (by omega) (by omega)
  have h20 : getRel s 20 = getRel s 12 &&& getRel s 19 := An 19 12 19 rfl (by omega) (by omega)
  have h21 : getRel s 21 = getRel s 17 &&& getRel s 20 := An 20 17 20 rfl (by omega) (by omega)
  have h22 : getRel s 22 = evalRule n 3 m prv s (.ex 3 21) := Ex 21 3 21 rfl (by omega)
  have h23 : getRel s 23 = evalRule n 3 m prv s (.ex 2 22) := Ex 22 2 22 rfl (by omega)
  have h24 : getRel s 24 = (2 ^ (n ^ 3) - 1) ^^^ getRel s 23 := No 23 23 rfl (by omega)
  have h25 : getRel s 25 = getRel s 8 &&& getRel s 24 := An 24 8 24 rfl (by omega) (by omega)
  have h26 : getRel s 26 = getRel s 1 ||| getRel s 25 := Or' 25 1 25 rfl (by omega) (by omega)
  have h27 : getRel s 27 = evalRule n 3 m prv [] (.lt 3 2) :=
    At 26 _ rfl (fun _ _ => by simp only [evalRule])
  have h28 : getRel s 28 = evalRule n 3 m prv [] (.lt 2 3) :=
    At 27 _ rfl (fun _ _ => by simp only [evalRule])
  have h29 : getRel s 29 = getRel s 9 &&& getRel s 28 := An 28 9 28 rfl (by omega) (by omega)
  have h30 : getRel s 30 = getRel s 11 &&& getRel s 29 := An 29 11 29 rfl (by omega) (by omega)
  have h31 : getRel s 31 = evalRule n 3 m prv s (.ex 2 30) := Ex 30 2 30 rfl (by omega)
  have h32 : getRel s 32 = getRel s 10 &&& getRel s 27 := An 31 10 27 rfl (by omega) (by omega)
  have h33 : getRel s 33 = getRel s 12 &&& getRel s 32 := An 32 12 32 rfl (by omega) (by omega)
  have h34 : getRel s 34 = getRel s 31 &&& getRel s 33 := An 33 31 33 rfl (by omega) (by omega)
  have h35 : getRel s 35 = evalRule n 3 m prv s (.ex 3 34) := Ex 34 3 34 rfl (by omega)
  have h36 : getRel s 36 = getRel s 9 &&& getRel s 11 := An 35 9 11 rfl (by omega) (by omega)
  have h37 : getRel s 37 = getRel s 35 &&& getRel s 36 := An 36 35 36 rfl (by omega) (by omega)
  have h38 : getRel s 38 = evalRule n 3 m prv s (.ex 2 37) := Ex 37 2 37 rfl (by omega)
  have h39 : getRel s 39 = getRel prv 44 :=
    (At 38 (.prev 44) rfl (fun _ _ => by simp only [evalRule])).trans (by simp only [evalRule])
  have h40 : getRel s 40 = getRel s 25 &&& getRel s 38 := An 39 25 38 rfl (by omega) (by omega)
  have h41 : getRel s 41 = evalRule n 3 m prv s (.ex 3 40) := Ex 40 3 40 rfl (by omega)
  have h42 : getRel s 42 = evalRule n 3 m prv s (.ex 2 41) := Ex 41 2 41 rfl (by omega)
  have h43 : getRel s 43 = evalRule n 3 m prv s (.ex 1 42) := Ex 42 1 42 rfl (by omega)
  have h44 : getRel s 44 = getRel s 39 ||| getRel s 43 := Or' 43 39 43 rfl (by omega) (by omega)
  clear At An Or' No Ex hs

  let P : Nat → Bool := fun x => B n (getRel prv 26) x 0 0
  have hP : ∀ x y z, x < n → y < n → z < n → B n (getRel s 1) x y z = P x := by
    intro x y z hx hy hz
    rw [h1]
    exact hR x y z 0 0 hx hy hz hn hn
  have k4 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 4) x y z = P y := by
    intro x y z hx hy hz
    rw [Bool.eq_iff_iff, h4, B_ex1 (getRel s 3) hx hy hz prv s 3 rfl]
    constructor
    · rintro ⟨v, hv, hb⟩
      rw [h3, B_and, h2, Bool.and_eq_true] at hb
      simp only [evalRule] at hb
      rw [B_mask _ hv hy hz, dig1 hv, dig2 hv hy, beq_iff_eq, hP v y z hv hy hz] at hb
      rw [← hb.2]; exact hb.1
    · intro hp
      refine ⟨y, hy, ?_⟩
      rw [h3, B_and, h2, Bool.and_eq_true]
      simp only [evalRule]
      rw [B_mask _ hy hy hz, dig1 hy, dig2 hy hy, beq_iff_eq, hP y y z hy hy hz]
      exact ⟨hp, rfl⟩
  have k7 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 7) x y z = P z := by
    intro x y z hx hy hz
    rw [Bool.eq_iff_iff, h7, B_ex1 (getRel s 6) hx hy hz prv s 6 rfl]
    constructor
    · rintro ⟨v, hv, hb⟩
      rw [h6, B_and, h5, Bool.and_eq_true] at hb
      simp only [evalRule] at hb
      rw [B_mask _ hv hy hz, dig1 hv, dig3 hv hy hz, beq_iff_eq, hP v y z hv hy hz] at hb
      rw [← hb.2]; exact hb.1
    · intro hp
      refine ⟨z, hz, ?_⟩
      rw [h6, B_and, h5, Bool.and_eq_true]
      simp only [evalRule]
      rw [B_mask _ hz hy hz, dig1 hz, dig3 hz hy hz, beq_iff_eq, hP z y z hz hy hz]
      exact ⟨hp, rfl⟩
  have k9 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 9) x y z = adj m x y := by
    intro x y z hx hy hz
    rw [h9]; simp only [evalRule]
    rw [B_mask _ hx hy hz, dig1 hx, dig2 hx hy]
  have k10 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 10) x y z = adj m x z := by
    intro x y z hx hy hz
    rw [h10]; simp only [evalRule]
    rw [B_mask _ hx hy hz, dig1 hx, dig3 hx hy hz]
  have k11 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 11) x y z = !(P y) := by
    intro x y z hx hy hz
    rw [h11, B_not _ hx hy hz, k4 x y z hx hy hz]
  have k12 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 12) x y z = !(P z) := by
    intro x y z hx hy hz
    rw [h12, B_not _ hx hy hz, k7 x y z hx hy hz]
  have k13 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 13) x y z = (y == z) := by
    intro x y z hx hy hz
    rw [h13]; simp only [evalRule]
    rw [B_mask _ hx hy hz, dig2 hx hy, dig3 hx hy hz]
  have k15 : ∀ x y z, x < n → y < n → z < n → B n (getRel s 15) x y z = adj m y z := by
    intro x y z hx hy hz
    rw [h15]; simp only [evalRule]
    rw [B_mask _ hx hy hz, dig2 hx hy, dig3 hx hy hz]
  have k21 : ∀ x y z, x < n → y < n → z < n →
      (B n (getRel s 21) x y z = true ↔
        (y ≠ z ∧ adj m y z = false) ∧ (P z = false ∧ (P y = false ∧ (adj m x y = true ∧ adj m x z = true)))) := by
    intro x y z hx hy hz
    rw [h21, h17, h20, h19, h18, h14, h16]
    simp only [B_and, B_not _ hx hy hz, k9 x y z hx hy hz, k10 x y z hx hy hz,
      k11 x y z hx hy hz, k12 x y z hx hy hz, k13 x y z hx hy hz, k15 x y z hx hy hz,
      Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  let Q : Nat → Prop := fun x => ∃ y < n, ∃ z < n,
    (y ≠ z ∧ adj m y z = false) ∧ (P z = false ∧ (P y = false ∧ (adj m x y = true ∧ adj m x z = true)))
  have k23 : ∀ x y z, x < n → y < n → z < n → (B n (getRel s 23) x y z = true ↔ Q x) := by
    intro x y z hx hy hz
    rw [h23, B_ex2 (getRel s 22) hx hy hz prv s 22 rfl]
    constructor
    · rintro ⟨v, hv, hb⟩
      rw [h22, B_ex3 (getRel s 21) hx hv hz prv s 21 rfl] at hb
      obtain ⟨w, hw, hb⟩ := hb
      exact ⟨v, hv, w, hw, (k21 x v w hx hv hw).1 hb⟩
    · rintro ⟨v, hv, w, hw, hq⟩
      refine ⟨v, hv, ?_⟩
      rw [h22, B_ex3 (getRel s 21) hx hv hz prv s 21 rfl]
      exact ⟨w, hw, (k21 x v w hx hv hw).2 hq⟩
  have k25 : ∀ x y z, x < n → y < n → z < n →
      (B n (getRel s 25) x y z = true ↔ P x = false ∧ ¬ Q x) := by
    intro x y z hx hy hz
    rw [h25, h8, h24]
    simp only [B_and, B_not _ hx hy hz, hP x y z hx hy hz, Bool.and_eq_true, Bool.not_eq_true']
    rw [← Bool.not_eq_true (B n (getRel s 23) x y z), k23 x y z hx hy hz]
  refine ⟨?_, ?_⟩
  · intro x y z y' z' hx hy hz hy' hz'
    rw [h26, B_or, B_or, hP x y z hx hy hz, hP x y' z' hx hy' hz']
    have : B n (getRel s 25) x y z = B n (getRel s 25) x y' z' := by
      rw [Bool.eq_iff_iff, k25 x y z hx hy hz, k25 x y' z' hx hy' hz']
    rw [this]
  · intro hne
    rw [h44, h39] at hne
    rcases or_ne_zero hne with hne | hne
    · exact hL hne
    rw [h43] at hne
    simp only [evalRule] at hne
    obtain ⟨t, ht, hp⟩ := maskOf_ne_zero hne
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := decomp hn ht
    simp only [List.any_eq_true, List.mem_range, set1 ha] at hp
    obtain ⟨x, hx, hp⟩ := hp
    change B n (getRel s 42) x b c = true at hp
    rw [h42, B_ex2 (getRel s 41) hx hb hc prv s 41 rfl] at hp
    obtain ⟨y, hy, hp⟩ := hp
    rw [h41, B_ex3 (getRel s 40) hx hy hc prv s 40 rfl] at hp
    obtain ⟨z, hz, hp⟩ := hp
    rw [h40, B_and, Bool.and_eq_true] at hp
    obtain ⟨hp25, hp38⟩ := hp
    have hQ := ((k25 x y z hx hy hz).1 hp25).2
    rw [h38, B_ex2 (getRel s 37) hx hy hz prv s 37 rfl] at hp38
    obtain ⟨w, hw, hp37⟩ := hp38
    rw [h37, h36] at hp37
    simp only [B_and, k9 x w z hx hw hz, k11 x w z hx hw hz, Bool.and_eq_true,
      Bool.not_eq_true'] at hp37
    obtain ⟨hp35, hxw, hPw⟩ := hp37
    rw [h35, B_ex3 (getRel s 34) hx hw hz prv s 34 rfl] at hp35
    obtain ⟨v, hv, hp34⟩ := hp35
    rw [h34, h33, h32] at hp34
    simp only [B_and, k10 x w v hx hw hv, k12 x w v hx hw hv, Bool.and_eq_true,
      Bool.not_eq_true'] at hp34
    obtain ⟨hp31, hPv, hxv, hp27⟩ := hp34
    rw [h27] at hp27
    simp only [evalRule] at hp27
    rw [B_mask _ hx hw hv, dig2 hx hw, dig3 hx hw hv, decide_eq_true_eq] at hp27
    rw [h31, B_ex2 (getRel s 30) hx hw hv prv s 30 rfl] at hp31
    obtain ⟨u, hu, hp30⟩ := hp31
    rw [h30, h29] at hp30
    simp only [B_and, k9 x u v hx hu hv, k11 x u v hx hu hv, Bool.and_eq_true,
      Bool.not_eq_true'] at hp30
    obtain ⟨hPu, hxu, hp28⟩ := hp30
    rw [h28] at hp28
    simp only [evalRule] at hp28
    rw [B_mask _ hx hu hv, dig2 hx hu, dig3 hx hu hv, decide_eq_true_eq] at hp28
    have key : ∀ p q, p < n → q < n → p ≠ q → P p = false → P q = false →
        adj m x p = true → adj m x q = true → adj m p q = true := by
      intro p q hp hq hpq hPp hPq hxp hxq
      by_contra hcon
      rw [Bool.not_eq_true] at hcon
      exact hQ ⟨p, hp, q, hq, ⟨hpq, hcon⟩, hPq, hPp, hxp, hxq⟩
    exact ⟨x, u, v, w, hx, hu, hv, hw, hxu, hxv, hxw,
      key u v hu hv (by omega) hPu hPv hxu hxv,
      key u w hu hw (by omega) hPu hPw hxu hxw,
      key v w hv hw (by omega) hPv hPw hxv hxw⟩

lemma iter_inv (hn : 0 < n) : ∀ k s, Inv n m s → Inv n m (iter n 3 m T k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih => intro s h; exact ih _ (step hn s h)

lemma init_inv : Inv n m (T.map fun _ => 0) := by
  have h26 : getRel (T.map fun _ => 0) 26 = 0 := rfl
  have h44 : getRel (T.map fun _ => 0) 44 = 0 := rfl
  refine ⟨?_, ?_⟩
  · intro a b c b' c' _ _ _ _ _
    rw [h26]
    simp [B]
  · intro h
    exact absurd h44 h

end PEqualNP.Outside.L_lib_24671

theorem PEqualNP.Outside.L_lib_24671 : (∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 9 28, PEqualNP.UniformTemplate.Rule.and 11 29, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.and 10 27, PEqualNP.UniformTemplate.Rule.and 12 32, PEqualNP.UniformTemplate.Rule.and 31 33, PEqualNP.UniformTemplate.Rule.ex 3 34, PEqualNP.UniformTemplate.Rule.and 9 11, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.ex 2 37, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.and 25 38, PEqualNP.UniformTemplate.Rule.ex 3 40, PEqualNP.UniformTemplate.Rule.ex 2 41, PEqualNP.UniformTemplate.Rule.ex 1 42, PEqualNP.UniformTemplate.Rule.or 39 43, PEqualNP.UniformTemplate.Rule.not 44]
  PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)) 44 ≠ 0 →
  ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true) := by
  intro n m k hn T h
  exact (PEqualNP.Outside.L_lib_24671.iter_inv (m := m) (show 0 < n by omega) k _
    PEqualNP.Outside.L_lib_24671.init_inv).2 h
