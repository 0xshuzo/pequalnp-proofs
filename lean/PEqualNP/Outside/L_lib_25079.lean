import PEqualNP.Defs
import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_25079

open PEqualNP.UniformTemplate

def Ready (n m : ℕ) (P : ℕ → Prop) (v : ℕ) : Prop :=
  ∀ a b c : ℕ, c < b → b < a → a < n → adj m v a = true → adj m v b = true →
    adj m v c = true → (P a ∨ P b ∨ P c)

def Peel (n m : ℕ) : ℕ → ℕ → Prop
  | 0 => fun _ => False
  | k + 1 => fun v => Peel n m k v ∨ (v < n ∧ Ready n m (Peel n m k) v)

noncomputable def peeledSet (n m k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (Peel n m k)

theorem peel_bounded {n m k v : ℕ} (h : Peel n m k v) : v < n := by
  induction k with
  | zero => exact h.elim
  | succ k ih => exact h.elim ih And.left

theorem mem_peeledSet (n m k v : ℕ) : v ∈ peeledSet n m k ↔ Peel n m k v := by
  classical
  simp only [peeledSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨peel_bounded h, h⟩⟩

theorem peel_fixed_next {n m k : ℕ} (h : Peel n m k = Peel n m (k + 1)) :
    Peel n m (k + 1) = Peel n m (k + 2) := by
  change (fun v => Peel n m k v ∨ (v < n ∧ Ready n m (Peel n m k) v)) =
    (fun v => Peel n m (k + 1) v ∨ (v < n ∧ Ready n m (Peel n m (k + 1)) v))
  rw [h]

theorem peel_card_strict {n m k : ℕ} (h : Peel n m k ≠ Peel n m (k + 1)) :
    (peeledSet n m k).card < (peeledSet n m (k + 1)).card := by
  have hs : peeledSet n m k ⊂ peeledSet n m (k + 1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro v hv
      exact (mem_peeledSet ..).mpr (Or.inl ((mem_peeledSet ..).mp hv))
    · intro he
      apply h
      funext v
      apply propext
      rw [← mem_peeledSet n m k v, ← mem_peeledSet n m (k + 1) v, he]
  exact Finset.card_lt_card hs

theorem peel_card_of_growth (n m k : ℕ) :
    Peel n m k ≠ Peel n m (k + 1) → k + 1 ≤ (peeledSet n m (k + 1)).card := by
  induction k with
  | zero =>
    intro h
    have hlt := peel_card_strict h
    omega
  | succ k ih =>
    intro h
    have hlt := peel_card_strict h
    have hprev : Peel n m k ≠ Peel n m (k + 1) := fun he => h (peel_fixed_next he)
    have hcard := ih hprev
    omega

theorem peel_fixed (n m k : ℕ) (hk : n ≤ k) : Peel n m k = Peel n m (k + 1) := by
  classical
  by_contra h
  have hg := peel_card_of_growth n m k h
  have hb : (peeledSet n m (k + 1)).card ≤ n := by
    have hsub : peeledSet n m (k + 1) ⊆ Finset.range n := Finset.filter_subset _ _
    simpa using Finset.card_le_card hsub
  omega

def Removed (n m : ℕ) (x : ℕ) : Prop :=
  ∀ S : ℕ → Bool,
    (∀ v : ℕ, v < n → Ready n m (fun a => S a = true) v → S v = true) → S x = true

theorem peel_in_closed (n m k : ℕ) (S : ℕ → Bool)
    (hS : ∀ v, v < n → Ready n m (fun a => S a = true) v → S v = true) :
    ∀ v, Peel n m k v → S v = true := by
  induction k with
  | zero => exact fun _ h => h.elim
  | succ k ih =>
    intro v hv
    rcases hv with hp | ⟨hn, hr⟩
    · exact ih v hp
    · apply hS v hn
      intro a b c hcb hba han ha hb hc
      rcases hr a b c hcb hba han ha hb hc with h | h | h
      · exact Or.inl (ih a h)
      · exact Or.inr (Or.inl (ih b h))
      · exact Or.inr (Or.inr (ih c h))

theorem peel_iff_removed (n m k v : ℕ) (hk : n ≤ k) :
    Peel n m k v ↔ Removed n m v := by
  classical
  refine ⟨fun h S hS => peel_in_closed n m k S hS v h, ?_⟩
  intro h
  let S : ℕ → Bool := fun x => decide (Peel n m k x)
  have hS : ∀ x, x < n → Ready n m (fun a => S a = true) x → S x = true := by
    intro x hx hr
    apply decide_eq_true
    rw [peel_fixed n m k hk]
    exact Or.inr ⟨hx, by simpa only [S, decide_eq_true_eq] using hr⟩
  exact of_decide_eq_true (h S hS)

-- The mask and row lemmas follow L_lib_7485.
theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

def pack {n : ℕ} (x y z : Fin n) : ℕ := x.val + n * (y.val + n * z.val)

private theorem join_lt {n k u v : ℕ} (hu : u < n) (hv : v < k) :
    u + n * v < n * k := by
  calc
    u + n * v < n + n * v := by omega
    _ = n * (v + 1) := by ring
    _ ≤ n * k := Nat.mul_le_mul_left _ hv

theorem pack_lt {n : ℕ} (x y z : Fin n) : pack x y z < n ^ 3 := by
  simpa [pack, pow_succ, Nat.mul_comm, Nat.mul_assoc] using
    join_lt x.isLt (join_lt y.isLt z.isLt)

@[local simp] theorem digit1 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[local simp] theorem digit2 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

@[local simp] theorem digit3 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 3 = z := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

@[local simp] theorem replace1 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 1 v = pack v y z := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

@[local simp] theorem replace2 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 2 v = pack x v z := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  unfold pack
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n]
  omega

@[local simp] theorem replace3 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 3 v = pack x y v := by
  simp only [setDig, digit3, Nat.reduceSub]
  unfold pack
  have expand (a : ℕ) : (x : ℕ) + n * ((y : ℕ) + n * a) = x + n * y + a * n ^ 2 := by ring
  rw [expand, expand]
  omega

def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 3 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 3 m s acc r])
    exact ⟨evalRule n 3 m s acc r :: tail, h.trans (by simp)⟩

theorem run_length (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    (run n m s rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [run]
  | cons r rs ih =>
    change (run _ _ _ rs (_ ++ [_])).length = _
    rw [ih]
    simp
    omega

def needed : Rule → ℕ
  | .and i j | .or i j => max (i - 1 + 1) (j - 1 + 1)
  | .not i | .ex _ i => i - 1 + 1
  | _ => 0

theorem eval_extend (n m : ℕ) (s l tail : List ℕ) (r : Rule) (h : needed r ≤ l.length) :
    evalRule n 3 m s l r = evalRule n 3 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def template : List Rule :=
  [.prev 25, .eq 1 2, .and 1 2, .ex 1 3, .eq 1 3, .and 1 5,
   .ex 1 6, .E 1 2, .not 4, .lt 3 2, .E 1 3, .not 7,
   .lt 2 3, .and 8 13, .and 9 14, .ex 2 15, .and 10 11, .and 12 17,
   .and 16 18, .ex 3 19, .and 8 9, .and 20 21, .ex 2 22, .not 23,
   .or 1 24, .not 25, .and 2 25, .ex 1 27, .not 28, .not 2,
   .not 8, .and 30 31, .and 29 32, .ex 2 33, .not 34, .and 26 35]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : template = template.take (i - 1) ++ r :: template.drop i)
    (len : (template.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 3 m template s
    getRel out i = evalRule n 3 m s out r := by
  let l := run n m s (template.take (i - 1)) []
  let v := evalRule n 3 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 3 m template s = run n m s (template.drop i) (l ++ [v]) := by
    unfold UniformTemplate.round
    conv_lhs => rw [split, List.foldl_append]
    rfl
  obtain ⟨tail, ht⟩ := run_extends n m s (template.drop i) (l ++ [v])
  dsimp only
  rw [expand, ht, List.append_assoc]
  have he := eval_extend n m s l ([v] ++ tail) r (hl ▸ hr)
  rw [← he]
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
  rfl

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y z : Fin n) : Prop :=
  (getRel s i).testBit (pack x y z) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

section
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y z : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 3 m s o (.prev j)) :
    Holds o i x y z ↔ Holds s j x y z := by
  unfold Holds; rw [h]; rfl

theorem bit_and (h : getRel o i = evalRule n 3 m s o (.and j k)) :
    Holds o i x y z ↔ Holds o j x y z ∧ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 3 m s o (.or j k)) :
    Holds o i x y z ↔ Holds o j x y z ∨ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 3 m s o (.not j)) :
    Holds o i x y z ↔ ¬ Holds o j x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_edge (h : getRel o i = evalRule n 3 m s o (.E 1 2)) :
    Holds o i x y z ↔ adj m x y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 3 m s o (.eq 1 2)) :
    Holds o i x y z ↔ x = y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq13 (h : getRel o i = evalRule n 3 m s o (.eq 1 3)) :
    Holds o i x y z ↔ x = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]


theorem bit_ex1 (h : getRel o i = evalRule n 3 m s o (.ex 1 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j v y z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 3 m s o (.ex 2 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x v z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace2]

theorem bit_ex3 (h : getRel o i = evalRule n 3 m s o (.ex 3 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x y v := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace3]

end

section
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y z : Fin n}

theorem bit_edge13 (h : getRel o i = evalRule n 3 m s o (.E 1 3)) :
    Holds o i x y z ↔ adj m x z = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less32 (h : getRel o i = evalRule n 3 m s o (.lt 3 2)) :
    Holds o i x y z ↔ z < y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less23 (h : getRel o i = evalRule n 3 m s o (.lt 2 3)) :
    Holds o i x y z ↔ y < z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

end

def nextState (n m : ℕ) (s : List ℕ) := UniformTemplate.round n 3 m template s

section
variable {n m : ℕ} {s : List ℕ} {x y z : Fin n}

theorem rule1 : Holds (nextState n m s) 1 x y z ↔
    Holds s 25 x y z :=
  bit_prev (row_eq n m s 1 (.prev 25) rfl (by decide) (by decide))

theorem rule2 : Holds (nextState n m s) 2 x y z ↔
    x = y :=
  bit_eq12 (row_eq n m s 2 (.eq 1 2) rfl (by decide) (by decide))

theorem rule3 : Holds (nextState n m s) 3 x y z ↔
    Holds (nextState n m s) 1 x y z ∧ Holds (nextState n m s) 2 x y z :=
  bit_and (row_eq n m s 3 (.and 1 2) rfl (by decide) (by decide))

theorem rule4 : Holds (nextState n m s) 4 x y z ↔
    ∃ v : Fin n, Holds (nextState n m s) 3 v y z :=
  bit_ex1 (row_eq n m s 4 (.ex 1 3) rfl (by decide) (by decide))

theorem rule5 : Holds (nextState n m s) 5 x y z ↔
    x = z :=
  bit_eq13 (row_eq n m s 5 (.eq 1 3) rfl (by decide) (by decide))

theorem rule6 : Holds (nextState n m s) 6 x y z ↔
    Holds (nextState n m s) 1 x y z ∧ Holds (nextState n m s) 5 x y z :=
  bit_and (row_eq n m s 6 (.and 1 5) rfl (by decide) (by decide))

theorem rule7 : Holds (nextState n m s) 7 x y z ↔
    ∃ v : Fin n, Holds (nextState n m s) 6 v y z :=
  bit_ex1 (row_eq n m s 7 (.ex 1 6) rfl (by decide) (by decide))

theorem rule8 : Holds (nextState n m s) 8 x y z ↔
    adj m x y = true :=
  bit_edge (row_eq n m s 8 (.E 1 2) rfl (by decide) (by decide))

theorem rule9 : Holds (nextState n m s) 9 x y z ↔
    ¬ Holds (nextState n m s) 4 x y z :=
  bit_not (row_eq n m s 9 (.not 4) rfl (by decide) (by decide))

theorem rule10 : Holds (nextState n m s) 10 x y z ↔
    z < y :=
  bit_less32 (row_eq n m s 10 (.lt 3 2) rfl (by decide) (by decide))

theorem rule11 : Holds (nextState n m s) 11 x y z ↔
    adj m x z = true :=
  bit_edge13 (row_eq n m s 11 (.E 1 3) rfl (by decide) (by decide))

theorem rule12 : Holds (nextState n m s) 12 x y z ↔
    ¬ Holds (nextState n m s) 7 x y z :=
  bit_not (row_eq n m s 12 (.not 7) rfl (by decide) (by decide))

theorem rule13 : Holds (nextState n m s) 13 x y z ↔
    y < z :=
  bit_less23 (row_eq n m s 13 (.lt 2 3) rfl (by decide) (by decide))

theorem rule14 : Holds (nextState n m s) 14 x y z ↔
    Holds (nextState n m s) 8 x y z ∧ Holds (nextState n m s) 13 x y z :=
  bit_and (row_eq n m s 14 (.and 8 13) rfl (by decide) (by decide))

theorem rule15 : Holds (nextState n m s) 15 x y z ↔
    Holds (nextState n m s) 9 x y z ∧ Holds (nextState n m s) 14 x y z :=
  bit_and (row_eq n m s 15 (.and 9 14) rfl (by decide) (by decide))

theorem rule16 : Holds (nextState n m s) 16 x y z ↔
    ∃ v : Fin n, Holds (nextState n m s) 15 x v z :=
  bit_ex2 (row_eq n m s 16 (.ex 2 15) rfl (by decide) (by decide))

theorem rule17 : Holds (nextState n m s) 17 x y z ↔
    Holds (nextState n m s) 10 x y z ∧ Holds (nextState n m s) 11 x y z :=
  bit_and (row_eq n m s 17 (.and 10 11) rfl (by decide) (by decide))

theorem rule18 : Holds (nextState n m s) 18 x y z ↔
    Holds (nextState n m s) 12 x y z ∧ Holds (nextState n m s) 17 x y z :=
  bit_and (row_eq n m s 18 (.and 12 17) rfl (by decide) (by decide))

theorem rule19 : Holds (nextState n m s) 19 x y z ↔
    Holds (nextState n m s) 16 x y z ∧ Holds (nextState n m s) 18 x y z :=
  bit_and (row_eq n m s 19 (.and 16 18) rfl (by decide) (by decide))

theorem rule20 : Holds (nextState n m s) 20 x y z ↔
    ∃ v : Fin n, Holds (nextState n m s) 19 x y v :=
  bit_ex3 (row_eq n m s 20 (.ex 3 19) rfl (by decide) (by decide))

theorem rule21 : Holds (nextState n m s) 21 x y z ↔
    Holds (nextState n m s) 8 x y z ∧ Holds (nextState n m s) 9 x y z :=
  bit_and (row_eq n m s 21 (.and 8 9) rfl (by decide) (by decide))

theorem rule22 : Holds (nextState n m s) 22 x y z ↔
    Holds (nextState n m s) 20 x y z ∧ Holds (nextState n m s) 21 x y z :=
  bit_and (row_eq n m s 22 (.and 20 21) rfl (by decide) (by decide))

theorem rule23 : Holds (nextState n m s) 23 x y z ↔
    ∃ v : Fin n, Holds (nextState n m s) 22 x v z :=
  bit_ex2 (row_eq n m s 23 (.ex 2 22) rfl (by decide) (by decide))

theorem rule24 : Holds (nextState n m s) 24 x y z ↔
    ¬ Holds (nextState n m s) 23 x y z :=
  bit_not (row_eq n m s 24 (.not 23) rfl (by decide) (by decide))

theorem rule25 : Holds (nextState n m s) 25 x y z ↔
    Holds (nextState n m s) 1 x y z ∨ Holds (nextState n m s) 24 x y z :=
  bit_or (row_eq n m s 25 (.or 1 24) rfl (by decide) (by decide))

theorem rule26 : Holds (nextState n m s) 26 x y z ↔
    ¬ Holds (nextState n m s) 25 x y z :=
  bit_not (row_eq n m s 26 (.not 25) rfl (by decide) (by decide))

theorem rule27 : Holds (nextState n m s) 27 x y z ↔
    Holds (nextState n m s) 2 x y z ∧ Holds (nextState n m s) 25 x y z :=
  bit_and (row_eq n m s 27 (.and 2 25) rfl (by decide) (by decide))

theorem rule28 : Holds (nextState n m s) 28 x y z ↔
    ∃ v : Fin n, Holds (nextState n m s) 27 v y z :=
  bit_ex1 (row_eq n m s 28 (.ex 1 27) rfl (by decide) (by decide))

theorem rule29 : Holds (nextState n m s) 29 x y z ↔
    ¬ Holds (nextState n m s) 28 x y z :=
  bit_not (row_eq n m s 29 (.not 28) rfl (by decide) (by decide))

theorem rule30 : Holds (nextState n m s) 30 x y z ↔
    ¬ Holds (nextState n m s) 2 x y z :=
  bit_not (row_eq n m s 30 (.not 2) rfl (by decide) (by decide))

theorem rule31 : Holds (nextState n m s) 31 x y z ↔
    ¬ Holds (nextState n m s) 8 x y z :=
  bit_not (row_eq n m s 31 (.not 8) rfl (by decide) (by decide))

theorem rule32 : Holds (nextState n m s) 32 x y z ↔
    Holds (nextState n m s) 30 x y z ∧ Holds (nextState n m s) 31 x y z :=
  bit_and (row_eq n m s 32 (.and 30 31) rfl (by decide) (by decide))

theorem rule33 : Holds (nextState n m s) 33 x y z ↔
    Holds (nextState n m s) 29 x y z ∧ Holds (nextState n m s) 32 x y z :=
  bit_and (row_eq n m s 33 (.and 29 32) rfl (by decide) (by decide))

theorem rule34 : Holds (nextState n m s) 34 x y z ↔
    ∃ v : Fin n, Holds (nextState n m s) 33 x v z :=
  bit_ex2 (row_eq n m s 34 (.ex 2 33) rfl (by decide) (by decide))

theorem rule35 : Holds (nextState n m s) 35 x y z ↔
    ¬ Holds (nextState n m s) 34 x y z :=
  bit_not (row_eq n m s 35 (.not 34) rfl (by decide) (by decide))

theorem rule36 : Holds (nextState n m s) 36 x y z ↔
    Holds (nextState n m s) 26 x y z ∧ Holds (nextState n m s) 35 x y z :=
  bit_and (row_eq n m s 36 (.and 26 35) rfl (by decide) (by decide))

end

theorem exists_copy_left {n : ℕ} (P : Fin n → Prop) (y : Fin n) :
    (∃ u, P u ∧ u = y) ↔ P y := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · exact fun hy => ⟨y, hy, rfl⟩

theorem exists_copy_right {n : ℕ} (P : Fin n → Prop) (y : Fin n) :
    (∃ u, u = y ∧ P u) ↔ P y := by
  simpa only [and_comm] using exists_copy_left P y

theorem ready_iff_no_triple {n m : ℕ} (P : ℕ → Prop) (x : Fin n) :
    Ready n m P x ↔
      ¬ ∃ a : Fin n,
        (∃ b : Fin n,
          (∃ c : Fin n, ¬ P c ∧ (adj m x c = true ∧ c < b)) ∧
            (¬ P b ∧ (b < a ∧ adj m x b = true))) ∧
          (adj m x a = true ∧ ¬ P a) := by
  classical
  constructor
  · rintro h ⟨a, ⟨b, ⟨c, hc, hec, hcb⟩, hb, hba, heb⟩, hea, ha⟩
    rcases h a b c hcb hba a.isLt hea heb hec with hp | hp | hp
    · exact ha hp
    · exact hb hp
    · exact hc hp
  · intro h a b c hcb hba han hea heb hec
    by_contra hp
    let af : Fin n := ⟨a, han⟩
    let bf : Fin n := ⟨b, by omega⟩
    let cf : Fin n := ⟨c, by omega⟩
    apply h
    refine ⟨af, ⟨bf, ⟨cf, ?_, hec, hcb⟩, ?_, hba, heb⟩, hea, ?_⟩
    · exact fun hc => hp (Or.inr (Or.inr hc))
    · exact fun hb => hp (Or.inr (Or.inl hb))
    · exact fun ha => hp (Or.inl ha)

theorem update_rule25 {n m : ℕ} {s : List ℕ} {P : ℕ → Prop}
    (hp : ∀ x y z : Fin n, Holds s 25 x y z ↔ P x) (x y z : Fin n) :
    Holds (nextState n m s) 25 x y z ↔ P x ∨ Ready n m P x := by
  simp only [rule25, rule24, rule23, rule22, rule21, rule20, rule19, rule18, rule17,
    rule16, rule15, rule14, rule13, rule12, rule11, rule10, rule9, rule8, rule7, rule6,
    rule5, rule4, rule3, rule2, rule1, hp, exists_copy_left, ready_iff_no_triple]

theorem readout_rule36 {n m : ℕ} {s : List ℕ} {P : ℕ → Prop}
    (hp : ∀ x y z : Fin n, Holds (nextState n m s) 25 x y z ↔ P x)
    (x y z : Fin n) :
    Holds (nextState n m s) 36 x y z ↔
      ¬ P x ∧ ∀ u : ℕ, u < n → u ≠ x → ¬ P u → adj m x u = true := by
  simp only [rule36, rule35, rule34, rule33, rule32, rule31, rule30, rule29, rule28,
    rule27, rule26, rule8, rule2, hp, exists_copy_right]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h u hu hne hp'
    by_contra he
    exact h ⟨⟨u, hu⟩, hp', fun eq => hne (congrArg Fin.val eq.symm), he⟩
  · rintro h ⟨u, hp', hne, he⟩
    exact he (h u u.isLt (fun eq => hne (Fin.ext eq.symm)) hp')

theorem iter_succ (n r m : ℕ) (rs : List Rule) (k : ℕ) (s : List ℕ) :
    iter n r m rs (k + 1) s = UniformTemplate.round n r m rs (iter n r m rs k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    show iter n r m rs (k + 1) (UniformTemplate.round n r m rs s) = _
    rw [ih]
    rfl

def state (n m k : ℕ) : List ℕ := iter n 3 m template k (template.map fun _ => 0)

theorem state_succ (n m k : ℕ) : state n m (k + 1) = nextState n m (state n m k) :=
  iter_succ n 3 m template k _

theorem peel_rule25 (n m k : ℕ) (x y z : Fin n) :
    Holds (state n m k) 25 x y z ↔ Peel n m k x := by
  induction k generalizing x y z with
  | zero =>
    change (0 : ℕ).testBit (pack x y z) = true ↔ False
    simp
  | succ k ih =>
    rw [state_succ, update_rule25 ih]
    change Peel n m k x ∨ Ready n m (Peel n m k) x ↔
      Peel n m k x ∨ ((x : ℕ) < n ∧ Ready n m (Peel n m k) x)
    simp only [x.isLt, true_and]

theorem state_rule36 (n m k : ℕ) (hk : 0 < k) (x y z : Fin n) :
    Holds (state n m k) 36 x y z ↔
      ¬ Peel n m k x ∧ ∀ u : ℕ, u < n → u ≠ x → ¬ Peel n m k u → adj m x u = true := by
  cases k with
  | zero => omega
  | succ k =>
    rw [state_succ]
    exact readout_rule36 (fun a b c => by rw [← state_succ]; exact peel_rule25 n m (k + 1) a b c)
      x y z

theorem pack_digits (n t : ℕ) (hn : 0 < n) (ht : t < n ^ 3) :
    let x : Fin n := ⟨dig n t 1, Nat.mod_lt _ hn⟩
    let y : Fin n := ⟨dig n t 2, Nat.mod_lt _ hn⟩
    let z : Fin n := ⟨dig n t 3, Nat.mod_lt _ hn⟩
    pack x y z = t := by
  have hz : t / (n * n) < n := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)).2
    simpa [pow_succ, Nat.mul_comm] using ht
  rw [← Nat.div_div_eq_div_mul] at hz
  simp only [pack, dig, Nat.reduceSub, pow_zero, Nat.div_one, pow_one, pow_two,
    ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt hz, Nat.mod_add_div]

theorem result (n m k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) (t : ℕ) (ht : t < n ^ 3) :
    (getRel (state n m k) 36).testBit t = true ↔
      ¬ Removed n m (dig n t 1) ∧
        ∀ u : ℕ, u < n → u ≠ dig n t 1 → ¬ Removed n m u → adj m (dig n t 1) u = true := by
  let x : Fin n := ⟨dig n t 1, Nat.mod_lt _ hn⟩
  let y : Fin n := ⟨dig n t 2, Nat.mod_lt _ hn⟩
  let z : Fin n := ⟨dig n t 3, Nat.mod_lt _ hn⟩
  have h := state_rule36 n m k (by omega) x y z
  unfold Holds at h
  rw [show pack x y z = t from pack_digits n t hn ht] at h
  simpa only [peel_iff_removed n m k _ hk] using h

end PEqualNP.Outside.L_lib_25079

set_option maxRecDepth 4000 in
theorem PEqualNP.Outside.L_lib_25079 : ∀ n m k : ℕ, 1 ≤ n → n ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25,
    PEqualNP.UniformTemplate.Rule.eq 1 2,
    PEqualNP.UniformTemplate.Rule.and 1 2,
    PEqualNP.UniformTemplate.Rule.ex 1 3,
    PEqualNP.UniformTemplate.Rule.eq 1 3,
    PEqualNP.UniformTemplate.Rule.and 1 5,
    PEqualNP.UniformTemplate.Rule.ex 1 6,
    PEqualNP.UniformTemplate.Rule.E 1 2,
    PEqualNP.UniformTemplate.Rule.not 4,
    PEqualNP.UniformTemplate.Rule.lt 3 2,
    PEqualNP.UniformTemplate.Rule.E 1 3,
    PEqualNP.UniformTemplate.Rule.not 7,
    PEqualNP.UniformTemplate.Rule.lt 2 3,
    PEqualNP.UniformTemplate.Rule.and 8 13,
    PEqualNP.UniformTemplate.Rule.and 9 14,
    PEqualNP.UniformTemplate.Rule.ex 2 15,
    PEqualNP.UniformTemplate.Rule.and 10 11,
    PEqualNP.UniformTemplate.Rule.and 12 17,
    PEqualNP.UniformTemplate.Rule.and 16 18,
    PEqualNP.UniformTemplate.Rule.ex 3 19,
    PEqualNP.UniformTemplate.Rule.and 8 9,
    PEqualNP.UniformTemplate.Rule.and 20 21,
    PEqualNP.UniformTemplate.Rule.ex 2 22,
    PEqualNP.UniformTemplate.Rule.not 23,
    PEqualNP.UniformTemplate.Rule.or 1 24,
    PEqualNP.UniformTemplate.Rule.not 25,
    PEqualNP.UniformTemplate.Rule.and 2 25,
    PEqualNP.UniformTemplate.Rule.ex 1 27,
    PEqualNP.UniformTemplate.Rule.not 28,
    PEqualNP.UniformTemplate.Rule.not 2,
    PEqualNP.UniformTemplate.Rule.not 8,
    PEqualNP.UniformTemplate.Rule.and 30 31,
    PEqualNP.UniformTemplate.Rule.and 29 32,
    PEqualNP.UniformTemplate.Rule.ex 2 33,
    PEqualNP.UniformTemplate.Rule.not 34,
    PEqualNP.UniformTemplate.Rule.and 26 35]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let rem : ℕ → Prop := fun x => ∀ S : ℕ → Bool,
    (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v c = true →
      (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 36) t = true ↔
      ¬ rem (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < n → u ≠ (PEqualNP.UniformTemplate.dig n t 1) → ¬ rem u → PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) u = true) := by
  intro n m k hn hk T s rem t ht
  exact PEqualNP.Outside.L_lib_25079.result n m k hn hk t ht
