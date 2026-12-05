import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25040

open PEqualNP.UniformTemplate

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

def template : List Rule := [.prev 25, .eq 1 2, .and 1 2, .ex 1 3, .eq 1 3, .and 1 5, .ex 1 6, .E 1 2, .not 4, .lt 3 2, .E 1 3, .not 7, .lt 2 3, .and 8 13, .and 9 14, .ex 2 15, .and 10 11, .and 12 17, .and 16 18, .ex 3 19, .and 8 9, .and 20 21, .ex 2 22, .not 23, .or 1 24, .not 1, .and 25 26, .ex 3 27, .ex 2 28, .ex 1 29, .not 30]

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

section Bits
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

end Bits



abbrev Step (n m : ℕ) (s : List ℕ) := round n 3 m template s

section Peeling
variable {n m : ℕ} {s : List ℕ} {x y z : Fin n}

private theorem r1 : Holds (Step n m s) 1 x y z ↔ Holds s 25 x y z :=
  bit_prev (row_eq n m s 1 (.prev 25) (by rfl) (by rfl) (by decide))
private theorem r2 : Holds (Step n m s) 2 x y z ↔ x = y :=
  bit_eq12 (row_eq n m s 2 (.eq 1 2) (by rfl) (by rfl) (by decide))
private theorem r3 : Holds (Step n m s) 3 x y z ↔
    Holds (Step n m s) 1 x y z ∧ Holds (Step n m s) 2 x y z :=
  bit_and (row_eq n m s 3 (.and 1 2) (by rfl) (by rfl) (by decide))
private theorem r4 : Holds (Step n m s) 4 x y z ↔
    ∃ v : Fin n, Holds (Step n m s) 3 v y z :=
  bit_ex1 (row_eq n m s 4 (.ex 1 3) (by rfl) (by rfl) (by decide))
private theorem r8 : Holds (Step n m s) 8 x y z ↔ adj m x y = true :=
  bit_edge (row_eq n m s 8 (.E 1 2) (by rfl) (by rfl) (by decide))
private theorem r9 : Holds (Step n m s) 9 x y z ↔ ¬ Holds (Step n m s) 4 x y z :=
  bit_not (row_eq n m s 9 (.not 4) (by rfl) (by rfl) (by decide))
private theorem r20 : Holds (Step n m s) 20 x y z ↔
    ∃ v : Fin n, Holds (Step n m s) 19 x y v :=
  bit_ex3 (row_eq n m s 20 (.ex 3 19) (by rfl) (by rfl) (by decide))
private theorem r21 : Holds (Step n m s) 21 x y z ↔
    Holds (Step n m s) 8 x y z ∧ Holds (Step n m s) 9 x y z :=
  bit_and (row_eq n m s 21 (.and 8 9) (by rfl) (by rfl) (by decide))
private theorem r22 : Holds (Step n m s) 22 x y z ↔
    Holds (Step n m s) 20 x y z ∧ Holds (Step n m s) 21 x y z :=
  bit_and (row_eq n m s 22 (.and 20 21) (by rfl) (by rfl) (by decide))
private theorem r23 : Holds (Step n m s) 23 x y z ↔
    ∃ v : Fin n, Holds (Step n m s) 22 x v z :=
  bit_ex2 (row_eq n m s 23 (.ex 2 22) (by rfl) (by rfl) (by decide))
private theorem r24 : Holds (Step n m s) 24 x y z ↔ ¬ Holds (Step n m s) 23 x y z :=
  bit_not (row_eq n m s 24 (.not 23) (by rfl) (by rfl) (by decide))
private theorem r25 : Holds (Step n m s) 25 x y z ↔
    Holds (Step n m s) 1 x y z ∨ Holds (Step n m s) 24 x y z :=
  bit_or (row_eq n m s 25 (.or 1 24) (by rfl) (by rfl) (by decide))
private theorem r26 : Holds (Step n m s) 26 x y z ↔ ¬ Holds (Step n m s) 1 x y z :=
  bit_not (row_eq n m s 26 (.not 1) (by rfl) (by rfl) (by decide))
private theorem r27 : Holds (Step n m s) 27 x y z ↔
    Holds (Step n m s) 25 x y z ∧ Holds (Step n m s) 26 x y z :=
  bit_and (row_eq n m s 27 (.and 25 26) (by rfl) (by rfl) (by decide))
private theorem r28 : Holds (Step n m s) 28 x y z ↔
    ∃ v : Fin n, Holds (Step n m s) 27 x y v :=
  bit_ex3 (row_eq n m s 28 (.ex 3 27) (by rfl) (by rfl) (by decide))
private theorem r29 : Holds (Step n m s) 29 x y z ↔
    ∃ v : Fin n, Holds (Step n m s) 28 x v z :=
  bit_ex2 (row_eq n m s 29 (.ex 2 28) (by rfl) (by rfl) (by decide))
private theorem r30 : Holds (Step n m s) 30 x y z ↔
    ∃ v : Fin n, Holds (Step n m s) 29 v y z :=
  bit_ex1 (row_eq n m s 30 (.ex 1 29) (by rfl) (by rfl) (by decide))
private theorem r31 : Holds (Step n m s) 31 x y z ↔ ¬ Holds (Step n m s) 30 x y z :=
  bit_not (row_eq n m s 31 (.not 30) (by rfl) (by rfl) (by decide))
end Peeling

private abbrev Unary (n : ℕ) (s : List ℕ) :=
  ∀ x y z y' z' : Fin n, Holds s 25 x y z ↔ Holds s 25 x y' z'

private theorem unary_step {n m : ℕ} {s : List ℕ} (u : Unary n s) :
    Unary n (Step n m s) := by
  intro x y z y' z'
  have h (a b c : Fin n) : Holds s 25 a b c ↔ Holds s 25 a y z := u _ _ _ _ _
  simp only [r25, r24, r23, r22, r21, r20, r9, r8, r4, r3, r2, r1, h]

private theorem peel_grows {n m : ℕ} {s : List ℕ} (x y z : Fin n)
    (h : Holds s 25 x y z) : Holds (Step n m s) 25 x y z :=
  r25.mpr (Or.inl (r1.mpr h))

private theorem peel_clip {n m : ℕ} (s : List ℕ)
    (clip : ∀ t, n ^ 3 ≤ t → (getRel s 25).testBit t = false) (t : ℕ) (ht : n ^ 3 ≤ t) :
    (getRel (Step n m s) 25).testBit t = false := by
  have h25 := row_eq n m s 25 (.or 1 24) (by rfl) (by rfl) (by decide)
  have h24 := row_eq n m s 24 (.not 23) (by rfl) (by rfl) (by decide)
  have h23 := row_eq n m s 23 (.ex 2 22) (by rfl) (by rfl) (by decide)
  have h1 := row_eq n m s 1 (.prev 25) (by rfl) (by rfl) (by decide)
  rw [h25]
  simp only [evalRule, Nat.testBit_or]
  rw [h1, h24]
  simp only [evalRule, clip t ht, Bool.false_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  rw [h23]
  simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]

private theorem peel_depends (n m : ℕ) (s t : List ℕ) (h : getRel s 25 = getRel t 25) :
    getRel (Step n m s) 25 = getRel (Step n m t) 25 := by
  have eval_eq (r : Rule) (hr : r ∈ template) (l : List ℕ) :
      evalRule n 3 m s l r = evalRule n 3 m t l r := by
    cases r with
    | prev i =>
      have hi : i = 25 := by simpa [template] using hr
      simpa [evalRule, hi] using h
    | _ => rfl
  have fold_eq (rs : List Rule) (included : ∀ r ∈ rs, r ∈ template) (acc : List ℕ) :
      run n m s rs acc = run n m t rs acc := by
    induction rs generalizing acc with
    | nil => rfl
    | cons r rs ih =>
      change run n m s rs (acc ++ [evalRule n 3 m s acc r]) =
        run n m t rs (acc ++ [evalRule n 3 m t acc r])
      rw [eval_eq r (included r (by simp)) acc]
      exact ih (fun x hx => included x (List.mem_cons_of_mem _ hx)) _
  exact congrArg (fun l => getRel l 25) (fold_eq template (fun _ h => h) [])

private theorem unpack {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ x y z : Fin n, pack x y z = t := by
  have zlt : t / n / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul hn]
    simpa [pow_succ, Nat.mul_assoc] using ht
  refine ⟨⟨t % n, Nat.mod_lt _ hn⟩, ⟨t / n % n, Nat.mod_lt _ hn⟩, ⟨t / n / n, zlt⟩, ?_⟩
  unfold pack
  rw [Nat.mod_add_div, Nat.mod_add_div]

private abbrev State (n m k : ℕ) :=
  iter n 3 m template k (template.map fun _ => 0)

private theorem iter_after (n m k : ℕ) (s : List ℕ) :
    iter n 3 m template (k + 1) s = Step n m (iter n 3 m template k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [iter, ih]
    rfl

private theorem state_succ (n m k : ℕ) : State n m (k + 1) = Step n m (State n m k) :=
  iter_after n m k _

private theorem unary_state (n m k : ℕ) : Unary n (State n m k) := by
  induction k with
  | zero => intro x y z y' z'; simp [State, iter, Holds, template, getRel]
  | succ k ih => rw [state_succ]; exact unary_step ih

private theorem clip_state (n m k : ℕ) (t : ℕ) (ht : n ^ 3 ≤ t) :
    (getRel (State n m k) 25).testBit t = false := by
  induction k generalizing t with
  | zero => simp [State, iter, template, getRel]
  | succ k ih => rw [state_succ]; exact peel_clip _ ih t ht

private noncomputable def marked {n : ℕ} (zero : Fin n) (s : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => (getRel s 25).testBit (pack x zero zero) = true

private theorem mem_marked {n : ℕ} (zero x : Fin n) (s : List ℕ) :
    x ∈ marked zero s ↔ Holds s 25 x zero zero := by simp [marked, Holds]

private theorem masks_eq_of_marked {n m a b : ℕ} (zero : Fin n)
    (eq : marked zero (State n m a) = marked zero (State n m b)) :
    getRel (State n m a) 25 = getRel (State n m b) 25 := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases h : t < n ^ 3
  · obtain ⟨x, y, z, rfl⟩ := unpack (Nat.zero_lt_of_lt zero.isLt) h
    apply Bool.eq_iff_iff.mpr
    change Holds (State n m a) 25 x y z ↔ Holds (State n m b) 25 x y z
    rw [unary_state n m a x y z zero zero, unary_state n m b x y z zero zero,
      ← mem_marked, ← mem_marked, eq]
  · rw [clip_state n m a t (by omega), clip_state n m b t (by omega)]

private theorem end_stable (n m : ℕ) (hn : 0 < n) (k : ℕ) (hk : n ≤ k) :
    getRel (State n m (k + 1)) 25 = getRel (State n m k) 25 := by
  let zero : Fin n := ⟨0, hn⟩
  let R (j : ℕ) := marked zero (State n m j)
  have extend (j : ℕ) : R j ⊆ R (j + 1) := by
    intro x hx
    apply (mem_marked zero x _).mpr
    rw [state_succ]
    exact peel_grows x zero zero ((mem_marked zero x _).mp hx)
  have found : ∃ i ≤ n, R (i + 1) = R i := by
    by_contra! h
    have many (j : ℕ) (hj : j ≤ n + 1) : j ≤ (R j).card := by
      induction j with
      | zero => omega
      | succ j ih =>
        have hj' : j ≤ n := by omega
        have small : (R j).card < (R (j + 1)).card := by
          apply Finset.card_lt_card
          exact lt_of_le_of_ne (extend j) (Ne.symm (h j hj'))
        have earlier := ih (by omega)
        omega
    have lower := many (n + 1) le_rfl
    have upper : (R (n + 1)).card ≤ n := by simpa using Finset.card_le_univ (R (n + 1))
    omega
  obtain ⟨i, hi, eq⟩ := found
  have same := masks_eq_of_marked zero eq
  have preserve (j : ℕ) (hj : i ≤ j) :
      getRel (State n m (j + 1)) 25 = getRel (State n m j) 25 := by
    induction j, hj using Nat.le_induction with
    | base => exact same
    | succ j hj ih =>
      calc
        getRel (State n m (j + 1 + 1)) 25 = getRel (Step n m (State n m (j + 1))) 25 := by
          rw [state_succ]
        _ = getRel (Step n m (State n m j)) 25 := peel_depends n m _ _ ih
        _ = getRel (State n m (j + 1)) 25 := by rw [state_succ]
  exact preserve k (hi.trans hk)

theorem flag_at (n m k : ℕ) (hn : 0 < n) (hk : n ≤ k) (t : ℕ) (ht : t < n ^ 3) :
    (getRel (State n m (k + 1)) 31).testBit t = true := by
  obtain ⟨x, y, z, rfl⟩ := unpack hn ht
  rw [state_succ]
  change Holds (Step n m (State n m k)) 31 x y z
  have same : getRel (Step n m (State n m k)) 25 = getRel (State n m k) 25 := by
    rw [← state_succ]
    exact end_stable n m hn k hk
  have rep (a b c : Fin n) :
      Holds (Step n m (State n m k)) 25 a b c ↔ Holds (State n m k) 25 a b c := by
    unfold Holds
    rw [same]
  simp only [r31, r30, r29, r28, r27, r26, r1, rep, and_not_self, exists_false]
  exact not_false

end PEqualNP.Outside.L_lib_25040

theorem PEqualNP.Outside.L_lib_25040 : (
  ∀ n m k : ℕ, 1 ≤ n → n + 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 25 26, PEqualNP.UniformTemplate.Rule.ex 3 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 3 →
      Nat.testBit (PEqualNP.UniformTemplate.getRel s 31) t = true
  ) := by
  intro n m k hn hk
  change ∀ t : ℕ, t < n ^ 3 →
    (PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.iter n 3 m PEqualNP.Outside.L_lib_25040.template k
        (PEqualNP.Outside.L_lib_25040.template.map fun _ => 0)) 31).testBit t = true
  intro t ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact PEqualNP.Outside.L_lib_25040.flag_at n m j (by omega) (by omega) t ht
