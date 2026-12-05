import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25055

open PEqualNP.UniformTemplate

-- The block of twelve rules.
def T : List Rule :=
  [Rule.eq 2 2, Rule.lt 2 1, Rule.E 1 2, Rule.and 2 3, Rule.and 1 4, Rule.ex 2 5, Rule.lt 1 2,
    Rule.and 3 7, Rule.and 6 8, Rule.ex 1 9, Rule.and 4 10, Rule.ex 2 11]

-- The twelve relations of one round, written out. None of them reads the previous round.
def R1 (n : ℕ) : ℕ := maskOf (n ^ 2) fun t => dig n t 2 == dig n t 2
def R2 (n : ℕ) : ℕ := maskOf (n ^ 2) fun t => decide (dig n t 2 < dig n t 1)
def R3 (n m : ℕ) : ℕ := maskOf (n ^ 2) fun t => adj m (dig n t 1) (dig n t 2)
def R4 (n m : ℕ) : ℕ := R2 n &&& R3 n m
def R5 (n m : ℕ) : ℕ := R1 n &&& R4 n m
def R6 (n m : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => Nat.testBit (R5 n m) (setDig n t 2 v)
def R7 (n : ℕ) : ℕ := maskOf (n ^ 2) fun t => decide (dig n t 1 < dig n t 2)
def R8 (n m : ℕ) : ℕ := R3 n m &&& R7 n
def R9 (n m : ℕ) : ℕ := R6 n m &&& R8 n m
def R10 (n m : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => Nat.testBit (R9 n m) (setDig n t 1 v)
def R11 (n m : ℕ) : ℕ := R4 n m &&& R10 n m
def R12 (n m : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => Nat.testBit (R11 n m) (setDig n t 2 v)

theorem round_eq (n m : ℕ) (prv : List ℕ) :
    UniformTemplate.round n 2 m T prv =
      [R1 n, R2 n, R3 n m, R4 n m, R5 n m, R6 n m, R7 n, R8 n m, R9 n m, R10 n m, R11 n m,
        R12 n m] := rfl

-- With no prev rule, every round after the first gives the same relations.
theorem iter_eq (n m : ℕ) : ∀ (k : ℕ) (s : List ℕ),
    iter n 2 m T (k + 1) s = UniformTemplate.round n 2 m T [] := by
  intro k
  induction k with
  | zero =>
    intro s
    show UniformTemplate.round n 2 m T s = UniformTemplate.round n 2 m T []
    rw [round_eq, round_eq]
  | succ k ih =>
    intro s
    show iter n 2 m T (k + 1) (UniformTemplate.round n 2 m T s) = _
    exact ih _

-- Reading one bit of a mask.
theorem tb_fold (p : ℕ → Bool) (t : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) a).testBit t =
      (a.testBit t || (decide (t ∈ l) && p t)) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons i l ih =>
    intro a
    rw [List.foldl_cons, ih]
    by_cases hi : p i = true
    · by_cases e : i = t
      · subst e
        simp [hi, Nat.one_shiftLeft]
      · have e' : t ≠ i := fun h => e h.symm
        simp [hi, e, e', Nat.one_shiftLeft]
    · by_cases e : i = t
      · subst e
        simp [hi]
      · have e' : t ≠ i := fun h => e h.symm
        simp [hi, e']

theorem tb_mask {N : ℕ} (p : ℕ → Bool) {t : ℕ} (ht : t < N) :
    (maskOf N p).testBit t = p t := by
  rw [maskOf, tb_fold]
  simp [ht]

theorem any_range (n : ℕ) (q : ℕ → Bool) :
    (List.range n).any q = true ↔ ∃ v, v < n ∧ q v = true := by
  simp [List.any_eq_true]

-- A pair (x, y) of vertices is the tuple x + n * y.
theorem pr_lt {n x y : ℕ} (hx : x < n) (hy : y < n) : x + n * y < n ^ 2 := by
  have h : n * y + n ≤ n * n := by
    calc n * y + n = n * (y + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n hy
  rw [pow_two]
  omega

theorem dig1 {n x y : ℕ} (hx : x < n) : dig n (x + n * y) 1 = x := by
  simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem dig2 {n x y : ℕ} (hx : x < n) (hy : y < n) : dig n (x + n * y) 2 = y := by
  have hn : 0 < n := by omega
  simp [dig, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem set1 {n x y : ℕ} (hx : x < n) (v : ℕ) : setDig n (x + n * y) 1 v = v + n * y := by
  rw [setDig, dig1 hx]
  simp
  omega

theorem set2 {n x y : ℕ} (hx : x < n) (hy : y < n) (v : ℕ) :
    setDig n (x + n * y) 2 v = x + n * v := by
  have e : (2 : ℕ) - 1 = 1 := rfl
  rw [setDig, dig2 hx hy, e, pow_one, Nat.mul_comm y n, Nat.mul_comm v n]
  omega

theorem pairIdx_comm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  simp only [pairIdx, Nat.min_comm u v, Nat.max_comm u v]

theorem adj_comm (m u v : ℕ) : adj m u v = adj m v u := by
  simp only [adj, pairIdx_comm u v, bne_comm (a := u)]

-- What each relation says of the pair (x, y).
theorem r4 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R4 n m).testBit (x + n * y) = (decide (y < x) && adj m x y) := by
  rw [R4, Nat.testBit_and, R2, R3, tb_mask _ (pr_lt hx hy), tb_mask _ (pr_lt hx hy), dig1 hx,
    dig2 hx hy]

theorem r5 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R5 n m).testBit (x + n * y) = (decide (y < x) && adj m x y) := by
  rw [R5, Nat.testBit_and, R1, tb_mask _ (pr_lt hx hy), r4 m hx hy]
  simp

theorem r6 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R6 n m).testBit (x + n * y) = true ↔ ∃ v, v < x ∧ adj m x v = true := by
  rw [R6, tb_mask _ (pr_lt hx hy), any_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [set2 hx hy, r5 m hx hv, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨v, h⟩
  · rintro ⟨v, hv, h⟩
    have hvn : v < n := by omega
    refine ⟨v, hvn, ?_⟩
    rw [set2 hx hy, r5 m hx hvn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hv, h⟩

theorem r8 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R8 n m).testBit (x + n * y) = (adj m x y && decide (x < y)) := by
  rw [R8, Nat.testBit_and, R3, R7, tb_mask _ (pr_lt hx hy), tb_mask _ (pr_lt hx hy), dig1 hx,
    dig2 hx hy]

theorem r9 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R9 n m).testBit (x + n * y) = true ↔
      (∃ v, v < x ∧ adj m x v = true) ∧ adj m x y = true ∧ x < y := by
  rw [R9, Nat.testBit_and, Bool.and_eq_true, r6 m hx hy, r8 m hx hy, Bool.and_eq_true,
    decide_eq_true_eq]

theorem r10 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R10 n m).testBit (x + n * y) = true ↔
      ∃ u, u < y ∧ adj m u y = true ∧ ∃ v, v < u ∧ adj m u v = true := by
  rw [R10, tb_mask _ (pr_lt hx hy), any_range]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [set1 hx, r9 m hu hy] at h
    exact ⟨u, h.2.2, h.2.1, h.1⟩
  · rintro ⟨u, huy, hadj, hv⟩
    have hu : u < n := by omega
    refine ⟨u, hu, ?_⟩
    rw [set1 hx, r9 m hu hy]
    exact ⟨hv, hadj, huy⟩

theorem r11 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R11 n m).testBit (x + n * y) = true ↔
      (y < x ∧ adj m x y = true) ∧
        ∃ u, u < y ∧ adj m u y = true ∧ ∃ v, v < u ∧ adj m u v = true := by
  rw [R11, Nat.testBit_and, Bool.and_eq_true, r4 m hx hy, r10 m hx hy, Bool.and_eq_true,
    decide_eq_true_eq]

theorem r12 {n x y : ℕ} (m : ℕ) (hx : x < n) (hy : y < n) :
    (R12 n m).testBit (x + n * y) = true ↔
      ∃ a, (a < x ∧ adj m x a = true) ∧
        ∃ u, u < a ∧ adj m u a = true ∧ ∃ v, v < u ∧ adj m u v = true := by
  rw [R12, tb_mask _ (pr_lt hx hy), any_range]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [set2 hx hy, r11 m hx ha] at h
    exact ⟨a, h⟩
  · rintro ⟨a, hax, h⟩
    have ha : a < n := by omega
    refine ⟨a, ha, ?_⟩
    rw [set2 hx hy, r11 m hx ha]
    exact ⟨hax, h⟩

theorem main (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (t : ℕ) (ht : t < n ^ 2) :
    (Nat.testBit (getRel (iter n 2 m T k (T.map fun _ => 0)) 12) t = true ↔
      ∃ a b c : ℕ, c < b ∧ b < a ∧ a < dig n t 1 ∧ adj m (dig n t 1) a = true ∧
        adj m a b = true ∧ adj m b c = true) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_eq, round_eq]
  show (R12 n m).testBit t = true ↔ _
  have hx : t % n < n := Nat.mod_lt _ hn
  have hy : t / n < n := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_two]
    exact ht
  have d : dig n t 1 = t % n := by simp [dig]
  have key := r12 m hx hy
  rw [Nat.mod_add_div] at key
  rw [d, key]
  constructor
  · rintro ⟨a, ⟨hax, h1⟩, u, hua, h2, v, hvu, h3⟩
    exact ⟨a, u, v, hvu, hua, hax, h1, by rw [adj_comm]; exact h2, h3⟩
  · rintro ⟨a, b, c, hcb, hba, hax, h1, h2, h3⟩
    exact ⟨a, ⟨hax, h1⟩, b, hba, by rw [adj_comm]; exact h2, c, hcb, h3⟩

end PEqualNP.Outside.L_lib_25055

theorem PEqualNP.Outside.L_lib_25055 : ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 2 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.and 1 4, PEqualNP.UniformTemplate.Rule.ex 2 5, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.and 6 8, PEqualNP.UniformTemplate.Rule.ex 1 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 2 11]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 12) t = true ↔
      ∃ a b c : ℕ, c < b ∧ b < a ∧ a < (PEqualNP.UniformTemplate.dig n t 1) ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) a = true ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m b c = true) := by
  intro n m k hn hk
  exact PEqualNP.Outside.L_lib_25055.main n m k hn hk
