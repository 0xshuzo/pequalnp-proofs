import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24670

open PEqualNP.UniformTemplate

def T : List Rule :=
  [.prev 26, .eq 1 2, .and 1 2, .ex 1 3, .eq 1 3, .and 1 5, .ex 1 6,
   .not 1, .E 1 2, .E 1 3, .not 4, .not 7, .eq 2 3, .not 13, .E 2 3,
   .not 15, .and 14 16, .and 9 10, .and 11 18, .and 12 19, .and 17 20,
   .ex 3 21, .ex 2 22, .not 23, .and 8 24, .or 1 25]

private theorem mask_bit (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : p N = true
    · simp only [h, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      rcases lt_trichotomy t N with ht | rfl | ht
      · simp [ht, ht.ne', Nat.lt_succ_of_lt ht]
      · simp [h]
      · simp [ht.ne, Nat.not_lt_of_ge ht.le, Nat.not_lt_of_ge ht]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      rcases lt_trichotomy t N with ht | rfl | ht
      · simp [ht, Nat.lt_succ_of_lt ht]
      · simp [Bool.eq_false_iff.mpr h]
      · simp [Nat.not_lt_of_ge ht.le, Nat.not_lt_of_ge ht]

def pack {n : ℕ} (x y z : Fin n) := x.val + n * (y.val + n * z.val)

private theorem join_lt {n k u v : ℕ} (hu : u < n) (hv : v < k) :
    u + n * v < n * k := by
  calc
    u + n * v < n + n * v := by omega
    _ = n * (v + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ n * k := Nat.mul_le_mul_left _ hv

theorem pack_lt {n : ℕ} (x y z : Fin n) : pack x y z < n ^ 3 := by
  simpa [pack, pow_succ, Nat.mul_comm, Nat.mul_assoc] using
    join_lt x.isLt (join_lt y.isLt z.isLt)

theorem pack_surj {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ x y z : Fin n, pack x y z = t := by
  have hz : t / n / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul hn]
    simpa [pow_succ] using ht
  exact ⟨⟨_, Nat.mod_lt t hn⟩, ⟨_, Nat.mod_lt (t / n) hn⟩, ⟨_, hz⟩, by
    simp only [pack, Nat.mod_add_div]⟩

private theorem d1 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

private theorem d2 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

private theorem d3 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 3 = z := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

private theorem rep1 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 1 v = pack v y z := by
  simp only [setDig, d1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

private theorem rep2 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 2 v = pack x v z := by
  simp only [setDig, d2, Nat.reduceSub, pow_one]
  unfold pack
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n]
  omega

private theorem rep3 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 3 v = pack x y v := by
  simp only [setDig, d3, Nat.reduceSub]
  unfold pack
  have expand (a : ℕ) : (x : ℕ) + n * ((y : ℕ) + n * a) = x + n * y + a * n ^ 2 := by ring
  rw [expand, expand]
  omega

def quantify (n i a : ℕ) := maskOf (n^3) fun t =>
  (List.range n).any fun v => a.testBit (setDig n t i v)

private theorem quantified {n : ℕ} (i a : ℕ) (x y z : Fin n) :
    (quantify n i a).testBit (pack x y z) = true ↔
      ∃ v : Fin n, a.testBit (setDig n (pack x y z) i v) = true := by
  simp only [quantify, mask_bit, decide_eq_true (pack_lt x y z), Bool.true_and,
    List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨⟨v,hv⟩, h⟩, fun ⟨v,h⟩ => ⟨v,v.isLt,h⟩⟩

def output (n m a : ℕ) :=
  let eqr := fun i j => maskOf (n^3) fun t => dig n t i == dig n t j
  let edge := fun i j => maskOf (n^3) fun t => adj m (dig n t i) (dig n t j)
  let neg := fun b => (2^(n^3)-1) ^^^ b
  let ry := quantify n 1 (a &&& eqr 1 2)
  let rz := quantify n 1 (a &&& eqr 1 3)
  let bad := (neg (eqr 2 3) &&& neg (edge 2 3)) &&&
    (neg rz &&& (neg ry &&& (edge 1 2 &&& edge 1 3)))
  a ||| (neg a &&& neg (quantify n 2 (quantify n 3 bad)))

theorem eval_last (n m : ℕ) (s : List ℕ) :
    getRel (UniformTemplate.round n 3 m T s) 26 = output n m (getRel s 26) := by
  simp only [T, UniformTemplate.round, List.foldl_cons, List.foldl_nil, List.cons_append,
    List.nil_append, evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ,
    output, quantify]

def Bad {n : ℕ} (m : ℕ) (U : Finset (Fin n)) (x : Fin n) :=
  ∃ y z : Fin n, (y ≠ z ∧ adj m y z ≠ true) ∧
    (z ∈ U ∧ y ∈ U ∧ adj m x y = true ∧ adj m x z = true)

def Represents {n : ℕ} (a : ℕ) (U : Finset (Fin n)) :=
  (∀ x y z : Fin n, a.testBit (pack x y z) = true ↔ x ∉ U) ∧
  (∀ t, n^3 ≤ t → a.testBit t = false)

private theorem neg_bit {n a : ℕ} (x y z : Fin n) :
    ((2^(n^3)-1) ^^^ a).testBit (pack x y z) = true ↔ ¬a.testBit (pack x y z) = true := by
  simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

open Classical in
theorem step {n m a : ℕ} {U : Finset (Fin n)} (h : Represents a U) :
    Represents (output n m a) (U.filter fun x => Bad m U x) := by
  classical
  constructor
  · intro x y z
    change _ ↔ ¬x ∈ U.filter (fun v => Bad m U v)
    rw [Finset.mem_filter]
    simp only [output, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
      neg_bit, quantified, rep1, rep2, rep3, mask_bit, decide_eq_true (pack_lt ..),
      Bool.true_and, d1, d2, d3, beq_iff_eq, Fin.val_inj, h.1, exists_eq_right, not_not,
      Bad]
    by_cases hx : x ∈ U <;> simp [hx]
  · intro t ht
    simp [output, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, Nat.not_lt_of_ge ht, h.2 t ht, quantify, mask_bit]

end PEqualNP.Outside.L_lib_24670

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24670

theorem PEqualNP.Outside.L_lib_24670 : (∀ n m k : ℕ, 1 ≤ n → n ≤ k →
  (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
    ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
      PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true) →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25]
  PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)) 26 = 2 ^ (n ^ 3) - 1) := by
  classical
  intro n m k hn hk ⟨p, inj, clique⟩
  change getRel (iter n 3 m T k (T.map fun _ => 0)) 26 = _
  have solve (j : ℕ) (s : List ℕ) (U : Finset (Fin n))
      (hr : Represents (getRel s 26) U) (hc : U.card ≤ j) :
      getRel (iter n 3 m T j s) 26 = 2^(n^3)-1 := by
    induction j generalizing s U with
    | zero =>
      have hU : U = ∅ := Finset.card_eq_zero.mp (by omega)
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n^3
      · obtain ⟨x,y,z,rfl⟩ := pack_surj hn ht
        simpa [iter,ht] using (hr.1 x y z).2 (by simp [hU])
      · simpa [iter,ht] using hr.2 t (by omega)
    | succ j ih =>
      apply ih (UniformTemplate.round n 3 m T s) (U.filter fun x => Bad m U x)
      · rw [eval_last]
        exact step hr
      · by_cases ne : U.Nonempty
        · obtain ⟨x,hx,hmin⟩ := U.exists_min_image (fun v => p v.val) ne
          have good : ¬Bad m U x := by
            rintro ⟨y,z,⟨hyz,hnedge⟩,hz,hy,exy,exz⟩
            have higher (w : Fin n) (hw : w ∈ U) (he : adj m x w = true) : p x < p w := by
              have hne : x.val ≠ w.val := by
                intro heq
                simp [adj,heq] at he
              exact lt_of_le_of_ne (hmin w hw) (inj _ _ x.isLt w.isLt hne)
            exact hnedge (clique _ _ _ x.isLt y.isLt z.isLt (fun e => hyz (Fin.ext e))
              exy exz (higher y hy exy) (higher z hz exz))
          have hlt : (U.filter fun v => Bad m U v).card < U.card := by
            apply Finset.card_lt_card
            exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun e =>
              good (Finset.mem_filter.mp (e.symm ▸ hx)).2⟩
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  apply solve k _ Finset.univ
  · change Represents 0 Finset.univ
    constructor <;> simp
  · simpa using hk
