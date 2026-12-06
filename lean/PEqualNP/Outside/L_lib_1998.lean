import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1998_aux

abbrev Word (q : ℕ) := Fin q → Bool
abbrev Order (m q : ℕ) := Fin m → Equiv.Perm (Fin q)

def flip (s x : Bool) : Bool := if s then !x else x

theorem flip_false (x : Bool) : flip false x = x := rfl
theorem flip_true (x : Bool) : flip true x = !x := rfl

theorem flip_flip (a b x : Bool) : flip a (flip b x) = flip (xor a b) x := by
  cases a <;> cases b <;> cases x <;> rfl

theorem not_flip (a x : Bool) : (!(flip a x)) = flip (!a) x := by
  cases a <;> cases x <;> rfl

theorem flip_ne_flip (a b x y : Bool) :
    flip a x ≠ flip b y ↔ flip (xor a b) x ≠ y := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem flip_preserves_ne (a x y : Bool) : flip a x ≠ flip a y ↔ x ≠ y := by
  cases a <;> cases x <;> cases y <;> decide

theorem eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

def pattern {m q : ℕ} (o : Order m q) (i : Fin m) (k : Fin q) : Bool :=
  decide (((o i).symm k).val % 2 = 1)

def Constraints {m q : ℕ} (o : Order m q) (π : Bool → Equiv.Perm (Fin m))
    (s : Bool → Fin m → Bool) (D : Bool → Fin m → Finset (Fin q))
    (v : Bool → Bool → Fin m → Word q) : Prop :=
  (∀ b i (k l : Fin q), l.val = k.val + 1 →
    v b false i (o i k) ≠ v b false i (o i l)) ∧
  (∀ j k, v false true j k ≠ v true true j k) ∧
  ∀ b i k, k ∉ D b i → v b true (π b i) k = flip (s b i) (v b false i k)

def Exact {m q : ℕ} (e : ℕ) (o : Order m q) : Prop :=
  ∀ (π : Bool → Equiv.Perm (Fin m)) (s : Bool → Fin m → Bool)
    (D : Bool → Fin m → Finset (Fin q)),
    (∀ b i, (D b i).card ≤ e) →
      ((∃ v, Constraints o π s D v) ↔ π false = π true)

def differences {q : ℕ} (x y : Word q) : Finset (Fin q) :=
  Finset.univ.filter fun k => x k ≠ y k

theorem mem_differences {q : ℕ} {x y : Word q} {k : Fin q} :
    k ∈ differences x y ↔ x k ≠ y k := by simp [differences]

def Separated {m q : ℕ} (e : ℕ) (o : Order m q) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ a : Bool,
    2 * e < (differences (fun k => flip a (pattern o i k)) (pattern o j)).card

theorem parity_succ (n : ℕ) : decide ((n + 1) % 2 = 1) = !(decide (n % 2 = 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem pattern_alternates {m q : ℕ} (o : Order m q) (i : Fin m)
    (k l : Fin q) (h : l.val = k.val + 1) :
    pattern o i (o i k) ≠ pattern o i (o i l) := by
  simp only [pattern, Equiv.symm_apply_apply, h, parity_succ]
  cases decide (k.val % 2 = 1) <;> decide

theorem alternating_eq_flip {q : ℕ} (v : Word q)
    (h : ∀ k l : Fin q, l.val = k.val + 1 → v k ≠ v l) :
    ∃ a : Bool, ∀ k : Fin q, v k = flip a (decide (k.val % 2 = 1)) := by
  by_cases hq : 0 < q
  · let a := v ⟨0, hq⟩
    refine ⟨a, ?_⟩
    have ht : ∀ n : ℕ, ∀ hn : n < q, v ⟨n, hn⟩ = flip a (decide (n % 2 = 1)) := by
      intro n
      induction n with
      | zero =>
          intro _
          cases ha : a <;> simpa [flip, a] using ha
      | succ n ih =>
          intro hn
          have hprev : n < q := by omega
          have hflip := eq_not_of_ne (Ne.symm (h ⟨n, hprev⟩ ⟨n + 1, hn⟩ rfl))
          rw [hflip, ih hprev, parity_succ]
          cases a <;> cases decide (n % 2 = 1) <;> rfl
    intro k
    exact ht k.val k.isLt
  · exact ⟨false, fun k => (hq (Nat.zero_lt_of_lt k.isLt)).elim⟩

theorem ordered_alternating_eq_flip {m q : ℕ} (o : Order m q) (i : Fin m)
    (v : Word q) (h : ∀ k l : Fin q, l.val = k.val + 1 → v (o i k) ≠ v (o i l)) :
    ∃ a : Bool, ∀ k, v k = flip a (pattern o i k) := by
  obtain ⟨a, ha⟩ := alternating_eq_flip (fun k => v (o i k)) h
  exact ⟨a, fun k => by simpa [pattern] using ha ((o i).symm k)⟩

theorem matching_equal_of_coloring {m q e : ℕ} (o : Order m q) (hsep : Separated e o)
    (π : Bool → Equiv.Perm (Fin m)) (s : Bool → Fin m → Bool)
    (D : Bool → Fin m → Finset (Fin q)) (hD : ∀ b i, (D b i).card ≤ e)
    (v : Bool → Bool → Fin m → Word q) (hv : Constraints o π s D v) :
    π false = π true := by
  apply Equiv.ext
  intro i
  let j := (π true).symm (π false i)
  have hj : π true j = π false i := (π true).apply_symm_apply _
  suffices i = j by simpa [← this] using hj.symm
  by_contra hij
  obtain ⟨a₀, ha₀⟩ := ordered_alternating_eq_flip o i (v false false i) (hv.1 false i)
  obtain ⟨a₁, ha₁⟩ := ordered_alternating_eq_flip o j (v true false j) (hv.1 true j)
  let t₀ := xor (s false i) a₀
  let t₁ := !(xor (s true j) a₁)
  let a := xor t₀ t₁
  have hsub :
      differences (fun k => flip a (pattern o i k)) (pattern o j) ⊆
        D false i ∪ D true j := by
    intro k hk
    by_contra hnone
    have h₀ : k ∉ D false i := fun h => hnone (Finset.mem_union.mpr (Or.inl h))
    have h₁ : k ∉ D true j := fun h => hnone (Finset.mem_union.mpr (Or.inr h))
    have hc₀ : v false true (π false i) k = flip t₀ (pattern o i k) := by
      rw [hv.2.2 false i k h₀, ha₀ k, flip_flip]
    have hc₁ : (!(v true true (π false i) k)) = flip t₁ (pattern o j k) := by
      rw [← hj, hv.2.2 true j k h₁, ha₁ k, flip_flip, not_flip]
    have heq : v false true (π false i) k = !v true true (π false i) k :=
      eq_not_of_ne (hv.2.1 (π false i) k)
    rw [hc₀, hc₁] at heq
    exact ((flip_ne_flip t₀ t₁ _ _).mpr (mem_differences.mp hk)) heq
  have hbound := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have ha := hsep i j hij a
  have hD₀ := hD false i
  have hD₁ := hD true j
  omega

theorem coloring_of_matching_equal {m q : ℕ} (o : Order m q)
    (π : Bool → Equiv.Perm (Fin m)) (s : Bool → Fin m → Bool)
    (D : Bool → Fin m → Finset (Fin q)) (hπ : π false = π true) :
    ∃ v, Constraints o π s D v := by
  let common : Fin m → Word q := fun j => pattern o ((π false).symm j)
  let right : Bool → Fin m → Word q := fun b j k => flip b (common j k)
  let v : Bool → Bool → Fin m → Word q := fun b side i k =>
    if side then right b i k else flip (s b i) (flip b (pattern o i k))
  refine ⟨v, ?_, ?_, ?_⟩
  · intro b i k l h
    have hp := pattern_alternates o i k l h
    change flip (s b i) (flip b (pattern o i (o i k))) ≠
      flip (s b i) (flip b (pattern o i (o i l)))
    exact (flip_preserves_ne _ _ _).mpr ((flip_preserves_ne _ _ _).mpr hp)
  · intro j k
    simp [v, right, flip]
  · intro b i k _
    have hinv : (π false).symm (π b i) = i := by
      cases b
      · simp
      · rw [hπ]
        simp
    change flip b (pattern o ((π false).symm (π b i)) k) =
      flip (s b i) (flip (s b i) (flip b (pattern o i k)))
    rw [hinv, flip_flip]
    cases s b i <;> rfl

theorem exact_of_separated {m q e : ℕ} (o : Order m q) (h : Separated e o) :
    Exact e o := by
  intro π s D hD
  constructor
  · rintro ⟨v, hv⟩
    exact matching_equal_of_coloring o h π s D hD v hv
  · exact coloring_of_matching_equal o π s D

theorem split_small_set {α : Type} [DecidableEq α] (bad : Finset α) (e : ℕ)
    (hbad : bad.card ≤ 2 * e) :
    ∃ B0 B1 : Finset α, B0 ∪ B1 = bad ∧ B0.card ≤ e ∧ B1.card ≤ e := by
  obtain ⟨B0, hsub, hc⟩ := Finset.exists_subset_card_eq (Nat.min_le_right e bad.card)
  refine ⟨B0, bad \ B0, ?_, hc.trans_le (Nat.min_le_left _ _), ?_⟩
  · exact Finset.union_sdiff_of_subset hsub
  · rw [Finset.card_sdiff_of_subset hsub, hc]
    omega

theorem not_exact_of_close_pair {m q e : ℕ} (o : Order m q) {i j : Fin m}
    (hij : i ≠ j) (a : Bool)
    (hclose : (differences (fun k => flip a (pattern o i k)) (pattern o j)).card ≤ 2 * e) :
    ¬ Exact e o := by
  intro hexact
  let row : Fin m → Word q := fun r k => flip (if r = i then a else false) (pattern o r k)
  let swap := Equiv.swap i j
  let bad := differences (row i) (row j)
  have hc : bad.card ≤ 2 * e := by simpa [bad, row, Ne.symm hij, flip] using hclose
  obtain ⟨B0, B1, hB, hB0, hB1⟩ := split_small_set bad e hc
  have hstable (r : Fin m) (k : Fin q) (hk : k ∉ bad) : row (swap r) k = row r k := by
    have hrow : row i k = row j k := by
      by_contra hn
      exact hk (mem_differences.mpr hn)
    by_cases hri : r = i
    · simpa [swap, hri] using hrow.symm
    · by_cases hrj : r = j
      · simpa [swap, hrj] using hrow
      · simp [swap, Equiv.swap_apply_of_ne_of_ne hri hrj]
  let π : Bool → Equiv.Perm (Fin m) := fun b => if b then swap else Equiv.refl _
  let D : Bool → Fin m → Finset (Fin q) := fun b _ => if b then B1 else B0
  let right : Fin m → Word q := fun r k => if k ∈ B0 then row (swap r) k else row r k
  let v : Bool → Bool → Fin m → Word q := fun b side r k =>
    if side then flip b (right r k) else flip b (row r k)
  have hcolor : Constraints o π (fun _ _ => false) D v := by
    refine ⟨?_, ?_, ?_⟩
    · intro b r k l hkl
      have hp := pattern_alternates o r k l hkl
      change flip b (flip (if r = i then a else false) (pattern o r (o r k))) ≠
        flip b (flip (if r = i then a else false) (pattern o r (o r l)))
      exact (flip_preserves_ne _ _ _).mpr ((flip_preserves_ne _ _ _).mpr hp)
    · intro r k
      simp [v, flip]
    · intro b r k hk
      cases b
      · have hk' : k ∉ B0 := hk
        simp [π, v, right, hk', flip]
      · have hk' : k ∉ B1 := hk
        by_cases hk0 : k ∈ B0
        · simp [π, v, right, hk0, swap, Equiv.swap_apply_self, flip]
        · have hnot : k ∉ bad := by simpa [← hB, hk0] using hk'
          simp [π, v, right, hk0, hstable r k hnot, flip]
  have hD : ∀ b r, (D b r).card ≤ e := by
    intro b r
    cases b
    · exact hB0
    · exact hB1
  have hπ := (hexact π (fun _ _ => false) D hD).mp ⟨v, hcolor⟩
  apply hij
  simpa [π, swap] using congrArg (fun p : Equiv.Perm (Fin m) => p i) hπ

theorem exact_iff_separated {m q e : ℕ} (o : Order m q) : Exact e o ↔ Separated e o := by
  constructor
  · intro hx i j hij a
    by_contra hclose
    exact (not_exact_of_close_pair o hij a (Nat.le_of_not_gt hclose)) hx
  · exact exact_of_separated o

open scoped BigOperators

def ball {q : ℕ} (e : ℕ) (x : Word q) : Finset (Word q) :=
  Finset.univ.filter fun y => (differences x y).card ≤ e

theorem mem_ball {q e : ℕ} {x y : Word q} :
    y ∈ ball e x ↔ (differences x y).card ≤ e := by simp [ball]

theorem differences_injective {q : ℕ} (x : Word q) :
    Function.Injective (differences x) := by
  intro y z h
  funext k
  have hm : (x k ≠ y k) ↔ x k ≠ z k := by
    simpa only [mem_differences] using (Finset.ext_iff.mp h k)
  cases hx : x k <;> cases hy : y k <;> cases hz : z k <;> simp_all

theorem ball_weighted_bound {q : ℕ} (e : ℕ) (x : Word q) :
    (ball e x).card * 2 ^ (q - e) ≤ 3 ^ q := by
  classical
  let masks := (Finset.univ : Finset (Fin q)).powerset
  let small := masks.filter fun D => D.card ≤ e
  have himage : (ball e x).card ≤ small.card := by
    apply Finset.card_le_card_of_injOn (differences x)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        mem_ball.mp hy⟩
    · exact (differences_injective x).injOn
  calc
    (ball e x).card * 2 ^ (q - e) ≤ small.card * 2 ^ (q - e) :=
      Nat.mul_le_mul_right _ himage
    _ = ∑ D ∈ small, 2 ^ (q - e) := by simp
    _ ≤ ∑ D ∈ small, 2 ^ (q - D.card) := by
      apply Finset.sum_le_sum
      intro D hD
      have hcard := (Finset.mem_filter.mp hD).2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ D ∈ masks, 2 ^ (q - D.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
        intro D _ _
        exact Nat.zero_le _)
    _ = 3 ^ q := by
      unfold masks
      rw [Finset.sum_powerset_apply_card (fun i => (2 : ℕ) ^ (q - i))]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (3 : ℕ) = 1 + 2 by decide, add_pow]
      exact Finset.sum_congr rfl fun D _ => by simp [Nat.mul_comm]

def flipWord {q : ℕ} (a : Bool) (x : Word q) : Word q := fun k => flip a (x k)

theorem differences_flip_comm {q : ℕ} (a : Bool) (x y : Word q) :
    differences (flipWord a x) y = differences (flipWord a y) x := by
  ext k
  simp only [mem_differences, flipWord]
  cases a <;> cases x k <;> cases y k <;> decide

def badWords {q : ℕ} (e : ℕ) (x : Word q) : Finset (Word q) :=
  ball e x ∪ ball e (flipWord true x)

theorem badWords_weighted_bound {q : ℕ} (e : ℕ) (x : Word q) :
    (badWords e x).card * 2 ^ (q - e) ≤ 2 * 3 ^ q := by
  have hu := Finset.card_union_le (ball e x) (ball e (flipWord true x))
  calc
    (badWords e x).card * 2 ^ (q - e) ≤
        ((ball e x).card + (ball e (flipWord true x)).card) * 2 ^ (q - e) :=
      Nat.mul_le_mul_right _ hu
    _ ≤ 2 * 3 ^ q := by
      rw [Nat.add_mul, two_mul]
      exact Nat.add_le_add (ball_weighted_bound e x) (ball_weighted_bound e (flipWord true x))

theorem union_badWords_weighted_bound {q : ℕ} (e : ℕ) (code : Finset (Word q)) :
    (code.biUnion (badWords e)).card * 2 ^ (q - e) ≤ code.card * (2 * 3 ^ q) := by
  calc
    (code.biUnion (badWords e)).card * 2 ^ (q - e) ≤
        (∑ x ∈ code, (badWords e x).card) * 2 ^ (q - e) :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ ∑ x ∈ code, 2 * 3 ^ q := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => badWords_weighted_bound e x
    _ = code.card * (2 * 3 ^ q) := by simp

def GoodCode {q : ℕ} (e : ℕ) (code : Finset (Word q)) : Prop :=
  ∀ x ∈ code, ∀ y ∈ code, x ≠ y → ∀ a : Bool, e < (differences (flipWord a x) y).card

theorem code_exists_of_count {q m e : ℕ}
    (hcount : m * (2 * 3 ^ q) < 2 ^ q * 2 ^ (q - e)) :
    ∃ code : Finset (Word q), code.card = m ∧ GoodCode e code := by
  classical
  induction m with
  | zero => exact ⟨∅, rfl, by simp [GoodCode]⟩
  | succ m ih =>
      have hstrict : m * (2 * 3 ^ q) < 2 ^ q * 2 ^ (q - e) :=
        (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans_lt hcount
      obtain ⟨code, hcard, hcode⟩ := ih hstrict
      let blocked := code.biUnion (badWords e)
      have hbound : blocked.card * 2 ^ (q - e) < 2 ^ q * 2 ^ (q - e) := by
        exact (union_badWords_weighted_bound e code).trans_lt (by rwa [hcard])
      have hless : blocked.card < 2 ^ q := by
        by_contra hneg
        exact (Nat.not_le_of_lt hbound) (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hneg))
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := blocked) (t := (Finset.univ : Finset (Word q))) (by simpa using hless)
      have hy' : ∀ x ∈ code, ∀ a : Bool, e < (differences (flipWord a x) y).card := by
        intro x hx a
        have hbad : y ∉ badWords e x :=
          fun hm => hy (Finset.mem_biUnion.mpr ⟨x, hx, hm⟩)
        apply Nat.lt_of_not_ge
        intro hc
        apply hbad
        cases a
        · exact Finset.mem_union.mpr (Or.inl (mem_ball.mpr hc))
        · exact Finset.mem_union.mpr (Or.inr (mem_ball.mpr hc))
      have hycode : y ∉ code := by
        intro hmem
        have hh := hy' y hmem false
        simp [flipWord, flip, differences] at hh
      refine ⟨insert y code, by simp [hycode, hcard], ?_⟩
      intro x hx z hz hxz a
      rcases Finset.mem_insert.mp hx with hxy | hx'
      · rcases Finset.mem_insert.mp hz with hzy | hz'
        · exact (hxz (hxy.trans hzy.symm)).elim
        · rw [hxy, differences_flip_comm]
          exact hy' z hz' a
      · rcases Finset.mem_insert.mp hz with hzy | hz'
        · rw [hzy]
          exact hy' x hx' a
        · exact hcode x hx' z hz' hxz a

theorem packing_count (m e : ℕ) :
    let t := Nat.clog 2 m
    let K := e + t + 2
    let q := 4 * K
    m * (2 * 3 ^ q) < 2 ^ q * 2 ^ (q - e) := by
  intro t K q
  have hm : m ≤ 2 ^ t := Nat.le_pow_clog (by decide) m
  have hbase : (3 : ℕ) ^ q ≤ 2 ^ (7 * K) := by
    change 3 ^ (4 * K) ≤ 2 ^ (7 * K)
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) K
  calc
    m * (2 * 3 ^ q) ≤ 2 ^ t * (2 * 2 ^ (7 * K)) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul_left _ hbase)
    _ = 2 ^ (t + 1 + 7 * K) := by simp [pow_add, Nat.mul_assoc]
    _ < 2 ^ (q + (q - e)) := Nat.pow_lt_pow_right (by decide) (by dsimp [q, K]; omega)
    _ = 2 ^ q * 2 ^ (q - e) := pow_add _ _ _

def doubleWord {q : ℕ} (x : Word q) (k : Fin (q * 2)) : Bool :=
  let p := finProdFinEquiv.symm k
  flip (x p.1) (decide (p.2.val = 1))

def bitPerm (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else Equiv.refl _

theorem bitPerm_symm_parity (b : Bool) (k : Fin 2) :
    decide (((bitPerm b).symm k).val = 1) = flip b (decide (k.val = 1)) := by
  cases b <;> fin_cases k <;> decide

def pairPerm {q : ℕ} (x : Word q) : Equiv.Perm (Fin q × Fin 2) where
  toFun p := (p.1, bitPerm (x p.1) p.2)
  invFun p := (p.1, (bitPerm (x p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def orderOfWord {q : ℕ} (x : Word q) : Equiv.Perm (Fin (q * 2)) :=
  finProdFinEquiv.symm.trans ((pairPerm x).trans finProdFinEquiv)

theorem orderOfWord_parity {q : ℕ} (x : Word q) (k : Fin (q * 2)) :
    decide (((orderOfWord x).symm k).val % 2 = 1) = doubleWord x k := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  let jj := (bitPerm (x i)).symm j
  have hmod : (jj.val + 2 * i.val) % 2 = jj.val := by omega
  simp only [orderOfWord, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  change decide ((jj.val + 2 * i.val) % 2 = 1) = doubleWord x (finProdFinEquiv (i, j))
  rw [hmod]
  simpa [doubleWord] using bitPerm_symm_parity (x i) j

theorem doubleWord_comparison (a b x y : Bool) :
    flip a (flip x b) ≠ flip y b ↔ flip a x ≠ y := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem differences_doubleWord_card {q : ℕ} (a : Bool) (x y : Word q) :
    (differences (flipWord a (doubleWord x)) (doubleWord y)).card =
      2 * (differences (flipWord a x) y).card := by
  let p := ((differences (flipWord a x) y).product (Finset.univ : Finset (Fin 2))).map
    (finProdFinEquiv : Fin q × Fin 2 ≃ Fin (q * 2)).toEmbedding
  have hp : differences (flipWord a (doubleWord x)) (doubleWord y) = p := by
    ext k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [p, Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_differences, flipWord, doubleWord]
    change _ ↔ (i, j) ∈ (differences (flipWord a x) y) ×ˢ (Finset.univ : Finset (Fin 2))
    rw [Finset.mem_product, and_iff_left (Finset.mem_univ j), mem_differences]
    exact doubleWord_comparison a (decide (j.val = 1)) (x i) (y i)
  rw [hp]
  simp [p, Nat.mul_comm]

theorem exists_separated_order (m e : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 32 * (e + Nat.clog 2 m + 1) ∧ ∃ o : Order m q, Separated e o := by
  let t := Nat.clog 2 m
  let K := e + t + 2
  let q := 4 * K
  obtain ⟨code, hcard, hcode⟩ := code_exists_of_count (q := q) (packing_count m e)
  let codeEquiv : Fin m ≃ code :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let selected : Fin m → Word q := fun i => (codeEquiv i).val
  let o : Order m (q * 2) := fun i => orderOfWord (selected i)
  refine ⟨q * 2, by dsimp [q, K]; omega, by dsimp [q, K, t]; omega, o, ?_⟩
  intro i j hij a
  have hne : selected i ≠ selected j := by
    intro heq
    exact hij (codeEquiv.injective (Subtype.ext heq))
  have hs := hcode (selected i) (codeEquiv i).property
    (selected j) (codeEquiv j).property hne a
  have hpattern (i : Fin m) : pattern o i = doubleWord (selected i) := by
    funext k
    exact orderOfWord_parity (selected i) k
  change 2 * e < (differences (flipWord a (pattern o i)) (pattern o j)).card
  rw [hpattern, hpattern, differences_doubleWord_card]
  omega

theorem exists_exact_order (m e : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 32 * (e + Nat.clog 2 m + 1) ∧ ∃ o : Order m q, Exact e o := by
  obtain ⟨q, hpos, hsize, o, ho⟩ := exists_separated_order m e
  exact ⟨q, hpos, hsize, o, exact_of_separated o ho⟩

theorem raw_flip_eq (s x : Bool) (inst : Decidable (s = true)) :
    @ite Bool (s = true) inst (!x) x = flip s x := by
  cases s <;> simp [flip]

theorem raw_pattern_eq {m q : ℕ} (o : Order m q) (i : Fin m) (k : Fin q)
    (inst : Decidable (((o i).symm k).val % 2 = 1)) :
    @decide (((o i).symm k).val % 2 = 1) inst = pattern o i k := by
  unfold pattern
  congr

theorem raw_differences_eq {q : ℕ} (x y : Word q)
    (inst : DecidablePred fun k => x k ≠ y k) :
    @Finset.filter (Fin q) (fun k => x k ≠ y k) inst Finset.univ = differences x y := by
  ext k
  simp [differences]

end PEqualNP.Outside.L_lib_1998_aux

theorem PEqualNP.Outside.L_lib_1998 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (m e : Nat), 2 ≤ m →
    let I := Fin m
    let Order := fun q : Nat => I → Equiv.Perm (Fin q)
    let flip := fun (s x : Bool) => if s then !x else x
    let exact := fun (q : Nat) (o : Order q) =>
      ∀ (π : Bool → Equiv.Perm I) (s : Bool → I → Bool) (D : Bool → I → Finset (Fin q)),
        (∀ b i, (D b i).card ≤ e) →
        ((∃ v : Bool → Bool → I → Fin q → Bool,
          (∀ b i (k l : Fin q), l.val = k.val + 1 →
            v b false i (o i k) ≠ v b false i (o i l)) ∧
          (∀ j k, v false true j k ≠ v true true j k) ∧
          ∀ b i k, k ∉ D b i → v b true (π b i) k = flip (s b i) (v b false i k)) ↔
          π false = π true)
    (∀ (q : Nat) (o : Order q),
      let w := fun (i : I) (k : Fin q) => decide (((o i).symm k).val % 2 = 1)
      exact q o ↔ ∀ i j : I, i ≠ j → ∀ a : Bool,
        2*e < (Finset.univ.filter (fun k => flip a (w i k) ≠ w j k)).card) ∧
    ∃ q : Nat, 0 < q ∧ q ≤ 32*(e + Nat.clog 2 m + 1) ∧ ∃ o : Order q, exact q o
  := by
  intro m e _
  constructor
  · intro q o
    dsimp only
    simp only [PEqualNP.Outside.L_lib_1998_aux.raw_flip_eq,
      PEqualNP.Outside.L_lib_1998_aux.raw_pattern_eq,
      PEqualNP.Outside.L_lib_1998_aux.raw_differences_eq]
    exact PEqualNP.Outside.L_lib_1998_aux.exact_iff_separated (e := e) o
  · dsimp only
    simp only [PEqualNP.Outside.L_lib_1998_aux.raw_flip_eq]
    exact PEqualNP.Outside.L_lib_1998_aux.exists_exact_order m e
