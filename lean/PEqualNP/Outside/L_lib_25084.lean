import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25084

open PEqualNP.UniformTemplate

def reachRules : List Rule :=
  [.prev 13, .eq 2 3, .and 1 2, .ex 2 3, .eq 1 2, .eq 3 2,
   .not 6, .E 3 2, .not 8, .and 7 9, .and 4 10, .ex 3 11, .or 5 12]

def tailRules : List Rule :=
  [.eq 1 3, .and 13 14, .ex 1 15, .lt 2 1, .and 13 17, .ex 2 18,
   .not 19, .lt 1 2, .and 13 21, .ex 1 22, .not 23, .and 8 16,
   .ex 3 25, .and 13 26, .ex 2 27, .and 5 28, .ex 1 29, .and 24 30,
   .and 20 28, .and 17 31, .ex 2 33, .and 32 34, .ex 1 35]

def rules : List Rule := reachRules ++ tailRules

end PEqualNP.Outside.L_lib_25084

namespace PEqualNP.Outside.L_lib_25084

open UniformTemplate hiding round

def Holds (s : List Nat) (i t : Nat) : Prop := (getRel s i).testBit t = true

private theorem bit_fold_mask (ts : List Nat) (p : Nat → Bool) (acc t : Nat) :
    (ts.foldl (fun a j => if p j then a ||| (1 <<< j) else a) acc).testBit t = true ↔
      acc.testBit t = true ∨ (t ∈ ts ∧ p t = true) := by
  induction ts generalizing acc with
  | nil => simp
  | cons j ts ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    have hbit : (1 <<< j).testBit t = decide (j = t) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases h : j = t
    · subst j
      cases p t <;> simp [hbit]
    · cases p j <;> simp [hbit, h, Ne.symm h]

theorem bit_maskOf {N t : Nat} {p : Nat → Bool} :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  simp [maskOf, bit_fold_mask]

variable {n r m a b i j k t : Nat} {prv cur : List Nat}

theorem bit_eval_E (ht : t < n ^ r) :
    (evalRule n r m prv cur (.E a b)).testBit t = true ↔
      adj m (dig n t a) (dig n t b) = true := by
  simp [evalRule, bit_maskOf, ht]

theorem bit_eval_eq (ht : t < n ^ r) :
    (evalRule n r m prv cur (.eq a b)).testBit t = true ↔ dig n t a = dig n t b := by
  simp [evalRule, bit_maskOf, ht]

theorem bit_eval_lt (ht : t < n ^ r) :
    (evalRule n r m prv cur (.lt a b)).testBit t = true ↔ dig n t a < dig n t b := by
  simp [evalRule, bit_maskOf, ht]

theorem bit_eval_and :
    (evalRule n r m prv cur (.and j k)).testBit t = true ↔ Holds cur j t ∧ Holds cur k t := by
  simp [evalRule, Holds]

theorem bit_eval_or :
    (evalRule n r m prv cur (.or j k)).testBit t = true ↔ Holds cur j t ∨ Holds cur k t := by
  simp [evalRule, Holds]

theorem bit_eval_not (ht : t < n ^ r) :
    (evalRule n r m prv cur (.not i)).testBit t = true ↔ ¬ Holds cur i t := by
  simp [evalRule, Holds, ht]

theorem bit_eval_ex (ht : t < n ^ r) :
    (evalRule n r m prv cur (.ex a i)).testBit t = true ↔
      ∃ v, v < n ∧ Holds cur i (setDig n t a v) := by
  simp [evalRule, Holds, bit_maskOf, ht, List.any_eq_true]

theorem bit_eval_prev :
    (evalRule n r m prv cur (.prev i)).testBit t = true ↔ Holds prv i t := Iff.rfl

private theorem length_foldl_snoc {α β : Type*} (f : List α → β → α)
    (rs : List β) (acc : List α) :
    (rs.foldl (fun xs rule => xs ++ [f xs rule]) acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp
  | cons rule rs ih => simp [ih, Nat.add_left_comm, Nat.add_comm]

private theorem getD_foldl_snoc {α β : Type*} (f : List α → β → α)
    (rs : List β) (acc : List α) (d : α) {p : Nat} (hp : p < acc.length) :
    (rs.foldl (fun xs rule => xs ++ [f xs rule]) acc).getD p d = acc.getD p d := by
  induction rs generalizing acc with
  | nil => rfl
  | cons rule rs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hp]

def Earlier (i : Nat) : Rule → Bool
  | .and j k | .or j k => decide (0 < j ∧ j < i) && decide (0 < k ∧ k < i)
  | .ex _ j | .not j => decide (0 < j ∧ j < i)
  | _ => true

theorem getRel_round_rule {rules : List Rule} {rl : Rule} (hi : 0 < i)
    (hr : rules[i - 1]? = some rl) (hw : Earlier i rl = true) :
    getRel (UniformTemplate.round n r m rules prv) i =
      evalRule n r m prv (UniformTemplate.round n r m rules prv) rl := by
  obtain ⟨hb, hrl⟩ := List.getElem?_eq_some_iff.mp hr
  let f := evalRule n r m prv
  let pre := (rules.take (i - 1)).foldl (fun xs rule => xs ++ [f xs rule]) []
  have hs : UniformTemplate.round n r m rules prv = (rules.drop i).foldl
      (fun xs rule => xs ++ [f xs rule]) (pre ++ [f pre rl]) := by
    unfold UniformTemplate.round
    conv_lhs => rw [← List.take_append_drop (i - 1) rules]
    rw [List.foldl_append, List.drop_eq_getElem_cons hb, hrl]
    simp [pre, f, show i - 1 + 1 = i by omega]
  have hlen : pre.length = i - 1 := by
    simp [pre, length_foldl_snoc, List.length_take_of_le (Nat.le_of_lt hb)]
  have hhere : getRel (UniformTemplate.round n r m rules prv) i = f pre rl := by
    rw [hs, getRel, getD_foldl_snoc _ _ _ _ (by simp [hlen]),
      List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  have hearlier : ∀ q, 0 < q → q < i →
      getRel (UniformTemplate.round n r m rules prv) q = getRel pre q := by
    intro q hq hqi
    have hqp : q - 1 < pre.length := by omega
    rw [hs, getRel, getD_foldl_snoc _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ hqp, getRel]
  rw [hhere]
  change f pre rl = f (UniformTemplate.round n r m rules prv) rl
  cases rl <;> simp only [Earlier, Bool.and_eq_true, decide_eq_true_eq] at hw
  all_goals simp only [f, evalRule]
  all_goals first
    | rw [hearlier _ hw.1 hw.2]
    | rw [hearlier _ hw.1.1 hw.1.2, hearlier _ hw.2.1 hw.2.2]

theorem iter_succ_right (k : Nat) (s : List Nat) (rules : List Rule) :
    iter n r m rules (k + 1) s = UniformTemplate.round n r m rules (iter n r m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change iter n r m rules (k + 1) (UniformTemplate.round n r m rules s) =
      UniformTemplate.round n r m rules (iter n r m rules k (UniformTemplate.round n r m rules s))
    exact ih _

def idx (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem idx_lt {x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    idx n x y z < n ^ 3 := by
  have hyz : y + n * z < n * n := calc
    y + n * z < n + n * z := Nat.add_lt_add_right hy _
    _ = n * (z + 1) := by ring
    _ ≤ n * n := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hz)
  unfold idx
  calc
    x + n * (y + n * z) < n + n * (y + n * z) := Nat.add_lt_add_right hx _
    _ = n * (y + n * z + 1) := by ring
    _ ≤ n * (n * n) := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hyz)
    _ = n ^ 3 := by ring

theorem dig_idx₁ {x y z : Nat} (hx : x < n) : dig n (idx n x y z) 1 = x := by
  simp [dig, idx, Nat.mod_eq_of_lt hx]

theorem dig_idx₂ {x y z : Nat} (hx : x < n) (hy : y < n) :
    dig n (idx n x y z) 2 = y := by
  have hn : 0 < n := Nat.zero_lt_of_lt hx
  simp only [dig, idx, show 2 - 1 = 1 by decide, pow_one]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]
  simp [Nat.mod_eq_of_lt hy]

theorem dig_idx₃ {x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (idx n x y z) 3 = z := by
  have hn : 0 < n := Nat.zero_lt_of_lt hx
  change (idx n x y z / n ^ 2) % n = z
  rw [pow_two, ← Nat.div_div_eq_div_mul, idx,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hy, Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_idx₁ {x y z v : Nat} (hx : x < n) :
    setDig n (idx n x y z) 1 v = idx n v y z := by
  rw [setDig, dig_idx₁ hx]
  simp only [idx, show 1 - 1 = 0 by decide, pow_zero, Nat.mul_one]
  omega

theorem setDig_idx₂ {x y z v : Nat} (hx : x < n) (hy : y < n) :
    setDig n (idx n x y z) 2 v = idx n x v z := by
  rw [setDig, dig_idx₂ hx hy]
  simp only [idx, show 2 - 1 = 1 by decide, pow_one]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm n y, Nat.mul_comm n v]
  omega

theorem setDig_idx₃ {x y z v : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (idx n x y z) 3 v = idx n x y v := by
  rw [setDig, dig_idx₃ hx hy hz]
  simp only [idx, show 3 - 1 = 2 by decide, Nat.mul_add]
  have hpow (w : Nat) : w * n ^ 2 = n * (n * w) := by ring
  rw [hpow z, hpow v]
  omega

theorem dig_lt (hn : 0 < n) (t a : Nat) : dig n t a < n := Nat.mod_lt _ hn

theorem idx_dig (ht : t < n ^ 3) :
    idx n (dig n t 1) (dig n t 2) (dig n t 3) = t := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at ht)
  have hz : t / n ^ 2 < n := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hn)).2
    simpa [pow_succ, Nat.mul_comm] using ht
  simp only [idx, dig, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide,
    show 3 - 1 = 2 by decide, pow_zero, pow_one, Nat.div_one]
  rw [Nat.mod_eq_of_lt hz, pow_two, ← Nat.div_div_eq_div_mul,
    Nat.mod_add_div, Nat.mod_add_div]

theorem adj_comm (m u v : Nat) : adj m u v = adj m v u := by
  simp [adj, pairIdx, min_comm u v, max_comm u v, bne_comm (a := u) (b := v)]

end PEqualNP.Outside.L_lib_25084

namespace PEqualNP.Outside.L_lib_25084

private noncomputable def reachStep (n : ℕ) (edge : ℕ → ℕ → Prop) (x : ℕ)
    (s : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun y => x = y ∨ ∃ z ∈ s, edge z y

private noncomputable def reachSet (n : ℕ) (edge : ℕ → ℕ → Prop) (x : ℕ) :
    ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => reachStep n edge x (reachSet n edge x k)

private theorem mem_reachSet_succ {n x k y : ℕ} {edge : ℕ → ℕ → Prop} :
    y ∈ reachSet n edge x (k + 1) ↔
      y < n ∧ (x = y ∨ ∃ z ∈ reachSet n edge x k, edge z y) := by
  simp only [reachSet, reachStep, Finset.mem_filter, Finset.mem_range]

private theorem reachSet_subset_range (n : ℕ) (edge : ℕ → ℕ → Prop) (x k : ℕ) :
    reachSet n edge x k ⊆ Finset.range n := by
  cases k with
  | zero => simp [reachSet]
  | succ k =>
      intro y hy
      exact Finset.mem_range.mpr (mem_reachSet_succ.mp hy).1

private theorem reachSet_subset_succ (n : ℕ) (edge : ℕ → ℕ → Prop) (x k : ℕ) :
    reachSet n edge x k ⊆ reachSet n edge x (k + 1) := by
  induction k with
  | zero => simp [reachSet]
  | succ k ih =>
      intro y hy
      obtain ⟨hyn, ht⟩ := mem_reachSet_succ.mp hy
      refine mem_reachSet_succ.mpr ⟨hyn, ht.imp_right ?_⟩
      rintro ⟨z, hz, hzy⟩
      exact ⟨z, ih hz, hzy⟩

private theorem reachSet_stability_persists {n x i k : ℕ} {edge : ℕ → ℕ → Prop}
    (hi : i ≤ k) (h : reachSet n edge x i = reachSet n edge x (i + 1)) :
    reachSet n edge x k = reachSet n edge x (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction d with
  | zero => simpa using h
  | succ d ih => exact congrArg (reachStep n edge x) ih

private theorem reachSet_stable {n x k : ℕ} {edge : ℕ → ℕ → Prop}
    (hk : n ≤ k) : reachSet n edge x k = reachSet n edge x (k + 1) := by
  by_contra h
  have hstrict (i : ℕ) (hi : i ≤ k) :
      reachSet n edge x i ⊂ reachSet n edge x (i + 1) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨reachSet_subset_succ n edge x i, fun eq => h (reachSet_stability_persists hi eq)⟩
  have hcard (i : ℕ) : i ≤ k + 1 → i ≤ (reachSet n edge x i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
        intro hi
        have hlt := Finset.card_lt_card (hstrict i (by omega))
        have hle := ih (by omega)
        omega
  have hle := Finset.card_le_card (reachSet_subset_range n edge x (k + 1))
  have hge := hcard (k + 1) le_rfl
  rw [Finset.card_range] at hle
  omega

private theorem reachSet_sound {n x : ℕ} {edge : ℕ → ℕ → Prop} {S : ℕ → Bool}
    (hx : S x = true)
    (hclosed : ∀ u v : ℕ, u < n → v < n → S u = true → edge u v → S v = true) :
    ∀ k y, y ∈ reachSet n edge x k → S y = true := by
  intro k
  induction k with
  | zero => simp [reachSet]
  | succ k ih =>
      intro y hy
      obtain ⟨hyn, rfl | ⟨z, hz, hzy⟩⟩ := mem_reachSet_succ.mp hy
      · exact hx
      · have hzn := Finset.mem_range.mp (reachSet_subset_range n edge x k hz)
        exact hclosed z y hzn hyn (ih z hz) hzy

private theorem mem_reachSet_iff_closed {n x y k : ℕ} {edge : ℕ → ℕ → Prop}
    (hx : x < n) (hk : n ≤ k) :
    y ∈ reachSet n edge x k ↔
      ∀ S : ℕ → Bool, S x = true →
        (∀ u v : ℕ, u < n → v < n → S u = true → edge u v → S v = true) →
        S y = true := by
  classical
  constructor
  · intro hy S hS hclosed
    exact reachSet_sound hS hclosed k y hy
  · intro hall
    let S : ℕ → Bool := fun v => decide (v ∈ reachSet n edge x k)
    have hseed : x ∈ reachSet n edge x k := by
      cases k with
      | zero => omega
      | succ k => exact mem_reachSet_succ.mpr ⟨hx, Or.inl rfl⟩
    have hS : S x = true := decide_eq_true hseed
    have hclosed (u v : ℕ) (_ : u < n) (hv : v < n) (hu : S u = true) (he : edge u v) :
        S v = true := by
      apply decide_eq_true
      rw [reachSet_stable (edge := edge) (x := x) hk]
      exact mem_reachSet_succ.mpr ⟨hv, Or.inr ⟨u, of_decide_eq_true hu, he⟩⟩
    exact of_decide_eq_true (hall S hS hclosed)

def reachStage (n : ℕ) (edge : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | k + 1, x, y => x = y ∨ ∃ z, z < n ∧ reachStage n edge k x z ∧ edge z y

private theorem mem_reachSet_iff_stage {n x y k : ℕ} {edge : ℕ → ℕ → Prop}
    (hy : y < n) : y ∈ reachSet n edge x k ↔ reachStage n edge k x y := by
  induction k generalizing y with
  | zero => simp [reachSet, reachStage]
  | succ k ih =>
      rw [mem_reachSet_succ, reachStage, and_iff_right hy]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨z, hz, he⟩
        have hzn := Finset.mem_range.mp (reachSet_subset_range n edge x k hz)
        exact ⟨z, hzn, (ih hzn).1 hz, he⟩
      · rintro ⟨z, hzn, hz, he⟩
        exact ⟨z, (ih hzn).2 hz, he⟩

theorem reachStage_iff_closed {n x y k : ℕ} {edge : ℕ → ℕ → Prop}
    (hx : x < n) (hy : y < n) (hk : n ≤ k) :
    reachStage n edge k x y ↔
      ∀ S : ℕ → Bool, S x = true →
        (∀ u v : ℕ, u < n → v < n → S u = true → edge u v → S v = true) →
        S y = true :=
  (mem_reachSet_iff_stage hy).symm.trans (mem_reachSet_iff_closed hx hk)

end PEqualNP.Outside.L_lib_25084

namespace PEqualNP.Outside.L_lib_25084

open PEqualNP.UniformTemplate

def Conn (n m x y : ℕ) : Prop :=
  ∀ S : ℕ → Bool, S x = true →
    (∀ u v : ℕ, u < n → v < n → S u = true →
      u ≠ v → adj m u v = false → S v = true) → S y = true

def complementEdge (m u v : ℕ) : Prop := u ≠ v ∧ adj m u v = false

theorem getRel13_round {n m x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n)
    (rest : List Rule) (prv : List ℕ) :
    Holds (UniformTemplate.round n 3 m (reachRules ++ rest) prv) 13 (idx n x y z) ↔
      x = y ∨ ∃ u, u < n ∧ Holds prv 13 (idx n x u u) ∧ complementEdge m u y := by
  let cur := UniformTemplate.round n 3 m (reachRules ++ rest) prv
  have h1 : getRel cur 1 = evalRule n 3 m prv cur (.prev 13) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h2 : getRel cur 2 = evalRule n 3 m prv cur (.eq 2 3) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h3 : getRel cur 3 = evalRule n 3 m prv cur (.and 1 2) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h4 : getRel cur 4 = evalRule n 3 m prv cur (.ex 2 3) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h5 : getRel cur 5 = evalRule n 3 m prv cur (.eq 1 2) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h6 : getRel cur 6 = evalRule n 3 m prv cur (.eq 3 2) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h7 : getRel cur 7 = evalRule n 3 m prv cur (.not 6) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h8 : getRel cur 8 = evalRule n 3 m prv cur (.E 3 2) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h9 : getRel cur 9 = evalRule n 3 m prv cur (.not 8) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h10 : getRel cur 10 = evalRule n 3 m prv cur (.and 7 9) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h11 : getRel cur 11 = evalRule n 3 m prv cur (.and 4 10) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h12 : getRel cur 12 = evalRule n 3 m prv cur (.ex 3 11) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have h13 : getRel cur 13 = evalRule n 3 m prv cur (.or 5 12) :=
    getRel_round_rule (by decide) (by rfl) (by decide)
  have rule3 {v u : ℕ} (hv : v < n) (hu : u < n) :
      Holds cur 3 (idx n x v u) ↔ Holds prv 13 (idx n x v u) ∧ v = u := by
    have ht := idx_lt hx hv hu
    simp (disch := omega) only [Holds, h3, bit_eval_and, h1, bit_eval_prev, h2,
      bit_eval_eq (n := n) (r := 3) ht, dig_idx₂, dig_idx₃]
  have rule4 {v u : ℕ} (hv : v < n) (hu : u < n) :
      Holds cur 4 (idx n x v u) ↔ Holds prv 13 (idx n x u u) := by
    have ht := idx_lt hx hv hu
    change (getRel cur 4).testBit (idx n x v u) = true ↔ _
    rw [h4, bit_eval_ex (n := n) (r := 3) ht]
    constructor
    · rintro ⟨w, hw, h⟩
      rw [setDig_idx₂ hx hv] at h
      obtain ⟨hp, rfl⟩ := (rule3 hw hu).mp h
      exact hp
    · intro h
      refine ⟨u, hu, ?_⟩
      rw [setDig_idx₂ hx hv]
      exact (rule3 hu hu).mpr ⟨h, rfl⟩
  have rule10 {v u : ℕ} (hv : v < n) (hu : u < n) :
      Holds cur 10 (idx n x v u) ↔ complementEdge m u v := by
    have ht := idx_lt hx hv hu
    simp (disch := omega) only [Holds, h10, bit_eval_and, h7, h9,
      bit_eval_not (n := n) (r := 3) ht, h6, h8, bit_eval_eq (n := n) (r := 3) ht,
      bit_eval_E (n := n) (r := 3) ht, dig_idx₂, dig_idx₃, Bool.not_eq_true, complementEdge]
  have rule12 :
      Holds cur 12 (idx n x y z) ↔
        ∃ u, u < n ∧ Holds prv 13 (idx n x u u) ∧ complementEdge m u y := by
    have ht := idx_lt hx hy hz
    change (getRel cur 12).testBit (idx n x y z) = true ↔ _
    rw [h12, bit_eval_ex (n := n) (r := 3) ht]
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    rw [setDig_idx₃ hx hy hz]
    change (getRel cur 11).testBit (idx n x y u) = true ↔ _
    rw [h11, bit_eval_and, rule4 hy hu, rule10 hy hu]
  have rule5 : Holds cur 5 (idx n x y z) ↔ x = y := by
    have ht := idx_lt hx hy hz
    simp (disch := omega) only [Holds, h5, bit_eval_eq (n := n) (r := 3) ht, dig_idx₁,
      dig_idx₂]
  change (getRel cur 13).testBit (idx n x y z) = true ↔ _
  rw [h13, bit_eval_or, rule5, rule12]

theorem getRel13_iter {n m k : ℕ} (rest : List Rule) :
    ∀ (x y z : ℕ) (_ : x < n) (_ : y < n) (_ : z < n),
      Holds (iter n 3 m (reachRules ++ rest) k ((reachRules ++ rest).map fun _ => 0))
          13 (idx n x y z) ↔
        reachStage n (complementEdge m) k x y := by
  induction k with
  | zero =>
      intro x y z _ _ _
      simp only [iter, reachStage, Holds]
      have hzero : getRel ((reachRules ++ rest).map fun _ => 0) 13 = 0 := by
        rfl
      rw [hzero]
      simp
  | succ k ih =>
      intro x y z hx hy hz
      rw [iter_succ_right, getRel13_round hx hy hz, reachStage]
      apply or_congr Iff.rfl
      apply exists_congr
      intro u
      apply and_congr_right
      intro hu
      rw [ih x u u hx hu hu]

theorem getRel13_iter_iff_conn {n m k x y z : ℕ} (rest : List Rule)
    (hx : x < n) (hy : y < n) (hz : z < n) (hk : n ≤ k) :
    Holds (iter n 3 m (reachRules ++ rest) k ((reachRules ++ rest).map fun _ => 0))
        13 (idx n x y z) ↔ Conn n m x y := by
  rw [getRel13_iter rest x y z hx hy hz, reachStage_iff_closed hx hy hk]
  constructor
  · intro h S hS hclosed
    exact h S hS (fun u v hu hv hSu he => hclosed u v hu hv hSu he.1 he.2)
  · intro h S hS hclosed
    exact h S hS (fun u v hu hv hSu hne hadj => hclosed u v hu hv hSu ⟨hne, hadj⟩)

end PEqualNP.Outside.L_lib_25084

namespace PEqualNP.Outside.L_lib_25084.TailLogic

def ClosedConn (n : ℕ) (E : ℕ → ℕ → Bool) (x y : ℕ) : Prop :=
  ∀ S : ℕ → Bool, S x = true →
    (∀ u v, u < n → v < n → S u = true → u ≠ v → E u v = false → S v = true) →
    S y = true

theorem closedConn_symm {n : ℕ} {E : ℕ → ℕ → Bool}
    (hE : ∀ x y, E x y = E y x) : ∀ ⦃x y⦄, ClosedConn n E x y → ClosedConn n E y x := by
  intro x y hxy S hy hS
  cases hx : S x with
  | true => rfl
  | false =>
    have hc (u v : ℕ) (hu : u < n) (hv : v < n) (hus : !(S u) = true)
        (hne : u ≠ v) (he : E u v = false) : !(S v) = true := by
      cases hvs : S v with
      | false => rfl
      | true =>
        have : S u = true := hS v u hv hu hvs (Ne.symm hne) (hE v u |>.trans he)
        simp [this] at hus
    have hyc := hxy (fun v => !(S v)) (by simp [hx]) hc
    simp [hy] at hyc

theorem closedConn_trans {n : ℕ} {E : ℕ → ℕ → Bool} :
    ∀ ⦃x y z⦄, ClosedConn n E x y → ClosedConn n E y z → ClosedConn n E x z := by
  intro x y z hxy hyz S hx hS
  exact hyz S (hxy S hx hS) hS

def Representative {n : ℕ} (R : Fin n → Fin n → Prop) (a : Fin n) : Prop :=
  ∀ u, u < a → ¬ R u a

def HasEdge {n : ℕ} (R E : Fin n → Fin n → Prop) (a : Fin n) : Prop :=
  ∃ u v, R a u ∧ R a v ∧ E u v

def EdgeWitness {n : ℕ} (R E : Fin n → Fin n → Prop) (a : Fin n) : Prop :=
  ∃ b, R a b ∧ ∃ c, E c b ∧ R c b

theorem edgeWitness_iff {n : ℕ} {R E : Fin n → Fin n → Prop}
    (hs : ∀ ⦃x y⦄, R x y → R y x) (ht : ∀ ⦃x y z⦄, R x y → R y z → R x z) (a : Fin n) :
    EdgeWitness R E a ↔ HasEdge R E a := by
  constructor
  · rintro ⟨b, hab, c, ecb, hcb⟩
    exact ⟨c, b, ht hab (hs hcb), hab, ecb⟩
  · rintro ⟨c, b, hac, hab, ecb⟩
    exact ⟨b, hab, c, ecb, ht (hs hac) hab⟩

theorem noLowerFrom_iff {n : ℕ} {R : Fin n → Fin n → Prop}
    (hs : ∀ ⦃x y⦄, R x y → R y x) (a : Fin n) :
    (¬ ∃ b, R a b ∧ b < a) ↔ Representative R a := by
  constructor
  · intro hn b hba h
    exact hn ⟨b, hs h, hba⟩
  · rintro hr ⟨b, h, hba⟩
    exact hr b hba (hs h)

theorem noLowerTo_iff {n : ℕ} {R : Fin n → Fin n → Prop} (b : Fin n) :
    (¬ ∃ a, R a b ∧ a < b) ↔ Representative R b := by
  constructor
  · intro hn a hab h
    exact hn ⟨a, h, hab⟩
  · rintro hr ⟨a, h, hab⟩
    exact hr a hab h

theorem finish_iff {n : ℕ} (R E : ℕ → ℕ → Prop) :
    (∃ a b : Fin n, b < a ∧
        Representative (fun x y : Fin n => R x y) a ∧
        Representative (fun x y : Fin n => R x y) b ∧
        HasEdge (fun x y : Fin n => R x y) (fun x y : Fin n => E x y) a ∧
        HasEdge (fun x y : Fin n => R x y) (fun x y : Fin n => E x y) b) ↔
      ∃ a b : ℕ, b < a ∧ a < n ∧
        (∀ u, u < a → ¬ R u a) ∧ (∀ u, u < b → ¬ R u b) ∧
        (∃ u v, u < n ∧ v < n ∧ R a u ∧ R a v ∧ E u v) ∧
        (∃ u v, u < n ∧ v < n ∧ R b u ∧ R b v ∧ E u v) := by
  have rep_iff (a : Fin n) :
      Representative (fun x y : Fin n => R x y) a ↔ ∀ u, u < a.val → ¬ R u a := by
    constructor
    · intro h u hu
      exact h ⟨u, Nat.lt_trans hu a.isLt⟩ hu
    · intro h u hu
      exact h u hu
  have edge_iff (a : Fin n) :
      HasEdge (fun x y : Fin n => R x y) (fun x y : Fin n => E x y) a ↔
        ∃ u v, u < n ∧ v < n ∧ R a u ∧ R a v ∧ E u v := by
    constructor
    · rintro ⟨u, v, hau, hav, huv⟩
      exact ⟨u, v, u.isLt, v.isLt, hau, hav, huv⟩
    · rintro ⟨u, v, hu, hv, hau, hav, huv⟩
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hau, hav, huv⟩
  constructor
  · rintro ⟨a, b, hlt, hra, hrb, hea, heb⟩
    exact ⟨a, b, hlt, a.isLt, (rep_iff a).mp hra, (rep_iff b).mp hrb,
      (edge_iff a).mp hea, (edge_iff b).mp heb⟩
  · rintro ⟨a, b, hlt, ha, hra, hrb, hea, heb⟩
    let a' : Fin n := ⟨a, ha⟩
    let b' : Fin n := ⟨b, Nat.lt_trans hlt ha⟩
    exact ⟨a', b', hlt, (rep_iff a').mpr hra, (rep_iff b').mpr hrb,
      (edge_iff a').mpr hea, (edge_iff b').mpr heb⟩

end PEqualNP.Outside.L_lib_25084.TailLogic

namespace PEqualNP.Outside.L_lib_25084

open PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_25084.TailLogic

private abbrev TupleRow (n : ℕ) := Fin n → Fin n → Fin n → Prop

private def vertex {n : ℕ} (v : ℕ) (x y z : Fin n) : Fin n :=
  if v = 1 then x else if v = 2 then y else z

private def validVar (v : ℕ) : Bool :=
  decide (1 ≤ v ∧ v ≤ 3)

private def staticRule : Rule → Bool
  | .E a b | .eq a b | .lt a b => validVar a && validVar b
  | .ex a _ => validVar a
  | .prev _ => false
  | _ => true

private def rowProp {n : ℕ} (E : Fin n → Fin n → Prop) (W : ℕ → TupleRow n)
    (rl : Rule) (x y z : Fin n) : Prop :=
  match rl with
  | .E a b => E (vertex a x y z) (vertex b x y z)
  | .eq a b => vertex a x y z = vertex b x y z
  | .lt a b => vertex a x y z < vertex b x y z
  | .and i j => W i x y z ∧ W j x y z
  | .or i j => W i x y z ∨ W j x y z
  | .not i => ¬ W i x y z
  | .ex a i =>
    ∃ v : Fin n, W i (if a = 1 then v else x) (if a = 2 then v else y)
      (if a = 3 then v else z)
  | .prev _ => False

private theorem tailRows_iff {n : ℕ} (E R : Fin n → Fin n → Prop)
    (hs : ∀ ⦃x y⦄, R x y → R y x) (ht : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (W : ℕ → TupleRow n)
    (read : ∀ i rl, 0 < i → rules[i - 1]? = some rl → Earlier i rl = true →
      staticRule rl = true → ∀ x y z, W i x y z ↔ rowProp E W rl x y z)
    (connected : ∀ x y z, W 13 x y z ↔ R x y) (x y z : Fin n) :
    W 36 x y z ↔ ∃ a b : Fin n, b < a ∧ Representative R a ∧ Representative R b ∧
      HasEdge R E a ∧ HasEdge R E b := by
  have row5 (a b c : Fin n) : W 5 a b c ↔ a = b := by
    simpa [rowProp, vertex] using read 5 (.eq 1 2) (by decide) rfl rfl rfl a b c
  have row8 (a b c : Fin n) : W 8 a b c ↔ E c b := by
    simpa [rowProp, vertex] using read 8 (.E 3 2) (by decide) rfl rfl rfl a b c
  have row14 (a b c : Fin n) : W 14 a b c ↔ a = c := by
    simpa [rowProp, vertex] using read 14 (.eq 1 3) (by decide) rfl rfl rfl a b c
  have row15 (a b c : Fin n) : W 15 a b c ↔ R a b ∧ a = c := by
    simpa only [rowProp, connected, row14] using
      read 15 (.and 13 14) (by decide) rfl rfl rfl a b c
  have row16 (a b c : Fin n) : W 16 a b c ↔ R c b := by
    simpa [rowProp, row15] using read 16 (.ex 1 15) (by decide) rfl rfl rfl a b c
  have row17 (a b c : Fin n) : W 17 a b c ↔ b < a := by
    simpa [rowProp, vertex] using read 17 (.lt 2 1) (by decide) rfl rfl rfl a b c
  have row18 (a b c : Fin n) : W 18 a b c ↔ R a b ∧ b < a := by
    simpa only [rowProp, connected, row17] using
      read 18 (.and 13 17) (by decide) rfl rfl rfl a b c
  have row19 (a b c : Fin n) : W 19 a b c ↔ ∃ v, R a v ∧ v < a := by
    simpa [rowProp, row18] using read 19 (.ex 2 18) (by decide) rfl rfl rfl a b c
  have row20 (a b c : Fin n) : W 20 a b c ↔ Representative R a := by
    have h : W 20 a b c ↔ ¬ ∃ v, R a v ∧ v < a := by
      simpa only [rowProp, row19] using read 20 (.not 19) (by decide) rfl rfl rfl a b c
    exact h.trans (noLowerFrom_iff hs a)
  have row21 (a b c : Fin n) : W 21 a b c ↔ a < b := by
    simpa [rowProp, vertex] using read 21 (.lt 1 2) (by decide) rfl rfl rfl a b c
  have row22 (a b c : Fin n) : W 22 a b c ↔ R a b ∧ a < b := by
    simpa only [rowProp, connected, row21] using
      read 22 (.and 13 21) (by decide) rfl rfl rfl a b c
  have row23 (a b c : Fin n) : W 23 a b c ↔ ∃ v, R v b ∧ v < b := by
    simpa [rowProp, row22] using read 23 (.ex 1 22) (by decide) rfl rfl rfl a b c
  have row24 (a b c : Fin n) : W 24 a b c ↔ Representative R b := by
    have h : W 24 a b c ↔ ¬ ∃ v, R v b ∧ v < b := by
      simpa only [rowProp, row23] using read 24 (.not 23) (by decide) rfl rfl rfl a b c
    exact h.trans (noLowerTo_iff b)
  have row25 (a b c : Fin n) : W 25 a b c ↔ E c b ∧ R c b := by
    simpa only [rowProp, row8, row16] using
      read 25 (.and 8 16) (by decide) rfl rfl rfl a b c
  have row26 (a b c : Fin n) : W 26 a b c ↔ ∃ v, E v b ∧ R v b := by
    simpa [rowProp, row25] using read 26 (.ex 3 25) (by decide) rfl rfl rfl a b c
  have row27 (a b c : Fin n) : W 27 a b c ↔ R a b ∧ ∃ v, E v b ∧ R v b := by
    simpa only [rowProp, connected, row26] using
      read 27 (.and 13 26) (by decide) rfl rfl rfl a b c
  have row28 (a b c : Fin n) : W 28 a b c ↔ HasEdge R E a := by
    have h : W 28 a b c ↔ EdgeWitness R E a := by
      simpa [rowProp, row27, EdgeWitness] using read 28 (.ex 2 27) (by decide) rfl rfl rfl a b c
    exact h.trans (edgeWitness_iff hs ht a)
  have row29 (a b c : Fin n) : W 29 a b c ↔ a = b ∧ HasEdge R E a := by
    simpa only [rowProp, row5, row28] using
      read 29 (.and 5 28) (by decide) rfl rfl rfl a b c
  have row30 (a b c : Fin n) : W 30 a b c ↔ HasEdge R E b := by
    simpa [rowProp, row29] using read 30 (.ex 1 29) (by decide) rfl rfl rfl a b c
  have row31 (a b c : Fin n) : W 31 a b c ↔ Representative R b ∧ HasEdge R E b := by
    simpa only [rowProp, row24, row30] using
      read 31 (.and 24 30) (by decide) rfl rfl rfl a b c
  have row32 (a b c : Fin n) : W 32 a b c ↔ Representative R a ∧ HasEdge R E a := by
    simpa only [rowProp, row20, row28] using
      read 32 (.and 20 28) (by decide) rfl rfl rfl a b c
  have row33 (a b c : Fin n) : W 33 a b c ↔ b < a ∧ Representative R b ∧ HasEdge R E b := by
    simpa only [rowProp, row17, row31] using
      read 33 (.and 17 31) (by decide) rfl rfl rfl a b c
  have row34 (a b c : Fin n) : W 34 a b c ↔ ∃ b', b' < a ∧ Representative R b' ∧ HasEdge R E b' := by
    simpa [rowProp, row33] using read 34 (.ex 2 33) (by decide) rfl rfl rfl a b c
  have row35 (a b c : Fin n) : W 35 a b c ↔
      (Representative R a ∧ HasEdge R E a) ∧
        (∃ b', b' < a ∧ Representative R b' ∧ HasEdge R E b') := by
    simpa only [rowProp, row32, row34] using
      read 35 (.and 32 34) (by decide) rfl rfl rfl a b c
  have row36 : W 36 x y z ↔ ∃ a, (Representative R a ∧ HasEdge R E a) ∧
      (∃ b, b < a ∧ Representative R b ∧ HasEdge R E b) := by
    simpa [rowProp, row35] using read 36 (.ex 1 35) (by decide) rfl rfl rfl x y z
  rw [row36]
  constructor
  · rintro ⟨a, ⟨hra, hea⟩, b, hba, hrb, heb⟩
    exact ⟨a, b, hba, hra, hrb, hea, heb⟩
  · rintro ⟨a, b, hba, hra, hrb, hea, heb⟩
    exact ⟨a, ⟨hra, hea⟩, b, hba, hrb, heb⟩

private theorem validVar_cases {a : ℕ} (ha : validVar a = true) :
    a = 1 ∨ a = 2 ∨ a = 3 := by
  have h := of_decide_eq_true ha
  change 1 ≤ a ∧ a ≤ 3 at h
  omega

private theorem dig_vertex {n a : ℕ} (x y z : Fin n) (ha : validVar a = true) :
    dig n (idx n x y z) a = (vertex a x y z).val := by
  rcases validVar_cases ha with rfl | rfl | rfl
  · exact dig_idx₁ x.isLt
  · exact dig_idx₂ x.isLt y.isLt
  · exact dig_idx₃ x.isLt y.isLt z.isLt

private theorem setDig_vertex {n a : ℕ} (x y z v : Fin n) (ha : validVar a = true) :
    setDig n (idx n x y z) a v =
      idx n ((if a = 1 then v else x) : Fin n) ((if a = 2 then v else y) : Fin n)
        ((if a = 3 then v else z) : Fin n) := by
  rcases validVar_cases ha with rfl | rfl | rfl
  · exact setDig_idx₁ x.isLt
  · exact setDig_idx₂ x.isLt y.isLt
  · exact setDig_idx₃ x.isLt y.isLt z.isLt

private def roundRow (n m : ℕ) (prv : List ℕ) (i : ℕ) (x y z : Fin n) : Prop :=
  Holds (round n 3 m rules prv) i (idx n x y z)

private theorem readRound {n m : ℕ} {prv : List ℕ} (i : ℕ) (rl : Rule)
    (hi : 0 < i) (hlookup : rules[i - 1]? = some rl) (hback : Earlier i rl = true)
    (hstatic : staticRule rl = true) (x y z : Fin n) :
    roundRow n m prv i x y z ↔ rowProp (fun a b => adj m a b = true) (roundRow n m prv) rl x y z := by
  change (getRel (round n 3 m rules prv) i).testBit (idx n x y z) = true ↔ _
  rw [getRel_round_rule hi hlookup hback]
  have hidx := idx_lt x.isLt y.isLt z.isLt
  cases rl with
  | E a b =>
    simp only [staticRule, Bool.and_eq_true] at hstatic
    rw [bit_eval_E hidx, dig_vertex x y z hstatic.1, dig_vertex x y z hstatic.2]
    rfl
  | eq a b =>
    simp only [staticRule, Bool.and_eq_true] at hstatic
    rw [bit_eval_eq hidx, dig_vertex x y z hstatic.1, dig_vertex x y z hstatic.2]
    exact Fin.ext_iff.symm
  | lt a b =>
    simp only [staticRule, Bool.and_eq_true] at hstatic
    rw [bit_eval_lt hidx, dig_vertex x y z hstatic.1, dig_vertex x y z hstatic.2]
    rfl
  | and i j => exact bit_eval_and
  | or i j => exact bit_eval_or
  | not i => exact bit_eval_not hidx
  | ex a j =>
    rw [bit_eval_ex hidx]
    change validVar a = true at hstatic
    change (∃ v : ℕ, v < n ∧ Holds (round n 3 m rules prv) j (setDig n (idx n x y z) a v)) ↔
      ∃ v : Fin n, roundRow n m prv j (if a = 1 then v else x) (if a = 2 then v else y)
        (if a = 3 then v else z)
    constructor
    · rintro ⟨v, hv, h⟩
      let w : Fin n := ⟨v, hv⟩
      change Holds (round n 3 m rules prv) j (setDig n (idx n x y z) a w) at h
      rw [setDig_vertex x y z w hstatic] at h
      exact ⟨w, h⟩
    · rintro ⟨v, h⟩
      refine ⟨v, v.isLt, ?_⟩
      rw [setDig_vertex x y z v hstatic]
      exact h
  | prev i => cases hstatic

theorem tailRound_conn_iff {n m t : ℕ} {prv : List ℕ}
    (hconn : ∀ x y z : ℕ, x < n → y < n → z < n →
      (Holds (round n 3 m rules prv) 13 (idx n x y z) ↔ ClosedConn n (adj m) x y))
    (ht : t < n ^ 3) :
    Holds (round n 3 m rules prv) 36 t ↔
      ∃ a b : ℕ, b < a ∧ a < n ∧
        (∀ u, u < a → ¬ ClosedConn n (adj m) u a) ∧
        (∀ u, u < b → ¬ ClosedConn n (adj m) u b) ∧
        (∃ u v, u < n ∧ v < n ∧ ClosedConn n (adj m) a u ∧ ClosedConn n (adj m) a v ∧
          adj m u v = true) ∧
        (∃ u v, u < n ∧ v < n ∧ ClosedConn n (adj m) b u ∧ ClosedConn n (adj m) b v ∧
          adj m u v = true) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at ht)
  let x : Fin n := ⟨dig n t 1, dig_lt hn t 1⟩
  let y : Fin n := ⟨dig n t 2, dig_lt hn t 2⟩
  let z : Fin n := ⟨dig n t 3, dig_lt hn t 3⟩
  have h36 : Holds (round n 3 m rules prv) 36 t ↔ roundRow n m prv 36 x y z := by
    change _ ↔ Holds (round n 3 m rules prv) 36 (idx n (dig n t 1) (dig n t 2) (dig n t 3))
    rw [idx_dig ht]
  let R (u v : Fin n) := ClosedConn n (adj m) u v
  have hs : ∀ ⦃u v⦄, R u v → R v u := by
    intro u v h
    exact closedConn_symm (adj_comm m) h
  have htr : ∀ ⦃u v w⦄, R u v → R v w → R u w := by
    intro u v w h₁ h₂
    exact closedConn_trans h₁ h₂
  have h13 (u v w : Fin n) : roundRow n m prv 13 u v w ↔ R u v :=
    hconn u v w u.isLt v.isLt w.isLt
  exact h36.trans <| (tailRows_iff (fun a b => adj m a b = true) R hs htr
    (roundRow n m prv) readRound h13 x y z).trans (finish_iff (ClosedConn n (adj m))
      (fun a b => adj m a b = true))

end PEqualNP.Outside.L_lib_25084

namespace PEqualNP.Outside.L_lib_25084

open PEqualNP.UniformTemplate hiding round

def goalTarget (n m : ℕ) : Prop :=
  let conn := PEqualNP.Outside.L_lib_25084.TailLogic.ClosedConn n (adj m)
  let rep (x : ℕ) : Prop := ∀ u : ℕ, u < x → ¬ conn u x
  let he (x : ℕ) : Prop := ∃ u v : ℕ, u < n ∧ v < n ∧ conn x u ∧ conn x v ∧ adj m u v = true
  ∃ a b : ℕ, b < a ∧ a < n ∧ rep a ∧ rep b ∧ he a ∧ he b

theorem finish (n m k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k)
    (t : ℕ) (ht : t < n ^ 3) :
    Holds (iter n 3 m rules k (rules.map fun _ => 0)) 36 t ↔ goalTarget n m := by
  cases k with
  | zero => omega
  | succ k =>
    rw [iter_succ_right]
    apply tailRound_conn_iff _ ht
    intro x y z hx hy hz
    rw [← iter_succ_right]
    exact getRel13_iter_iff_conn tailRules hx hy hz hk

end PEqualNP.Outside.L_lib_25084

theorem PEqualNP.Outside.L_lib_25084 : (∀ n m k : ℕ, 1 ≤ n → n ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 13, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 3 11, PEqualNP.UniformTemplate.Rule.or 5 12, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 13 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 13 17, PEqualNP.UniformTemplate.Rule.ex 2 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 13 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 3 25, PEqualNP.UniformTemplate.Rule.and 13 26, PEqualNP.UniformTemplate.Rule.ex 2 27, PEqualNP.UniformTemplate.Rule.and 5 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.and 24 30, PEqualNP.UniformTemplate.Rule.and 20 28, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 33, PEqualNP.UniformTemplate.Rule.and 32 34, PEqualNP.UniformTemplate.Rule.ex 1 35]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let conn : ℕ → ℕ → Prop := fun x y => ∀ S : ℕ → Bool, S x = true →
    (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → PEqualNP.UniformTemplate.adj m u v = false → S v = true) → S y = true
  let rep : ℕ → Prop := fun x => ∀ u : ℕ, u < x → ¬ conn u x
  let he : ℕ → Prop := fun x => ∃ u v : ℕ, u < n ∧ v < n ∧ conn x u ∧ conn x v ∧ PEqualNP.UniformTemplate.adj m u v = true
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 36) t = true ↔
      ∃ a b : ℕ, b < a ∧ a < n ∧ rep a ∧ rep b ∧ he a ∧ he b)) := by
  intro n m k hn hk
  exact PEqualNP.Outside.L_lib_25084.finish n m k hn hk
