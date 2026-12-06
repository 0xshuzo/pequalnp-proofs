import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_729

open PEqualNP.CircuitLowerBounds

def ipBool {m : ℕ} (x y : Fin m → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card)

def hadM {m : ℕ} (x y : Fin m → Bool) : ℝ :=
  if ipBool x y = true then -1 else 1

theorem odd_card_xor {m : ℕ} (x y1 y2 : Fin m → Bool) :
    (ipBool x (fun i => xor (y1 i) (y2 i))) = xor (ipBool x y1) (ipBool x y2) := by
  have hcard : ∀ (a b : Fin m → Bool),
      (Finset.univ.filter (fun i : Fin m => x i = true ∧ xor (a i) (b i) = true)).card +
      2 * (Finset.univ.filter (fun i : Fin m => x i = true ∧ a i = true ∧ b i = true)).card =
      (Finset.univ.filter (fun i : Fin m => x i = true ∧ a i = true)).card +
      (Finset.univ.filter (fun i : Fin m => x i = true ∧ b i = true)).card := by
    intro a b
    simp only [Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> cases a i <;> cases b i <;> decide
  have h := hcard y1 y2
  unfold ipBool
  by_cases h1 : Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y1 i = true)).card <;>
  by_cases h2 : Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y2 i = true)).card
  · simp only [h1, h2, decide_true, Bool.xor_self, decide_eq_false_iff_not]
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
    rintro ⟨k3, hk3⟩; omega
  · simp only [h1, h2, decide_true, decide_false, Bool.true_xor, Bool.not_false, decide_eq_true_eq]
    rw [Nat.not_odd_iff_even] at h2
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
    refine ⟨k1 + k2 - (Finset.univ.filter (fun i : Fin m => x i = true ∧ y1 i = true ∧ y2 i = true)).card, ?_⟩
    omega
  · simp only [h1, h2, decide_true, decide_false, Bool.false_xor, decide_eq_true_eq]
    rw [Nat.not_odd_iff_even] at h1
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
    refine ⟨k1 + k2 - (Finset.univ.filter (fun i : Fin m => x i = true ∧ y1 i = true ∧ y2 i = true)).card, ?_⟩
    omega
  · simp only [h1, h2, decide_false, Bool.xor_self, decide_eq_false_iff_not]
    rw [Nat.not_odd_iff_even] at h1 h2
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
    rintro ⟨k3, hk3⟩; omega

theorem hadM_mul {m : ℕ} (x y1 y2 : Fin m → Bool) :
    hadM x y1 * hadM x y2 = hadM x (fun i => xor (y1 i) (y2 i)) := by
  unfold hadM
  rw [odd_card_xor]
  cases ipBool x y1 <;> cases ipBool x y2 <;> norm_num

theorem ipBool_flip {m : ℕ} (x y : Fin m → Bool) (i0 : Fin m) (hy : y i0 = true) :
    ipBool (Function.update x i0 (!x i0)) y = !ipBool x y := by
  have hdiff : ∀ (x' : Fin m → Bool), x' i0 = false →
      (Finset.univ.filter (fun i : Fin m => Function.update x' i0 true i = true ∧ y i = true)).card =
      (Finset.univ.filter (fun i : Fin m => x' i = true ∧ y i = true)).card + 1 := by
    intro x' hx'
    have hset : Finset.univ.filter (fun i : Fin m => Function.update x' i0 true i = true ∧ y i = true) =
        insert i0 (Finset.univ.filter (fun i : Fin m => x' i = true ∧ y i = true)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = i0
      · subst hi; simp [hy, hx']
      · simp [hi]
    rw [hset, Finset.card_insert_of_notMem]
    simp [hx']
  unfold ipBool
  cases hx0 : x i0
  · have h := hdiff x hx0
    simp only [Bool.not_false]
    rw [h]
    by_cases hodd : Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card
    · simp only [hodd, decide_true, Bool.not_true, decide_eq_false_iff_not]
      rcases hodd with ⟨k, hk⟩; rintro ⟨k', hk'⟩; omega
    · simp only [hodd, decide_false, Bool.not_false, decide_eq_true_eq]
      rw [Nat.not_odd_iff_even] at hodd
      rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  · let x' := Function.update x i0 false
    have hx'0 : x' i0 = false := by simp [x']
    have hback : Function.update x' i0 true = x := by
      ext i; by_cases hi : i = i0
      · subst hi; simp [x', hx0]
      · simp [x', hi]
    have h := hdiff x' hx'0
    rw [hback] at h
    simp only [Bool.not_true]
    change decide (Odd (Finset.univ.filter (fun i : Fin m => x' i = true ∧ y i = true)).card) = _
    rw [h]
    by_cases hodd : Odd (Finset.univ.filter (fun i : Fin m => x' i = true ∧ y i = true)).card
    · have hne : ¬ Odd ((Finset.univ.filter (fun i : Fin m => x' i = true ∧ y i = true)).card + 1) := by
        rcases hodd with ⟨k, hk⟩; rintro ⟨k', hk'⟩; omega
      simp [hodd, hne]
    · have hye : Odd ((Finset.univ.filter (fun i : Fin m => x' i = true ∧ y i = true)).card + 1) := by
        rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      simp [hodd, hye]

theorem sum_hadM_eq {m : ℕ} (y : Fin m → Bool) :
    (∑ x : Fin m → Bool, hadM x y) = if y = fun _ => false then (2 ^ m : ℝ) else 0 := by
  by_cases hy0 : y = fun _ => false
  · subst hy0
    rw [if_pos rfl]
    have hall : ∀ x : Fin m → Bool, hadM x (fun _ => false) = 1 := by
      intro x; unfold hadM ipBool; simp
    simp [hall]
  · rw [if_neg hy0]
    have hex : ∃ i0 : Fin m, y i0 = true := by
      by_contra hall; push_neg at hall
      apply hy0; ext i; exact Bool.eq_false_iff.mpr (hall i)
    rcases hex with ⟨i0, hi0⟩
    let flip : (Fin m → Bool) → (Fin m → Bool) := fun x => Function.update x i0 (!x i0)
    have hinv : ∀ x, flip (flip x) = x := by
      intro x; ext i; by_cases hi : i = i0
      · subst hi; simp [flip]
      · simp [flip, hi]
    have hneg : ∀ x, hadM (flip x) y = - hadM x y := by
      intro x; unfold hadM; rw [ipBool_flip x y i0 hi0]
      cases ipBool x y <;> norm_num
    have hsum_eq : (∑ x : Fin m → Bool, hadM (flip x) y) = ∑ x : Fin m → Bool, hadM x y := by
      refine Fintype.sum_equiv (Equiv.ofBijective flip ⟨?_, ?_⟩) _ _ (fun _ => rfl)
      · intro a b h; have := congrArg flip h; rwa [hinv, hinv] at this
      · intro b; exact ⟨flip b, hinv b⟩
    have hsum_neg : (∑ x : Fin m → Bool, hadM (flip x) y) = - ∑ x : Fin m → Bool, hadM x y := by
      simp [hneg, Finset.sum_neg_distrib]
    linarith

theorem sum_hadM_mul {m : ℕ} (y1 y2 : Fin m → Bool) :
    (∑ x : Fin m → Bool, hadM x y1 * hadM x y2) = if y1 = y2 then (2 ^ m : ℝ) else 0 := by
  simp_rw [hadM_mul]
  rw [sum_hadM_eq]
  have hiff : (fun i => xor (y1 i) (y2 i)) = (fun _ => false) ↔ y1 = y2 := by
    constructor
    · intro h; ext i
      have hi := congrFun h i
      cases h1 : y1 i <;> cases h2 : y2 i <;> simp [h1, h2] at hi ⊢
    · intro h; subst h; ext i; simp
  by_cases heq : y1 = y2
  · rw [if_pos (hiff.mpr heq), if_pos heq]
  · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]

theorem sum_hadM_all {m : ℕ} :
    (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y) = (2 ^ m : ℝ) := by
  rw [Finset.sum_comm]
  simp_rw [sum_hadM_eq]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin m => false)]
  simp

theorem finset_sq_sum_le_card_mul_sum_sq {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    by_cases ht0 : t.card = 0
    · have hemp : t = ∅ := Finset.card_eq_zero.mp ht0
      subst hemp; simp
    · have ht_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
      set S := ∑ x ∈ t, f x
      set Q := ∑ x ∈ t, (f x) ^ 2
      have hdiff : (0 : ℝ) ≤ (t.card : ℝ) * Q - S ^ 2 := by linarith
      have hmul : (t.card : ℝ) * (f a + S) ^ 2 ≤ (t.card : ℝ) * (((t.card : ℝ) + 1) * (f a ^ 2 + Q)) := by
        have h1 : (0 : ℝ) ≤ ((t.card : ℝ) * f a - S) ^ 2 := sq_nonneg _
        have h2 : (0 : ℝ) ≤ ((t.card : ℝ) + 1) * ((t.card : ℝ) * Q - S ^ 2) := mul_nonneg (by linarith) hdiff
        linarith
      exact le_of_mul_le_mul_left hmul ht_pos

theorem lindsey_rect {m : ℕ} (A B : Finset (Fin m → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, hadM x y) ^ 2 ≤ (A.card : ℝ) * (B.card : ℝ) * (2 ^ m : ℝ) := by
  have hcs := finset_sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => ∑ y ∈ B, hadM x y)
  have hle_all : (∑ x ∈ A, (∑ y ∈ B, hadM x y) ^ 2) ≤ ∑ x : Fin m → Bool, (∑ y ∈ B, hadM x y) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hexpand : (∑ x : Fin m → Bool, (∑ y ∈ B, hadM x y) ^ 2) = (B.card : ℝ) * (2 ^ m : ℝ) := by
    calc (∑ x : Fin m → Bool, (∑ y ∈ B, hadM x y) ^ 2)
        = ∑ x : Fin m → Bool, ∑ y1 ∈ B, ∑ y2 ∈ B, hadM x y1 * hadM x y2 := by
          apply Finset.sum_congr rfl; intro x _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y1 _; rw [Finset.mul_sum]
      _ = ∑ y1 ∈ B, ∑ y2 ∈ B, ∑ x : Fin m → Bool, hadM x y1 * hadM x y2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y1 _; rw [Finset.sum_comm]
      _ = ∑ y1 ∈ B, ∑ y2 ∈ B, (if y1 = y2 then (2 ^ m : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro y1 _; apply Finset.sum_congr rfl; intro y2 _
          exact sum_hadM_mul y1 y2
      _ = ∑ y1 ∈ B, (2 ^ m : ℝ) := by
          apply Finset.sum_congr rfl; intro y1 hy1
          rw [Finset.sum_ite_eq B y1, if_pos hy1]
      _ = (B.card : ℝ) * (2 ^ m : ℝ) := by simp
  have hA : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem wires_len_foldl (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g t ih => rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

theorem wires_getD_lt_foldl (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false =
      x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g t ih =>
    simp only [List.foldl_cons]
    have hi' : i < (x ++ [g.op.eval (g.inputs.map fun k => x.getD k false)]).length := by simp; omega
    rw [ih _ hi']
    simp [List.getD, List.getElem?_append_left hi]

theorem wires_getD_gate (C : Circuit) (x : List Bool) (j : ℕ) (g : Gate)
    (hj : C.gates[j]? = some g) :
    (C.wires x).getD (x.length + j) false =
      let prev := (C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
      g.op.eval (g.inputs.map fun k => prev.getD k false) := by
  have hjlt : j < C.gates.length := by
    by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj
  have hsplit : C.gates = C.gates.take j ++ g :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have hdrop : C.gates.drop j = g :: C.gates.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hjlt]
      have hg : C.gates[j] = g := by
        rw [List.getElem?_eq_getElem hjlt] at hj; exact Option.some.inj hj
      rw [hg]
    rw [← hdrop, h1]
  unfold Circuit.wires
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  set prev := (C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
  have hplen : prev.length = x.length + j := by
    rw [wires_len_foldl, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
  have hilt : x.length + j < (prev ++ [g.op.eval (g.inputs.map fun k => prev.getD k false)]).length := by
    simp [hplen]
  rw [wires_getD_lt_foldl _ _ _ hilt]
  simp [List.getD, hplen]

def gateOpCountEval (op : GateOp) (len cnt : ℕ) : Bool :=
  match op with
  | GateOp.and => decide (cnt = len)
  | GateOp.or => decide (1 ≤ cnt)
  | GateOp.mod d => decide (cnt % d = 0)
  | GateOp.maj => decide (len ≤ 2 * cnt)
  | GateOp.not => false

theorem gateOp_eval_eq_of_count (op : GateOp) (hop : op ≠ GateOp.not) (l : List Bool) :
    op.eval l = gateOpCountEval op l.length (l.count true) := by
  cases op with
  | not => exact absurd rfl hop
  | mod d => rfl
  | maj => rfl
  | and =>
    simp only [GateOp.eval, gateOpCountEval]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, id_eq, decide_eq_true_eq]
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
      have hle := List.count_le_length (a := true) (l := t)
      cases a
      · rw [List.count_cons_of_ne (by decide)]; simp only [Bool.false_eq_true, false_and, false_iff]; omega
      · rw [List.count_cons_self]; simp only [true_and, Nat.add_right_cancel_iff]; exact ih
  | or =>
    simp only [GateOp.eval, gateOpCountEval]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, id_eq, decide_eq_true_eq]
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.mem_cons, exists_eq_or_imp]
      cases a
      · rw [List.count_cons_of_ne (by decide)]; simp [ih]
      · rw [List.count_cons_self]; simp

theorem disc_sq_of_rect_decomp {m K : ℕ} (w : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (A B : ℕ → Finset (Fin m → Bool))
    (hpart : ∀ x : Fin m → Bool, ∃ t < K, x ∈ A t)
    (hdisj : ∀ t1 < K, ∀ t2 < K, t1 ≠ t2 → Disjoint (A t1) (A t2))
    (hw : ∀ t < K, ∀ x ∈ A t, ∀ y : Fin m → Bool, w x y = true ↔ y ∈ B t) :
    (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0)) ^ 2 ≤
      (K : ℝ) * (8 ^ m : ℝ) := by
  have hsum_card : (∑ t ∈ Finset.range K, (A t).card) = 2 ^ m := by
    have hunion : (Finset.range K).biUnion A = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
      exact hpart x
    rw [← Finset.card_biUnion (fun t1 ht1 t2 ht2 hne => hdisj t1 (Finset.mem_range.mp ht1) t2 (Finset.mem_range.mp ht2) hne),
        hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hrew : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0)) =
      ∑ t ∈ Finset.range K, ∑ x ∈ A t, ∑ y ∈ B t, hadM x y := by
    have hunion : (Finset.range K).biUnion A = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
      exact hpart x
    have houter : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0)) =
        ∑ x ∈ (Finset.range K).biUnion A, ∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0) := by
      rw [hunion]
    rw [houter, Finset.sum_biUnion (fun t1 ht1 t2 ht2 hne => hdisj t1 (Finset.mem_range.mp ht1) t2 (Finset.mem_range.mp ht2) hne)]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro x hx
    have hinner : (∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0)) =
        ∑ y : Fin m → Bool, if y ∈ B t then hadM x y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ B t
      · rw [if_pos hy, if_pos ((hw t (Finset.mem_range.mp ht) x hx y).mpr hy), mul_one]
      · rw [if_neg hy, if_neg (fun h => hy ((hw t (Finset.mem_range.mp ht) x hx y).mp h)), mul_zero]
    rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrew]
  have hcs := finset_sq_sum_le_card_mul_sum_sq (s := Finset.range K)
    (f := fun t => ∑ x ∈ A t, ∑ y ∈ B t, hadM x y)
  rw [Finset.card_range] at hcs
  have hbound : (∑ t ∈ Finset.range K, (∑ x ∈ A t, ∑ y ∈ B t, hadM x y) ^ 2) ≤ (8 ^ m : ℝ) := by
    calc (∑ t ∈ Finset.range K, (∑ x ∈ A t, ∑ y ∈ B t, hadM x y) ^ 2)
        ≤ ∑ t ∈ Finset.range K, (A t).card * (B t).card * (2 ^ m : ℝ) :=
          Finset.sum_le_sum (fun t _ => lindsey_rect (A t) (B t))
      _ ≤ ∑ t ∈ Finset.range K, (A t).card * (2 ^ m : ℝ) * (2 ^ m : ℝ) := by
          apply Finset.sum_le_sum; intro t _
          have hB : ((B t).card : ℝ) ≤ (2 ^ m : ℝ) := by
            have h1 : (B t).card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
            have h2 : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
            exact_mod_cast (h2 ▸ h1)
          gcongr
      _ = (∑ t ∈ Finset.range K, ((A t).card : ℝ)) * (2 ^ m : ℝ) * (2 ^ m : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = (2 ^ m : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ) := by
          have hc : (∑ t ∈ Finset.range K, ((A t).card : ℝ)) = (2 ^ m : ℝ) := by exact_mod_cast hsum_card
          rw [hc]
      _ = (8 ^ m : ℝ) := by
          have : (8 : ℝ) = 2 * 2 * 2 := by norm_num
          rw [this, mul_pow, mul_pow]
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem disc_sq_of_single_side {m : ℕ} (w : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (hside : (∀ x x' y, w x y = w x' y) ∨ (∀ x y y', w x y = w x y')) :
    (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0)) ^ 2 ≤
      (8 ^ m : ℝ) := by
  rcases hside with hy_only | hx_only
  · let A : ℕ → Finset (Fin m → Bool) := fun _ => Finset.univ
    let B : ℕ → Finset (Fin m → Bool) := fun _ => Finset.univ.filter (fun y => w (fun _ => false) y = true)
    have h := disc_sq_of_rect_decomp (K := 1) w A B
      (fun x => ⟨0, by omega, Finset.mem_univ x⟩)
      (fun t1 ht1 t2 ht2 hne => by omega)
      (fun t ht x _ y => by simp [B, hy_only x (fun _ => false) y])
    simpa using h
  · let A0 := Finset.univ.filter (fun x => w x (fun _ => false) = true)
    let B0 : Finset (Fin m → Bool) := Finset.univ
    have hrew : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0)) =
        ∑ x ∈ A0, ∑ y ∈ B0, hadM x y := by
      have h1 : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if w x y = true then (1 : ℝ) else 0)) =
          ∑ x : Fin m → Bool, if x ∈ A0 then ∑ y : Fin m → Bool, hadM x y else 0 := by
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : x ∈ A0
        · rw [if_pos hx]
          have hwt : ∀ y, w x y = true := fun y => by
            rw [hx_only x y (fun _ => false)]; exact (Finset.mem_filter.mp hx).2
          apply Finset.sum_congr rfl; intro y _; rw [if_pos (hwt y), mul_one]
        · rw [if_neg hx]
          have hwf : ∀ y, w x y ≠ true := fun y h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_only x (fun _ => false) y]; exact h⟩)
          apply Finset.sum_eq_zero; intro y _; rw [if_neg (hwf y), mul_zero]
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hrew]
    have hl := lindsey_rect A0 B0
    have hA : (A0.card : ℝ) ≤ (2 ^ m : ℝ) := by
      have h1 : A0.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
      exact_mod_cast (h2 ▸ h1)
    have hB : (B0.card : ℝ) = (2 ^ m : ℝ) := by simp [B0]
    have h2 : (0 : ℝ) ≤ (2 ^ m : ℝ) := by positivity
    have h8 : (2 ^ m : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ) = (8 ^ m : ℝ) := by
      have : (8 : ℝ) = 2 * 2 * 2 := by norm_num
      rw [this, mul_pow, mul_pow]
    rw [hB] at hl
    have hmul : (A0.card : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ) ≤ (2 ^ m : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ) := by
      have h22 : (0 : ℝ) ≤ (2 ^ m : ℝ) * (2 ^ m : ℝ) := by positivity
      calc (A0.card : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ)
          = (A0.card : ℝ) * ((2 ^ m : ℝ) * (2 ^ m : ℝ)) := by ring
        _ ≤ (2 ^ m : ℝ) * ((2 ^ m : ℝ) * (2 ^ m : ℝ)) := mul_le_mul_of_nonneg_right hA h22
        _ = (2 ^ m : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ) := by ring
    linarith

theorem disc_bound_of_encoding {m N F W : ℕ} (C : Circuit)
    (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hm : 1 ≤ m)
    (hlen : ∀ x y, (e x y).length = N)
    (hpart : ∀ p, (∀ x x' y, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y', (e x y).getD p false = (e x y').getD p false))
    (hstruct : ∀ j g, C.gates[j]? = some g →
      (N + j = C.output → g.op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp) ∧ g.inputs.length ≤ F) ∧
      (N + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < N ∨ N + j ≤ i ∨
        ∃ h : Gate, C.gates[i - N]? = some h ∧ h.op = GateOp.not ∧ ∀ i' ∈ h.inputs, i' < N))
    (hdec : ∀ x y, C.eval (e x y) = ipBool x y) :
    2 ^ m ≤ 8 * F ^ 2 * (W + 2) := by
  have hip_not_single : ∀ w : (Fin m → Bool) → (Fin m → Bool) → Bool,
      (∀ x y, w x y = ipBool x y) →
      ¬ ((∀ x x' y, w x y = w x' y) ∨ (∀ x y y', w x y = w x y')) := by
    intro w hw hsingle
    let i0 : Fin m := ⟨0, by omega⟩
    let z : Fin m → Bool := fun _ => false
    let u : Fin m → Bool := fun i => decide (i = i0)
    have hz : ipBool z u = false := by unfold ipBool; simp [z]
    have hz2 : ipBool u z = false := by unfold ipBool; simp [z]
    have hu : ipBool u u = true := by
      unfold ipBool
      have hset : Finset.univ.filter (fun i : Fin m => u i = true ∧ u i = true) = {i0} := by
        ext i; simp [u]
      rw [hset, Finset.card_singleton]; decide
    rcases hsingle with hy | hx
    · have h1 := hy z u u
      rw [hw, hw, hz, hu] at h1; exact absurd h1 (by decide)
    · have h1 := hx u z u
      rw [hw, hw, hz2, hu] at h1; exact absurd h1 (by decide)
  have hout_ge : N ≤ C.output := by
    by_contra hlt; push_neg at hlt
    apply hip_not_single (fun x y => (e x y).getD C.output false)
    · intro x y
      rw [← hdec x y]; unfold Circuit.eval Circuit.wires
      exact (wires_getD_lt_foldl C.gates (e x y) C.output (by rw [hlen]; exact hlt)).symm
    · exact hpart C.output
  have hout_lt : C.output < N + C.gates.length := by
    by_contra hge; push_neg at hge
    apply hip_not_single (fun _ _ => false)
    · intro x y
      rw [← hdec x y]; unfold Circuit.eval Circuit.wires
      have hwl : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (e x y)).length = N + C.gates.length := by
        rw [wires_len_foldl, hlen]
      have hge' : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (e x y)).length ≤ C.output := by rw [hwl]; exact hge
      rw [List.getD, List.getElem?_eq_none hge']; rfl
    · left; intros; rfl
  let j_out := C.output - N
  have hj_out_lt : j_out < C.gates.length := by omega
  have hj_out_eq : N + j_out = C.output := by omega
  let g_out := C.gates[j_out]
  have hg_out_some : C.gates[j_out]? = some g_out := List.getElem?_eq_getElem hj_out_lt
  have hg_out_op : g_out.op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp) := (hstruct j_out g_out hg_out_some).1 hj_out_eq |>.1
  have hg_out_len : g_out.inputs.length ≤ F := (hstruct j_out g_out hg_out_some).1 hj_out_eq |>.2
  let L := g_out.inputs.length
  let prevW : (Fin m → Bool) → (Fin m → Bool) → List Bool := fun x y =>
    (C.gates.take j_out).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (e x y)
  have hev_out : ∀ x y, C.eval (e x y) = g_out.op.eval (g_out.inputs.map fun i => (prevW x y).getD i false) := by
    intro x y
    unfold Circuit.eval
    rw [← hj_out_eq, ← hlen x y]
    exact wires_getD_gate C (e x y) j_out g_out hg_out_some
  have hLpos : 1 ≤ L := by
    by_contra h0
    have hnil : g_out.inputs = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply hip_not_single (fun _ _ => g_out.op.eval [])
    · intro x y; rw [← hdec x y, hev_out x y, hnil]; rfl
    · left; intros; rfl
  have hwire_disc : ∀ i : ℕ,
      (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if (prevW x y).getD i false = true then (1 : ℝ) else 0)) ^ 2 ≤
        ((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ) := by
    intro i
    have hplen : ∀ x y, (prevW x y).length = N + j_out := fun x y => by
      dsimp [prevW]; rw [wires_len_foldl, hlen, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_out_lt)]
    by_cases hi_ge : N + j_out ≤ i
    · have hz : ∀ x y, (prevW x y).getD i false = false := fun x y => by
        have hge' : (prevW x y).length ≤ i := by rw [hplen]; exact hi_ge
        rw [List.getD, List.getElem?_eq_none hge']; rfl
      have h0 : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if (prevW x y).getD i false = true then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by rw [hz x y]; simp
      rw [h0]; rw [zero_pow (by norm_num)]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    · push_neg at hi_ge
      by_cases hi_lt : i < N
      · have heq : ∀ x y, (prevW x y).getD i false = (e x y).getD i false := fun x y => by
          dsimp [prevW]; exact wires_getD_lt_foldl _ (e x y) i (by rw [hlen]; exact hi_lt)
        have h1 := disc_sq_of_single_side (fun x y => (e x y).getD i false) (hpart i)
        simp_rw [heq]
        have h8 : (0 : ℝ) ≤ (8 ^ m : ℝ) := by positivity
        have hW : (1 : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ W + 1 by omega)
        nlinarith
      · push_neg at hi_lt
        let j := i - N
        have hj_lt : j < j_out := by omega
        have hj_lt_len : j < C.gates.length := by omega
        let gj := C.gates[j]
        have hgj_some : C.gates[j]? = some gj := List.getElem?_eq_getElem hj_lt_len
        have hgj_spec := (hstruct j gj hgj_some).2 (by omega)
        have hgj_len : gj.inputs.length ≤ W := hgj_spec.1
        have hgj_in := hgj_spec.2
        let prevJ : (Fin m → Bool) → (Fin m → Bool) → List Bool := fun x y =>
          ((C.gates.take j_out).take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) (e x y)
        have hwire_gj : ∀ x y, (prevW x y).getD i false = gj.op.eval (gj.inputs.map fun k => (prevJ x y).getD k false) := by
          intro x y
          let Cpref : Circuit := { gates := C.gates.take j_out, output := 0 }
          have hgj_take : Cpref.gates[j]? = some gj := by
            dsimp [Cpref, gj]; rw [List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj_lt_len]
          have hst := wires_getD_gate Cpref (e x y) j gj hgj_take
          dsimp only [Cpref] at hst
          have hi_eq : i = (e x y).length + j := by rw [hlen]; omega
          rw [hi_eq]; exact hst
        have hsingle_in : ∀ k ∈ gj.inputs,
            (∀ x x' y, (prevJ x y).getD k false = (prevJ x' y).getD k false) ∨
            (∀ x y y', (prevJ x y).getD k false = (prevJ x y').getD k false) := by
          intro k hk
          have hpj_len : ∀ x y, (prevJ x y).length = N + j := fun x y => by
            dsimp [prevJ]; rw [wires_len_foldl, hlen, List.length_take, List.length_take]
            have : min j (min j_out C.gates.length) = j := by omega
            exact congrArg (N + ·) this
          rcases hgj_in k hk with hkN | hkge | ⟨h, hh_some, hh_op, hh_in⟩
          · have heq : ∀ x y, (prevJ x y).getD k false = (e x y).getD k false := fun x y => by
              dsimp [prevJ]; exact wires_getD_lt_foldl _ (e x y) k (by rw [hlen]; exact hkN)
            simp_rw [heq]; exact hpart k
          · have hz : ∀ x y, (prevJ x y).getD k false = false := fun x y => by
              have hge' : (prevJ x y).length ≤ k := by rw [hpj_len]; exact hkge
              rw [List.getD, List.getElem?_eq_none hge']; rfl
            left; intro x x' y; rw [hz, hz]
          · by_cases hkge2 : N + j ≤ k
            · have hz : ∀ x y, (prevJ x y).getD k false = false := fun x y => by
                have hge' : (prevJ x y).length ≤ k := by rw [hpj_len]; exact hkge2
                rw [List.getD, List.getElem?_eq_none hge']; rfl
              left; intro x x' y; rw [hz, hz]
            · by_cases hkN2 : k < N
              · have heq : ∀ x y, (prevJ x y).getD k false = (e x y).getD k false := fun x y => by
                  dsimp [prevJ]; exact wires_getD_lt_foldl _ (e x y) k (by rw [hlen]; exact hkN2)
                simp_rw [heq]; exact hpart k
              · let jh := k - N
                have hjh_lt : jh < j := by omega
                let Cpref2 : Circuit := { gates := (C.gates.take j_out).take j, output := 0 }
                have hh_take : Cpref2.gates[jh]? = some h := by
                  dsimp [Cpref2]
                  rw [List.getElem?_take_of_lt hjh_lt, List.getElem?_take_of_lt (lt_trans hjh_lt hj_lt)]
                  exact hh_some
                have hst2 : ∀ x y, (prevJ x y).getD k false =
                    !(match h.inputs with | [] => false | k' :: _ => (e x y).getD k' false) := by
                  intro x y
                  have hk_eq : k = (e x y).length + jh := by rw [hlen]; omega
                  rw [hk_eq]
                  have h1 := wires_getD_gate Cpref2 (e x y) jh h hh_take
                  dsimp only [Cpref2] at h1
                  change (Cpref2.wires (e x y)).getD ((e x y).length + jh) false = _
                  rw [h1, hh_op]
                  cases hhi : h.inputs with
                  | nil => rfl
                  | cons k' rest =>
                    simp only [GateOp.eval, List.map_cons, List.headD_cons]
                    have hk'N : k' < N := hh_in k' (by rw [hhi]; exact List.mem_cons_self ..)
                    have hw := wires_getD_lt_foldl (((C.gates.take j_out).take j).take jh) (e x y) k' (by rw [hlen]; exact hk'N)
                    congr 1
                simp_rw [hst2]
                cases hhi : h.inputs with
                | nil => left; intros; rfl
                | cons k' rest =>
                  rcases hpart k' with hy | hx
                  · left; intro x x' y; simp only; rw [hy x x' y]
                  · right; intro x y y'; simp only; rw [hx x y y']
        by_cases hnot : gj.op = GateOp.not
        · have hsingle_gj : (∀ x x' y, (prevW x y).getD i false = (prevW x' y).getD i false) ∨
              (∀ x y y', (prevW x y).getD i false = (prevW x y').getD i false) := by
            simp_rw [hwire_gj, hnot]
            cases hgi : gj.inputs with
            | nil => left; intros; rfl
            | cons k0 rest =>
              have hk0 := hsingle_in k0 (by rw [hgi]; exact List.mem_cons_self ..)
              rcases hk0 with hy | hx
              · left; intro x x' y; simp only [hgi, List.map_cons, GateOp.eval, List.headD_cons, hy x x' y]
              · right; intro x y y'; simp only [hgi, List.map_cons, GateOp.eval, List.headD_cons, hx x y y']
          have h1 := disc_sq_of_single_side (fun x y => (prevW x y).getD i false) hsingle_gj
          have h8 : (0 : ℝ) ≤ (8 ^ m : ℝ) := by positivity
          have hW : (1 : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ W + 1 by omega)
          nlinarith
        · classical
          let isYOnly : ℕ → Bool := fun k => decide (∀ x x' y, (prevJ x y).getD k false = (prevJ x' y).getD k false)
          let cX : (Fin m → Bool) → ℕ := fun x =>
            (gj.inputs.filter (fun k => !isYOnly k) |>.map fun k => (prevJ x (fun _ => false)).getD k false).count true
          let cY : (Fin m → Bool) → ℕ := fun y =>
            (gj.inputs.filter isYOnly |>.map fun k => (prevJ (fun _ => false) y).getD k false).count true
          have hcount_split : ∀ x y,
              (gj.inputs.map fun k => (prevJ x y).getD k false).count true = cX x + cY y := by
            intro x y
            dsimp only [cX, cY]
            have hgen : ∀ (ks : List ℕ), (∀ k ∈ ks, (∀ x x' y, (prevJ x y).getD k false = (prevJ x' y).getD k false) ∨
                (∀ x y y', (prevJ x y).getD k false = (prevJ x y').getD k false)) →
                (ks.map fun k => (prevJ x y).getD k false).count true =
                ((ks.filter fun k => !isYOnly k).map fun k => (prevJ x (fun _ => false)).getD k false).count true +
                ((ks.filter isYOnly).map fun k => (prevJ (fun _ => false) y).getD k false).count true := by
              intro ks hks
              induction ks with
              | nil => simp
              | cons k t ih =>
                have hk := hks k (List.mem_cons_self ..)
                have iht := ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
                simp only [List.map_cons, List.count_cons, List.filter_cons]
                by_cases hy : isYOnly k = true
                · have hy' : ∀ x x' y, (prevJ x y).getD k false = (prevJ x' y).getD k false := by
                    simpa [isYOnly] using hy
                  simp only [hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.count_cons]
                  rw [hy' x (fun _ => false) y]; omega
                · have hny : isYOnly k = false := Bool.eq_false_iff.mpr hy
                  have hx' : ∀ x y y', (prevJ x y).getD k false = (prevJ x y').getD k false := by
                    rcases hk with h1 | h2
                    · exact absurd (by simpa [isYOnly] using h1) hy
                    · exact h2
                  simp only [hny, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.count_cons]
                  rw [hx' x y (fun _ => false)]; omega
            exact hgen gj.inputs hsingle_in
          have hcX_le : ∀ x, cX x < W + 1 := by
            intro x
            have h1 : cX x ≤ ((gj.inputs.filter fun k => !isYOnly k).map fun k => (prevJ x (fun _ => false)).getD k false).length :=
              List.count_le_length
            rw [List.length_map] at h1
            have h2 := List.length_filter_le (fun k => !isYOnly k) gj.inputs
            omega
          let evalCnt : ℕ → Bool := fun cnt => gateOpCountEval gj.op gj.inputs.length cnt
          have hev_cnt : ∀ x y, (prevW x y).getD i false = evalCnt (cX x + cY y) := by
            intro x y
            rw [hwire_gj x y, gateOp_eval_eq_of_count gj.op hnot, hcount_split x y, List.length_map]
          let A : ℕ → Finset (Fin m → Bool) := fun t => Finset.univ.filter (fun x => cX x = t)
          let B : ℕ → Finset (Fin m → Bool) := fun t => Finset.univ.filter (fun y => evalCnt (t + cY y) = true)
          exact disc_sq_of_rect_decomp (K := W + 1) (fun x y => (prevW x y).getD i false) A B
            (fun x => ⟨cX x, hcX_le x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
            (fun t1 _ t2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
            (fun t _ x hx y => by
              have hxt : cX x = t := (Finset.mem_filter.mp hx).2
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hev_cnt x y, hxt])
  let T : ℕ :=
    match g_out.op with
    | GateOp.and => L
    | GateOp.or => 1
    | GateOp.maj => (L + 1) / 2
    | _ => 0
  have hT_le : T ≤ F := by
    rcases hg_out_op with hop | hop | hop <;> dsimp only [T] <;> rw [hop] <;> dsimp <;> omega
  let wSum : (Fin m → Bool) → (Fin m → Bool) → ℕ := fun x y =>
    (g_out.inputs.map fun i => (prevW x y).getD i false).count true
  have hthresh : ∀ x y, ipBool x y = true ↔ T ≤ wSum x y := by
    intro x y
    rw [← hdec x y, hev_out x y]
    have hnot : g_out.op ≠ GateOp.not := by
      rcases hg_out_op with hop | hop | hop <;> (rw [hop]; intro h; cases h)
    rw [gateOp_eval_eq_of_count g_out.op hnot]
    have hleL : wSum x y ≤ L := by
      simpa [wSum, L] using List.count_le_length (a := true) (l := g_out.inputs.map fun i => (prevW x y).getD i false)
    rcases hg_out_op with hop | hop | hop
    · dsimp only [T, wSum, L] at hleL ⊢; rw [hop]; simp only [gateOpCountEval, List.length_map, decide_eq_true_eq]; omega
    · dsimp only [T, wSum]; rw [hop]; simp only [gateOpCountEval, decide_eq_true_eq]
    · dsimp only [T, wSum, L] at hleL ⊢; rw [hop]; simp only [gateOpCountEval, List.length_map, decide_eq_true_eq]; omega
  have hpt : ∀ x y : Fin m → Bool,
      (1 / 2 : ℝ) ≤ (-hadM x y) * ((wSum x y : ℝ) - ((T : ℝ) - 1 / 2)) := by
    intro x y
    by_cases hip : ipBool x y = true
    · have hge : T ≤ wSum x y := (hthresh x y).mp hip
      have hgeR : (T : ℝ) ≤ (wSum x y : ℝ) := by exact_mod_cast hge
      have hM : hadM x y = -1 := by simp [hadM, hip]
      rw [hM]; linarith
    · have hlt : wSum x y < T := by
        have hnot := mt (hthresh x y).mpr hip; omega
      have hleR : (wSum x y : ℝ) ≤ (T : ℝ) - 1 := by
        have : wSum x y + 1 ≤ T := by omega
        have : (wSum x y : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast this
        linarith
      have hM : hadM x y = 1 := by simp [hadM, hip]
      rw [hM]; linarith
  have hsum_ge : (4 ^ m : ℝ) / 2 ≤
      ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, (-hadM x y) * ((wSum x y : ℝ) - ((T : ℝ) - 1 / 2)) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Bool))) fun x _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Bool))) fun y _ => hpt x y
    have h4 : (∑ _x : Fin m → Bool, ∑ _y : Fin m → Bool, (1 / 2 : ℝ)) = (4 ^ m : ℝ) / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have : (4 : ℝ) = 2 * 2 := by norm_num
      rw [this, mul_pow]; ring
    linarith
  have hwSum_cast : ∀ x y, (wSum x y : ℝ) =
      (g_out.inputs.map fun i => if (prevW x y).getD i false = true then (1 : ℝ) else 0).sum := by
    intro x y; unfold wSum
    suffices ∀ (ls : List Bool), ((ls.count true : ℕ) : ℝ) = (ls.map fun b => if b = true then (1 : ℝ) else 0).sum by
      simpa [List.map_map, Function.comp_def] using this (g_out.inputs.map fun i => (prevW x y).getD i false)
    intro ls
    induction ls with
    | nil => simp
    | cons b t ih =>
      rw [List.count_cons, List.map_cons, List.sum_cons]
      cases b
      · simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, zero_add]; exact ih
      · simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]; rw [ih, add_comm]
  let D : ℕ → ℝ := fun i =>
    ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (if (prevW x y).getD i false = true then (1 : ℝ) else 0)
  have hrhs_eq : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, (-hadM x y) * ((wSum x y : ℝ) - ((T : ℝ) - 1 / 2))) =
      ((T : ℝ) - 1 / 2) * (2 ^ m : ℝ) - (g_out.inputs.map D).sum := by
    have hsplit : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, (-hadM x y) * ((wSum x y : ℝ) - ((T : ℝ) - 1 / 2))) =
        ((T : ℝ) - 1 / 2) * (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y) -
        ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, hadM x y * (wSum x y : ℝ) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hsplit, sum_hadM_all]
    congr 1
    simp_rw [hwSum_cast]
    clear hsum_ge hpt hsplit
    induction g_out.inputs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih, D]
  rw [hrhs_eq] at hsum_ge
  let A : ℝ := (F : ℝ) * (2 ^ m : ℝ)
  let B : ℝ := (g_out.inputs.map fun i => |D i|).sum
  have hT_bound : ((T : ℝ) - 1 / 2) * (2 ^ m : ℝ) ≤ A := by
    have hTF : (T : ℝ) ≤ (F : ℝ) := by exact_mod_cast hT_le
    have h2 : (0 : ℝ) ≤ (2 ^ m : ℝ) := by positivity
    dsimp [A]; nlinarith
  have hneg_sum_le : -(g_out.inputs.map D).sum ≤ B := by
    dsimp [B]
    clear hsum_ge hrhs_eq hT_bound
    induction g_out.inputs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have := neg_le_abs (D a)
      linarith
  have h4m_le : (4 ^ m : ℝ) ≤ 2 * (A + B) := by linarith
  have hB_sq : B ^ 2 ≤ (F : ℝ) ^ 2 * ((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ) := by
    have hlist_cs : ∀ (l : List ℕ) (f : ℕ → ℝ),
        (l.map f).sum ^ 2 ≤ (l.length : ℝ) * (l.map fun i => (f i) ^ 2).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        by_cases ht0 : t.length = 0
        · have hemp : t = [] := List.eq_nil_of_length_eq_zero ht0
          subst hemp; simp
        · have ht_pos : (0 : ℝ) < (t.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
          set S := (t.map f).sum
          set Q := (t.map fun i => (f i) ^ 2).sum
          have hdiff : (0 : ℝ) ≤ (t.length : ℝ) * Q - S ^ 2 := by linarith
          have hmul : (t.length : ℝ) * (f a + S) ^ 2 ≤ (t.length : ℝ) * (((t.length : ℝ) + 1) * (f a ^ 2 + Q)) := by
            have h1 : (0 : ℝ) ≤ ((t.length : ℝ) * f a - S) ^ 2 := sq_nonneg _
            have h2 : (0 : ℝ) ≤ ((t.length : ℝ) + 1) * ((t.length : ℝ) * Q - S ^ 2) := mul_nonneg (by linarith) hdiff
            linarith
          exact le_of_mul_le_mul_left hmul ht_pos
    have h1 := hlist_cs g_out.inputs (fun i => |D i|)
    have h2 : (g_out.inputs.map fun i => (|D i|) ^ 2).sum ≤ (g_out.inputs.length : ℝ) * (((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ)) := by
      have hgen : ∀ (l : List ℕ) (M : ℝ), (∀ i ∈ l, (|D i|) ^ 2 ≤ M) → (l.map fun i => (|D i|) ^ 2).sum ≤ (l.length : ℝ) * M := by
        intro l M hM
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have ha := hM a (List.mem_cons_self ..)
          have ht := ih (fun i hi => hM i (List.mem_cons_of_mem _ hi))
          linarith
      apply hgen g_out.inputs (((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ))
      intro i _; rw [sq_abs]; exact hwire_disc i
    have hLF : (g_out.inputs.length : ℝ) ≤ (F : ℝ) := by exact_mod_cast hg_out_len
    have hLnn : (0 : ℝ) ≤ (g_out.inputs.length : ℝ) := Nat.cast_nonneg _
    have hFnn : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg _
    have hW8 : (0 : ℝ) ≤ ((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ) := by positivity
    have h3 : (g_out.inputs.length : ℝ) * (g_out.inputs.map fun i => (|D i|) ^ 2).sum ≤
        (F : ℝ) ^ 2 * (((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ)) := by
      calc (g_out.inputs.length : ℝ) * (g_out.inputs.map fun i => (|D i|) ^ 2).sum
          ≤ (g_out.inputs.length : ℝ) * ((g_out.inputs.length : ℝ) * (((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 hLnn
        _ = (g_out.inputs.length : ℝ) ^ 2 * (((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ)) := by ring
        _ ≤ (F : ℝ) ^ 2 * (((W + 1 : ℕ) : ℝ) * (8 ^ m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hW8
    dsimp [B]; linarith
  have hW1_pos : (0 : ℝ) < ((W + 1 : ℕ) : ℝ) := by positivity
  have hA_sq : A ^ 2 = (F : ℝ) ^ 2 * (4 ^ m : ℝ) := by
    dsimp [A]; rw [mul_pow]; congr 1
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, ← pow_mul, mul_comm, pow_mul]
  have h4_le_8 : (4 ^ m : ℝ) ≤ (8 ^ m : ℝ) := by gcongr; norm_num
  have hpoly : ((W + 1 : ℕ) : ℝ) * (A + B) ^ 2 ≤
      ((W + 2 : ℕ) : ℝ) * (((W + 1 : ℕ) : ℝ) * A ^ 2 + B ^ 2) := by
    have hW2 : ((W + 2 : ℕ) : ℝ) = ((W + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hW2]
    nlinarith [sq_nonneg (((W + 1 : ℕ) : ℝ) * A - B)]
  have hAB_sq : (A + B) ^ 2 ≤ 2 * (F : ℝ) ^ 2 * ((W + 2 : ℕ) : ℝ) * (8 ^ m : ℝ) := by
    have hF2 : (0 : ℝ) ≤ (F : ℝ) ^ 2 := sq_nonneg _
    have hA_le : A ^ 2 ≤ (F : ℝ) ^ 2 * (8 ^ m : ℝ) := by rw [hA_sq]; exact mul_le_mul_of_nonneg_left h4_le_8 hF2
    have h1 : ((W + 1 : ℕ) : ℝ) * A ^ 2 + B ^ 2 ≤ ((W + 1 : ℕ) : ℝ) * (2 * (F : ℝ) ^ 2 * (8 ^ m : ℝ)) := by
      have hW1A : ((W + 1 : ℕ) : ℝ) * A ^ 2 ≤ ((W + 1 : ℕ) : ℝ) * ((F : ℝ) ^ 2 * (8 ^ m : ℝ)) :=
        mul_le_mul_of_nonneg_left hA_le (le_of_lt hW1_pos)
      linarith
    have hW2_nn : (0 : ℝ) ≤ ((W + 2 : ℕ) : ℝ) := by positivity
    have h2 : ((W + 1 : ℕ) : ℝ) * (A + B) ^ 2 ≤ ((W + 1 : ℕ) : ℝ) * (2 * (F : ℝ) ^ 2 * ((W + 2 : ℕ) : ℝ) * (8 ^ m : ℝ)) := by
      calc ((W + 1 : ℕ) : ℝ) * (A + B) ^ 2
          ≤ ((W + 2 : ℕ) : ℝ) * (((W + 1 : ℕ) : ℝ) * A ^ 2 + B ^ 2) := hpoly
        _ ≤ ((W + 2 : ℕ) : ℝ) * (((W + 1 : ℕ) : ℝ) * (2 * (F : ℝ) ^ 2 * (8 ^ m : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hW2_nn
        _ = ((W + 1 : ℕ) : ℝ) * (2 * (F : ℝ) ^ 2 * ((W + 2 : ℕ) : ℝ) * (8 ^ m : ℝ)) := by ring
    exact le_of_mul_le_mul_left h2 hW1_pos
  have h16_le : (16 ^ m : ℝ) ≤ 8 * (F : ℝ) ^ 2 * ((W + 2 : ℕ) : ℝ) * (8 ^ m : ℝ) := by
    have h4sq : (4 ^ m : ℝ) ^ 2 = (16 ^ m : ℝ) := by
      have : (16 : ℝ) = 4 ^ 2 := by norm_num
      rw [this, ← pow_mul, mul_comm, pow_mul]
    have h4nn : (0 : ℝ) ≤ (4 ^ m : ℝ) := by positivity
    nlinarith
  have h8pos : (0 : ℝ) < (8 ^ m : ℝ) := by positivity
  have h16_split : (16 ^ m : ℝ) = (2 ^ m : ℝ) * (8 ^ m : ℝ) := by
    rw [← mul_pow]; norm_num
  rw [h16_split] at h16_le
  have hreal : (2 ^ m : ℝ) ≤ 8 * (F : ℝ) ^ 2 * ((W + 2 : ℕ) : ℝ) := by nlinarith
  exact_mod_cast hreal

def encodeBits {c : ℕ} (v : Fin c → Bool) : ℕ :=
  (List.range c).foldl (fun acc t => acc + if h : t < c then (if v ⟨t, h⟩ = true then 2 ^ t else 0) else 0) 0

theorem encodeBits_lt_and_bit {c : ℕ} (v : Fin c → Bool) :
    encodeBits v < 2 ^ c ∧ ∀ (t : Fin c), ((encodeBits v / 2 ^ t.val) % 2 == 1) = v t := by
  unfold encodeBits
  suffices ∀ (k : ℕ) (hk : k ≤ c),
      let val := (List.range k).foldl (fun acc t => acc + if h : t < c then (if v ⟨t, h⟩ = true then 2 ^ t else 0) else 0) 0
      val < 2 ^ k ∧ ∀ (t : ℕ) (ht : t < k), ((val / 2 ^ t) % 2 == 1) = v ⟨t, lt_of_lt_of_le ht hk⟩ by
    have h := this c (le_refl c)
    exact ⟨h.1, fun t => h.2 t.val t.isLt⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨by simp, fun t ht => by omega⟩
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨hlt, hbit⟩
    set val := (List.range j).foldl (fun acc t => acc + if h : t < c then (if v ⟨t, h⟩ = true then 2 ^ t else 0) else 0) 0
    have hstep : (List.range (j + 1)).foldl (fun acc t => acc + if h : t < c then (if v ⟨t, h⟩ = true then 2 ^ t else 0) else 0) 0 =
        val + if v ⟨j, by omega⟩ = true then 2 ^ j else 0 := by
      rw [List.range_succ, List.foldl_append]
      simp [val, show j < c by omega]
    rw [hstep]
    constructor
    · have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
      cases v ⟨j, by omega⟩ <;> simp <;> omega
    · intro t ht
      by_cases htj : t = j
      · subst htj
        cases hvj : v ⟨t, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [Nat.div_eq_of_lt hlt]; rfl
        · simp only [↓reduceIte]
          rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt]; rfl
      · have htj' : t < j := by omega
        cases hvj : v ⟨j, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hbit t htj'
        · simp only [↓reduceIte]
          have hpow : 2 ^ j = 2 ^ t * 2 ^ (j - t) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt htj')]
          have hdiv : (val + 2 ^ j) / 2 ^ t = val / 2 ^ t + 2 ^ (j - t) := by
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
          have heven : 2 ∣ 2 ^ (j - t) := by
            have h1 : j - t = (j - t - 1) + 1 := by omega
            rw [h1, Nat.pow_succ]; exact ⟨2 ^ (j - t - 1), by omega⟩
          rcases heven with ⟨q, hq⟩
          rw [hdiv, hq]
          have hmod : (val / 2 ^ t + 2 * q) % 2 = (val / 2 ^ t) % 2 := by omega
          rw [hmod]
          exact hbit t htj'

def decodeBits (c code : ℕ) : Fin c → Bool :=
  fun t => (code / 2 ^ t.val) % 2 == 1

theorem decodeBits_encodeBits {c : ℕ} (v : Fin c → Bool) :
    decodeBits c (encodeBits v) = v := by
  ext t; exact (encodeBits_lt_and_bit v).2 t

def blockOf {b c : ℕ} (x : Fin (b * c) → Bool) (r : ℕ) : Fin c → Bool :=
  fun t => if h : r * c + t.val < b * c then x ⟨r * c + t.val, h⟩ else false

def prefixPar {b c : ℕ} (x y : Fin (b * c) → Bool) : ℕ → Bool
  | 0 => ipBool (blockOf x 0) (blockOf y 0)
  | r + 1 => xor (prefixPar x y r) (ipBool (blockOf x (r + 1)) (blockOf y (r + 1)))

theorem prefixPar_eq_ip {b c : ℕ} (hb : 1 ≤ b) (x y : Fin (b * c) → Bool) :
    prefixPar x y (b - 1) = ipBool x y := by

  have hgen : ∀ r, r ≤ b → 1 ≤ r →
      prefixPar x y (r - 1) = decide (Odd (Finset.univ.filter (fun i : Fin (b * c) => i.val < r * c ∧ x i = true ∧ y i = true)).card) := by
    intro r
    induction r with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hle _
      by_cases hk0 : k = 0
      · subst hk0
        have hbij : (Finset.univ.filter (fun t : Fin c => blockOf x 0 t = true ∧ blockOf y 0 t = true)).card =
            (Finset.univ.filter (fun i : Fin (b * c) => i.val < c ∧ x i = true ∧ y i = true)).card := by
          refine Finset.card_bij (fun (t : Fin c) _ => ⟨t.val, by have := t.isLt; nlinarith⟩) ?_ ?_ ?_
          · intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨htx, hty⟩
            have hlt : 0 * c + t.val < b * c := by have := t.isLt; nlinarith
            have hbx : blockOf x 0 t = x ⟨t.val, by have := t.isLt; nlinarith⟩ := by
              unfold blockOf; rw [dif_pos hlt]; congr 1; apply Fin.ext; simp
            have hby : blockOf y 0 t = y ⟨t.val, by have := t.isLt; nlinarith⟩ := by
              unfold blockOf; rw [dif_pos hlt]; congr 1; apply Fin.ext; simp
            rw [hbx] at htx; rw [hby] at hty
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt, htx, hty⟩
          · intro t1 _ t2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨hltc, hix, hiy⟩
            refine ⟨⟨i.val, hltc⟩, ?_, Fin.ext rfl⟩
            have hlt : 0 * c + i.val < b * c := by simpa using i.isLt
            have hbx : blockOf x 0 ⟨i.val, hltc⟩ = x i := by
              unfold blockOf; rw [dif_pos hlt]; congr 1; apply Fin.ext; simp
            have hby : blockOf y 0 ⟨i.val, hltc⟩ = y i := by
              unfold blockOf; rw [dif_pos hlt]; congr 1; apply Fin.ext; simp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx.symm ▸ hix, hby.symm ▸ hiy⟩
        change prefixPar x y 0 = decide (Odd (Finset.univ.filter (fun i : Fin (b * c) => i.val < 1 * c ∧ x i = true ∧ y i = true)).card)
        simp only [Nat.one_mul, prefixPar, ipBool, hbij]
      · have hk1 : 1 ≤ k := by omega
        have ihk := ih (by omega) hk1
        have hstep_par : prefixPar x y k = xor (prefixPar x y (k - 1)) (ipBool (blockOf x k) (blockOf y k)) := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq]
          simp [prefixPar, ← hk_eq]
        rw [Nat.add_sub_cancel, hstep_par, ihk]
        let S1 := Finset.univ.filter (fun i : Fin (b * c) => i.val < k * c ∧ x i = true ∧ y i = true)
        let S2 := Finset.univ.filter (fun i : Fin (b * c) => k * c ≤ i.val ∧ i.val < (k + 1) * c ∧ x i = true ∧ y i = true)
        let S12 := Finset.univ.filter (fun i : Fin (b * c) => i.val < (k + 1) * c ∧ x i = true ∧ y i = true)
        have hS12 : S12 = S1 ∪ S2 := by
          ext i; simp only [S12, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hx, hy⟩
            by_cases h : i.val < k * c
            · left; exact ⟨h, hx, hy⟩
            · right; exact ⟨by omega, hlt, hx, hy⟩
          · rintro (⟨h, hx, hy⟩ | ⟨_, h, hx, hy⟩)
            · exact ⟨by nlinarith, hx, hy⟩
            · exact ⟨h, hx, hy⟩
        have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1 h2 => by
          simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
        have hcard_eq : S12.card = S1.card + S2.card := by rw [hS12, Finset.card_union_of_disjoint hdisj]
        have hS2_card : (Finset.univ.filter (fun t : Fin c => blockOf x k t = true ∧ blockOf y k t = true)).card = S2.card := by
          refine Finset.card_bij (fun (t : Fin c) _ => ⟨k * c + t.val, by have := t.isLt; nlinarith⟩) ?_ ?_ ?_
          · intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨htx, hty⟩
            have hlt : k * c + t.val < b * c := by have := t.isLt; nlinarith
            have hbx : blockOf x k t = x ⟨k * c + t.val, hlt⟩ := by unfold blockOf; rw [dif_pos hlt]
            have hby : blockOf y k t = y ⟨k * c + t.val, hlt⟩ := by unfold blockOf; rw [dif_pos hlt]
            rw [hbx] at htx; rw [hby] at hty
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right (k * c) t.val, by have := t.isLt; nlinarith, htx, hty⟩
          · intro t1 _ t2 _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨hge_kc, hlt_k1c, hix, hiy⟩
            have hsub_lt : i.val - k * c < c := by
              rw [Nat.sub_lt_iff_lt_add hge_kc]; nlinarith
            refine ⟨⟨i.val - k * c, hsub_lt⟩, ?_, Fin.ext (by dsimp; omega)⟩
            have hlt : k * c + (i.val - k * c) < b * c := by have := i.isLt; omega
            have hbx : blockOf x k ⟨i.val - k * c, hsub_lt⟩ = x i := by
              unfold blockOf; rw [dif_pos hlt]; congr 1; apply Fin.ext; dsimp; omega
            have hby : blockOf y k ⟨i.val - k * c, hsub_lt⟩ = y i := by
              unfold blockOf; rw [dif_pos hlt]; congr 1; apply Fin.ext; dsimp; omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx.symm ▸ hix, hby.symm ▸ hiy⟩
        unfold ipBool
        change xor (decide (Odd S1.card)) (decide (Odd (Finset.univ.filter (fun t : Fin c => blockOf x k t = true ∧ blockOf y k t = true)).card)) = decide (Odd S12.card)
        rw [hS2_card, hcard_eq]
        by_cases ho1 : Odd S1.card <;> by_cases ho2 : Odd S2.card
        · have hne : ¬ Odd (S1.card + S2.card) := by rcases ho1 with ⟨a1, h1⟩; rcases ho2 with ⟨a2, h2⟩; rintro ⟨a3, h3⟩; omega
          rw [decide_eq_true ho1, decide_eq_true ho2, decide_eq_false hne]; rfl
        · have hy : Odd (S1.card + S2.card) := by
            rw [Nat.not_odd_iff_even] at ho2; rcases ho1 with ⟨a1, h1⟩; rcases ho2 with ⟨a2, h2⟩; exact ⟨a1 + a2, by omega⟩
          rw [decide_eq_true ho1, decide_eq_false ho2, decide_eq_true hy]; rfl
        · have hy : Odd (S1.card + S2.card) := by
            rw [Nat.not_odd_iff_even] at ho1; rcases ho1 with ⟨a1, h1⟩; rcases ho2 with ⟨a2, h2⟩; exact ⟨a1 + a2, by omega⟩
          rw [decide_eq_false ho1, decide_eq_true ho2, decide_eq_true hy]; rfl
        · have hne : ¬ Odd (S1.card + S2.card) := by
            rw [Nat.not_odd_iff_even] at ho1 ho2; rcases ho1 with ⟨a1, h1⟩; rcases ho2 with ⟨a2, h2⟩; rintro ⟨a3, h3⟩; omega
          rw [decide_eq_false ho1, decide_eq_false ho2, decide_eq_false hne]; rfl
  rw [hgen b (le_refl b) hb]
  unfold ipBool
  have hset : Finset.univ.filter (fun i : Fin (b * c) => i.val < b * c ∧ x i = true ∧ y i = true) =
      Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true) := by
    ext i; simp [i.isLt]
  rw [hset]

def gadgetEdge (n k b c : ℕ) (x y : Fin (b * c) → Bool) (u v : ℕ) : Bool :=
  let N0 := 2 + 2 * b * 4 ^ c
  let Wlay := 2 * 4 ^ c
  if !(u < v) then false
  else if N0 + (k - 2 - b) ≤ v then false
  else if N0 ≤ v then true
  else if u = 0 ∧ v = 1 then true
  else if u = 0 then
    let r := (v - 2) / Wlay
    let code := (v - 2) % Wlay
    let par := (code / 4 ^ c == 1)
    let rem := code % 4 ^ c
    let aNat := rem / 2 ^ c
    let bNat := rem % 2 ^ c
    decide (decodeBits c aNat = blockOf x r) &&
      (if r = 0 then par == ipBool (decodeBits c aNat) (decodeBits c bNat) else true)
  else if u = 1 then
    let r := (v - 2) / Wlay
    let code := (v - 2) % Wlay
    let par := (code / 4 ^ c == 1)
    let rem := code % 4 ^ c
    let bNat := rem % 2 ^ c
    decide (decodeBits c bNat = blockOf y r) &&
      (if r = b - 1 then par == true else true)
  else
    let r1 := (u - 2) / Wlay
    let code1 := (u - 2) % Wlay
    let par1 := (code1 / 4 ^ c == 1)
    let r2 := (v - 2) / Wlay
    let code2 := (v - 2) % Wlay
    let par2 := (code2 / 4 ^ c == 1)
    let rem2 := code2 % 4 ^ c
    let aNat2 := rem2 / 2 ^ c
    let bNat2 := rem2 % 2 ^ c
    if r1 = r2 then false
    else if r2 = r1 + 1 then par2 == xor par1 (ipBool (decodeBits c aNat2) (decodeBits c bNat2))
    else true

def gadgetEnc (n k b c : ℕ) (x y : Fin (b * c) → Bool) : List Bool :=
  List.ofFn fun idx : Fin (n * n) => gadgetEdge n k b c x y (idx.val / n) (idx.val % n)

theorem gadgetEnc_len (n k b c : ℕ) (x y : Fin (b * c) → Bool) :
    (gadgetEnc n k b c x y).length = n * n := by simp [gadgetEnc]

theorem gadgetEnc_getD (n k b c : ℕ) (x y : Fin (b * c) → Bool) (u v : ℕ) (hu : u < n) (hv : v < n) :
    (gadgetEnc n k b c x y).getD (u * n + v) false = gadgetEdge n k b c x y u v := by
  have hlt : u * n + v < n * n := by nlinarith
  have hdiv : (u * n + v) / n = u := by
    rw [Nat.mul_comm u n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv]; omega
  have hmod : (u * n + v) % n = v := by
    rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  simp [gadgetEnc, List.getD, hlt, hdiv, hmod]

theorem gadgetEnc_single_side (n k b c : ℕ) (p : ℕ) :
    (∀ x x' y, (gadgetEnc n k b c x y).getD p false = (gadgetEnc n k b c x' y).getD p false) ∨
    (∀ x y y', (gadgetEnc n k b c x y).getD p false = (gadgetEnc n k b c x y').getD p false) := by
  by_cases hp : p < n * n
  · have hn0 : 0 < n := by
      by_cases h0 : n = 0
      · subst h0; simp at hp
      · omega
    let u := p / n
    let v := p % n
    have hu : u < n := Nat.div_lt_of_lt_mul hp
    have hv : v < n := Nat.mod_lt p hn0
    have hpeq : p = u * n + v := by have := Nat.div_add_mod p n; dsimp [u, v]; nlinarith
    have hget : ∀ x y, (gadgetEnc n k b c x y).getD p false = gadgetEdge n k b c x y u v := fun x y => by
      rw [hpeq]; exact gadgetEnc_getD n k b c x y u v hu hv
    simp_rw [hget]
    by_cases hu0 : u = 0
    · right; intro x y y'; simp [gadgetEdge, hu0]
    · by_cases hu1 : u = 1
      · left; intro x x' y; simp [gadgetEdge, hu0, hu1]
      · left; intro x x' y; simp [gadgetEdge, hu0, hu1]
  · left; intro x x' y
    have h1 : (gadgetEnc n k b c x y).length ≤ p := by rw [gadgetEnc_len]; omega
    have h2 : (gadgetEnc n k b c x' y).length ≤ p := by rw [gadgetEnc_len]; omega
    rw [List.getD, List.getElem?_eq_none h1, List.getD, List.getElem?_eq_none h2]

theorem gadgetEnc_clique_iff {n k b c : ℕ} (hb : 1 ≤ b) (hk : b + 2 ≤ k)
    (hn : 2 + 2 * b * 4 ^ c + (k - 2 - b) ≤ n) (x y : Fin (b * c) → Bool) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      (gadgetEnc n k b c x y).getD (u.val * n + v.val) false = true) ↔
    ipBool x y = true := by
  let N0 := 2 + 2 * b * 4 ^ c
  let Wlay := 2 * 4 ^ c
  have hN0_eq : N0 = 2 + b * Wlay := by dsimp [N0, Wlay]; ring
  have hn' : N0 + (k - 2 - b) ≤ n := hn
  have h2c_pos : 0 < 2 ^ c := Nat.pow_pos (by omega)
  have h4c_eq : 4 ^ c = 2 ^ c * 2 ^ c := by
    have : 4 = 2 * 2 := by norm_num
    rw [this, mul_pow]
  have h4c_pos : 0 < 4 ^ c := Nat.pow_pos (by omega)
  have hW_pos : 0 < Wlay := by dsimp [Wlay]; omega
  have hN0_ge2 : 2 ≤ N0 := by omega
  have hn_ge2 : 2 ≤ n := by omega
  constructor
  · rintro ⟨S, hScard, hSedge⟩

    have hSlt : ∀ u ∈ S, u.val < N0 + (k - 2 - b) := by
      intro u hu
      have hgt1 : 1 < S.card := by omega
      rcases Finset.one_lt_card.mp hgt1 with ⟨v1, hv1, v2, hv2, hv12⟩
      have ⟨v, hv, hvu⟩ : ∃ v ∈ S, v ≠ u := if h : v1 = u then ⟨v2, hv2, h ▸ hv12.symm⟩ else ⟨v1, hv1, h⟩
      rcases lt_or_gt_of_ne hvu with hlt | hgt
      · have he := hSedge v hv u hu hlt
        rw [gadgetEnc_getD n k b c x y v.val u.val v.isLt u.isLt] at he
        by_contra hge; push_neg at hge
        have hltv : v.val < u.val := hlt
        simp [gadgetEdge, N0, hltv, hge] at he
      · have he := hSedge u hu v hv hgt
        rw [gadgetEnc_getD n k b c x y u.val v.val u.isLt v.isLt] at he
        by_contra hge; push_neg at hge
        have hltv : u.val < v.val := hgt
        have hvge : N0 + (k - 2 - b) ≤ v.val := by omega
        simp [gadgetEdge, N0, hltv, hvge] at he

    let col : Fin n → ℕ := fun u =>
      if u.val = 0 then 0
      else if u.val = 1 then 1
      else if u.val < N0 then 2 + (u.val - 2) / Wlay
      else 2 + b + (u.val - N0)
    have hcol_lt : ∀ u ∈ S, col u < k := by
      intro u hu
      have hlt := hSlt u hu
      dsimp only [col]
      split_ifs with h0 h1 hN0
      · omega
      · omega
      · have hdiv : (u.val - 2) / Wlay < b := by
          rw [Nat.div_lt_iff_lt_mul hW_pos]
          rw [hN0_eq] at hN0; omega
        omega
      · omega

    have hcol_inj : Set.InjOn col (S : Set (Fin n)) := by
      intro u hu v hv hceq
      by_contra hne
      have hsame_edge : ∀ a ∈ S, ∀ b' ∈ S, a < b' → col a = col b' → False := by
        intro a ha b' hb' hab hcol_eq
        have he := hSedge a ha b' hb' hab
        rw [gadgetEnc_getD n k b c x y a.val b'.val a.isLt b'.isLt] at he
        have ha_lt := hSlt a ha
        have hb_lt := hSlt b' hb'
        have hab' : a.val < b'.val := hab
        dsimp only [col] at hcol_eq
        by_cases ha0 : a.val = 0
        · have hb0 : b'.val ≠ 0 := by omega
          rw [if_pos ha0, if_neg hb0] at hcol_eq
          by_cases hb1 : b'.val = 1
          · rw [if_pos hb1] at hcol_eq; omega
          · rw [if_neg hb1] at hcol_eq
            by_cases hbN : b'.val < N0
            · rw [if_pos hbN] at hcol_eq; have := Nat.le_add_right 2 ((b'.val - 2) / Wlay); omega
            · rw [if_neg hbN] at hcol_eq; omega
        · by_cases ha1 : a.val = 1
          · have hb0 : b'.val ≠ 0 := by omega
            have hb1 : b'.val ≠ 1 := by omega
            rw [if_neg ha0, if_pos ha1, if_neg hb0, if_neg hb1] at hcol_eq
            by_cases hbN : b'.val < N0
            · rw [if_pos hbN] at hcol_eq; have := Nat.le_add_right 2 ((b'.val - 2) / Wlay); omega
            · rw [if_neg hbN] at hcol_eq; omega
          · have hb0 : b'.val ≠ 0 := by omega
            have hb1 : b'.val ≠ 1 := by omega
            by_cases haN0 : a.val < N0
            · by_cases hbN0 : b'.val < N0
              · simp only [ha0, ha1, haN0, hb0, hb1, hbN0, ↓reduceIte] at hcol_eq
                have hr_eq : (a.val - 2) / Wlay = (b'.val - 2) / Wlay := by omega
                have hnotge : ¬ (N0 + (k - 2 - b) ≤ b'.val) := by omega
                have hnotN0 : ¬ (N0 ≤ b'.val) := by omega
                simp [gadgetEdge, N0, Wlay, hab', hnotge, hnotN0, ha0, ha1, hr_eq] at he
              · simp only [ha0, ha1, haN0, hb0, hb1, hbN0, ↓reduceIte] at hcol_eq
                have hdiv : (a.val - 2) / Wlay < b := by
                  rw [Nat.div_lt_iff_lt_mul hW_pos]
                  rw [hN0_eq] at haN0; omega
                omega
            · have hbN0 : ¬ b'.val < N0 := by omega
              simp only [ha0, ha1, haN0, hb0, hb1, hbN0, ↓reduceIte] at hcol_eq
              omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsame_edge u hu v hv hlt hceq
      · exact hsame_edge v hv u hu hgt hceq.symm

    have hcol_img : S.image col = Finset.range k := by
      apply Finset.eq_of_subset_of_card_le
      · intro c0 hc0
        rcases Finset.mem_image.mp hc0 with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr (hcol_lt u hu)
      · rw [Finset.card_image_of_injOn hcol_inj, hScard, Finset.card_range]
    have hhas_col : ∀ t < k, ∃ u ∈ S, col u = t := fun t ht => by
      have hm : t ∈ S.image col := hcol_img ▸ Finset.mem_range.mpr ht
      exact Finset.mem_image.mp hm

    have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ S := by
      rcases hhas_col 0 (by omega) with ⟨u, hu, hcu⟩
      have hu0 : u.val = 0 := by
        dsimp only [col] at hcu
        by_cases h0 : u.val = 0
        · exact h0
        · rw [if_neg h0] at hcu
          by_cases h1 : u.val = 1
          · rw [if_pos h1] at hcu; omega
          · rw [if_neg h1] at hcu
            by_cases hN : u.val < N0
            · rw [if_pos hN] at hcu; have := Nat.le_add_right 2 ((u.val - 2) / Wlay); omega
            · rw [if_neg hN] at hcu; omega
      have : u = ⟨0, by omega⟩ := Fin.ext hu0
      exact this ▸ hu
    have h1_mem : (⟨1, by omega⟩ : Fin n) ∈ S := by
      rcases hhas_col 1 (by omega) with ⟨u, hu, hcu⟩
      have hu1 : u.val = 1 := by
        dsimp only [col] at hcu
        by_cases h0 : u.val = 0
        · rw [if_pos h0] at hcu; omega
        · rw [if_neg h0] at hcu
          by_cases h1 : u.val = 1
          · exact h1
          · rw [if_neg h1] at hcu
            by_cases hN : u.val < N0
            · rw [if_pos hN] at hcu; have := Nat.le_add_right 2 ((u.val - 2) / Wlay); omega
            · rw [if_neg hN] at hcu; omega
      have : u = ⟨1, by omega⟩ := Fin.ext hu1
      exact this ▸ hu
    have hlayer : ∀ r < b, ∃ u ∈ S, 2 ≤ u.val ∧ u.val < N0 ∧ (u.val - 2) / Wlay = r := by
      intro r hr
      rcases hhas_col (2 + r) (by omega) with ⟨u, hu, hcu⟩
      have hu_ge2 : 2 ≤ u.val := by dsimp only [col] at hcu; split_ifs at hcu <;> omega
      have hu_ltN0 : u.val < N0 := by dsimp only [col] at hcu; split_ifs at hcu <;> omega
      have hu_div : (u.val - 2) / Wlay = r := by
        have h0 : u.val ≠ 0 := by omega
        have h1 : u.val ≠ 1 := by omega
        simp only [col, h0, h1, hu_ltN0, ↓reduceIte] at hcu; omega
      exact ⟨u, hu, hu_ge2, hu_ltN0, hu_div⟩

    let vr : ℕ → Fin n := fun r => if h : r < b then Classical.choose (hlayer r h) else ⟨0, by omega⟩
    have hvr_mem : ∀ r < b, vr r ∈ S := fun r hr => by simp only [vr, hr, dite_true]; exact (Classical.choose_spec (hlayer r hr)).1
    have hvr_ge2 : ∀ r < b, 2 ≤ (vr r).val := fun r hr => by simp only [vr, hr, dite_true]; exact (Classical.choose_spec (hlayer r hr)).2.1
    have hvr_ltN0 : ∀ r < b, (vr r).val < N0 := fun r hr => by simp only [vr, hr, dite_true]; exact (Classical.choose_spec (hlayer r hr)).2.2.1
    have hvr_div : ∀ r < b, ((vr r).val - 2) / Wlay = r := fun r hr => by simp only [vr, hr, dite_true]; exact (Classical.choose_spec (hlayer r hr)).2.2.2

    have hvr_A : ∀ r < b,
        let code := ((vr r).val - 2) % Wlay
        let par := (code / 4 ^ c == 1)
        let rem := code % 4 ^ c
        decodeBits c (rem / 2 ^ c) = blockOf x r ∧
        (r = 0 → par = ipBool (decodeBits c (rem / 2 ^ c)) (decodeBits c (rem % 2 ^ c))) := by
      intro r hr
      have he := hSedge ⟨0, by omega⟩ h0_mem (vr r) (hvr_mem r hr) (by change 0 < (vr r).val; have := hvr_ge2 r hr; omega)
      rw [gadgetEnc_getD n k b c x y 0 (vr r).val (by omega) (vr r).isLt] at he
      have hge2 := hvr_ge2 r hr
      have hltN0 := hvr_ltN0 r hr
      have hdiv := hvr_div r hr
      have hlt0 : 0 < (vr r).val := by omega
      have hne1 : (vr r).val ≠ 1 := by omega
      have hnotN0 : ¬ (N0 ≤ (vr r).val) := by omega
      have hnotK : ¬ (N0 + (k - 2 - b) ≤ (vr r).val) := by omega
      simp only [gadgetEdge, N0, Wlay, hlt0, hnotK, hnotN0, hne1, and_false, ↓reduceIte, decide_true, Bool.not_true,
        Bool.false_eq_true, hdiv, Bool.and_eq_true, decide_eq_true_eq] at he
      refine ⟨he.1, fun hr0 => ?_⟩
      subst hr0; have h2 := he.2; simp only [↓reduceIte, beq_iff_eq] at h2; dsimp only [Wlay]; exact h2

    have hvr_B : ∀ r < b,
        let code := ((vr r).val - 2) % Wlay
        let par := (code / 4 ^ c == 1)
        let rem := code % 4 ^ c
        decodeBits c (rem % 2 ^ c) = blockOf y r ∧
        (r = b - 1 → par = true) := by
      intro r hr
      have he := hSedge ⟨1, by omega⟩ h1_mem (vr r) (hvr_mem r hr) (by change 1 < (vr r).val; have := hvr_ge2 r hr; omega)
      rw [gadgetEnc_getD n k b c x y 1 (vr r).val (by omega) (vr r).isLt] at he
      have hge2 := hvr_ge2 r hr
      have hltN0 := hvr_ltN0 r hr
      have hdiv := hvr_div r hr
      have hlt1 : 1 < (vr r).val := by omega
      have hnotN0 : ¬ (N0 ≤ (vr r).val) := by omega
      have hnotK : ¬ (N0 + (k - 2 - b) ≤ (vr r).val) := by omega
      simp only [gadgetEdge, N0, Wlay, hlt1, hnotK, hnotN0, Nat.one_ne_zero, false_and, ↓reduceIte,
        decide_true, Bool.not_true, Bool.false_eq_true, hdiv, Bool.and_eq_true, decide_eq_true_eq] at he
      refine ⟨he.1, fun hrb => ?_⟩
      simpa [hrb] using he.2

    have hpar_eq : ∀ r < b, ((((vr r).val - 2) % Wlay) / 4 ^ c == 1) = prefixPar x y r := by
      intro r
      induction r with
      | zero =>
        intro h0
        have hA := hvr_A 0 h0
        have hB := hvr_B 0 h0
        dsimp only at hA hB
        rw [hA.2 rfl, hA.1, hB.1]; rfl
      | succ r ih =>
        intro hr1
        have hr : r < b := by omega
        have ihr := ih hr
        have hlt_v : (vr r).val < (vr (r + 1)).val := by
          have hd1 := hvr_div r hr
          have hd2 := hvr_div (r + 1) hr1
          have hg1 := hvr_ge2 r hr
          have hg2 := hvr_ge2 (r + 1) hr1
          have hm1 := Nat.div_add_mod ((vr r).val - 2) Wlay
          have hm2 := Nat.div_add_mod ((vr (r + 1)).val - 2) Wlay
          rw [hd1] at hm1; rw [hd2] at hm2
          have hml1 := Nat.mod_lt ((vr r).val - 2) hW_pos
          rw [Nat.mul_succ] at hm2
          have hsub_lt : (vr r).val - 2 < (vr (r + 1)).val - 2 := by omega
          omega
        have he := hSedge (vr r) (hvr_mem r hr) (vr (r + 1)) (hvr_mem (r + 1) hr1) hlt_v
        rw [gadgetEnc_getD n k b c x y (vr r).val (vr (r + 1)).val (vr r).isLt (vr (r + 1)).isLt] at he
        have hg1 := hvr_ge2 r hr
        have hltN0 := hvr_ltN0 (r + 1) hr1
        have hd1 := hvr_div r hr
        have hd2 := hvr_div (r + 1) hr1
        have hne0 : (vr r).val ≠ 0 := by omega
        have hne1 : (vr r).val ≠ 1 := by omega
        have hnotN0 : ¬ (N0 ≤ (vr (r + 1)).val) := by omega
        have hnotK : ¬ (N0 + (k - 2 - b) ≤ (vr (r + 1)).val) := by omega
        have hneq_r : r ≠ r + 1 := by omega
        simp only [gadgetEdge, N0, Wlay, hlt_v, hnotK, hnotN0, hne0, hne1, false_and, ↓reduceIte,
          decide_true, Bool.not_true, Bool.false_eq_true, hd1, hd2, hneq_r, beq_iff_eq] at he
        have hA := (hvr_A (r + 1) hr1).1
        have hB := (hvr_B (r + 1) hr1).1
        rw [he, ihr, hA, hB]; rfl
    have hlast_true := (hvr_B (b - 1) (by omega)).2 rfl
    have hlast_eq := hpar_eq (b - 1) (by omega)
    rw [← prefixPar_eq_ip hb x y, ← hlast_eq]
    exact hlast_true
  · intro hip

    let codeOf : ℕ → ℕ := fun r =>
      (if prefixPar x y r = true then 4 ^ c else 0) +
      encodeBits (blockOf x r) * 2 ^ c + encodeBits (blockOf y r)
    have hcode_lt : ∀ r, codeOf r < Wlay := fun r => by
      have ha := (encodeBits_lt_and_bit (blockOf x r)).1
      have hb' := (encodeBits_lt_and_bit (blockOf y r)).1
      dsimp only [codeOf, Wlay]
      rw [h4c_eq]
      cases prefixPar x y r <;> simp <;> nlinarith
    have hcode_par : ∀ r, (codeOf r / 4 ^ c == 1) = prefixPar x y r := fun r => by
      have ha := (encodeBits_lt_and_bit (blockOf x r)).1
      have hb' := (encodeBits_lt_and_bit (blockOf y r)).1
      have hrem_lt : encodeBits (blockOf x r) * 2 ^ c + encodeBits (blockOf y r) < 4 ^ c := by
        rw [h4c_eq]; nlinarith
      dsimp only [codeOf]
      cases hpr : prefixPar x y r
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [Nat.div_eq_of_lt hrem_lt]; rfl
      · simp only [↓reduceIte, Nat.add_assoc]
        rw [Nat.add_div_left _ h4c_pos, Nat.div_eq_of_lt hrem_lt]; rfl
    have hcode_a : ∀ r, decodeBits c ((codeOf r % 4 ^ c) / 2 ^ c) = blockOf x r := fun r => by
      have ha := (encodeBits_lt_and_bit (blockOf x r)).1
      have hb' := (encodeBits_lt_and_bit (blockOf y r)).1
      have hrem_lt : encodeBits (blockOf x r) * 2 ^ c + encodeBits (blockOf y r) < 4 ^ c := by
        rw [h4c_eq]; nlinarith
      have hmod : codeOf r % 4 ^ c = encodeBits (blockOf x r) * 2 ^ c + encodeBits (blockOf y r) := by
        dsimp only [codeOf]
        cases prefixPar x y r
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact Nat.mod_eq_of_lt hrem_lt
        · simp only [↓reduceIte, Nat.add_assoc]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt]
      rw [hmod, Nat.mul_comm _ (2 ^ c), Nat.mul_add_div h2c_pos, Nat.div_eq_of_lt hb', Nat.add_zero]
      exact decodeBits_encodeBits _
    have hcode_b : ∀ r, decodeBits c ((codeOf r % 4 ^ c) % 2 ^ c) = blockOf y r := fun r => by
      have ha := (encodeBits_lt_and_bit (blockOf x r)).1
      have hb' := (encodeBits_lt_and_bit (blockOf y r)).1
      have hrem_lt : encodeBits (blockOf x r) * 2 ^ c + encodeBits (blockOf y r) < 4 ^ c := by
        rw [h4c_eq]; nlinarith
      have hmod : codeOf r % 4 ^ c = encodeBits (blockOf x r) * 2 ^ c + encodeBits (blockOf y r) := by
        dsimp only [codeOf]
        cases prefixPar x y r
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact Nat.mod_eq_of_lt hrem_lt
        · simp only [↓reduceIte, Nat.add_assoc]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt]
      rw [hmod, Nat.mul_comm _ (2 ^ c), Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
      exact decodeBits_encodeBits _

    let vertOf : Fin k → Fin n := fun t =>
      if h0 : t.val = 0 then ⟨0, by omega⟩
      else if h1 : t.val = 1 then ⟨1, by omega⟩
      else if h2 : t.val < 2 + b then
        ⟨2 + (t.val - 2) * Wlay + codeOf (t.val - 2), by
          have hc := hcode_lt (t.val - 2)
          rw [hN0_eq] at hn'; have hle_b : (t.val - 2) + 1 ≤ b := by omega
          nlinarith⟩
      else ⟨N0 + (t.val - (2 + b)), by have := t.isLt; omega⟩
    have hvert_mono : StrictMono vertOf := by
      intro t1 t2 ht
      have h12 : t1.val < t2.val := ht
      show (vertOf t1).val < (vertOf t2).val
      dsimp only [vertOf]
      by_cases a0 : t1.val = 0
      · rw [dif_pos a0]
        by_cases b0 : t2.val = 0
        · omega
        · rw [dif_neg b0]
          by_cases b1 : t2.val = 1
          · rw [dif_pos b1]; dsimp; omega
          · rw [dif_neg b1]
            by_cases b2 : t2.val < 2 + b
            · rw [dif_pos b2]; dsimp; omega
            · rw [dif_neg b2]; dsimp; omega
      · rw [dif_neg a0]
        by_cases a1 : t1.val = 1
        · rw [dif_pos a1]
          have b0 : t2.val ≠ 0 := by omega
          have b1 : t2.val ≠ 1 := by omega
          rw [dif_neg b0, dif_neg b1]
          by_cases b2 : t2.val < 2 + b
          · rw [dif_pos b2]; dsimp; omega
          · rw [dif_neg b2]; dsimp; omega
        · rw [dif_neg a1]
          have b0 : t2.val ≠ 0 := by omega
          have b1 : t2.val ≠ 1 := by omega
          rw [dif_neg b0, dif_neg b1]
          by_cases a2 : t1.val < 2 + b
          · rw [dif_pos a2]
            have hc1 := hcode_lt (t1.val - 2)
            by_cases b2 : t2.val < 2 + b
            · rw [dif_pos b2]; dsimp
              have hstep : (t1.val - 2) + 1 ≤ t2.val - 2 := by omega
              nlinarith
            · rw [dif_neg b2]; dsimp
              rw [hN0_eq]; have hle_b : (t1.val - 2) + 1 ≤ b := by omega
              nlinarith
          · rw [dif_neg a2]
            have b2 : ¬ t2.val < 2 + b := by omega
            rw [dif_neg b2]; dsimp; omega
    have hlayer_ltN0 : ∀ r < b, 2 + r * Wlay + codeOf r < N0 := fun r hr => by
      have hc := hcode_lt r; rw [hN0_eq]; have hle_b : r + 1 ≤ b := by omega
      nlinarith
    have hlayer_div : ∀ r, (2 + r * Wlay + codeOf r - 2) / Wlay = r := fun r => by
      have hsub : 2 + r * Wlay + codeOf r - 2 = r * Wlay + codeOf r := by omega
      rw [hsub, Nat.mul_comm r Wlay, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt (hcode_lt r)]; omega
    have hlayer_mod : ∀ r, (2 + r * Wlay + codeOf r - 2) % Wlay = codeOf r := fun r => by
      have hsub : 2 + r * Wlay + codeOf r - 2 = r * Wlay + codeOf r := by omega
      rw [hsub, Nat.mul_comm r Wlay, Nat.mul_add_mod, Nat.mod_eq_of_lt (hcode_lt r)]
    refine ⟨Finset.univ.image vertOf, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hvert_mono.injective, Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨t1, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨t2, _, rfl⟩
      have ht12 : t1.val < t2.val := hvert_mono.lt_iff_lt.mp huv
      rw [gadgetEnc_getD n k b c x y (vertOf t1).val (vertOf t2).val (vertOf t1).isLt (vertOf t2).isLt]
      have hlt_uv : (vertOf t1).val < (vertOf t2).val := huv
      have hv_lt_top : (vertOf t2).val < N0 + (k - 2 - b) := by
        dsimp only [vertOf]
        by_cases b0 : t2.val = 0
        · rw [dif_pos b0]; dsimp; omega
        · rw [dif_neg b0]
          by_cases b1 : t2.val = 1
          · rw [dif_pos b1]; dsimp; omega
          · rw [dif_neg b1]
            by_cases b2 : t2.val < 2 + b
            · rw [dif_pos b2]; dsimp; have := hlayer_ltN0 (t2.val - 2) (by omega); omega
            · rw [dif_neg b2]; dsimp; have := t2.isLt; omega
      have hnot_top : ¬ (N0 + (k - 2 - b) ≤ (vertOf t2).val) := by omega

      by_cases hv_apex : N0 ≤ (vertOf t2).val
      · unfold gadgetEdge
        change (if !(decide ((vertOf t1).val < (vertOf t2).val)) then false
          else if N0 + (k - 2 - b) ≤ (vertOf t2).val then false
          else if N0 ≤ (vertOf t2).val then true else _) = true
        rw [decide_eq_true hlt_uv, Bool.not_true, if_neg (by decide), if_neg hnot_top, if_pos hv_apex]
      ·
        have ht2_lt : t2.val < 2 + b := by
          by_contra hge
          have hval : (vertOf t2).val = N0 + (t2.val - (2 + b)) := by
            dsimp only [vertOf]
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg hge]
          omega
        by_cases a0 : t1.val = 0
        · have hu_eq : (vertOf t1).val = 0 := by dsimp only [vertOf]; rw [dif_pos a0]
          by_cases b1 : t2.val = 1
          · have hv_eq : (vertOf t2).val = 1 := by dsimp only [vertOf]; rw [dif_neg (by omega), dif_pos b1]
            rw [hu_eq, hv_eq]
            unfold gadgetEdge
            rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide),
                if_neg (by change ¬ (N0 + (k - 2 - b) ≤ 1); omega), if_neg (by change ¬ (N0 ≤ 1); omega), if_pos ⟨rfl, rfl⟩]
          · let r2 := t2.val - 2
            have hr2 : r2 < b := by omega
            have hv_eq : (vertOf t2).val = 2 + r2 * Wlay + codeOf r2 := by
              dsimp only [vertOf]; rw [dif_neg (by omega), dif_neg b1, dif_pos ht2_lt]
            rw [hu_eq, hv_eq]
            unfold gadgetEdge
            have hlt1 : 0 < 2 + r2 * Wlay + codeOf r2 := by omega
            have hltN0 := hlayer_ltN0 r2 hr2
            have hne1 : ¬ (0 = 0 ∧ 2 + r2 * Wlay + codeOf r2 = 1) := by omega
            rw [decide_eq_true hlt1, Bool.not_true, if_neg (by decide),
                if_neg (by change ¬ (N0 + (k - 2 - b) ≤ _); omega),
                if_neg (by change ¬ (N0 ≤ _); omega),
                if_neg hne1, if_pos rfl]
            dsimp only
            change decide (decodeBits c (((2 + r2 * Wlay + codeOf r2 - 2) % Wlay % 4 ^ c) / 2 ^ c) = blockOf x ((2 + r2 * Wlay + codeOf r2 - 2) / Wlay)) &&
              (if (2 + r2 * Wlay + codeOf r2 - 2) / Wlay = 0 then
                ((2 + r2 * Wlay + codeOf r2 - 2) % Wlay / 4 ^ c == 1) ==
                  ipBool (decodeBits c (((2 + r2 * Wlay + codeOf r2 - 2) % Wlay % 4 ^ c) / 2 ^ c))
                    (decodeBits c (((2 + r2 * Wlay + codeOf r2 - 2) % Wlay % 4 ^ c) % 2 ^ c))
              else true) = true
            rw [hlayer_div r2, hlayer_mod r2, hcode_a r2, hcode_b r2, hcode_par r2]; simp only [decide_true, Bool.true_and]
            by_cases hr0 : r2 = 0
            · rw [if_pos hr0, hr0]; simp [prefixPar]
            · rw [if_neg hr0]; rfl
        · by_cases a1 : t1.val = 1
          · have hu_eq : (vertOf t1).val = 1 := by dsimp only [vertOf]; rw [dif_neg a0, dif_pos a1]
            let r2 := t2.val - 2
            have hr2 : r2 < b := by omega
            have hv_eq : (vertOf t2).val = 2 + r2 * Wlay + codeOf r2 := by
              dsimp only [vertOf]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos ht2_lt]
            rw [hu_eq, hv_eq]
            unfold gadgetEdge
            have hlt1 : 1 < 2 + r2 * Wlay + codeOf r2 := by omega
            have hltN0 := hlayer_ltN0 r2 hr2
            rw [decide_eq_true hlt1, Bool.not_true, if_neg (by decide),
                if_neg (by change ¬ (N0 + (k - 2 - b) ≤ _); omega),
                if_neg (by change ¬ (N0 ≤ _); omega),
                if_neg (by omega), if_neg (by omega), if_pos rfl]
            dsimp only
            change decide (decodeBits c (((2 + r2 * Wlay + codeOf r2 - 2) % Wlay % 4 ^ c) % 2 ^ c) = blockOf y ((2 + r2 * Wlay + codeOf r2 - 2) / Wlay)) &&
              (if (2 + r2 * Wlay + codeOf r2 - 2) / Wlay = b - 1 then
                ((2 + r2 * Wlay + codeOf r2 - 2) % Wlay / 4 ^ c == 1) == true
              else true) = true
            rw [hlayer_div r2, hlayer_mod r2, hcode_b r2, hcode_par r2]; simp only [decide_true, Bool.true_and]
            by_cases hrb : r2 = b - 1
            · rw [if_pos hrb, hrb, prefixPar_eq_ip hb x y, hip]; rfl
            · rw [if_neg hrb]; rfl
          · let r1 := t1.val - 2
            let r2 := t2.val - 2
            have hr12 : r1 < r2 := by omega
            have hr2 : r2 < b := by omega
            have hu_eq : (vertOf t1).val = 2 + r1 * Wlay + codeOf r1 := by
              dsimp only [vertOf]; rw [dif_neg a0, dif_neg a1, dif_pos (by omega)]
            have hv_eq : (vertOf t2).val = 2 + r2 * Wlay + codeOf r2 := by
              dsimp only [vertOf]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos ht2_lt]
            rw [hu_eq, hv_eq]
            have hlt12 : 2 + r1 * Wlay + codeOf r1 < 2 + r2 * Wlay + codeOf r2 := by
              rw [← hu_eq, ← hv_eq]; exact hlt_uv
            have hltN0 := hlayer_ltN0 r2 hr2
            unfold gadgetEdge
            rw [decide_eq_true hlt12, Bool.not_true, if_neg (by decide),
                if_neg (by change ¬ (N0 + (k - 2 - b) ≤ _); omega),
                if_neg (by change ¬ (N0 ≤ _); omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            dsimp only
            change (if (2 + r1 * Wlay + codeOf r1 - 2) / Wlay = (2 + r2 * Wlay + codeOf r2 - 2) / Wlay then false
              else if (2 + r2 * Wlay + codeOf r2 - 2) / Wlay = (2 + r1 * Wlay + codeOf r1 - 2) / Wlay + 1 then
                ((2 + r2 * Wlay + codeOf r2 - 2) % Wlay / 4 ^ c == 1) ==
                  xor ((2 + r1 * Wlay + codeOf r1 - 2) % Wlay / 4 ^ c == 1)
                    (ipBool (decodeBits c (((2 + r2 * Wlay + codeOf r2 - 2) % Wlay % 4 ^ c) / 2 ^ c))
                      (decodeBits c (((2 + r2 * Wlay + codeOf r2 - 2) % Wlay % 4 ^ c) % 2 ^ c)))
              else true) = true
            rw [hlayer_div r1, hlayer_div r2, hlayer_mod r1, hlayer_mod r2, hcode_a r2, hcode_b r2, hcode_par r1, hcode_par r2]
            rw [if_neg (by omega)]
            by_cases hsucc : r2 = r1 + 1
            · rw [if_pos hsucc, hsucc]; simp [prefixPar]
            · rw [if_neg hsucc]

theorem main :
∀ (n k b c F W : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ b → b + 2 ≤ k → 2 + 2 * b * 4 ^ c + (k - 2 - b) ≤ n →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (n * n + j = C.output → g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.maj} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ F) ∧
    (n * n + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < n * n ∨ n * n + j ≤ i ∨
      ∃ h : PEqualNP.CircuitLowerBounds.Gate, C.gates[i - n * n]? = some h ∧ h.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ ∀ i' ∈ h.inputs, i' < n * n)) →
  C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) →
  2 ^ (b * c) ≤ 8 * F ^ 2 * (W + 2) := by
  intro n k b c F W C hb hk hn hstruct hdec
  by_cases hc0 : c = 0
  · subst hc0

    have hk3 : 3 ≤ k := by omega
    have hkn : k ≤ n := by omega
    have hFpos : 1 ≤ F := by
      by_contra hF0
      have hF_eq0 : F = 0 := by omega

      have hno_empty : C.eval (List.replicate (n * n) false) = false := by
        cases hv : C.eval (List.replicate (n * n) false)
        · rfl
        · exfalso
          rcases (hdec _ (List.length_replicate ..)).mp hv with ⟨S, hcard, hedge⟩
          have h1 : 1 < S.card := by omega
          rcases Finset.one_lt_card.mp h1 with ⟨u, hu, v, hv', huv⟩
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · have h := hedge u hu v hv' hlt; simp [List.getD] at h
          · have h := hedge v hv' u hu hgt; simp [List.getD] at h

      have hyes_full : C.eval (List.replicate (n * n) true) = true := by
        rw [hdec _ (List.length_replicate ..)]
        obtain ⟨S, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
        refine ⟨S, hcard, fun u _ v _ _ => ?_⟩
        have hlt : u.val * n + v.val < n * n := by have := u.isLt; have := v.isLt; nlinarith
        simp [List.getD, hlt]
      by_cases hout_lt : C.output < n * n
      ·
        let x1 : List Bool := List.ofFn fun idx : Fin (n * n) => decide (idx.val = C.output)
        have hx1_len : x1.length = n * n := by simp [x1]
        have hx1_ev : C.eval x1 = true := by
          unfold Circuit.eval Circuit.wires
          rw [wires_getD_lt_foldl C.gates x1 C.output (by rw [hx1_len]; exact hout_lt)]
          simp [x1, List.getD, hout_lt]
        rcases (hdec x1 hx1_len).mp hx1_ev with ⟨S, hcard, hedge⟩
        have h1 : 1 < S.card := by omega
        rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b', hb', hab⟩
        have h2 : (S.erase a |>.erase b').Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have hc : (S.erase a |>.erase b').card = 0 := by rw [hemp]; rfl
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb'⟩), Finset.card_erase_of_mem ha] at hc
          omega
        rcases h2 with ⟨d, hd⟩
        have hdb : d ≠ b' := (Finset.mem_erase.mp hd).1
        have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
        have hdS : d ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
        have htriple : ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u < v ∧ v < w := by
          rcases lt_or_gt_of_ne hab with h1' | h1'
          · rcases lt_or_gt_of_ne hda with h2' | h2'
            · exact ⟨d, hdS, a, ha, b', hb', h2', h1'⟩
            · rcases lt_or_gt_of_ne hdb with h3' | h3'
              · exact ⟨a, ha, d, hdS, b', hb', h2', h3'⟩
              · exact ⟨a, ha, b', hb', d, hdS, h1', h3'⟩
          · rcases lt_or_gt_of_ne hdb with h2' | h2'
            · exact ⟨d, hdS, b', hb', a, ha, h2', h1'⟩
            · rcases lt_or_gt_of_ne hda with h3' | h3'
              · exact ⟨b', hb', d, hdS, a, ha, h2', h3'⟩
              · exact ⟨b', hb', a, ha, d, hdS, h1', h3'⟩
        rcases htriple with ⟨u, hu, v, hv, w, hw, huv, hvw⟩
        have he1 := hedge u hu v hv huv
        have he2 := hedge u hu w hw (lt_trans huv hvw)
        have hlt1 : u.val * n + v.val < n * n := by have := u.isLt; have := v.isLt; nlinarith
        have hlt2 : u.val * n + w.val < n * n := by have := u.isLt; have := w.isLt; nlinarith
        simp [x1, List.getD, hlt1] at he1
        simp [x1, List.getD, hlt2] at he2
        have : v.val < w.val := hvw
        omega
      · by_cases hout_ge : n * n + C.gates.length ≤ C.output
        · unfold Circuit.eval Circuit.wires at hyes_full
          have hwl : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.replicate (n * n) true)).length = n * n + C.gates.length := by
            rw [wires_len_foldl, List.length_replicate]
          have hge' : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.replicate (n * n) true)).length ≤ C.output := by rw [hwl]; exact hout_ge
          rw [List.getD, List.getElem?_eq_none hge'] at hyes_full
          exact absurd hyes_full (by decide)
        · let j := C.output - n * n
          have hjlt : j < C.gates.length := by omega
          let g := C.gates[j]
          have hgs : C.gates[j]? = some g := List.getElem?_eq_getElem hjlt
          have hglen : g.inputs.length ≤ F := (hstruct j g hgs).1 (by omega) |>.2
          have hnil : g.inputs = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hconst : ∀ x : List Bool, x.length = n * n → C.eval x = g.op.eval [] := fun x hx => by
            unfold Circuit.eval
            have hjeq : C.output = x.length + j := by rw [hx]; omega
            rw [hjeq, wires_getD_gate C x j g hgs, hnil]; rfl
          rw [hconst _ (List.length_replicate ..)] at hno_empty hyes_full
          rw [hno_empty] at hyes_full
          exact absurd hyes_full (by decide)
    simp only [Nat.mul_zero, pow_zero]
    have : 1 ≤ F ^ 2 := by nlinarith
    nlinarith
  · have hm : 1 ≤ b * c := by
      have hc1 : 1 ≤ c := by omega
      nlinarith
    refine disc_bound_of_encoding (m := b * c) (N := n * n) (F := F) (W := W) C
      (gadgetEnc n k b c) hm (gadgetEnc_len n k b c) (gadgetEnc_single_side n k b c) hstruct ?_
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [hdec (gadgetEnc n k b c x y) (gadgetEnc_len n k b c x y)]
    exact gadgetEnc_clique_iff hb hk hn x y

end PEqualNP.Outside.L_clb_729

theorem PEqualNP.Outside.L_clb_729 :
∀ (n k b c F W : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ b → b + 2 ≤ k → 2 + 2 * b * 4 ^ c + (k - 2 - b) ≤ n →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (n * n + j = C.output → g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.maj} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ F) ∧
    (n * n + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < n * n ∨ n * n + j ≤ i ∨
      ∃ h : PEqualNP.CircuitLowerBounds.Gate, C.gates[i - n * n]? = some h ∧ h.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ ∀ i' ∈ h.inputs, i' < n * n)) →
  C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) →
  2 ^ (b * c) ≤ 8 * F ^ 2 * (W + 2) := PEqualNP.Outside.L_clb_729.main
