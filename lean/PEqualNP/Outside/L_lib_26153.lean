import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26153 : (∀ (N : List (List ℕ)),
  let n : ℕ := N.length
  let M : List (List ℕ) := N ++ [List.range n, List.range n]
  (∀ w : ℕ, w < n → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < n)) →
  ((∃ p q : ℕ → ℕ, p 0 = n ∧ q 0 = n + 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) ↔
   (∃ p q : ℕ → ℕ, p 0 < n ∧ q 0 < n ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)))) := by
  intro N
  dsimp only
  intro hN

  have hlow : ∀ v : ℕ, v < N.length →
      (N ++ [List.range N.length, List.range N.length]).getD v [] = N.getD v [] := by
    clear * -
    grind

  have hat0 : (N ++ [List.range N.length, List.range N.length]).getD N.length [] =
      List.range N.length := by
    clear * -
    simp_all only [List.getD_eq_getElem?_getD, List.length_append, List.length_cons, List.length_nil, zero_add,
    Nat.reduceAdd, lt_add_iff_pos_right, Order.lt_two_iff, zero_le, getElem?_pos, Std.le_refl,
    List.getElem_append_right, tsub_self, List.getElem_cons_zero, Option.getD_some]

  have hat1 : (N ++ [List.range N.length, List.range N.length]).getD (N.length + 1) [] =
      List.range N.length := by
    clear * -
    simp_all only [List.getD_eq_getElem?_getD, List.length_append, List.length_cons, List.length_nil, zero_add,
    Nat.reduceAdd, add_lt_add_iff_left, Order.lt_two_iff, Std.le_refl, getElem?_pos, le_add_iff_nonneg_right, zero_le,
    List.getElem_append_right, add_tsub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, Option.getD_some]

  have hclos : ∀ r : ℕ → ℕ, r 0 < N.length →
      (∀ i : ℕ, r i < N.length → r (i + 1) ∈ N.getD (r i) []) → ∀ i : ℕ, r i < N.length := by
    intro r h0 hs i
    induction i with
    | zero => exact h0
    | succ k ih =>

      clear * - hN hs ih
      simp_all only [List.getD_eq_getElem?_getD, getElem?_pos, Option.getD_some, ne_eq]
      (grind only [Nat.lt_of_succ_lt_succ])
  constructor
  · rintro ⟨p, q, hp0, hq0, hs, hd⟩

    obtain ⟨hp1, hq1⟩ : p 1 < N.length ∧ q 1 < N.length := by
      clear * - hp0 hq0 hs hat0 hat1
      grind

    obtain ⟨hps, hqs⟩ :
        (∀ i : ℕ, p (i + 1) < N.length → p (i + 1 + 1) ∈ N.getD (p (i + 1)) []) ∧
        (∀ i : ℕ, q (i + 1) < N.length → q (i + 1 + 1) ∈ N.getD (q (i + 1)) []) := by
      clear * - hs hlow
      simp_all only [List.getD_eq_getElem?_getD, getElem?_pos, Option.getD_some]
      (grind only [CoxeterSystem.getD_rightInvSeq])
    have hpb : ∀ i : ℕ, p (i + 1) < N.length := hclos (fun i => p (i + 1)) hp1 hps
    have hqb : ∀ i : ℕ, q (i + 1) < N.length := hclos (fun i => q (i + 1)) hq1 hqs
    refine ⟨fun i => p (i + 1), fun i => q (i + 1), hp1, hq1, ?_, ?_⟩
    · show ∀ i : ℕ, p (i + 1 + 1) ∈ N.getD (p (i + 1)) [] ∧ q (i + 1 + 1) ∈ N.getD (q (i + 1)) []

      clear * - hps hqs hpb hqb
      intro i
      simp_all only [List.getD_eq_getElem?_getD, getElem?_pos, Option.getD_some, forall_const, and_self]
    · show ∀ i j : ℕ, p (i + 1) ≠ q (j + 1)

      clear * - hd
      intro i j
      simp_all only [ne_eq, not_false_eq_true]
  · rintro ⟨p, q, hp0, hq0, hs, hd⟩
    have hpb : ∀ i : ℕ, p i < N.length := hclos p hp0 (fun i _ => (hs i).1)
    have hqb : ∀ i : ℕ, q i < N.length := hclos q hq0 (fun i _ => (hs i).2)
    refine ⟨fun i => Nat.casesOn i N.length p, fun i => Nat.casesOn i (N.length + 1) q,
      rfl, rfl, ?_, ?_⟩
    · intro i
      cases i with
      | zero =>
        show p 0 ∈ (N ++ [List.range N.length, List.range N.length]).getD N.length [] ∧
          q 0 ∈ (N ++ [List.range N.length, List.range N.length]).getD (N.length + 1) []

        clear * - hpb hqb hat0 hat1
        simp_all only [List.getD_eq_getElem?_getD, List.length_append, List.length_cons, List.length_nil, zero_add,
        Nat.reduceAdd, lt_add_iff_pos_right, Order.lt_two_iff, zero_le, getElem?_pos, Std.le_refl,
        List.getElem_append_right, tsub_self, List.getElem_cons_zero, Option.getD_some, add_lt_add_iff_left,
        le_add_iff_nonneg_right, add_tsub_cancel_left, List.getElem_cons_succ, List.mem_range, and_self]
      | succ k =>
        show p (k + 1) ∈ (N ++ [List.range N.length, List.range N.length]).getD (p k) [] ∧
          q (k + 1) ∈ (N ++ [List.range N.length, List.range N.length]).getD (q k) []

        clear * - hs hpb hqb hlow
        simp_all only [List.getD_eq_getElem?_getD, getElem?_pos, Option.getD_some, and_self]
    · intro i j
      cases i with
      | zero =>
        cases j with
        | zero =>
          show N.length ≠ N.length + 1

          clear * -
          simp_all only [ne_eq, Nat.left_eq_add, one_ne_zero, not_false_eq_true]
        | succ j =>
          show N.length ≠ q j

          clear * - hqb
          simp_all only [ne_eq]
          (grind only [ne_of_lt])
      | succ i =>
        cases j with
        | zero =>
          show p i ≠ N.length + 1

          clear * - hpb
          simp_all only [ne_eq]
          (grind only [Nat.succ_sub])
        | succ j =>
          show p i ≠ q j
          exact hd i j
