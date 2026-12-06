import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30374_aux

open Finset

private abbrev V := Fin 13
private abbrev Graph := V → Finset V

private def ofLists (M : List (List ℕ)) : Graph :=
  fun v => univ.filter fun w => w.val ∈ M.getD v.val []

private def addEdge (G : Graph) (v w : V) : Graph :=
  Function.update G v (insert w (G v))

private inductive Tree : Type
  | fail : Tree
  | leaf : ℕ → Tree
  | branch : V → (V → Tree) → Tree

private def stable (G : Graph) (s t : V) (mask : ℕ) : Prop :=
  mask.testBit s.val = true ∧ mask.testBit t.val = false ∧
    ∀ v : V, ∃ w ∈ G v, mask.testBit w.val = mask.testBit v.val

private instance (G : Graph) (s t : V) (mask : ℕ) : Decidable (stable G s t mask) := by
  unfold stable
  infer_instance

private def check (s t : V) : Tree → Graph → Bool
  | .fail, _ => false
  | .leaf mask, G => decide (stable G s t mask)
  | .branch v children, G =>
    decide ((G v).card < 3) &&
      (List.ofFn (fun w : V =>
        if w ≠ v ∧ w ∉ G v then check s t (children w) (addEdge G v w) else true)).all id

private theorem find_partition {s t : V} (tree : Tree) {G M : Graph}
    (size : ∀ v, 3 ≤ (M v).card) (noLoop : ∀ v, v ∉ M v) (included : ∀ v, G v ⊆ M v)
    (good : check s t tree G = true) : ∃ mask, stable M s t mask := by
  induction tree generalizing G with
  | fail => simp [check] at good
  | leaf mask =>
    have h : stable G s t mask := of_decide_eq_true good
    refine ⟨mask, h.1, h.2.1, fun v => ?_⟩
    obtain ⟨w, hw, eq⟩ := h.2.2 v
    exact ⟨w, included v hw, eq⟩
  | branch v children ih =>
    simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at good
    obtain ⟨w, hw, fresh⟩ := exists_mem_notMem_of_card_lt_card (good.1.trans_le (size v))
    have distinct : w ≠ v := fun eq => noLoop v (eq ▸ hw)
    have edgeOK : w ≠ v ∧ w ∉ G v := ⟨distinct, fresh⟩
    apply ih w (G := addEdge G v w) ?_ ?_
    · intro u
      by_cases same : u = v
      · subst u
        simpa [addEdge] using insert_subset hw (included v)
      · simpa [addEdge, Function.update_of_ne same] using included u
    · have m : (if w ≠ v ∧ w ∉ G v then check s t (children w) (addEdge G v w) else true) ∈
          List.ofFn (fun w : V =>
            if w ≠ v ∧ w ∉ G v then check s t (children w) (addEdge G v w) else true) :=
        List.mem_ofFn.mpr ⟨w, rfl⟩
      have h := (List.all_eq_true.mp good.2) _ m
      simpa only [id_eq, ite_eq_left edgeOK] using h

private theorem from_partition (M : List (List ℕ)) (mask : ℕ) {s t : V}
    (h : stable (ofLists M) s t mask) :
    ∃ p q : ℕ → ℕ, p 0 = s.val ∧ q 0 = t.val ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      ∀ i j : ℕ, p i ≠ q j := by
  choose move edge eq using h.2.2
  let walk (a : V) : ℕ → V := Nat.rec a (fun _ v => move v)
  have stays (a : V) (i : ℕ) : mask.testBit (walk a i).val = mask.testBit a.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (eq (walk a i)).trans ih
  refine ⟨fun i => (walk s i).val, fun i => (walk t i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(mem_filter.mp (edge (walk s i))).2, (mem_filter.mp (edge (walk t i))).2⟩
  · intro i j same
    have eqMask := congrArg mask.testBit same
    rw [stays s i, stays t j, h.1, h.2.1] at eqMask
    contradiction

private theorem lift_completion (N : List (List ℕ)) (s t : V) (tree : Tree)
    (hTree : check s t tree (ofLists N) = true) :
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 →
        (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
          (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = s.val ∧ q 0 = t.val ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        ∀ i j : ℕ, p i ≠ q j := by
  intro M _ premise
  have embed (v : V) : ofLists N v ⊆ ofLists M v := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (premise v.val v.isLt).1 w.val (mem_filter.mp hw).2⟩
  have noLoop (v : V) : v ∉ ofLists M v :=
    fun h => ((premise v.val v.isLt).2.1 v.val (mem_filter.mp h).2).2 rfl
  have size (v : V) : 3 ≤ (ofLists M v).card := by
    let val : V ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have eq : (ofLists M v).map val = (M.getD v.val []).toFinset := by
      ext u
      constructor
      · intro h
        obtain ⟨w, hw, rfl⟩ := mem_map.mp h
        exact List.mem_toFinset.mpr (mem_filter.mp hw).2
      · intro h
        have hu := List.mem_toFinset.mp h
        have hv := ((premise v.val v.isLt).2.1 u hu).1
        exact mem_map.mpr ⟨⟨u, hv⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
    have h := (premise v.val v.isLt).2.2
    rw [← eq, card_map] at h
    exact h
  obtain ⟨mask, hMask⟩ := find_partition tree size noLoop embed hTree
  exact from_partition M mask hMask


private def original : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [0, 6]]

private def certificate : Tree :=
  (Tree.branch 2 (fun w => ([Tree.leaf 3162,
(Tree.branch 6 (fun w => ([Tree.fail,
Tree.fail,
Tree.leaf 7211,
Tree.leaf 88,
Tree.leaf 88,
Tree.leaf 120,
Tree.fail,
Tree.leaf 7211,
Tree.leaf 7211,
Tree.leaf 7211,
Tree.leaf 3160,
Tree.leaf 2136,
Tree.leaf 4216] : List Tree).getD w.val Tree.fail)),
Tree.fail,
Tree.fail,
Tree.fail,
Tree.leaf 3162,
(Tree.branch 4 (fun w => ([Tree.leaf 3178,
Tree.leaf 3098,
Tree.leaf 3178,
Tree.leaf 24,
Tree.fail,
Tree.fail,
Tree.fail,
Tree.leaf 3178,
Tree.leaf 3178,
Tree.leaf 3178,
Tree.leaf 3096,
Tree.leaf 2072,
Tree.leaf 3178] : List Tree).getD w.val Tree.fail)),
Tree.leaf 3162,
Tree.leaf 3162,
Tree.leaf 3162,
(Tree.branch 6 (fun w => ([Tree.fail,
Tree.fail,
Tree.leaf 7211,
Tree.leaf 88,
Tree.leaf 88,
Tree.leaf 120,
Tree.fail,
Tree.leaf 7211,
Tree.leaf 7211,
Tree.leaf 7211,
(Tree.branch 1 (fun w => ([Tree.leaf 3164,
Tree.fail,
Tree.fail,
Tree.leaf 90,
Tree.leaf 90,
Tree.leaf 122,
Tree.leaf 90,
Tree.leaf 3164,
Tree.leaf 3164,
Tree.leaf 602,
Tree.fail,
Tree.leaf 2138,
Tree.leaf 3164] : List Tree).getD w.val Tree.fail)),
Tree.leaf 2136,
Tree.leaf 4216] : List Tree).getD w.val Tree.fail)),
(Tree.branch 10 (fun w => ([Tree.leaf 5243,
Tree.leaf 1114,
Tree.fail,
Tree.leaf 1114,
Tree.leaf 1114,
Tree.leaf 1146,
Tree.leaf 1114,
(Tree.branch 0 (fun w => ([Tree.fail,
Tree.fail,
Tree.leaf 6189,
Tree.leaf 4137,
Tree.leaf 4153,
Tree.leaf 4137,
Tree.leaf 4217,
Tree.fail,
Tree.leaf 6445,
Tree.leaf 6957,
Tree.leaf 7209,
Tree.leaf 6185,
Tree.leaf 4137] : List Tree).getD w.val Tree.fail)),
(Tree.branch 6 (fun w => ([Tree.fail,
Tree.fail,
Tree.leaf 2140,
Tree.leaf 88,
Tree.leaf 88,
Tree.leaf 120,
Tree.fail,
Tree.leaf 7211,
Tree.leaf 7211,
Tree.leaf 7211,
(Tree.branch 1 (fun w => ([Tree.leaf 3164,
Tree.fail,
Tree.fail,
Tree.leaf 90,
Tree.leaf 90,
Tree.leaf 122,
Tree.leaf 90,
Tree.leaf 3164,
Tree.leaf 3164,
Tree.leaf 602,
Tree.fail,
Tree.leaf 6187,
Tree.leaf 3164] : List Tree).getD w.val Tree.fail)),
Tree.leaf 2140,
Tree.leaf 4216] : List Tree).getD w.val Tree.fail)),
Tree.leaf 1626,
Tree.fail,
Tree.fail,
Tree.leaf 5242] : List Tree).getD w.val Tree.fail)),
Tree.leaf 3162] : List Tree).getD w.val Tree.fail))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem checked : check 3 7 certificate (ofLists original) = true := by decide

end PEqualNP.Outside.L_lib_30374_aux

theorem PEqualNP.Outside.L_lib_30374 :
  let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [0, 6]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  exact PEqualNP.Outside.L_lib_30374_aux.lift_completion PEqualNP.Outside.L_lib_30374_aux.original 3 7
    PEqualNP.Outside.L_lib_30374_aux.certificate PEqualNP.Outside.L_lib_30374_aux.checked
