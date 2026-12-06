import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30784_aux

open Finset

private abbrev V := Fin 22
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
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 →
        (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
          (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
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


private def original : List (List ℕ) := [[1, 2], [9, 10], [3, 4], [11, 12], [14, 15], [16, 17, 21], [7, 8], [8, 19], [0, 20], [2, 3, 10], [2, 3], [4, 12, 13], [4, 5, 13], [4, 5], [5, 6, 15], [5, 6], [6, 17, 18], [6, 7, 18], [6, 7], [0, 8], [0, 1], [6, 17, 18]]

private def certificate : Tree :=
  (Tree.branch 6 (fun w => ([Tree.leaf 1184682,
(Tree.branch 20 (fun w => ([Tree.fail,
Tree.fail,
Tree.leaf 660139,
Tree.leaf 1184168,
Tree.leaf 660139,
Tree.leaf 1180064,
Tree.leaf 660139,
Tree.leaf 1048960,
Tree.leaf 660139,
Tree.leaf 660651,
Tree.leaf 660139,
Tree.leaf 660139,
Tree.leaf 666283,
Tree.leaf 660139,
Tree.leaf 660139,
Tree.leaf 660139,
Tree.leaf 660139,
Tree.leaf 856747,
Tree.leaf 660139,
Tree.leaf 1573248,
Tree.fail,
Tree.leaf 660139] : List Tree).getD w.val Tree.fail)),
Tree.leaf 1184682,
(Tree.branch 10 (fun w => ([Tree.leaf 1574275,
Tree.leaf 659629,
Tree.fail,
Tree.fail,
Tree.leaf 659629,
Tree.leaf 1181090,
Tree.leaf 659629,
Tree.leaf 1049986,
Tree.leaf 659629,
Tree.leaf 659629,
Tree.fail,
Tree.leaf 659629,
Tree.leaf 665773,
Tree.leaf 659629,
Tree.leaf 659629,
Tree.leaf 659629,
Tree.leaf 659629,
Tree.leaf 856237,
Tree.leaf 659629,
Tree.leaf 1574274,
Tree.leaf 659629,
Tree.leaf 659629] : List Tree).getD w.val Tree.fail)),
Tree.leaf 1184682,
(Tree.branch 13 (fun w => ([Tree.leaf 1584011,
Tree.leaf 671925,
Tree.leaf 1585039,
Tree.leaf 671925,
Tree.fail,
Tree.fail,
Tree.leaf 671925,
Tree.leaf 1059722,
Tree.leaf 671925,
Tree.leaf 671925,
Tree.leaf 671925,
Tree.leaf 671925,
Tree.leaf 671925,
Tree.fail,
(Tree.branch 18 (fun w => ([Tree.leaf 1076170,
Tree.leaf 540885,
Tree.leaf 1076170,
Tree.leaf 540885,
Tree.leaf 1076170,
Tree.leaf 540885,
Tree.fail,
Tree.fail,
Tree.leaf 540885,
Tree.leaf 540885,
Tree.leaf 540885,
Tree.leaf 540885,
Tree.leaf 540885,
Tree.leaf 540885,
(Tree.branch 4 (fun w => ([Tree.leaf 524437,
Tree.leaf 1573783,
Tree.leaf 524437,
Tree.leaf 1576863,
Tree.fail,
Tree.leaf 655541,
Tree.leaf 524501,
Tree.leaf 524437,
Tree.leaf 524693,
Tree.leaf 524949,
Tree.leaf 525461,
Tree.leaf 526485,
Tree.leaf 528533,
Tree.leaf 532629,
Tree.fail,
Tree.fail,
Tree.leaf 590037,
Tree.leaf 655509,
Tree.leaf 786581,
Tree.leaf 524437,
Tree.leaf 1573269,
Tree.leaf 2621653] : List Tree).getD w.val Tree.fail)),
Tree.leaf 540885,
Tree.leaf 540885,
Tree.leaf 540885,
Tree.fail,
Tree.leaf 1076170,
Tree.leaf 540885,
Tree.leaf 540885] : List Tree).getD w.val Tree.fail)),
Tree.leaf 671925,
Tree.leaf 671925,
Tree.leaf 868533,
Tree.leaf 671925,
Tree.leaf 1584010,
Tree.leaf 671925,
Tree.leaf 671925] : List Tree).getD w.val Tree.fail)),
Tree.fail,
Tree.fail,
Tree.fail,
Tree.leaf 1185194,
Tree.leaf 1184682,
Tree.leaf 1184682,
Tree.leaf 1190826,
Tree.leaf 1184682,
Tree.leaf 1184682,
Tree.leaf 1184682,
Tree.leaf 1184682,
Tree.leaf 1381290,
Tree.leaf 1184682,
Tree.leaf 1184682,
(Tree.branch 8 (fun w => ([Tree.fail,
Tree.leaf 136106,
Tree.leaf 1708715,
Tree.leaf 135592,
Tree.leaf 1708715,
Tree.leaf 131488,
Tree.leaf 1708715,
Tree.leaf 384,
Tree.fail,
Tree.leaf 136104,
Tree.leaf 136616,
Tree.leaf 137640,
Tree.leaf 135584,
Tree.leaf 139680,
Tree.leaf 147872,
Tree.leaf 1708715,
Tree.leaf 196992,
Tree.leaf 131456,
Tree.leaf 262528,
Tree.leaf 524672,
Tree.fail,
Tree.leaf 1708715] : List Tree).getD w.val Tree.fail)),
Tree.leaf 1184682] : List Tree).getD w.val Tree.fail))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem checked : check 7 15 certificate (ofLists original) = true := by decide

end PEqualNP.Outside.L_lib_30784_aux

theorem PEqualNP.Outside.L_lib_30784 :
  let N : List (List ℕ) := [[1, 2], [9, 10], [3, 4], [11, 12], [14, 15], [16, 17, 21], [7, 8], [8, 19], [0, 20], [2, 3, 10], [2, 3], [4, 12, 13], [4, 5, 13], [4, 5], [5, 6, 15], [5, 6], [6, 17, 18], [6, 7, 18], [6, 7], [0, 8], [0, 1], [6, 17, 18]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  exact PEqualNP.Outside.L_lib_30784_aux.lift_completion PEqualNP.Outside.L_lib_30784_aux.original 7 15
    PEqualNP.Outside.L_lib_30784_aux.certificate PEqualNP.Outside.L_lib_30784_aux.checked
