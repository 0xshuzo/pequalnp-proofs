import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18972

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C18972 : Circuit :=
  ⟨[
  ⟨GateOp.and, [1, 5]⟩,
  ⟨GateOp.and, [2, 6]⟩,
  ⟨GateOp.and, [3, 7]⟩,
  ⟨GateOp.and, [4, 8]⟩,
  ⟨GateOp.or, [15, 16]⟩,
  ⟨GateOp.or, [19, 17]⟩,
  ⟨GateOp.or, [20, 18]⟩,
  ⟨GateOp.and, [0, 21]⟩,
  ⟨GateOp.and, [2, 9]⟩,
  ⟨GateOp.and, [3, 10]⟩,
  ⟨GateOp.and, [4, 11]⟩,
  ⟨GateOp.or, [23, 24]⟩,
  ⟨GateOp.or, [26, 25]⟩,
  ⟨GateOp.and, [1, 27]⟩,
  ⟨GateOp.and, [6, 9]⟩,
  ⟨GateOp.and, [7, 10]⟩,
  ⟨GateOp.and, [8, 11]⟩,
  ⟨GateOp.or, [29, 30]⟩,
  ⟨GateOp.or, [32, 31]⟩,
  ⟨GateOp.and, [5, 33]⟩,
  ⟨GateOp.and, [2, 3]⟩,
  ⟨GateOp.and, [6, 7]⟩,
  ⟨GateOp.and, [9, 10]⟩,
  ⟨GateOp.and, [13, 14]⟩,
  ⟨GateOp.or, [35, 36]⟩,
  ⟨GateOp.or, [39, 37]⟩,
  ⟨GateOp.or, [40, 38]⟩,
  ⟨GateOp.and, [12, 41]⟩,
  ⟨GateOp.and, [2, 4]⟩,
  ⟨GateOp.and, [6, 8]⟩,
  ⟨GateOp.and, [9, 11]⟩,
  ⟨GateOp.or, [43, 44]⟩,
  ⟨GateOp.or, [46, 45]⟩,
  ⟨GateOp.and, [13, 47]⟩,
  ⟨GateOp.and, [3, 4]⟩,
  ⟨GateOp.and, [7, 8]⟩,
  ⟨GateOp.and, [10, 11]⟩,
  ⟨GateOp.or, [49, 50]⟩,
  ⟨GateOp.or, [52, 51]⟩,
  ⟨GateOp.and, [14, 53]⟩,
  ⟨GateOp.or, [22, 28]⟩,
  ⟨GateOp.or, [55, 34]⟩,
  ⟨GateOp.or, [42, 48]⟩,
  ⟨GateOp.or, [57, 54]⟩,
  ⟨GateOp.not, [56]⟩,
  ⟨GateOp.not, [58]⟩,
  ⟨GateOp.and, [59, 60]⟩,
  ⟨GateOp.not, [61]⟩
], 62⟩

lemma C18972_fanin : FanInTwo C18972 := by
  intro g hg
  simp only [C18972, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by simp, by simp⟩

lemma C18972_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 15 C18972 := by
  intro j hj i hi
  have hj' : j < 48 := hj
  interval_cases j <;> simp [C18972, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> omega

lemma C18972_noDead :
    ∀ j < C18972.size, C18972.output = 15 + j ∨
      ∃ i < C18972.size, j < i ∧ 15 + j ∈ (C18972.gates.getD i ⟨GateOp.and, []⟩).inputs := by
  have h : ∀ j : Fin 48, C18972.output = 15 + j.val ∨
      ∃ i : Fin 48, j.val < i.val ∧ 15 + j.val ∈ (C18972.gates.getD i.val ⟨GateOp.and, []⟩).inputs := by
    decide
  intro j hj
  rcases h ⟨j, hj⟩ with h1 | ⟨i, hlt, hmem⟩
  · exact Or.inl h1
  · exact Or.inr ⟨i.val, i.isLt, hlt, hmem⟩

lemma C18972_noDoubleNot :
    ∀ g ∈ C18972.gates, g.op = GateOp.not → 15 ≤ g.inputs.headD 0 →
      (C18972.gates.getD (g.inputs.headD 0 - 15) ⟨GateOp.and, []⟩).op ≠ GateOp.not := by
  intro g hg hnot hge
  simp only [C18972, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [C18972] at hnot ⊢

lemma C18972_hasGateNot :
    ∃ g ∈ C18972.gates, g.op = GateOp.not ∧ 15 ≤ g.inputs.headD 0 := by
  refine ⟨⟨GateOp.not, [61]⟩, ?_, rfl, by decide⟩
  simp [C18972]

lemma C18972_eval (x : Fin 15 → Bool) :
    C18972.eval (List.ofFn x) =
      ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 0 && x 4 && x 8) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 1 && x 4 && x 11) || (x 2 && x 3 && x 12) || (x 2 && x 4 && x 13) || (x 3 && x 4 && x 14) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 5 && x 8 && x 11) || (x 6 && x 7 && x 12) || (x 6 && x 8 && x 13) || (x 7 && x 8 && x 14) || (x 9 && x 10 && x 12) || (x 9 && x 11 && x 13) || (x 10 && x 11 && x 14) || (x 12 && x 13 && x 14)) := by
  have h1 : C18972.eval (List.ofFn x) =
      !(!(
        ((x 0 && ((x 1 && x 5) || (x 2 && x 6) || (x 3 && x 7) || (x 4 && x 8))) ||
         (x 1 && ((x 2 && x 9) || (x 3 && x 10) || (x 4 && x 11))) ||
         (x 5 && ((x 6 && x 9) || (x 7 && x 10) || (x 8 && x 11))))
      ) && !(
        ((x 12 && ((x 2 && x 3) || (x 6 && x 7) || (x 9 && x 10) || (x 13 && x 14))) ||
         (x 13 && ((x 2 && x 4) || (x 6 && x 8) || (x 9 && x 11))) ||
         (x 14 && ((x 3 && x 4) || (x 7 && x 8) || (x 10 && x 11))))
      )) := by
    simp only [C18972, Circuit.eval, Circuit.wires, GateOp.eval, List.ofFn_succ, List.ofFn_zero,
      List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, Bool.and_true, Bool.or_false, id_eq, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    rfl
  rw [h1]
  simp only [Bool.not_and, Bool.not_not, Bool.and_or_distrib_left, Bool.and_or_distrib_right]
  ac_rfl

theorem L_meta_18972_body :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 15 C ∧ C.size ≤ 48 ∧ (∀ x : Fin 15 → Bool, C.eval (List.ofFn x) = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 0 && x 4 && x 8) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 1 && x 4 && x 11) || (x 2 && x 3 && x 12) || (x 2 && x 4 && x 13) || (x 3 && x 4 && x 14) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 5 && x 8 && x 11) || (x 6 && x 7 && x 12) || (x 6 && x 8 && x 13) || (x 7 && x 8 && x 14) || (x 9 && x 10 && x 12) || (x 9 && x 11 && x 13) || (x 10 && x 11 && x 14) || (x 12 && x 13 && x 14))) ∧ (∀ j < C.size, C.output = 15 + j ∨ ∃ i < C.size, j < i ∧ 15 + j ∈ (C.gates.getD i ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).inputs) ∧ (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → 15 ≤ g.inputs.headD 0 → (C.gates.getD (g.inputs.headD 0 - 15) ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not) ∧ (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ 15 ≤ g.inputs.headD 0) :=
  ⟨C18972, C18972_fanin, C18972_readsBack, by decide, C18972_eval, C18972_noDead, C18972_noDoubleNot, C18972_hasGateNot⟩

end PEqualNP.Outside.L_meta_18972

theorem PEqualNP.Outside.L_meta_18972 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 15 C ∧ C.size ≤ 48 ∧ (∀ x : Fin 15 → Bool, C.eval (List.ofFn x) = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 0 && x 4 && x 8) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 1 && x 4 && x 11) || (x 2 && x 3 && x 12) || (x 2 && x 4 && x 13) || (x 3 && x 4 && x 14) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 5 && x 8 && x 11) || (x 6 && x 7 && x 12) || (x 6 && x 8 && x 13) || (x 7 && x 8 && x 14) || (x 9 && x 10 && x 12) || (x 9 && x 11 && x 13) || (x 10 && x 11 && x 14) || (x 12 && x 13 && x 14))) ∧ (∀ j < C.size, C.output = 15 + j ∨ ∃ i < C.size, j < i ∧ 15 + j ∈ (C.gates.getD i ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).inputs) ∧ (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → 15 ≤ g.inputs.headD 0 → (C.gates.getD (g.inputs.headD 0 - 15) ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not) ∧ (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ 15 ≤ g.inputs.headD 0) :=
  PEqualNP.Outside.L_meta_18972.L_meta_18972_body