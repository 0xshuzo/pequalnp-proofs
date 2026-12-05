import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144807

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩
  ], 10⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma sz : wit.size ≤ 5 := by decide

lemma vecEq (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 100000 in
lemma evAll : ∀ (v0 v1 v2 v3 v4 v5 : Bool),
    wit.eval (List.ofFn ![v0, v1, v2, v3, v4, v5]) = (18412967080782462976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![v0, v1, v2, v3, v4, v5]) := by
  decide +kernel

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18412967080782462976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨wit, fan, sz, fun x => ?_⟩
  rw [vecEq x]
  exact evAll (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_144807

theorem PEqualNP.Outside.L_meta_144807 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18412967080782462976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  PEqualNP.Outside.L_meta_144807.main
