import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.Grant135919
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def size8 : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

theorem size8Control : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 8 ∧ C.depth 6 = 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (262706171014380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨size8, ?_, ?_, by decide, by decide, ?_⟩
  · simp [FanInTwo, size8]
  · intro j hj
    change j < 8 at hj
    interval_cases j <;> decide +kernel
  · decide +kernel

def depth4 : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [14, 13]⟩], 15⟩

theorem depth4Control : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 10 ∧ C.depth 6 = 4 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (262706171014380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨depth4, ?_, ?_, by decide, by decide, ?_⟩
  · simp [FanInTwo, depth4]
  · intro j hj
    change j < 10 at hj
    interval_cases j <;> decide +kernel
  · decide +kernel

end PEqualNP.Outside.Grant135919
