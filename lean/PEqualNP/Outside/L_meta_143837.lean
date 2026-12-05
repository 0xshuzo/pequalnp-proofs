import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143837
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 3]⟩], 9⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (11529390970076430336 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390970076430336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_143837

theorem PEqualNP.Outside.L_meta_143837 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390970076430336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  PEqualNP.Outside.L_meta_143837.main
