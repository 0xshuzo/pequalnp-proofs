import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18820
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def witness : Circuit := ⟨[⟨GateOp.or, [0, 16]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.or, [4, 20]⟩, ⟨GateOp.or, [5, 21]⟩, ⟨GateOp.or, [6, 22]⟩, ⟨GateOp.or, [7, 23]⟩, ⟨GateOp.or, [8, 24]⟩, ⟨GateOp.or, [9, 25]⟩, ⟨GateOp.or, [10, 26]⟩, ⟨GateOp.or, [11, 27]⟩, ⟨GateOp.or, [12, 28]⟩, ⟨GateOp.or, [13, 29]⟩, ⟨GateOp.or, [14, 30]⟩, ⟨GateOp.or, [15, 31]⟩, ⟨GateOp.or, [32, 33]⟩, ⟨GateOp.or, [48, 34]⟩, ⟨GateOp.or, [49, 35]⟩, ⟨GateOp.or, [50, 36]⟩, ⟨GateOp.or, [37, 38]⟩, ⟨GateOp.or, [52, 39]⟩, ⟨GateOp.or, [53, 40]⟩, ⟨GateOp.or, [54, 41]⟩, ⟨GateOp.or, [42, 43]⟩, ⟨GateOp.or, [56, 44]⟩, ⟨GateOp.or, [57, 45]⟩, ⟨GateOp.or, [58, 46]⟩, ⟨GateOp.or, [32, 37]⟩, ⟨GateOp.or, [60, 42]⟩, ⟨GateOp.or, [33, 38]⟩, ⟨GateOp.or, [62, 43]⟩, ⟨GateOp.or, [34, 39]⟩, ⟨GateOp.or, [64, 44]⟩, ⟨GateOp.or, [35, 40]⟩, ⟨GateOp.or, [66, 45]⟩, ⟨GateOp.or, [36, 41]⟩, ⟨GateOp.or, [68, 46]⟩, ⟨GateOp.and, [51, 55]⟩, ⟨GateOp.or, [51, 55]⟩, ⟨GateOp.and, [71, 59]⟩, ⟨GateOp.or, [70, 72]⟩, ⟨GateOp.or, [61, 63]⟩, ⟨GateOp.or, [65, 67]⟩, ⟨GateOp.or, [74, 75]⟩, ⟨GateOp.and, [61, 63]⟩, ⟨GateOp.and, [65, 67]⟩, ⟨GateOp.and, [74, 75]⟩, ⟨GateOp.and, [76, 69]⟩, ⟨GateOp.or, [77, 78]⟩, ⟨GateOp.or, [81, 79]⟩, ⟨GateOp.or, [82, 80]⟩, ⟨GateOp.or, [73, 83]⟩, ⟨GateOp.or, [84, 47]⟩], 85⟩
theorem mono : Monotone2 witness := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem rep : Represents (fun u v : Fin 16 => decide (u ≠ v ∨ u.val = 15)) witness := by decide +kernel
end PEqualNP.Outside.L_meta_18820

theorem PEqualNP.Outside.Grant1795978009OneHole : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 16 => decide (u ≠ v ∨ u.val = 15)) 54 :=
  ⟨PEqualNP.Outside.L_meta_18820.witness,PEqualNP.Outside.L_meta_18820.mono,by decide,PEqualNP.Outside.L_meta_18820.rep⟩
