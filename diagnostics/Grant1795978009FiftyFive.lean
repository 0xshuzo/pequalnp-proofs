import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18820
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def witness : Circuit := ⟨[⟨GateOp.or, [0, 16]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.or, [4, 20]⟩, ⟨GateOp.or, [5, 21]⟩, ⟨GateOp.or, [6, 22]⟩, ⟨GateOp.or, [7, 23]⟩, ⟨GateOp.or, [8, 24]⟩, ⟨GateOp.or, [9, 25]⟩, ⟨GateOp.or, [10, 26]⟩, ⟨GateOp.or, [11, 27]⟩, ⟨GateOp.or, [12, 28]⟩, ⟨GateOp.or, [13, 29]⟩, ⟨GateOp.or, [14, 30]⟩, ⟨GateOp.or, [15, 31]⟩, ⟨GateOp.or, [32, 33]⟩, ⟨GateOp.or, [48, 34]⟩, ⟨GateOp.or, [49, 35]⟩, ⟨GateOp.or, [36, 37]⟩, ⟨GateOp.or, [51, 38]⟩, ⟨GateOp.or, [52, 39]⟩, ⟨GateOp.or, [40, 41]⟩, ⟨GateOp.or, [54, 42]⟩, ⟨GateOp.or, [55, 43]⟩, ⟨GateOp.or, [44, 45]⟩, ⟨GateOp.or, [57, 46]⟩, ⟨GateOp.or, [58, 47]⟩, ⟨GateOp.or, [32, 36]⟩, ⟨GateOp.or, [60, 40]⟩, ⟨GateOp.or, [61, 44]⟩, ⟨GateOp.or, [33, 37]⟩, ⟨GateOp.or, [63, 41]⟩, ⟨GateOp.or, [64, 45]⟩, ⟨GateOp.or, [34, 38]⟩, ⟨GateOp.or, [66, 42]⟩, ⟨GateOp.or, [67, 46]⟩, ⟨GateOp.or, [35, 39]⟩, ⟨GateOp.or, [69, 43]⟩, ⟨GateOp.or, [70, 47]⟩, ⟨GateOp.and, [50, 53]⟩, ⟨GateOp.and, [56, 59]⟩, ⟨GateOp.or, [50, 53]⟩, ⟨GateOp.or, [56, 59]⟩, ⟨GateOp.and, [74, 75]⟩, ⟨GateOp.or, [72, 73]⟩, ⟨GateOp.or, [77, 76]⟩, ⟨GateOp.and, [62, 65]⟩, ⟨GateOp.and, [68, 71]⟩, ⟨GateOp.or, [62, 65]⟩, ⟨GateOp.or, [68, 71]⟩, ⟨GateOp.and, [81, 82]⟩, ⟨GateOp.or, [79, 80]⟩, ⟨GateOp.or, [84, 83]⟩, ⟨GateOp.or, [78, 85]⟩], 86⟩
theorem mono : Monotone2 witness := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem rep : Represents (fun u v : Fin 16 => decide (u ≠ v)) witness := by decide +kernel
end PEqualNP.Outside.L_meta_18820

theorem PEqualNP.Outside.Grant1795978009FiftyFive : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 16 => decide (u ≠ v)) 55 :=
  ⟨PEqualNP.Outside.L_meta_18820.witness,PEqualNP.Outside.L_meta_18820.mono,by decide,PEqualNP.Outside.L_meta_18820.rep⟩
