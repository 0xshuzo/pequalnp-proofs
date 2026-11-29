import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19159
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def board (u v : Fin 5) : Bool := (7722878 : Nat).testBit (5*u.val+v.val)
def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [17, 12]⟩, ⟨.not, [18]⟩, ⟨.or, [17, 12]⟩, ⟨.and, [19, 20]⟩],21⟩

theorem smallSigned : FanInTwo witness ∧ witness.size = 12 ∧ Represents board witness := by
  refine ⟨?_,rfl,by decide +kernel⟩
  simp [FanInTwo,witness]

def smallMono : Circuit := ⟨[⟨.or, [9, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 6]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [13, 19]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [1, 22]⟩, ⟨.or, [7, 23]⟩, ⟨.and, [20, 24]⟩, ⟨.or, [25, 16]⟩],26⟩

theorem monoSeventeen : RepSizeAtMost board 17 := by
  exact ⟨smallMono,by simp [smallMono,Monotone2],by decide,by decide +kernel⟩

theorem thisBoard (s : ℕ) (hs : 12 ≤ s) : RepSizeAtMost board (s+(2*5-5)) := by
  obtain ⟨D,hD,hsize,hr⟩ := monoSeventeen
  exact ⟨D,hD,hsize.trans (by omega),hr⟩

end PEqualNP.Outside.L_meta_19159
