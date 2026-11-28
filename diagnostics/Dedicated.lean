import PEqualNP.Defs
namespace SevenConic
abbrev P := Fin 31
def zeros : List Nat := [1005584175, 2011168350, 1874853053, 1602222459, 1056961271, 2113922542, 2080361437, 2013239227, 1878994807, 1610505967, 1073528287, 2147056574, 2146629501, 2145775355, 2144067063, 2140650479, 2133817311, 2120150975, 2092818303, 2038152959, 1928822271, 1710160895, 1272838143, 398192639, 796385278, 1592770556, 1038057465, 2076114930, 2004746213, 1862008779, 1576533911]
def axes : List Nat := [12, 16, 18, 21, 28, 29]
def noninc (x : P) : Nat := zeros.getD x.val 0
def absolute (x : P) : Prop := x.val ∈ axes
instance (x : P) : Decidable (absolute x) := by unfold absolute; infer_instance
def forced (a b c : P) : Nat := noninc a ^^^ (noninc a &&& noninc b &&& noninc c)
def fits (p : P) (x : Nat) : Prop := x &&& noninc p = x
instance (p : P) (x : Nat) : Decidable (fits p x) := by unfold fits; infer_instance
def row (a b c : P) : Prop := b ≠ a → c ≠ a → c ≠ b →
    ∀ x : P, fits x (forced a b c) → x=a
instance (a b c : P) : Decidable (row a b c) := by unfold row; infer_instance
def between (a : P) : Prop := ∀ b c : Fin 6,
  row a ⟨axes.getD b.val 0 % 31, Nat.mod_lt _ (by decide)⟩
        ⟨axes.getD c.val 0 % 31, Nat.mod_lt _ (by decide)⟩
instance (a : P) : Decidable (between a) := by unfold between; infer_instance
theorem a12 : between 12 := by decide +kernel
theorem a16 : between 16 := by decide +kernel
theorem a18 : between 18 := by decide +kernel
theorem a21 : between 21 := by decide +kernel
theorem a28 : between 28 := by decide +kernel
theorem a29 : between 29 := by decide +kernel
end SevenConic
