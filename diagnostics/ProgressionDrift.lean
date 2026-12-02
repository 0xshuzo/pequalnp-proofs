import PEqualNP.Defs
namespace PEqualNP.Outside.Progression238
open Finset
def weight (i : Fin 3) : Nat := if i.val=1 then 2 else 1
def mass (i : Nat) :=
  ∑ r : Fin 3, ∑ s : Fin 3, ∑ t : Fin 3,
    if r.val+s.val+t.val=i then weight r*weight s*weight t else 0
def quadratic (i : Nat) :=
  ∑ r : Fin 3, ∑ s : Fin 3, ∑ t : Fin 3,
    if r.val+s.val+t.val=i then weight r*weight s*weight t*(5*(r.val^2+s.val^2+t.val^2)) else 0

/-- The first variation of a merging threefold frequency follows a quadratic in the index. -/
theorem identities : ∀ i : Fin 7, mass i=Nat.choose 6 i ∧
    quadratic i=(i.val^2+4*i.val)*mass i := by decide +kernel

theorem drift (i : Fin 7) (k j : ℚ) :
    (quadratic i : ℚ) + (mass i : ℚ)* (-(k+j+4)*(i.val:ℚ)+k*j) =
    (mass i : ℚ)*((i.val:ℚ)-k)*((i.val:ℚ)-j) := by
  rw [(identities i).2]
  push_cast
  ring
end PEqualNP.Outside.Progression238
