import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.ForcedTickets
open scoped BigOperators

/-- 'slots' are the binary slots with a ticket for a class. 'mono' are the
disjoint monochromatic skipped-raw slots reserved for that same class. -/
theorem per_color (need slots mono skipped : Nat) (owed : need ≤ slots)
    (fixed : skipped ≤ slots+mono) (light : 0<skipped → need ≤ 1) :
    need+(skipped-1) ≤ slots+mono := by
  by_cases h : 0<skipped
  · have w:=light h
    omega
  · omega

theorem all_colors {J : Type} [Fintype J] (need slots mono skipped : J → Nat)
    (owed : ∀ j, need j ≤ slots j) (fixed : ∀ j, skipped j ≤ slots j+mono j)
    (light : ∀ j, 0<skipped j → need j ≤ 1) :
    (∑ j, need j) + (∑ j, (skipped j - 1)) ≤ (∑ j, slots j)+(∑ j, mono j) := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => per_color _ _ _ _ (owed j) (fixed j) (light j))

def tariff (a b : Nat) := (a-1)+(b-1)+(a+b-1)
theorem four_reads (a b : Nat) (enough : 4≤a+b) : 4≤tariff a b := by
  unfold tariff
  omega
theorem three_same (a : Nat) (enough : 3≤a) : 4≤tariff a 0 := by
  unfold tariff
  omega
theorem exact_price (a b : Nat) (pos : 0<a+b) :
    tariff a b + 1 + (if a=0 then 0 else 1) + (if b=0 then 0 else 1) = 2*(a+b) := by
  unfold tariff
  split <;> split <;> omega

theorem covers_all {U : Type} [Fintype U] (a b : U → Nat)
    (covered : ∀ u, 4≤tariff (a u) (b u))
    (N e w : Nat)
    (budget : 4*128 + 4*(e+w) + (∑ u,tariff (a u) (b u)) ≤ 4*N+4*Fintype.card U) :
    128 ≤ N := by
  have total : (∑ u : U, 4) ≤ ∑ u,tariff (a u) (b u) := Finset.sum_le_sum (fun u _ => covered u)
  have eq : (∑ _u : U, (4:Nat)) = Fintype.card U*4 := by simp
  omega

end PEqualNP.Outside.L_pcx_134_aux.ForcedTickets
