import PEqualNP.Defs

namespace CollisionBlock
/-- The number of flags in a threshold-two block, retaining the only name if unique. -/
inductive State (F : Type) where
  | empty
  | one (f : F)
  | many

def change {F : Type} [DecidableEq F] (u : F) : State F → Bool
  | .empty => false
  | .one v => decide (u ≠ v)
  | .many => true

theorem four {F J : Type} [DecidableEq F] (a b c d : F)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (state : J → State F) (outer : J → Bool → Bool) (target : F → J → Bool)
    (agree : ∀ u j, target u j = outer j (change u (state j)))
    (cross : ∃ j, target a j ≠ target b j ∧ target c j ≠ target d j) : False := by
  obtain ⟨j,hab,hcd⟩ := cross
  simp only [agree] at hab hcd
  cases h : state j with
  | empty => simp [h,change] at hab
  | many => simp [h,change] at hab
  | one z =>
    by_cases ha : a = z
    · subst z
      simp [h,change,Ne.symm ac,Ne.symm ad] at hcd
    · by_cases hb : b = z
      · subst z
        simp [h,change,Ne.symm bc,Ne.symm bd] at hcd
      · simp [h,change,ha,hb] at hab

/-- When two flags live in different blocks, no threshold-two output fires. -/
theorem different {B F : Type} [DecidableEq F] (block : F → B) (p q : F)
    (diff : block p ≠ block q) (i : B) :
    ¬ ∃ a ∈ ({p,q} : Finset F), ∃ b ∈ ({p,q} : Finset F),
      a ≠ b ∧ block a = i ∧ block b = i := by
  rintro ⟨a,ha,b,hb,ne,hai,hbi⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> grind
end CollisionBlock
namespace CollisionCost
open Finset CollisionBlock

/-- Four distinct names can be selected whenever a finite set has more than three. -/
private theorem atMostThree {I : Type} [DecidableEq I] (U : Finset I)
    (impossible : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → False) : U.card ≤ 3 := by
  classical
  by_contra! big
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  have ca := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (U.erase a).card by omega)
  have cb := card_erase_of_mem hb
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((U.erase a).erase b).card by omega)
  have cc := card_erase_of_mem hc
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (((U.erase a).erase b).erase c).card by omega)
  simp only [mem_erase] at hb hc hd
  exact impossible a ha b hb.2 c hc.2.2 d hd.2.2.2 (Ne.symm hb.1)
    (Ne.symm hd.1) (Ne.symm hc.2.1) (Ne.symm hd.2.2.1) (Ne.symm hc.1) (Ne.symm hd.2.1)

/-- The response of every simple name in this block factors through the block's
  threshold bit, with the rest of the physical circuit freely depending on the opposite name. -/
theorem three {I J F : Type} [DecidableEq I] [DecidableEq F]
    (U : Finset I) (sig : I → F) (inj : Function.Injective sig)
    (state : J → State F) (outer : J → Bool → Bool) (f : I → J → Bool)
    (within : ∀ x ∈ U, ∀ j, f x j = outer j (change (sig x) (state j)))
    (cross : ∀ a b c d, a ≠ b → c ≠ d → ∃ j, f a j ≠ f b j ∧ f c j ≠ f d j) :
    U.card ≤ 3 := by
  apply atMostThree U
  intro a ha b hb c hc d hd ab cd ac ad bc bd
  obtain ⟨j,h1,h2⟩ := cross a b c d ab cd
  rw [within a ha j,within b hb j] at h1
  rw [within c hc j,within d hd j] at h2
  exact four (sig a) (sig b) (sig c) (sig d) (fun h => ac (inj h))
    (fun h => ad (inj h)) (fun h => bc (inj h)) (fun h => bd (inj h)) state outer
    (fun u t => outer t (change u (state t))) (fun _ _ => rfl) ⟨j,h1,h2⟩

/-- A nontrivial simple row sees the default value on every simple column beyond its own block. -/
theorem simpleCols {J : Type} [Fintype J] [DecidableEq J] (C U : Finset J)
    (f : J → Bool) (blank : Bool) (n : Nat)
    (balanced : (univ.filter fun j => f j = blank).card = n) (tiny : U.card ≤ 3)
    (outside : ∀ j ∈ C, j ∉ U → f j = blank) : C.card ≤ n+3 := by
  classical
  have sub : C ⊆ (univ.filter fun j => f j = blank) ∪ U := by
    intro j hj
    by_cases h : j ∈ U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,outside j hj h⟩)
  have h := card_le_card sub
  have u := card_union_le (univ.filter fun j => f j = blank) U
  omega

/-- Prefix price, local read price and outer connectivity are separate physical ledgers.
The two exception counts allow both shared and individually bypassed flags. -/
theorem gatePrice (N n L gates prep localG outerG ports reads groups compound shared bypass
    rows cols : Nat)
    (even : N = 2*n) (wide : 64 ≤ N) (names : 2*N ≤ L+2)
    (prefixFee : L+compound ≤ prep+ports)
    (participants : ports+shared ≤ reads)
    (localFee : reads ≤ localG+groups) (outerFee : groups ≤ outerG+1)
    (total : prep+localG+outerG ≤ gates)
    (rowNames : N ≤ 1+compound+shared+bypass+rows)
    (colNames : N ≤ 1+compound+shared+bypass+cols)
    (geometric : 2 ≤ rows → cols ≤ n+3) : 5*N ≤ 2*(gates+bypass)+14 := by
  by_cases h : 2 ≤ rows
  · have cut := geometric h
    omega
  · omega

end CollisionCost
