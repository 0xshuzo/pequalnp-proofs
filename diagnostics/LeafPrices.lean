import PEqualNP.Defs

namespace LeafPrices
open Finset

/-- Two bits per hole give its occupant among the four rows other than the missing row. -/
def occ : Fin 24 → Nat := ![228,180,216,120,156,108,225,177,201,57,141,45,
  210,114,198,54,78,30,147,99,135,39,75,27]
def mask : Fin 16 → Nat := ![0,3,12,15,48,51,60,63,192,195,204,207,240,243,252,255]
def filled : Fin 16 → Nat := ![0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4]
def cap : Nat → Nat
  | 0 => 24
  | 1 => 6
  | 2 => 2
  | _ => 1

def completions (p : Fin 24) (h : Fin 16) : Finset (Fin 24) :=
  univ.filter fun q => occ q &&& mask h = occ p &&& mask h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem capacity : ∀ p h, (completions p h).card ≤ cap (filled h) := by decide +kernel

abbrev Terminal := Fin 5 × Fin 24

/-- A bin fixes the missing row, the surviving holes, and the occupants on their complement. -/
def bin (r : Fin 5) (p : Fin 24) (h : Fin 16) : Finset Terminal :=
  (completions p h).image (fun q => (r,q))

theorem bin_price (r : Fin 5) (p : Fin 24) (h : Fin 16) :
    (bin r p h).card ≤ cap (filled h) :=
  (Finset.card_image_le).trans (capacity p h)

theorem cover_price {I : Type} [DecidableEq I] (S : Finset I) (T : Finset Terminal)
    (r : I → Fin 5) (p : I → Fin 24) (h : I → Fin 16) (j : Nat)
    (level : ∀ i ∈ S, filled (h i) = j)
    (covered : T ⊆ S.biUnion (fun i => bin (r i) (p i) (h i))) :
    T.card ≤ S.card * cap j := by
  classical
  calc
    T.card ≤ _ := Finset.card_le_card covered
    _ ≤ ∑ i ∈ S, (bin (r i) (p i) (h i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, cap j := Finset.sum_le_sum fun i hi => by
      simpa only [level i hi] using bin_price (r i) (p i) (h i)
    _ = _ := by simp

/-- The input and negative-head counts are hypotheses. The three intermediate
positive levels are disjoint by their different numbers of positive literals. -/
theorem strict_floor (a b c total : Nat)
    (first : 24 ≤ a * cap 1) (second : 24 ≤ b * cap 2) (third : 24 ≤ c * cap 3)
    (count : 45 + (1+4+12+24+24) + a+b+c ≤ total) : 150 ≤ total := by
  simp [cap] at first second third
  omega

end LeafPrices
