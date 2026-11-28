import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9341.ParityRoots
open Finset
abbrev V := Fin 21
abbrev Root := Fin 13
def sides : Array Nat := #[0,0,0,0,0,0,0,0,0,1,0,0,1]
def rowWords : Array Nat := #[1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def columnWords : Array Nat := #[81939,163878,327756,655512,1311024,524897,1049794,2437,4874,9748,19496,38992,77984,155968,311936,623872,1247744,398337,796674,1593348,1089545]
def expected : Array (Array Nat) := #[#[2,2,2,2,2,2,3,3,3,3,3,3,3,4,3,4,3,4,3,3,4],#[2,2,2,2,2,2,4,3,3,3,3,3,3,3,4,3,4,3,4,3,3],#[2,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,3,3,3],#[1,2,2,2,2,2,3,3,4,4,3,3,4,3,3,4,3,4,3,3,3],#[2,2,2,2,3,2,3,2,3,3,3,3,3,4,3,4,3,4,3,3,4],#[1,2,2,2,3,2,4,2,3,3,4,3,3,3,3,4,3,4,3,3,4],#[2,1,2,2,3,2,3,2,4,3,3,4,3,4,3,4,3,3,3,3,4],#[2,2,2,2,3,2,3,2,4,3,3,4,3,3,3,4,3,4,3,3,3],#[2,2,3,2,3,3,2,4,2,3,2,3,3,4,3,4,3,3,3,3,4],#[3,3,3,3,3,4,2,4,2,3,3,3,2,3,2,3,2,4,3,2,4],#[2,1,2,3,3,3,3,2,2,4,3,3,3,3,3,3,3,4,4,4,3],#[2,2,2,2,2,3,3,3,3,3,3,3,3,4,2,4,4,3,3,3,4],#[2,4,1,3,3,3,3,4,4,3,3,3,2,3,3,2,2,3,3,3,4]]
def witnesses : Array (Array Nat) := #[#[0,0,1,3,0,1,7,2,2,2,2,2,2,2,0,1,0,1,4,2,2],#[0,0,1,2,0,1,2,8,3,3,3,3,3,3,0,1,0,1,2,5,3],#[0,0,1,2,0,1,2,3,5,4,4,4,4,4,0,1,0,1,2,3,5],#[2,1,0,0,2,0,0,0,0,0,0,0,0,0,2,0,5,0,0,0,0],#[2,1,0,0,2,0,0,0,0,0,0,0,0,0,2,0,4,0,0,0,0],#[0,0,1,2,0,1,2,3,5,4,4,4,4,4,0,1,0,1,2,3,5],#[0,0,1,5,0,1,3,2,2,2,2,2,2,2,0,1,0,1,3,2,2],#[2,1,0,0,2,0,0,0,0,0,0,0,0,0,2,0,4,0,0,0,0],#[1,2,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],#[2,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,1],#[0,0,4,1,0,2,1,1,1,1,1,1,1,1,0,2,0,2,1,1,1],#[0,0,1,2,0,1,2,4,3,3,3,3,3,3,0,1,0,1,2,4,3],#[0,1,5,2,2,0,1,0,1,3,2,2,2,2,2,2,2,0,1,3,0]]
def fee (r : Root) (i : V) := (expected[r.val]?.getD #[])[i.val]?.getD 0
def beacon (r : Root) (i : V) := (witnesses[r.val]?.getD #[])[i.val]?.getD 0
def mark (r : Root) (k j : Nat) :=
  ((if sides[r.val]?.getD 0 = 0 then columnWords else rowWords)[k]?.getD 0).testBit j
def fiber (r : Root) (k : Nat) (f : V → Nat) :=
  ∑ j : V, if mark r k j.val then f j else 0
def minusOne (r : Root) (i j : V) := fee r j - (if i=j then 1 else 0)
set_option maxHeartbeats 0 in
theorem bad : ∀ (r : Root) (i : V), beacon r i < 21 ∧
    fiber r (beacon r i) (minusOne r i) % 2 = 1 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem filterRoots {ι : Type} [DecidableEq ι] (r : Root) (i : V) (s : Finset ι)
    (inc : ι → V → Nat)
    (evenRow : ∀ t ∈ s, ∀ k < 21, fiber r k (inc t) % 2 = 0)
    (exactDegrees : ∀ j, (∑ t ∈ s, inc t j) = minusOne r i j) : False := by
  classical
  let k := beacon r i
  have bo := bad r i
  have ident : fiber r k (minusOne r i) = ∑ t ∈ s, fiber r k (inc t) := by
    unfold fiber
    simp_rw [← exactDegrees]
    calc
      _ = ∑ j : V, ∑ t ∈ s, if mark r k j.val then inc t j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : mark r k j.val <;> simp [h]
      _ = _ := Finset.sum_comm
  have allEven : ∀ u : Finset ι, u ⊆ s → (∑ t ∈ u, fiber r k (inc t)) % 2 = 0 := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert z u hz ih =>
      intro hu
      have gz := evenRow z (hu (by simp)) k bo.1
      have gu := ih (fun t ht => hu (Finset.mem_insert_of_mem ht))
      rw [Finset.sum_insert hz, Nat.add_mod, gz, gu]
  have h := allEven s (by intro x hx; exact hx)
  have odd : fiber r k (minusOne r i) % 2 = 1 := bo.2
  rw [ident,h] at odd
  exact Nat.zero_ne_one odd
end PEqualNP.Outside.L_meta_9341.ParityRoots
