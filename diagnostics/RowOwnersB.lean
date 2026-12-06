import PEqualNP.Defs

namespace RowOwners
open Finset

/-- On a fixed almost-assignment, asking for its unique missing row is absorbing. -/
def advance {A R H : Type} (query : A → R) (next : A → H → A)
    (assignment : R → Option H) (s : A) : A :=
  match assignment (query s) with
  | none => s
  | some h => next s h

def path {A : Type} (g : A → A) (start : A) : Nat → A
  | 0 => start
  | n+1 => g (path g start n)

theorem frozen {A : Type} (g : A → A) (s : A) (n : Nat)
    (hit : g (path g s n) = path g s n) (k : Nat) :
    path g s (n+k) = path g s n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      path g s (n + (k+1)) = g (path g s (n+k)) := rfl
      _ = g (path g s n) := congrArg g ih
      _ = path g s n := hit

theorem same_owner {A R H : Type} (query : A → R) (next : A → H → A)
    (w : R → Option H) (s : A) (n m : Nat)
    (a : w (query (path (advance query next w) s n)) = none)
    (b : w (query (path (advance query next w) s m)) = none) :
    path (advance query next w) s n = path (advance query next w) s m := by
  let g := advance query next w
  have hn : g (path g s n) = path g s n := by change advance query next w (path (advance query next w) s n) = _; rw [advance,a]
  have hm : g (path g s m) = path g s m := by change advance query next w (path (advance query next w) s m) = _; rw [advance,b]
  rcases le_total n m with le|le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact (frozen g s n hn k).symm
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact frozen g s m hm k

/-- A collection of late positive entries covers the indicated number of
private assignments, each on at most the stated per-entry capacity. -/
theorem slots {I W : Type} [DecidableEq W] (S : Finset I) (obs : I → Finset W)
    (worlds : Finset W) (rate : Nat) (seen : worlds ⊆ S.biUnion obs)
    (bounded : ∀ i ∈ S, (obs i).card ≤ rate) :
    worlds.card ≤ S.card * rate := by
  classical
  calc
    worlds.card ≤ _ := card_le_card seen
    _ ≤ ∑ i ∈ S, (obs i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S, rate := sum_le_sum bounded
    _ = _ := by simp

/-- The first d<t rows cost one mixed entry each. The remaining levels
have 24 private assignments per depth and capacities 6, 2 and 1. -/
theorem physical_floor (first second third early1 early2 early3 total : Nat)
    (small1 : 1 ≤ early1) (small2 : 5 ≤ early2) (small3 : 17 ≤ early3)
    (late1 : 96 ≤ 6 * first) (late2 : 72 ≤ 2 * second) (late3 : 48 ≤ third)
    (paid : 45 + 65 + early1 + first + early2 + second + early3 + third ≤ total) :
    233 ≤ total := by omega

end RowOwners
