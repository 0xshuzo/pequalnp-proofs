import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17683
open PEqualNP.CircuitLowerBounds
def charge (g : Gate) : Nat := match g.op with | .or => 1 | _ => 0
namespace Cut
open PEqualNP.CircuitLowerBounds
def back (n : Nat) (gs : List Gate) (outs : Finset Nat) : Finset Nat :=
  match gs with
  | [] => outs
  | g::tail =>
    let T := back (n+1) tail outs
    match g.op with
    | .and => if n∈T then T.erase n ∪ g.inputs.toFinset else T
    | _ => T
def joins (gs : List Gate) : Nat :=
  (gs.map (fun g => match g.op with | .and => 1 | _ => 0)).sum

theorem count (gs : List Gate) (fan : ∀ g∈gs,g.inputs.length ≤ 2) (n : Nat) (W : Finset Nat) :
    (back n gs W).card ≤ joins gs + W.card := by
  induction gs generalizing n with
  | nil => simp [back,joins]
  | cons g tail ih =>
    let T := back (n+1) tail W
    have old : T.card ≤ joins tail + W.card := ih (fun t ht => fan t (List.mem_cons_of_mem _ ht)) (n+1)
    have two := (List.toFinset_card_le g.inputs).trans (fan g List.mem_cons_self)
    cases op : g.op with
    | and =>
      have sum : joins (g::tail)=1+joins tail := by simp [joins,op]
      rw [sum]
      change (match g.op with | .and => if n∈T then T.erase n ∪ g.inputs.toFinset else T | _ => T).card ≤ _
      rw [op]
      by_cases inside : n∈T
      · rw [if_pos inside]
        have uc := Finset.card_union_le (T.erase n) g.inputs.toFinset
        rw [Finset.card_erase_of_mem inside] at uc
        have nonempty := Finset.card_pos.mpr ⟨n,inside⟩
        omega
      · rw [if_neg inside]
        omega
    | or => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old
    | not => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old
    | mod m => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old
    | maj => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old

theorem sumCost (gs : List Gate) (ao : ∀ g∈gs, g.op=.and ∨ g.op=.or) :
    (gs.map charge).sum + joins gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g tail ih =>
    have old := ih (fun t ht => ao t (List.mem_cons_of_mem _ ht))
    rcases ao g List.mem_cons_self with op | op <;>
      simp only [List.map_cons,List.sum_cons,joins,charge,op,List.length_cons] at * <;> omega

theorem twinSize (a b : Nat) : ({a,b} : Finset Nat).card ≤ 2 := by
  calc
    _ ≤ ({b} : Finset Nat).card+1 := Finset.card_insert_le _ _
    _ = 2 := by simp
end Cut

end PEqualNP.Outside.L_meta_17683
