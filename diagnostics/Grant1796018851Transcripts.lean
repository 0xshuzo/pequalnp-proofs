import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669
variable {E : Type} [DecidableEq E]
abbrev Tree (E : Type) := List (List Bool × E)
def node (t : Tree E) (a : List Bool) := (t.find? (fun r => decide (r.1=a))).map Prod.snd
def treeStep (t : Tree E) (S : Finset E) (a : List Bool) :=
  (node t a).elim a (fun e => a++[decide (e∈S)])
def walk (t : Tree E) (S : Finset E) : Nat → List Bool
  | 0 => []
  | d+1 => treeStep t S (walk t S d)
def forced (t : Tree E) (a : List Bool) :=
  ((t.filter (fun r => (r.1++[true]).isPrefixOf a)).map Prod.snd).toFinset

theorem walk_fold (t : Tree E) (S : Finset E) (n : Nat) :
    (List.range n).foldl (fun a _ => treeStep t S a) []=walk t S n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.foldl_append,ih,walk]

theorem node_member {t : Tree E} {a : List Bool} {e : E} (h : node t a=some e) : (a,e)∈t := by
  unfold node at h
  cases eq : t.find? (fun r => decide (r.1=a)) with
  | none => simp [eq] at h
  | some r =>
    have k : r.1=a := of_decide_eq_true (List.find?_some (p:=fun z : List Bool × E => decide (z.1=a)) eq)
    have s : r.2=e := by simpa [eq] using h
    have mem := List.mem_of_find?_eq_some eq
    simpa [←k,←s] using mem


def candidates (t : Tree E) : List (List Bool) :=
  [] :: ((t.map fun v => v.1 ++ [false]) ++ (t.map fun v => v.1 ++ [true]))

theorem candidates_length (t : Tree E) : (candidates t).length = 2*t.length+1 := by
  simp [candidates, two_mul]

theorem route_candidate (t : Tree E) (S : Finset E) (n : Nat) :
    (List.range n).foldl (fun a _ => treeStep t S a) [] ∈ candidates t := by
  rw [walk_fold]
  induction n with
  | zero => simp [walk,candidates]
  | succ n ih =>
    cases eq : node t (walk t S n) with
    | none => simpa [walk,treeStep,eq] using ih
    | some e =>
      have hm := node_member eq
      change treeStep t S (walk t S n) ∈ candidates t
      rw [treeStep,eq]
      change (walk t S n ++ [decide (e∈S)]) ∈ _ :: (_ ++ _)
      apply List.mem_cons_of_mem
      by_cases he : e∈S
      · apply List.mem_append.mpr
        right
        exact List.mem_map.mpr ⟨(walk t S n,e),hm,by simp [he]⟩
      · apply List.mem_append.mpr
        left
        exact List.mem_map.mpr ⟨(walk t S n,e),hm,by simp [he]⟩

theorem slots_count (t : Tree E) (k : Nat) (N : Nat) (ht : t.length ≤ N) (hk : k ≤ N) :
    (candidates t).length * (k/2+1) ≤ 2 * (N+1)^2 := by
  rw [candidates_length]
  have h1 : 2*t.length+1 ≤ 2*(N+1) := by omega
  have h2 : k/2+1 ≤ N+1 := by omega
  calc
    _ ≤ 2*(N+1)*(N+1) := Nat.mul_le_mul h1 h2
    _ = _ := by ring

end PEqualNP.Outside.L_meta_33669
