import PEqualNP.Defs

namespace FanoDualTickets
def sub (a b : Nat) : Bool := (a &&& b) == a
def edges : List Nat := [129, 257, 1025, 130, 514, 8194, 260, 4100, 8196, 136, 2056, 4104, 1040, 2064, 8208, 544, 1056, 4128, 320, 576, 2112]
def cover (p : Nat) : Bool := edges.all (fun e => (p &&& e) != 0)
def clear (ks : List Nat) (s : Nat) : Bool := ks.all (fun k => !(sub k s))
abbrev Ticket := Nat × Nat × Nat
def fit (ks : List Nat) (t : Ticket) : Bool :=
  cover t.1 && clear ks t.1 && !cover t.2.1 &&
    cover t.2.2 && clear ks (t.2.1 ||| t.2.2)
def bases (ks : List Nat) := ks ++ (List.range 14).map (fun i => 2^i)
def separate (ks : List Nat) (t u : Ticket) : Bool :=
  (bases ks).all (fun a =>
    sub (a &&& t.1 &&& u.1) t.2.1 || sub (a &&& t.1 &&& u.1) u.2.1)
def apart (ks : List Nat) : List Ticket → Bool
  | [] => true
  | t :: ts => ts.all (separate ks t) && apart ks ts
def price (ks : List Nat) (cap : Nat) (ts : List Ticket) : Bool :=
  decide (cap+2 ≤ ts.length) && ts.all (fit ks) && apart ks ts
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
def deck : List (List Nat × Nat × List Ticket) := [
([127, 1534],8,[(16256, 15869, 8957),(16256, 14327, 6391),(16256, 12283, 12667),(16256, 8189, 8957),(16139, 16250, 12667),(16256, 16253, 8957),(16139, 16123, 12667),(15281, 15343, 11375),(16069, 16123, 12667),(12204, 12255, 5727)]),
([127, 1534, 16256],1,[(16139, 16250, 12667),(2879, 15679, 2879),(5727, 12127, 5727)]),
([127, 4030],7,[(16256, 12283, 12667),(16256, 8189, 8957),(16139, 16250, 12667),(16069, 16061, 8957),(12667, 16123, 12667),(16069, 16253, 8957),(5727, 15839, 5727),(11375, 15343, 11375),(15093, 15327, 5727)]),
([127, 4030, 16256],0,[(16139, 16250, 12667),(16069, 16061, 8957)]),
([127, 8086],8,[(16256, 8189, 8957),(16139, 16250, 12667),(12204, 12278, 1534),(15281, 15325, 8957),(16069, 16061, 8957),(8957, 16253, 8957),(11375, 15343, 11375),(12667, 16123, 12667),(2879, 15679, 2879),(5727, 12127, 5727)]),
([127, 16256],10,[(16139, 16250, 12667),(8086, 8188, 1534),(12204, 12282, 1534),(15281, 15341, 8957),(16069, 16061, 8957),(14296, 14326, 1534),(15842, 15838, 1534),(1534, 15742, 1534),(2879, 15935, 2879),(5727, 15711, 5727),(6391, 14071, 6391),(8957, 7933, 8957)]),
([1534, 2879],6,[(16256, 12283, 12667),(16256, 8189, 8957),(16256, 16253, 8957),(16256, 15869, 8957),(16069, 16063, 127),(16139, 15343, 11375),(15842, 14327, 6391),(16069, 16126, 127)]),
([1534, 4030],5,[(16139, 16254, 127),(16256, 12283, 12667),(16256, 8189, 8957),(16069, 16063, 127),(16069, 15869, 8957),(16256, 16126, 127),(127, 16253, 127)]),
([1534, 7095],5,[(16256, 8189, 8957),(16256, 15356, 8957),(16069, 16063, 127),(16139, 16247, 127),(127, 16254, 127),(11375, 14319, 11375),(14296, 15869, 8957)]),
([1534, 8086],6,[(16139, 16254, 127),(16256, 8189, 8957),(15281, 15327, 127),(8957, 15869, 8957),(16069, 16063, 127),(16139, 16247, 127),(11375, 14319, 11375),(12667, 12283, 12667)]),
([1534, 15093],5,[(16256, 16124, 10236),(16069, 15343, 11375),(16139, 16253, 127),(127, 16254, 127),(16139, 15839, 5727),(8957, 14325, 8957),(11375, 14319, 11375)]),
([1534, 15281],6,[(127, 16254, 127),(16256, 15356, 10236),(16069, 16123, 127),(16139, 16253, 127),(5727, 15839, 5727),(11375, 14319, 11375),(8957, 14325, 8957),(14835, 15803, 12667)]),
([4030, 6110],4,[(16139, 16254, 127),(16256, 8189, 8957),(127, 15839, 127),(127, 16063, 127),(16069, 14327, 6391),(15281, 12283, 12667)]),
([4030, 7895],4,[(16256, 8189, 8957),(127, 16247, 127),(127, 16254, 127),(12667, 16123, 12667),(12667, 12283, 12667),(16256, 16254, 127)]),
([4030, 13305],4,[(127, 16253, 127),(127, 16254, 127),(16069, 16123, 127),(16256, 15356, 10236),(8086, 12279, 6391),(11375, 8175, 11375)])
]
theorem fifteen : deck.length = 15 ∧ deck.all (fun a => price a.1 a.2.1 a.2.2) = true := by decide +kernel

/-- If each pair is separated by a monotone decoder then it has a
distinguishing input. Mutually incompatible pairs require different inputs. -/
theorem ports {B J : Type*} [Fintype B] [Fintype J]
    (yes no : J → B → Bool) (decode : (B → Bool) → Bool) (inc : Monotone decode)
    (hy : ∀ j, decode (yes j)=true) (hn : ∀ j, decode (no j)=false)
    (unique : ∀ i j b, yes i b=true → no i b=false → yes j b=true → no j b=false → i=j) :
    Fintype.card J ≤ Fintype.card B := by
  classical
  have one (j : J) : ∃ b, yes j b=true ∧ no j b=false := by
    by_contra noPort
    have le : yes j ≤ no j := by
      intro b
      cases a : yes j b <;> cases c : no j b <;> try decide
      exact False.elim (noPort ⟨b,a,c⟩)
    have bad := inc le
    rw [hy,hn] at bad
    exact (by decide : ¬(true ≤ false)) bad
  choose port mark using one
  apply Fintype.card_le_of_injective port
  intro i j eqn
  have old := mark i
  rw [eqn] at old
  exact unique i j _ old.1 old.2 (mark j).1 (mark j).2
end FanoDualTickets
