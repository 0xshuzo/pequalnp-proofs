import PEqualNP.Defs

namespace TwoMissed
abbrev V := Fin 12
def perms : List Nat := [205163983024656, 204124633502256, 134787753923136, 133765516182096, 188534406463506, 170933931298866, 184402679500866, 166819316117586, 92574005762166, 91534656239766, 22197776660646, 21175538919606, 75944429201016, 58343954036376, 71812702238376, 54229338855096]
def edgeMasks : List Nat := [66, 96, 129, 144, 160, 264, 272, 516, 520, 544, 1026, 1028, 1040, 2049, 2050, 2056]
def roots : List Nat := [3,10,24,65,72,130]
def bit (i j : Nat) : Nat := (1 <<< i) ||| (1 <<< j)
def move (p i : Nat) : Nat := (p >>> (4*i)) % 16
def carried (p i j : Nat) : Nat := bit (move p i) (move p j)
def tags (i j : Nat) := perms.any (fun p => roots.contains (carried p i j))
def good (i j : V) : Bool :=
    let q := bit i.val j.val
    decide (i=j) || edgeMasks.contains q || tags i.val j.val || (q==5) || (q==320)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem dataAll : ∀ i j : V, good i j = true := by decide +kernel
def verify (p : Nat) : Bool :=
  (List.range 12).all (fun i => decide (move p i < 12) && (List.range 12).all (fun j =>
    (decide (move p i = move p j) == decide (i = j)) &&
      (edgeMasks.contains (bit i j) == edgeMasks.contains (carried p i j))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem automorphisms : perms.all verify = true := by decide +kernel

theorem exception {M : V → Prop}
    (noEdge : ∀ i j, M i → M j → edgeMasks.contains (bit i.val j.val) = false)
    (six : ∀ i j, M i → M j → ∀ p ∈ perms, roots.contains (carried p i.val j.val) = false)
    {i j} (hi : M i) (hj : M j) (dif : i ≠ j) :
    bit i.val j.val = 5 ∨ bit i.val j.val = 320 := by
  have nt : tags i.val j.val = false := by
    cases z : tags i.val j.val with
    | false => rfl
    | true =>
      obtain ⟨p,hp,hz⟩ := List.any_eq_true.mp (show perms.any _ = true from z)
      rw [six i j hi hj p hp] at hz
      contradiction
  have yes := dataAll i j
  simpa [good,dif,noEdge i j hi hj,nt] using yes
end TwoMissed
