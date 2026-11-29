import PEqualNP.Defs

namespace JointCost9822
def norm (v : Nat) := if v.testBit 0 then v ^^^ 255 else v
def options (a b : Nat) : List Nat :=
  [norm (a &&& b),norm (a ||| b),norm (a &&& (255 ^^^ b)),norm (b &&& (255 ^^^ a))]
def next (bank : List Nat) : List Nat :=
  ((bank.flatMap (fun a => bank.flatMap (options a))).eraseDups).filter (fun c => !bank.contains c)
def raw : List Nat := [0,170,204,240]
def doneAt (targets bank : List Nat) := targets.all (fun v => bank.contains (norm v))
def possible (targets : List Nat) : Nat → List Nat → Bool
  | 0,bank => doneAt targets bank
  | n+1,bank => doneAt targets bank || (next bank).any (fun c => possible targets n (c::bank))
inductive Build (targets : List Nat) : Nat → List Nat → Prop
  | done {n bank} : doneAt targets bank=true → Build targets n bank
  | step {n bank c} : c∈next bank → Build targets n (c::bank) → Build targets (n+1) bank
theorem reflects {targets bank n} (h : Build targets n bank) : possible targets n bank=true := by
  induction h with
  | @done n bank h => cases n <;> simp [possible,h]
  | step hc _ ih =>
    simp only [possible,Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨_,hc,ih⟩)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
theorem fee0 : ¬ Build [176,236] 3 raw := by
  intro h
  have impossible : possible [176,236] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee1 : ¬ Build [92,176] 3 raw := by
  intro h
  have impossible : possible [92,176] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee2 : ¬ Build [92,236] 3 raw := by
  intro h
  have impossible : possible [92,236] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee3 : ¬ Build [232] 3 raw := by
  intro h
  have impossible : possible [232] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee4 : ¬ Build [184] 2 raw := by
  intro h
  have impossible : possible [184] 2 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee5 : ¬ Build [102] 2 raw := by
  intro h
  have impossible : possible [102] 2 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
end JointCost9822
