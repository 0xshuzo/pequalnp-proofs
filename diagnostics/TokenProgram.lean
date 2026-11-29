import PEqualNP.Defs

namespace TokenProgram
open Finset
def lhs (r : Nat) := r % 512
def rhs (r : Nat) := (r / 512) % 512
def head (r : Nat) := r / 262144
inductive Build (valid : Nat → Prop) : List Nat → Prop
  | empty : Build valid []
  | add {bank r} : Build valid bank → valid r →
      (lhs r < 42 ∨ lhs r ∈ bank) → (rhs r < 42 ∨ rhs r ∈ bank) → Build valid (head r :: bank)

def checked (debt owner : Nat → Nat) (r : Nat) : Prop :=
  debt (head r) &&& ((debt (lhs r) ||| debt (rhs r)) ||| (2 ^ owner (head r))) = debt (head r)
instance (d c : Nat → Nat) (r : Nat) : Decidable (checked d c r) := by unfold checked; infer_instance

theorem split {d c r} (ok : checked d c r) {j : Nat}
    (hit : (d (head r)).testBit j = true) :
    (d (lhs r)).testBit j = true ∨ (d (rhs r)).testBit j = true ∨ j = c (head r) := by
  have h := congrArg (fun n : Nat => n.testBit j) ok
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,hit,Bool.true_and] at h
  simp_all [Bool.or_eq_true,eq_comm]

theorem paid {v : Nat → Prop} {d c : Nat → Nat} (raw : ∀ i, i<42 → d i=0)
    (safe : ∀ r, v r → checked d c r) {bank : List Nat} (proof : Build v bank) :
    ∀ k ∈ bank, ∀ j, (d k).testBit j = true → j ∈ bank.toFinset.image c := by
  induction proof with
  | empty => simp
  | @add bank r prev ok la rb ih =>
    intro k mem j hit
    have extend : bank.toFinset.image c ⊆ (head r :: bank).toFinset.image c := by
      simp only [List.toFinset_cons,image_insert]
      exact subset_insert _ _
    have pre (x : Nat) (avail : x<42 ∨ x∈bank) (hz : (d x).testBit j=true) :
        j∈(head r :: bank).toFinset.image c := by
      rcases avail with input|old
      · simp [raw x input] at hz
      · exact extend (ih x old j hz)
    rcases List.mem_cons.mp mem with eq|old
    · subst k
      rcases split (safe r ok) hit with left|right|own
      · exact pre _ la left
      · exact pre _ rb right
      · exact mem_image.mpr ⟨_,List.mem_toFinset.mpr List.mem_cons_self,own.symm⟩
    · exact extend (ih k old j hit)

theorem floor {v : Nat → Prop} {d c : Nat → Nat} (raw : ∀ i, i<42 → d i=0)
    (safe : ∀ r, v r → checked d c r) {bank : List Nat} (proof : Build v bank)
    {k : Nat} (target : k∈bank) {N : Nat} (allTokens : ∀ j : Fin N, (d k).testBit j.val=true) :
    N ≤ bank.length := by
  have h : (range N) ⊆ bank.toFinset.image c := by
    intro j mem
    exact paid raw safe proof k target j (allTokens ⟨j,mem_range.mp mem⟩)
  have a := card_le_card h
  have b := card_image_le (f:=c) (s:=bank.toFinset)
  have e := bank.toFinset_card_le
  simp only [card_range] at a
  omega
end TokenProgram
