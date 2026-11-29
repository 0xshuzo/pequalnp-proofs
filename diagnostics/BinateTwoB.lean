import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.MiddleCut
abbrev Word := Fin 64
def leBits (a b : Word) : Prop := a.val &&& b.val = a.val
instance (a b : Word) : Decidable (leBits a b) := by unfold leBits; infer_instance
def chain (u : Word) : Fin 20 := ⟨(#[0,0,14,0,8,8,14,0,4,4,18,4,12,8,14,0,2,2,16,2,10,10,16,2,6,6,18,4,12,8,14,0,1,1,15,1,9,9,15,1,5,5,19,5,13,9,15,1,3,3,17,3,11,10,16,2,7,6,18,4,12,8,14,0][u.val]! : Nat) % 20, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
theorem sameChain : ∀ u v : Word, chain u = chain v → leBits u v ∨ leBits v u := by decide +kernel

abbrev I := Fin 14
abbrev J := Fin 7
abbrev P := Fin 21
def board (x : I → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def twice (p : P) : Nat := #[3,5,9,17,33,65,6,10,18,34,66,12,20,36,68,24,40,72,48,80,96][p.val]!
def atRow (s : Bool) (a : Nat) (j : J) : I → Bool := fun i =>
  if i.val < 7 then if s then decide (i.val=j.val) else a.testBit i.val
  else if s then a.testBit (i.val-7) else decide (i.val-7 = j.val)
def answer (s : Bool) (p : P) (j : J) := board (atRow s (twice p) j)
def loss (s : Bool) (a b : P) := ∃ j : J, answer s a j=true ∧ answer s b j=false
instance (s : Bool) (a b : P) : Decidable (loss s a b) := by unfold loss; infer_instance
set_option maxRecDepth 2000 in
set_option maxHeartbeats 1800000 in
theorem blocked : ∀ (s : Bool) (a b : P), a ≠ b → loss s a b := by decide +kernel

def chain5 (u : Fin 32) : Fin 10 := ⟨(#[0,0,7,0,4,4,7,0,2,2,9,2,6,4,7,0,1,1,8,1,5,5,8,1,3,3,9,2,6,4,7,0][u.val]! : Nat)%10, Nat.mod_lt _ (by decide)⟩
def sub5 (a b : Fin 32) := a.val &&& b.val = a.val
instance (a b : Fin 32) : Decidable (sub5 a b) := by unfold sub5; infer_instance
theorem narrow : ∀ a b, chain5 a = chain5 b → sub5 a b ∨ sub5 b a := by decide +kernel
/-- Five coordinates can be individually reoriented before this theorem;
the sixth coordinate has completely unrestricted decoding behavior. -/
theorem atLeastTwoBinate (s : Bool) (encode : Nat → Bool × Fin 32)
    (decode : Bool → Fin 32 → J → Bool)
    (ord : ∀ phase a b j, sub5 a b → decode phase a j=true → decode phase b j=true)
    (faith : ∀ p j, decode (encode (twice p)).1 (encode (twice p)).2 j = answer s p j) : False := by
  let mark (p : P) := ((encode (twice p)).1, chain5 (encode (twice p)).2)
  have inj : Function.Injective mark := by
    intro p q he
    by_contra hn
    have f : (encode (twice p)).1 = (encode (twice q)).1 := congrArg (fun z : Bool × Fin 10 => z.1) he
    have c : chain5 (encode (twice p)).2 = chain5 (encode (twice q)).2 := congrArg (fun z : Bool × Fin 10 => z.2) he
    have no {u v : P} (ne : u ≠ v) (eq : (encode (twice u)).1=(encode (twice v)).1)
        (pos : sub5 (encode (twice u)).2 (encode (twice v)).2) : False := by
      obtain ⟨j,yes,off⟩ := blocked s u v ne
      have ok := ord (encode (twice u)).1 _ _ j pos ((faith u j).trans yes)
      rw [eq,faith,off] at ok
      contradiction
    rcases narrow _ _ c with h|h
    · exact no hn f h
    · exact no (Ne.symm hn) f.symm h
  have card := Fintype.card_le_of_injective mark inj
  simp at card
end PEqualNP.Outside.L_meta_9753.MiddleCut
