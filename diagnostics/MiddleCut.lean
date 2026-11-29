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

theorem sixCannot (s : Bool) (encode : Nat → Word) (decode : Word → J → Bool)
    (pos : ∀ a b j, leBits a b → decode a j=true → decode b j=true)
    (faithful : ∀ p j, decode (encode (twice p)) j = answer s p j) : False := by
  let C (p : P) := chain (encode (twice p))
  have flip {p q : P} (ne : p≠q) (h : leBits (encode (twice p)) (encode (twice q))) : False := by
    obtain ⟨j,hp,hq⟩ := blocked s p q ne
    rw [← faithful p j] at hp
    have eq := pos _ _ j h hp
    rw [faithful q j,hq] at eq
    contradiction
  have inj : Function.Injective C := by
    intro p q eq
    by_contra ne
    rcases sameChain _ _ eq with h|h
    · exact flip ne h
    · exact flip (Ne.symm ne) h
  have card := Fintype.card_le_of_injective C inj
  simp at card
end PEqualNP.Outside.L_meta_9753.MiddleCut
