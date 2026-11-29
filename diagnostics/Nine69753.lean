import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69753.Upper
abbrev Pt := Fin 5 × Fin 5
abbrev Wire := Set Pt
abbrev G := Wire × Wire × Bool

def init : Set Wire := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
    (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
def step (A : Set Wire) (g : G) : Set Wire := A ∪
    {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def target : Wire := {p | (26957187 : Nat).testBit (5*p.1.val+p.2.val) = true}

def row (i : Fin 5) : Wire := {p | p.1 = i}
def col (m : Nat) : Wire := {p | m.testBit p.2.val = true}
theorem row_mem (i : Fin 5) : row i ∈ init := Or.inl ⟨{x | x = i}, rfl⟩
theorem col_mem (m : Nat) : col m ∈ init := Or.inr ⟨{x | m.testBit x.val = true}, rfl⟩
theorem keep {a : Wire} {A : Set Wire} (g : G) (h : a ∈ A) : a ∈ step A g := Or.inl h
theorem joined {a b : Wire} {A : Set Wire} (ha : a ∈ A) (hb : b ∈ A) :
    a ∪ b ∈ step A (a,b,false) := Or.inr ⟨ha,hb,rfl⟩
theorem met {a b : Wire} {A : Set Wire} (ha : a ∈ A) (hb : b ∈ A) :
    a ∩ b ∈ step A (a,b,true) := Or.inr ⟨ha,hb,rfl⟩
def w0 : Wire := row 0 ∩ col 3
def g0 : G := (row 0,col 3,true)
def w1 : Wire := row 1 ∩ col 12
def g1 : G := (row 1,col 12,true)
def w2 : Wire := row 2 ∩ col 21
def g2 : G := (row 2,col 21,true)
def w3 : Wire := row 3 ∩ col 22
def g3 : G := (row 3,col 22,true)
def w4 : Wire := row 4 ∩ col 25
def g4 : G := (row 4,col 25,true)
def w5 : Wire := w0 ∪ w1
def g5 : G := (w0,w1,false)
def w6 : Wire := w5 ∪ w2
def g6 : G := (w5,w2,false)
def w7 : Wire := w6 ∪ w3
def g7 : G := (w6,w3,false)
def w8 : Wire := w7 ∪ w4
def g8 : G := (w7,w4,false)
theorem table : target = w8 := by
  ext p
  exact (show ∀ i j : Fin 5, ((26957187 : Nat).testBit (5*i.val+j.val) = true) ↔ (((((i = 0 ∧ (3 : Nat).testBit j.val = true) ∨ (i = 1 ∧ (12 : Nat).testBit j.val = true)) ∨ (i = 2 ∧ (21 : Nat).testBit j.val = true)) ∨ (i = 3 ∧ (22 : Nat).testBit j.val = true)) ∨ (i = 4 ∧ (25 : Nat).testBit j.val = true)) by decide +kernel) p.1 p.2
theorem nine : ∃ gs : List G, gs.length = 9 ∧ target ∈ gs.foldl step init := by
  refine ⟨[g0,g1,g2,g3,g4,g5,g6,g7,g8],rfl,?_⟩
  let A1 := step init g0
  have h0 : w0 ∈ A1 := met (row_mem 0) (col_mem 3)
  let A2 := step A1 g1
  have h1 : w1 ∈ A2 := met (keep g0 (row_mem 1)) (keep g0 (col_mem 12))
  let A3 := step A2 g2
  have h2 : w2 ∈ A3 := met (keep g1 (keep g0 (row_mem 2))) (keep g1 (keep g0 (col_mem 21)))
  let A4 := step A3 g3
  have h3 : w3 ∈ A4 := met (keep g2 (keep g1 (keep g0 (row_mem 3)))) (keep g2 (keep g1 (keep g0 (col_mem 22))))
  let A5 := step A4 g4
  have h4 : w4 ∈ A5 := met (keep g3 (keep g2 (keep g1 (keep g0 (row_mem 4))))) (keep g3 (keep g2 (keep g1 (keep g0 (col_mem 25)))))
  let A6 := step A5 g5
  have h5 : w5 ∈ A6 := joined (keep g4 (keep g3 (keep g2 (keep g1 (h0))))) (keep g4 (keep g3 (keep g2 (h1))))
  let A7 := step A6 g6
  have h6 : w6 ∈ A7 := joined (h5) (keep g5 (keep g4 (keep g3 (h2))))
  let A8 := step A7 g7
  have h7 : w7 ∈ A8 := joined (h6) (keep g6 (keep g5 (keep g4 (h3))))
  let A9 := step A8 g8
  have h8 : w8 ∈ A9 := joined (h7) (keep g7 (keep g6 (keep g5 (h4))))
  rw [table]
  exact h8
end PEqualNP.Outside.L_meta_69753.Upper
