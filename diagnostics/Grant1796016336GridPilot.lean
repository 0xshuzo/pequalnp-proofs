import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.ThreeGrids
abbrev I := Fin 5
def inc (a b : Nat) : Bool := (a &&& b)==a
def forced (a b : I → Nat) (c : Nat) (i j : I) : Bool := inc c (a i ||| b j)
def safe (a b : I → Nat) (c : Nat) (i j : I) : Bool :=
  let s := a i ||| b j ||| c
  (List.finRange 5).all fun u => (u==i || !(inc (a u) s)) && (u==j || !(inc (b u) s))
def NoFit (a b : I → Nat) (c : Nat) : Prop :=
  (∃ i, ∀ j,safe a b c i j=false) ∨ (∃ j,∀ i,safe a b c i j=false) ∨
  (∃ i j k, j≠k ∧ forced a b c i j=true ∧ forced a b c i k=true) ∨
  (∃ i j k, i≠k ∧ forced a b c i j=true ∧ forced a b c k j=true)
instance (a b : I → Nat) (c : Nat) : Decidable (NoFit a b c) := by unfold NoFit; infer_instance
structure Fits (a b : I → Nat) (c : Nat) (p : I ≃ I) : Prop where
  inner : ∀ i,safe a b c i (p i)=true
  outer : ∀ i j,forced a b c i j=true → p i=j
theorem excluded {a b : I → Nat} {c : Nat} {p : I ≃ I} (h : NoFit a b c) (fit : Fits a b c p) : False := by
  rcases h with ⟨i,none⟩|⟨j,none⟩|⟨i,j,k,ne,l,r⟩|⟨i,j,k,ne,l,r⟩
  · have := none (p i)
    have := fit.inner i
    simp_all
  · obtain ⟨i,rfl⟩ := p.surjective j
    have := none i
    have := fit.inner i
    simp_all
  · exact ne ((fit.outer _ _ l).symm.trans (fit.outer _ _ r))
  · exact ne (p.injective ((fit.outer _ _ l).trans (fit.outer _ _ r).symm))
def left (z : Fin 3) : I → Nat := fun i =>
  (if z.val=0 then [3,5,6,9,10] else [3,37,38,73,74]).getD i.val 0
def right (z : Fin 3) : I → Nat := fun i =>
  (if z.val=0 then [48,80,96,144,192] else if z.val=1 then [28,112,140,144,224]
   else [56,84,140,144,224]).getD i.val 0
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem firstPage : ∀ i : Fin 32, NoFit (left 0) (right 0) i.val := by decide +kernel
end PEqualNP.Outside.L_meta_10025.ThreeGrids
