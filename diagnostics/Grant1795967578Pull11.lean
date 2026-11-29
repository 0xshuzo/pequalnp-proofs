import PEqualNP.Outside.L_meta_10492

namespace PullFee9815
open PEqualNP.Outside.L_meta_10492.Eight

abbrev X := Fin 8 → Bool
def f (x : X) : Bool :=
  (x 0 && x 4) || (x 0 && x 6) || (x 1 && x 4) ||
  (x 2 && x 5) || (x 2 && x 6) || (x 2 && x 7) ||
  (x 3 && x 4) || (x 3 && x 5)
def ix : Fin 8 → Nat := ![3,1,5,4,0,7,6,3]
def raw (i : Fin 8) : Wire X := fun x => x i
def sig (i : Fin 8) : Sig := inputs.getD (ix i) zero
def project (r : Row) (i : Fin 8) : Bool := bit r (sig i)
theorem member : ∀ i : Fin 8, sig i ∈ varsX 251 := by decide +kernel
theorem pull : ∀ r : Row, f (project r) = bit r (graphGoal 251) := by decide +kernel

theorem normalized {k : Nat} {ws : List (Wire X)} (run : Run true f k ws)
    (ready : ∀ w ∈ ws, ∃ i : Fin 8, w = raw i) : 11 ≤ k := by
  let roots := (varsX 251).map observe
  have avail : supply true roots (ws.map (restrictRows project)) := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,rfl⟩ := ready _ hw
    exact Or.inl (List.mem_map.mpr ⟨sig i, member i, rfl⟩)
  have eq : restrictRows project f = observe (graphGoal 251) := by
    funext r
    exact pull r
  have nc : ¬Constant (restrictRows project f) := by
    rintro ⟨v,h⟩
    have z := congrFun h (0 : Row)
    have a := congrFun h (3 : Row)
    have z' : f (project 0) = false := by decide +kernel
    have a' : f (project 3) = true := by decide +kernel
    change f (project 0) = v at z
    change f (project 3) = v at a
    rw [z'] at z
    rw [a'] at a
    exact Bool.noConfusion (z.trans a.symm)
  have bound := projected_bound project run nc (p:=0) Reach.start avail
    (L:=11) (fun q bs hr ha => low251 q bs hr (eq ▸ ha))
  omega
end PullFee9815
