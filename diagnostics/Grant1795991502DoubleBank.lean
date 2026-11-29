import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8935.Correlated
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.ReadK PEqualNP.TopForm
abbrev G := edgeGraph 6 [(0,3),(0,4),(1,4),(1,5),(2,5),(2,3)]
def wire (p q r t : Nat) : Circuit := ⟨[
  ⟨.or,[0,1]⟩, ⟨.or,[3,5]⟩, ⟨.and,[p,q]⟩,
  ⟨.or,[0,5]⟩, ⟨.or,[1,3]⟩, ⟨.and,[r,t]⟩, ⟨.and,[8,11]⟩,
  ⟨.and,[6,4]⟩, ⟨.and,[2,7]⟩, ⟨.or,[13,14]⟩, ⟨.or,[12,15]⟩],16⟩
def C := wire 6 7 9 10
def opt : Circuit := ⟨[⟨.or,[3,4]⟩,⟨.and,[0,6]⟩,⟨.or,[4,5]⟩,⟨.and,[1,8]⟩,
  ⟨.or,[3,5]⟩,⟨.and,[2,10]⟩,⟨.or,[7,9]⟩,⟨.or,[12,11]⟩],13⟩
theorem semantics : ∀ x : Fin 6→Bool, circuitFun 6 C x=graphFun G ∅ x ∧ circuitFun 6 opt x=circuitFun 6 C x := by decide +kernel
theorem normal : IsAO2 6 C ∧ TopForm G C ∧ junk G C={2,5} ∧ C.size=11 ∧ IsAO2 6 opt ∧ opt.size=8 := by decide +kernel
theorem double : G.Adj 0 3 ∧ G.Adj 1 5 ∧ readsAtMost C 6 [0,3] 1=false ∧ readsAtMost C 6 [1,5] 1=false ∧
    gateVal 6 C 2 (pairInput (0:Fin 6) 3)=true ∧ gateVal 6 C 2 (pairInput (1:Fin 6) 5)=true ∧
    gateVal 6 C 5 (pairInput (0:Fin 6) 3)=true ∧ gateVal 6 C 5 (pairInput (1:Fin 6) 5)=true ∧
    ¬BelowF G C 2 ∧ ¬BelowF G C 5 := by decide +kernel
theorem firstCannot (p q : Fin 8) : BelowF G (wire p q 9 10) 2 →
    gateVal 6 (wire p q 9 10) 2 (pairInput (0:Fin 6) 3)=false ∨
    gateVal 6 (wire p q 9 10) 2 (pairInput (1:Fin 6) 5)=false := by
  revert p q;decide +kernel
theorem retainsFirst (p q : Fin 8) (r t : Fin 11) :
    (gateVal 6 (wire p q 9 10) 2 (pairInput (0:Fin 6) 3)=false →
      circuitFun 6 (wire p q r t) (pairInput (0:Fin 6) 3)=false) ∧
    (gateVal 6 (wire p q 9 10) 2 (pairInput (1:Fin 6) 5)=false →
      circuitFun 6 (wire p q r t) (pairInput (1:Fin 6) 5)=false) := by
  revert p q r t;decide +kernel
theorem simultaneous (p q : Fin 8) (r t : Fin 11) (safe : BelowF G (wire p q r t) 2) :
    circuitFun 6 (wire p q r t) (pairInput (0:Fin 6) 3)=false ∨
    circuitFun 6 (wire p q r t) (pairInput (1:Fin 6) 5)=false := by
  have same : BelowF G (wire p q 9 10) 2 := safe
  exact (firstCannot p q same).imp (retainsFirst p q r t).1 (retainsFirst p q r t).2
end PEqualNP.Outside.L_meta_8935.Correlated
