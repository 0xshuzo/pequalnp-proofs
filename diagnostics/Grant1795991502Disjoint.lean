import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8935.DisjointControl
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.ReadK PEqualNP.TopForm
abbrev G := edgeGraph 6 [(0,3),(0,4),(1,4),(1,5),(2,5),(2,3)]
def wire (p q : Nat) : Circuit := ⟨[
  ⟨.or,[0,1]⟩, ⟨.or,[3,5]⟩, ⟨.and,[p,q]⟩,
  ⟨.and,[8,0]⟩, ⟨.and,[9,3]⟩, ⟨.and,[8,1]⟩, ⟨.and,[11,5]⟩,
  ⟨.and,[6,4]⟩, ⟨.and,[2,7]⟩, ⟨.or,[10,12]⟩, ⟨.or,[13,14]⟩, ⟨.or,[15,16]⟩],17⟩
def C := wire 6 7
def opt : Circuit := ⟨[⟨.or,[3,4]⟩,⟨.and,[0,6]⟩,⟨.or,[4,5]⟩,⟨.and,[1,8]⟩,
  ⟨.or,[3,5]⟩,⟨.and,[2,10]⟩,⟨.or,[7,9]⟩,⟨.or,[12,11]⟩],13⟩
theorem semantics : ∀ x : Fin 6→Bool, circuitFun 6 C x=graphFun G ∅ x ∧ circuitFun 6 opt x=circuitFun 6 C x := by decide +kernel
theorem normal : IsAO2 6 C ∧ TopForm G C ∧ junk G C={2,3,5} ∧ C.size=12 ∧ IsAO2 6 opt ∧ opt.size=8 := by decide +kernel
theorem double : G.Adj 0 3 ∧ G.Adj 1 5 ∧ (s((0:Fin 6),3) : Sym2 (Fin 6))≠s(1,5) ∧
    readsAtMost C 6 [0,3] 1=false ∧ readsAtMost C 6 [1,5] 1=false ∧
    gateVal 6 C 2 (pairInput (0:Fin 6) 3)=true ∧ gateVal 6 C 2 (pairInput (1:Fin 6) 5)=true ∧
    ¬BelowF G C 2 := by decide +kernel
theorem noEarlierBank : ∀ p q : Fin 8, BelowF G (wire p q) 2 →
    circuitFun 6 (wire p q) (pairInput (0:Fin 6) 3)=false ∨
    circuitFun 6 (wire p q) (pairInput (1:Fin 6) 5)=false := by decide +kernel
end PEqualNP.Outside.L_meta_8935.DisjointControl
