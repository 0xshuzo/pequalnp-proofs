import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17679.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover
set_option maxHeartbeats 4000000
def C : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[0,5]⟩,⟨.and,[9,10]⟩,⟨.or,[4,5]⟩,⟨.or,[12,6]⟩,⟨.or,[13,7]⟩,⟨.and,[11,14]⟩,⟨.or,[5,8]⟩,⟨.and,[1,16]⟩,⟨.or,[6,8]⟩,⟨.and,[2,18]⟩,⟨.or,[7,8]⟩,⟨.and,[3,20]⟩,⟨.or,[15,17]⟩,⟨.or,[22,19]⟩,⟨.or,[23,21]⟩], 24⟩
def E : Finset (Fin 4 × Fin 5) := {(0,0),(0,1),(0,2),(0,3),(1,1),(2,2),(3,3),(1,4),(2,4),(3,4)}
abbrev touch (u : Fin 9) (e : Fin 4 × Fin 5) := Fin.castAdd 5 e.1=u ∨ Fin.natAdd 4 e.2=u
def board (x : Fin 9 → Bool) := decide (∃ e∈E,x (Fin.castAdd 5 e.1)=true ∧ x (Fin.natAdd 4 e.2)=true)
theorem geometry :
 (∀ a b : Fin 4, ∀ i j : Fin 5, a≠b → i≠j → ¬((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)) ∧
 (E.filter (touch 4)).card=1 ∧ (E.filter (touch 0)).card=4 ∧
 (∀ u v : Fin 9, u≠v → (E.filter (touch u)).card=1 → (∃e∈E,touch u e ∧ touch v e) →
  3≤(E.filter (touch v)).card) ∧ (∀ u : Fin 9, (E.filter (fun e => ¬ touch u e)).Nonempty) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro u v uv deg hit
    have sole : ∀ k : Fin 9, (E.filter (touch k)).card=1 → k=4 := by decide +kernel
    obtain rfl := sole u deg
    obtain ⟨e,he,hu,hv⟩ := hit
    have tagged : ∀ f∈E, touch 4 f → f=(0,0) := by decide +kernel
    obtain rfl := tagged e he hu
    rcases hv with eq|eq
    · subst v; decide +kernel
    · exact (uv eq).elim
  · intro u
    have nonzero : ∀ k : Fin 9, 0 < (E.filter (fun e => ¬touch k e)).card := by decide +kernel
    exact Finset.card_pos.mp (nonzero u)
theorem physical : IsAO2 9 C := by decide +kernel
theorem read_count : readers 0 C 0 = {0,1} ∧ (gateAt C 0).inputs=[0,1] ∧
  (gateAt C 1).inputs=[0,5] ∧ (gateAt C 0).op=.or ∧ (gateAt C 1).op=.or := by exact ⟨by decide +kernel,rfl,rfl,rfl,rfl⟩
theorem correct : circuitFun 9 C = board := by
  funext x
  exact (by decide +kernel : ∀ z : Fin 9 → Bool, circuitFun 9 C z=board z) x
end PEqualNP.Outside.L_meta_17679.Control
