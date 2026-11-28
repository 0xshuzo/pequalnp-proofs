import Mathlib
import PEqualNP.Defs
namespace Test18601
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

theorem minimumCover {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ S : Finset (Fin n), (∀ a b, G.Adj a b → a∈S ∨ b∈S) ∧ S.card=G.vertexCoverNum.toNat ∧
       ∀ T : Finset (Fin n), (∀ a b, G.Adj a b → a∈T ∨ b∈T) → S.card≤T.card := by
  classical
  obtain ⟨Sset,hSenc,hScov⟩ := G.vertexCoverNum_exists
  let S : Finset (Fin n) := Sset.toFinset
  refine ⟨S,?_,?_,?_⟩
  · intro a b hab
    simpa [S] using hScov hab
  · have h1 : Sset.encard = (S.card : ℕ∞) := by
      simpa [S] using Set.encard_eq_coe_toFinset_card Sset
    rw [←hSenc,h1];rfl
  · intro T hT
    have hc : G.IsVertexCover (T : Set (Fin n)) := fun a b hab => by simpa using hT a b hab
    have le := hc.vertexCoverNum_le
    rw [←hSenc,Set.encard_eq_coe_toFinset_card Sset,Set.encard_coe_eq_coe_finsetCard] at le
    exact_mod_cast le

theorem matchingCover {n : ℕ} (G : SimpleGraph (Fin n)) (M : G.Subgraph)
    (mat : M.IsPerfectMatching) (S : Finset (Fin n)) (hc : ∀a b,G.Adj a b → a∈S ∨ b∈S) :
    n≤2*S.card := by
  classical
  have unique := SimpleGraph.Subgraph.isPerfectMatching_iff.mp mat
  let mate (i : Fin n) := Classical.choose (unique i)
  have spec (i : Fin n) : M.Adj i (mate i) := (Classical.choose_spec (unique i)).1
  have inv (i : Fin n) : mate (mate i)=i :=
    ((Classical.choose_spec (unique (mate i))).2 i (M.adj_symm (spec i))).symm
  have sub : Sᶜ ⊆ S.image mate := by
    intro i hi
    have ni := Finset.mem_compl.mp hi
    have yes := (hc i (mate i) (M.adj_sub (spec i))).resolve_left ni
    exact Finset.mem_image.mpr ⟨mate i,yes,inv i⟩
  have le := (Finset.card_le_card sub).trans (Finset.card_image_le)
  have ct := Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at ct
  omega
end Test18601
