import Mathlib
import PEqualNP.Defs
namespace Tariff6192
open scoped BigOperators
private lemma degree_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

private lemma edge_cover_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hcover : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    G.edgeFinset.card ≤ ∑ v ∈ S, G.degree v := by
  classical
  calc
    G.edgeFinset.card ≤ (S.biUnion (fun v => G.incidenceFinset v)).card := by
      apply Finset.card_le_card
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        apply Finset.mem_biUnion.mpr
        rcases hcover u v hadj with hu | hv
        · exact ⟨u, hu, SimpleGraph.mem_incidenceFinset.mpr
            (G.mk'_mem_incidenceSet_left_iff.mpr hadj)⟩
        · exact ⟨v, hv, SimpleGraph.mem_incidenceFinset.mpr
            (G.mk'_mem_incidenceSet_right_iff.mpr hadj)⟩
    _ ≤ ∑ v ∈ S, G.degree v := by
      simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using
        (Finset.card_biUnion_le (s := S) (t := fun v => G.incidenceFinset v))

variable {n:Nat} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (z:Fin n) (D:Finset (Fin n))
def degreeRule := ∀ i,G.degree i=if i=z then 0 else if i∈D then 2 else 3
theorem edges (d3:D.card=3) (zd:z∉D) (deg:degreeRule G z D) :
   2*G.edgeSet.ncard+6=3*n := by
  classical
  have per (i:Fin n) : G.degree i+(if i∈D then 1 else 0)+(if i=z then 3 else 0)=3 := by
    by_cases h:i=z
    · subst i; simp [deg z,zd]
    · by_cases mem:i∈D <;> simp [deg i,h,mem]
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>per i)
  have count : (∑i:Fin n,if i∈D then 1 else 0)=3 := by
    rw [←Finset.sum_filter]
    simpa using d3
  simp only [Finset.sum_add_distrib,count,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have twice := G.sum_degrees_eq_twice_card_edges
  have co : G.edgeSet.ncard=G.edgeFinset.card := by rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
  omega

theorem coverFloor (d3:D.card=3) (zd:z∉D) (deg:degreeRule G z D)
    (S:Finset (Fin n)) (cover:∀a b,G.Adj a b→a∈S∨b∈S) :
    2*n ≤ G.edgeSet.ncard+S.card+4 := by
  have bound := edge_cover_bound G S cover
  have dmax (i) : G.degree i≤3 := by rw [deg i]; split_ifs <;> decide
  have cap := Finset.sum_le_sum (s:=S) (fun i _=>dmax i)
  simp only [Finset.sum_const,smul_eq_mul] at cap
  have sum := edges G z D d3 zd deg
  have co : G.edgeSet.ncard=G.edgeFinset.card := by rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
  omega
end Tariff6192
