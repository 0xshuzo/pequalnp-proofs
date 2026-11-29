import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Product
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
theorem fuel_witness {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (d : ℕ) (i : Fin C.size), C.gateValFuel U d i = true →
      ∃ k : Fin C.size, (∃ v ∈ C.leftVars k, v ∈ U) ∧ (∃ v ∈ C.rightVars k, v ∈ U) := by
  intro d
  induction d with
  | zero =>
    intro i h
    simp [AndCountCircuit.gateValFuel] at h
  | succ d ih =>
    intro i h
    simp only [AndCountCircuit.gateValFuel, Bool.and_eq_true,
      AndCountCircuit.sideTrue, decide_eq_true_eq] at h
    obtain ⟨hl, hr⟩ := h
    rcases hl with hl | ⟨j, _, _, hj⟩
    · rcases hr with hr | ⟨j, _, _, hj⟩
      · exact ⟨i, hl, hr⟩
      · exact ih j hj
    · exact ih j hj



theorem edgeCover {n:Nat} (G:SimpleGraph (Fin n)) (C:AndCountCircuit n)
    (_wf:C.WellFormed) (correct:C.Computes G) (out:C.outVars=∅)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (u v:Fin n) (uv:G.Adj u v) :
    ∃ i, (u∈C.leftVars i ∧ v∈C.rightVars i) ∨ (v∈C.leftVars i ∧ u∈C.rightVars i) := by
  classical
  have ev := (correct {u,v}).mpr ⟨u,by simp,v,by simp,uv⟩
  simp only [AndCountCircuit.eval,decide_eq_true_eq,out,Finset.notMem_empty,false_and,
      exists_false,false_or] at ev
  obtain ⟨i,_,on⟩ := ev
  obtain ⟨j,⟨a,ha,ay⟩,⟨b,hb,by'⟩⟩ := fuel_witness C {u,v} C.size i on
  refine ⟨j,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ay by'
  rcases ay with rfl|rfl <;> rcases by' with rfl|rfl
  · exact False.elim (Finset.disjoint_left.mp (dis j) ha hb)
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (Finset.disjoint_left.mp (dis j) ha hb)
end PEqualNP.Outside.L_meta_8528.Product
