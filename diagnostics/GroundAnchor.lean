import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_709_aux.GroundAnchor

abbrev Ground := Fin 11
abbrev Wire := Finset Ground

def label (a b : Wire) (z : Ground) : Fin 3 :=
  if z ∈ a then 0 else if z ∈ b then 1 else 2

theorem zero_iff (a b : Wire) (z : Ground) : label a b z = 0 ↔ z ∈ a := by
  by_cases ha : z ∈ a <;> by_cases hb : z ∈ b <;> simp [label,ha,hb]

theorem one_iff (a b : Wire) (hd : Disjoint a b) (z : Ground) :
    label a b z = 1 ↔ z ∈ b := by
  by_cases ha : z ∈ a
  · have hb : z ∉ b := fun h => (Finset.disjoint_left.mp hd) ha h
    simp [label,ha,hb]
  · by_cases hb : z ∈ b <;> simp [label,ha,hb]

theorem two_iff (a b : Wire) (z : Ground) :
    label a b z = 2 ↔ z ∈ (a ∪ b)ᶜ := by
  by_cases ha : z ∈ a <;> by_cases hb : z ∈ b <;> simp [label,ha,hb]

theorem fiber_size (a b : Wire) (ha : a.card = 4) (hb : b.card = 4)
    (hd : Disjoint a b) (k : Fin 3) :
    Fintype.card {z : Ground // label a b z = k} = if k = 2 then 3 else 4 := by
  have transfer (s : Wire) (i : Fin 3) (equiv : ∀z, label a b z = i ↔ z ∈ s) :
      Fintype.card {z : Ground // label a b z = i} = s.card := by
    let e : {z : Ground // label a b z = i} ≃ {z : Ground // z ∈ s} :=
      Equiv.subtypeEquivRight equiv
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  fin_cases k
  · exact (transfer a 0 (zero_iff a b)).trans ha
  · exact (transfer b 1 (one_iff a b hd)).trans hb
  · have hcomp : (a ∪ b)ᶜ.card = 3 := by
      rw [Finset.card_compl,Finset.card_union_of_disjoint hd,ha,hb]
      decide
    exact (transfer _ 2 (two_iff a b)).trans hcomp

theorem transport (a b c d : Wire) (ha : a.card = 4) (hb : b.card = 4)
    (hc : c.card = 4) (hd : d.card = 4) (hab : Disjoint a b) (hcd : Disjoint c d) :
    ∃ e : Equiv.Perm Ground, a.map e.toEmbedding = c ∧ b.map e.toEmbedding = d := by
  classical
  let eF (i : Fin 3) : {z : Ground // label a b z = i} ≃ {z : Ground // label c d z = i} :=
    Fintype.equivOfCardEq ((fiber_size a b ha hb hab i).trans (fiber_size c d hc hd hcd i).symm)
  let e : Equiv.Perm Ground :=
    ((Equiv.sigmaFiberEquiv (label a b)).symm.trans (Equiv.sigmaCongrRight eF)).trans
      (Equiv.sigmaFiberEquiv (label c d))
  have keep (z : Ground) : label c d (e z) = label a b z := by
    exact (eF (label a b z) ⟨z,rfl⟩).property
  have mapped (x y : Wire) (mem : ∀z, z ∈ x ↔ e z ∈ y) : x.map e.toEmbedding = y := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    constructor
    · intro h
      obtain ⟨t,ht,et⟩ := Finset.mem_map.mp h
      have te : t = v := e.injective et
      subst t
      exact (mem v).mp ht
    · intro h
      exact Finset.mem_map.mpr ⟨v,(mem v).mpr h,rfl⟩
  refine ⟨e,mapped a c (fun z => ?_),mapped b d (fun z => ?_)⟩
  · rw [← zero_iff a b z, ← zero_iff c d (e z),keep]
  · rw [← one_iff a b hab z, ← one_iff c d hcd (e z),keep]

end PEqualNP.Outside.L_clb_709_aux.GroundAnchor
