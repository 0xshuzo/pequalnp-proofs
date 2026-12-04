import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.ExteriorPetals

/-- At most one arm must be sacrificed per crossing helper, independently of
how many private wires or other arms that helper reads. -/
theorem hit {m h : Nat} (supports : Fin h → Finset (Fin m))
    (nonempty : ∀ j, (supports j).Nonempty) :
    ∃ killed : Finset (Fin m), killed.card ≤ h ∧
      m ≤ (Finset.univ \ killed).card + h ∧
      ∀ j, ∃ i ∈ killed, i ∈ supports j := by
  classical
  choose f hf using nonempty
  let k := Finset.univ.image f
  refine ⟨k, ?_, ?_, ?_⟩
  · simpa [k] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin h))) (f := f))
  · have sub : k ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
    have eqv := Finset.card_sdiff_add_card_eq_card sub
    have small : k.card ≤ h := by
      simpa [k] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin h))) (f := f))
    simp only [Finset.card_univ,Fintype.card_fin] at eqv
    omega
  · intro j
    exact ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hf j⟩

/-- The connected binary DAG on m+K+1 raw wires plus h used helpers has
no room for the restricted t-petal DAG once its excess is preserved.
The hypotheses isolate the restriction-minor inequality and finite floor. -/
theorem exact_debit (m K h t whole residue : Nat)
    (live : m ≤ t+h) (localFloor : 3*t ≤ residue+1)
    (minor : residue+(1+m+K+h) ≤ whole+(2*t+1)) :
    K+2*m ≤ whole+1 := by omega

end PEqualNP.Outside.L_meta_9743.ExteriorPetals
