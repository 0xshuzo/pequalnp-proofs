import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.TightStars
abbrev V := Fin 20
def nb : V → Nat := ![131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def mate : V → V := ![7,6,19,0,4,5,2,12,8,14,17,10,11,9,13,1,15,16,18,3]
def arc (r s : V) := (nb r).testBit (mate s).val = true
instance (r s : V) : Decidable (arc r s) := inferInstanceAs (Decidable ((nb r).testBit (mate s).val = true))
theorem mate_inj : Function.Injective mate := by
  have h : ∀ r s, mate r = mate s → r=s := by decide +kernel
  exact fun _ _ => h _ _
theorem loop : ∀ r, arc r r := by decide +kernel
theorem fromRoot (visit : V → Prop) (step : ∀ a b, arc a b → visit a → visit b) (r : V) : visit 0 → visit r := by
  intro seed
  fin_cases r
  · exact seed
  · exact (step 10 1 (by decide +kernel) (step 0 10 (by decide +kernel) seed))
  · exact (step 19 2 (by decide +kernel) (step 3 19 (by decide +kernel) (step 0 3 (by decide +kernel) seed)))
  · exact (step 0 3 (by decide +kernel) seed)
  · exact (step 5 4 (by decide +kernel) (step 0 5 (by decide +kernel) seed))
  · exact (step 0 5 (by decide +kernel) seed)
  · exact (step 3 6 (by decide +kernel) (step 0 3 (by decide +kernel) seed))
  · exact (step 5 7 (by decide +kernel) (step 0 5 (by decide +kernel) seed))
  · exact (step 3 8 (by decide +kernel) (step 0 3 (by decide +kernel) seed))
  · exact (step 7 9 (by decide +kernel) (step 5 7 (by decide +kernel) (step 0 5 (by decide +kernel) seed)))
  · exact (step 0 10 (by decide +kernel) seed)
  · exact (step 3 11 (by decide +kernel) (step 0 3 (by decide +kernel) seed))
  · exact (step 6 12 (by decide +kernel) (step 3 6 (by decide +kernel) (step 0 3 (by decide +kernel) seed)))
  · exact (step 10 13 (by decide +kernel) (step 0 10 (by decide +kernel) seed))
  · exact (step 6 14 (by decide +kernel) (step 3 6 (by decide +kernel) (step 0 3 (by decide +kernel) seed)))
  · exact (step 5 15 (by decide +kernel) (step 0 5 (by decide +kernel) seed))
  · exact (step 10 16 (by decide +kernel) (step 0 10 (by decide +kernel) seed))
  · exact (step 11 17 (by decide +kernel) (step 3 11 (by decide +kernel) (step 0 3 (by decide +kernel) seed)))
  · exact (step 11 18 (by decide +kernel) (step 3 11 (by decide +kernel) (step 0 3 (by decide +kernel) seed)))
  · exact (step 3 19 (by decide +kernel) (step 0 3 (by decide +kernel) seed))
theorem toRoot (visit : V → Prop) (step : ∀ a b, arc a b → visit a → visit b) (r : V) : visit r → visit 0 := by
  intro seed
  fin_cases r
  · exact seed
  · exact (step 8 0 (by decide +kernel) (step 1 8 (by decide +kernel) seed))
  · exact (step 2 0 (by decide +kernel) seed)
  · exact (step 8 0 (by decide +kernel) (step 3 8 (by decide +kernel) seed))
  · exact (step 2 0 (by decide +kernel) (step 12 2 (by decide +kernel) (step 4 12 (by decide +kernel) seed)))
  · exact (step 7 0 (by decide +kernel) (step 5 7 (by decide +kernel) seed))
  · exact (step 2 0 (by decide +kernel) (step 12 2 (by decide +kernel) (step 6 12 (by decide +kernel) seed)))
  · exact (step 7 0 (by decide +kernel) seed)
  · exact (step 8 0 (by decide +kernel) seed)
  · exact (step 8 0 (by decide +kernel) (step 9 8 (by decide +kernel) seed))
  · exact (step 11 0 (by decide +kernel) (step 10 11 (by decide +kernel) seed))
  · exact (step 11 0 (by decide +kernel) seed)
  · exact (step 2 0 (by decide +kernel) (step 12 2 (by decide +kernel) seed))
  · exact (step 7 0 (by decide +kernel) (step 13 7 (by decide +kernel) seed))
  · exact (step 2 0 (by decide +kernel) (step 14 2 (by decide +kernel) seed))
  · exact (step 2 0 (by decide +kernel) (step 12 2 (by decide +kernel) (step 15 12 (by decide +kernel) seed)))
  · exact (step 7 0 (by decide +kernel) (step 16 7 (by decide +kernel) seed))
  · exact (step 2 0 (by decide +kernel) (step 14 2 (by decide +kernel) (step 17 14 (by decide +kernel) seed)))
  · exact (step 8 0 (by decide +kernel) (step 9 8 (by decide +kernel) (step 18 9 (by decide +kernel) seed)))
  · exact (step 2 0 (by decide +kernel) (step 19 2 (by decide +kernel) seed))
theorem fullOpposite (A B : Finset V) (cover : ∀ a b, arc a b → a ∈ A ∨ mate b ∈ B)
    (total : A.card + B.card ≤ 20) : A = Finset.univ ∨ B = Finset.univ := by
  classical
  let Z := (Finset.univ : Finset V) \ A
  have sub : Z.image mate ⊆ B := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact (cover z z (loop z)).resolve_left (Finset.mem_sdiff.mp hz).2
  have zs : Z.card = 20 - A.card := by
    change ((Finset.univ : Finset V) \ A).card = 20 - A.card
    rw [Finset.card_sdiff]
    simp [V]
  have ac : A.card ≤ 20 := by simpa using Finset.card_le_univ A
  have same : Z.image mate = B := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ mate_inj,zs]
    omega
  have closure : ∀ a b, arc a b → a∈Z → b∈Z := by
    intro a b e ha
    have hb := (cover a b e).resolve_left (Finset.mem_sdiff.mp ha).2
    rw [← same] at hb
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hb
    exact mate_inj eq ▸ hj
  by_cases blank : Z = ∅
  · left
    apply Finset.eq_univ_of_forall
    intro r
    by_contra missing
    have z : r∈Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,missing⟩
    simp [blank] at z
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr blank
    have root := toRoot (fun z => z∈Z) closure v hv
    have full : Z = Finset.univ := Finset.eq_univ_of_forall (fun r => fromRoot (fun z => z∈Z) closure r root)
    right
    apply Finset.eq_univ_of_card
    rw [← same,Finset.card_image_of_injective _ mate_inj,full]
    simp
end PEqualNP.Outside.L_meta_9838.TightStars
