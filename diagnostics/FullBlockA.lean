import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_706_aux.Block

private theorem pad {α : Type*} [DecidableEq α] {U V : Finset α} {k : ℕ}
    (h : U ⊆ V) (lo : U.card ≤ k) (hi : k ≤ V.card) :
    ∃ W : Finset α, U ⊆ W ∧ W ⊆ V ∧ W.card = k := by
  have add := Finset.card_sdiff_add_card_eq_card h
  obtain ⟨T,ts,tc⟩ := Finset.exists_subset_card_eq (show k - U.card ≤ (V \ U).card by omega)
  have dis : Disjoint U T := Finset.disjoint_left.mpr
    (fun _ hu ht => (Finset.mem_sdiff.mp (ts ht)).2 hu)
  refine ⟨U ∪ T,Finset.subset_union_left,?_,?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with hu | ht
    · exact h hu
    · exact (Finset.mem_sdiff.mp (ts ht)).1
  · rw [Finset.card_union_of_disjoint dis,tc]
    omega

/-- Exact obstruction to crossing two complete interval blocks in one direction. -/
theorem singleton_iff {n k g : ℕ} (U V : Finset (Fin n))
    (hk : 0 < k) (bigU : k ≤ U.card) (smallV : V.card ≤ k+g) (room : k+g < n) :
    (∃ X Y : Finset (Fin n), X ⊆ U ∧ V ⊆ Y ∧ X.card = k ∧ Y.card = k+g ∧
      (X \ Y).card = 1) ↔ ((U \ V).Nonempty ∧ (V \ U).card ≤ g+1) := by
  classical
  constructor
  · rintro ⟨X,Y,xu,vy,xc,yc,one⟩
    obtain ⟨a,h⟩ := Finset.card_eq_one.mp one
    have ha : a ∈ X \ Y := by rw [h]; exact Finset.mem_singleton_self _
    have axy := Finset.mem_sdiff.mp ha
    have sub : V \ U ⊆ Y \ X := by
      intro u hu
      have t := Finset.mem_sdiff.mp hu
      exact Finset.mem_sdiff.mpr ⟨vy t.1,fun hx => t.2 (xu hx)⟩
    have a1 := Finset.card_sdiff_add_card_inter X Y
    have a2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm Y X] at a2
    have b := Finset.card_le_card sub
    exact ⟨⟨a,Finset.mem_sdiff.mpr ⟨xu axy.1,fun hv => axy.2 (vy hv)⟩⟩,by omega⟩
  · rintro ⟨⟨a,ha⟩,near⟩
    have av := (Finset.mem_sdiff.mp ha).2
    have au := (Finset.mem_sdiff.mp ha).1
    let I := V ∩ U
    obtain ⟨B,bi,bc⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (k-1) I.card)
    have bo : B ⊆ U.erase a := by
      intro u hu
      have t := Finset.mem_inter.mp (bi hu)
      exact Finset.mem_erase.mpr ⟨fun eq => av (eq ▸ t.1),t.2⟩
    obtain ⟨W,bw,wu,wc⟩ := pad (k:=k-1) bo
        (by rw [bc]; exact Nat.min_le_left _ _)
        (by rw [Finset.card_erase_of_mem au]; omega)
    have vs : V ∪ W ⊆ (Finset.univ : Finset (Fin n)).erase a := by
      intro u hu
      rcases Finset.mem_union.mp hu with hv | hw
      · exact Finset.mem_erase.mpr ⟨fun eq => av (eq ▸ hv),Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (wu hw)).1,Finset.mem_univ _⟩
    have cu : (V ∪ W).card ≤ k+g := by
      have uv := Finset.card_union_add_card_inter V W
      have add := Finset.card_sdiff_add_card_inter V U
      have sub : B ⊆ V ∩ W := fun u hu => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (bi hu)).1,bw hu⟩
      have bound := Finset.card_le_card sub
      change B.card = min (k-1) (V ∩ U).card at bc
      omega
    obtain ⟨Y,vy,ys,yc⟩ := pad (k:=k+g) vs cu (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
      omega)
    have aw : a ∉ W := fun h => (Finset.mem_erase.mp (wu h)).1 rfl
    refine ⟨insert a W,Y,Finset.insert_subset au (fun u hu => (Finset.mem_erase.mp (wu hu)).2),
      fun u hu => vy (Finset.mem_union_left _ hu),?_,yc,?_⟩
    · rw [Finset.card_insert_of_notMem aw,wc]
      omega
    · have dif : insert a W \ Y = {a} := by
        ext u
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨eq | hw,hy⟩
          · exact eq
          · exact False.elim (hy (vy (Finset.mem_union_right _ hw)))
        · rintro rfl
          exact ⟨Or.inl rfl,fun h => (Finset.mem_erase.mp (ys h)).1 rfl⟩
      rw [dif,Finset.card_singleton]

end PEqualNP.Outside.L_clb_706_aux.Block
