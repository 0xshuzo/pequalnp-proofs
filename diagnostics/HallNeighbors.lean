import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_691.HallNeighbors
variable {m : Nat}
abbrev E (m : Nat) := Fin m × Fin m
noncomputable def neigh (x : Finset (E m)) (s : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j => ∃ i∈s, (i,j)∈x)

theorem neighbors {x y : Finset (E m)} {s t : Finset (Fin m)} {a : E m}
    (size : s.card+t.card=m+1)
    (none : ∀ i∈s, ∀ j∈t, (i,j)∉y)
    (uniq : ∀ e∈x, e∉y → e=a)
    (σ : Equiv.Perm (Fin m)) (good : ∀ i, (i,σ i)∈x) :
    a.1∈s ∧ a.2∈t ∧ neigh x s = insert a.2 (Finset.univ \ t) := by
  classical
  let U := Finset.univ \ t
  let N := s.map σ.toEmbedding
  have cardU : U.card = m-t.card := by
    simp [U,Finset.card_sdiff_of_subset]
  have cardN : N.card = s.card := Finset.card_map _
  have tc : t.card ≤ m := by simpa using Finset.card_le_univ t
  have outside : ∃ i ∈ s, σ i ∈ t := by
    by_contra! no
    have sub : N ⊆ U := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no i hi⟩
    have := Finset.card_le_card sub
    omega
  obtain ⟨i,ii,ij⟩ := outside
  have pi := uniq (i,σ i) (good i) (none i ii _ ij)
  have ai := congrArg Prod.fst pi
  have aj := congrArg Prod.snd pi
  change i = a.1 at ai
  change σ i = a.2 at aj
  have atc : a.2 ∈ t := aj ▸ ij
  have an : a.2 ∉ U := fun h => (Finset.mem_sdiff.mp h).2 atc
  have sub : neigh x s ⊆ insert a.2 U := by
    intro j hj
    obtain ⟨z,zs,zx⟩ := (Finset.mem_filter.mp hj).2
    by_cases jt : j ∈ t
    · have e := uniq (z,j) zx (none z zs j jt)
      exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.snd e))
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,jt⟩)
  have ne : N ⊆ neigh x s := by
    intro j hj
    obtain ⟨z,zs,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,zs,good z⟩
  have cc : (insert a.2 U).card=U.card+1 := Finset.card_insert_of_notMem an
  have eq : N=insert a.2 U := Finset.eq_of_subset_of_card_le (ne.trans sub) (by omega)
  refine ⟨ai ▸ ii,atc,Finset.Subset.antisymm sub ?_⟩
  exact eq ▸ ne

theorem recover {x : Finset (E m)} {s t : Finset (Fin m)} {j : Fin m}
    (jt : j∈t) (h : neigh x s = insert j (Finset.univ \ t)) :
    (∑ q ∈ neigh x s, q.val) = j.val + ∑ q ∈ Finset.univ \ t, q.val := by
  classical
  rw [h, Finset.sum_insert (fun mem => (Finset.mem_sdiff.mp mem).2 jt)]

end PEqualNP.Outside.L_clb_691.HallNeighbors
