import Mathlib
namespace PEqualNP.Outside.L_meta_17681.Extension
def privateCol {n m} (E : Finset (Fin n × Fin m)) (p : Fin n) (j : Fin m) : Prop :=
  (p,j)∈E ∧ ∀ e∈E, e.2=j → e.1=p

def repeated {n m} (E : Finset (Fin n × Fin m)) : Prop :=
  ∃ p j k, j≠k ∧ privateCol E p j ∧ privateCol E p k

def squareFree {n m} (E : Finset (Fin n × Fin m)) : Prop := ∀ a b i j,
  a≠b → i≠j → ¬((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)


end PEqualNP.Outside.L_meta_17681.Extension
namespace PEqualNP.Outside.L_meta_17681.Extension

def incidentRows {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (i,j)∈E)

@[simp] theorem mem_incidentRows {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) (i : Fin n) :
    i∈incidentRows E j ↔ (i,j)∈E := by simp [incidentRows]

def activeColumns {n m} (E : Finset (Fin n × Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => (incidentRows E j).Nonempty)

private noncomputable def sig {n} (N : Finset (Fin n)) : Finset (Fin n) :=
  if h : 2 ≤ N.card then (Finset.exists_subset_card_eq h).choose else N

private theorem sig_sub {n} (N : Finset (Fin n)) : sig N ⊆ N := by
  classical
  by_cases h : 2 ≤ N.card
  · simpa only [sig,dif_pos h] using (Finset.exists_subset_card_eq h).choose_spec.1
  · simp [sig,h]

private theorem sig_large {n} (N : Finset (Fin n)) (h : 2 ≤ N.card) : (sig N).card = 2 := by
  classical
  simpa only [sig,dif_pos h] using (Finset.exists_subset_card_eq h).choose_spec.2

private theorem sig_bound {n} (N : Finset (Fin n)) (h : N.Nonempty) :
    (sig N).card=1 ∨ (sig N).card=2 := by
  classical
  by_cases big : 2 ≤ N.card
  · exact Or.inr (sig_large N big)
  · left
    have pos := Finset.card_pos.mpr h
    simpa only [sig,dif_neg big] using (by omega : N.card=1)

private theorem only_parent {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) (p : Fin n)
    (hp : p∈sig (incidentRows E j)) (one : (sig (incidentRows E j)).card=1) : privateCol E p j := by
  classical
  have sm : ¬2 ≤ (incidentRows E j).card := by
    intro big
    have two := sig_large _ big
    omega
  have sub := sig_sub (incidentRows E j) hp
  refine ⟨(mem_incidentRows ..).mp sub,?_⟩
  rintro ⟨a,b⟩ hab eq
  change b=j at eq
  subst b
  exact Finset.card_le_one.mp (by omega : (incidentRows E j).card ≤ 1) a
    ((mem_incidentRows E j a).mpr hab) p sub

theorem normalized_columns_bound {n m} (E : Finset (Fin n × Fin m))
    (sq : squareFree E) (nd : ¬ repeated E) :
    (activeColumns E).card ≤ n+n.choose 2 := by
  classical
  let f (j : Fin m) := sig (incidentRows E j)
  let A := (Finset.univ : Finset (Fin n)).powersetCard 1
  let B := (Finset.univ : Finset (Fin n)).powersetCard 2
  have bound : (activeColumns E).card ≤ (A ∪ B).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      have ne := (Finset.mem_filter.mp hj).2
      rcases sig_bound _ ne with one|two
      · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,one⟩)
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,two⟩)
    · intro j hj k hk eq
      change sig (incidentRows E j) = sig (incidentRows E k) at eq
      by_contra diff
      have ne := (Finset.mem_filter.mp hj).2
      rcases sig_bound _ ne with one|two
      · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (sig (incidentRows E j)).card)
        exact nd ⟨p,j,k,diff,only_parent E j p hp one,
          only_parent E k p (eq ▸ hp) (eq ▸ one)⟩
      · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<(sig (incidentRows E j)).card)
        have aj := (mem_incidentRows E j a).mp (sig_sub _ ha)
        have bj := (mem_incidentRows E j b).mp (sig_sub _ hb)
        have ak := (mem_incidentRows E k a).mp (sig_sub _ (eq ▸ ha))
        have bk := (mem_incidentRows E k b).mp (sig_sub _ (eq ▸ hb))
        exact sq a b j k ab diff ⟨aj,ak,bj,bk⟩
  have count := Finset.card_union_le A B
  exact bound.trans (by simpa [A,B,Finset.card_powersetCard] using count)

end PEqualNP.Outside.L_meta_17681.Extension
