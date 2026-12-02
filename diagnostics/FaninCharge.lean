import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743_aux

/-- Nodes with at most one label or with an earlier equal signal are free.
Every other eligible node has two eligible earlier parents and is charged. -/
theorem faninCharge {α : Type*} [DecidableEq α] (labels : ℕ → Finset α)
    (eligible charged : ℕ → Prop) [DecidablePred charged]
    (step : ∀ j, eligible j →
      (labels j).card ≤ 1 ∨
      (∃ a < j, eligible a ∧ labels j = labels a) ∨
      ∃ a < j, ∃ b < j, eligible a ∧ eligible b ∧ charged j ∧
        labels j ⊆ labels a ∪ labels b)
    (k : ℕ) (roots : Finset ℕ) (scope : ∀ j ∈ roots, j < k ∧ eligible j) :
    (roots.biUnion labels).card ≤ roots.card + ((Finset.range k).filter charged).card := by
  classical
  induction k generalizing roots with
  | zero =>
    have : roots = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact Nat.not_lt_zero _ (scope j hj).1
    simp [this]
  | succ k ih =>
    let P := (Finset.range k).filter charged
    let Q := (Finset.range (k+1)).filter charged
    have pq : P ⊆ Q := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hb,hc⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega),hc⟩
    have hpq := Finset.card_le_card pq
    change (roots.biUnion labels).card ≤ roots.card + Q.card
    by_cases hk : k ∈ roots
    · let R := roots.erase k
      have rs : ∀ j ∈ R, j < k ∧ eligible j := by
        intro j hj
        obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hj
        obtain ⟨hb,he⟩ := scope j hr
        exact ⟨by omega,he⟩
      have er : R.card + 1 = roots.card := Finset.card_erase_add_one hk
      have cover : roots.biUnion labels ⊆ R.biUnion labels ∪ labels k := by
        intro x hx
        obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx
        by_cases e : j = k
        · exact Finset.mem_union_right _ (e ▸ hxj)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨e,hj⟩,hxj⟩)
      rcases step k (scope k hk).2 with small | ⟨a,ha,ea,h⟩ | ⟨a,ha,b,hb,ea,eb,hck,h⟩
      · have ind : (R.biUnion labels).card ≤ R.card + P.card := ih R rs
        have c := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
        omega
      · let T := insert a R
        have ts : ∀ j ∈ T, j < k ∧ eligible j := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact ⟨ha,ea⟩
          · exact rs j hj
        have ind : (T.biUnion labels).card ≤ T.card + P.card := ih T ts
        have ct : T.card ≤ R.card+1 := Finset.card_insert_le _ _
        have sub : roots.biUnion labels ⊆ T.biUnion labels := by
          intro x hx
          rcases Finset.mem_union.mp (cover hx) with hx | hx
          · obtain ⟨j,hj,m⟩ := Finset.mem_biUnion.mp hx
            exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_insert_of_mem hj,m⟩
          · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self _ _,h ▸ hx⟩
        have := Finset.card_le_card sub
        omega
      · let T := insert a (insert b R)
        have ts : ∀ j ∈ T, j < k ∧ eligible j := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact ⟨ha,ea⟩
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact ⟨hb,eb⟩
          · exact rs j hj
        have ind : (T.biUnion labels).card ≤ T.card + P.card := ih T ts
        have ct : T.card ≤ R.card+2 := by
          have h1 := Finset.card_insert_le a (insert b R)
          have h2 := Finset.card_insert_le b R
          dsimp [T]
          omega
        have sub : roots.biUnion labels ⊆ T.biUnion labels := by
          intro x hx
          rcases Finset.mem_union.mp (cover hx) with hx | hx
          · obtain ⟨j,hj,m⟩ := Finset.mem_biUnion.mp hx
            exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj),m⟩
          · rcases Finset.mem_union.mp (h hx) with m | m
            · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self _ _,m⟩
            · exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),m⟩
        have := Finset.card_le_card sub
        have gain : P.card + 1 ≤ Q.card := by
          have ne : k ∉ P := by simp [P]
          have ins : insert k P ⊆ Q := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | m
            · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hck⟩
            · exact pq m
          simpa [Finset.card_insert_of_notMem ne] using Finset.card_le_card ins
        omega
    · have rs : ∀ j ∈ roots, j < k ∧ eligible j := by
        intro j hj
        have ne : j ≠ k := fun e => hk (e ▸ hj)
        obtain ⟨hb,he⟩ := scope j hj
        exact ⟨by omega,he⟩
      have ind : (roots.biUnion labels).card ≤ roots.card + P.card := ih roots rs
      omega

end PEqualNP.Outside.L_meta_9743_aux
