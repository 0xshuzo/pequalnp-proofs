import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24470 : (
  ∀ (n k : ℕ), 0 < k → ∀ (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ a, ∃ b : Fin n → Bool, ∀ u v, adj a u = true → adj a v = true → adj u v = true → b u ≠ b v) →
    ∃ c : Fin n → Fin (2 * (n / k) + k), ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n k hk adj hsym hirr hnb

  have greedy : ∀ T : Finset (Fin n),
      (∀ a ∈ T, (T.filter (fun u => adj a u = true)).card < k) →
      ∃ c : Fin n → ℕ, (∀ u ∈ T, c u < k) ∧
        ∀ u ∈ T, ∀ v ∈ T, adj u v = true → c u ≠ c v := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 0, by simp, by simp⟩
    | insert x T hx ih =>
      intro hdeg
      obtain ⟨c', hc'b, hc'p⟩ := ih (by
        intro a ha
        have h1 := hdeg a (Finset.mem_insert_of_mem ha)
        have h2 : (T.filter (fun u => adj a u = true)).card ≤
            ((insert x T).filter (fun u => adj a u = true)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
        omega)
      set used := (T.filter (fun u => adj x u = true)).image c' with hused
      have hcard : used.card < k := by
        have h1 := hdeg x (Finset.mem_insert_self x T)
        have h2 : (T.filter (fun u => adj x u = true)).card ≤
            ((insert x T).filter (fun u => adj x u = true)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
        have h3 : used.card ≤ (T.filter (fun u => adj x u = true)).card := Finset.card_image_le
        omega
      have hne : (Finset.range k \ used).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.le_card_sdiff used (Finset.range k)
        simp only [Finset.card_range] at this
        omega
      obtain ⟨j, hj⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_range] at hj
      refine ⟨fun u => if u = x then j else c' u, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simp [hj.1]
        · have : u ≠ x := fun h => hx (h ▸ hu)
          simp [this, hc'b u hu]
      · intro u hu v hv huv
        have key : ∀ w ∈ T, adj x w = true → j ≠ c' w := by
          intro w hw hxw heq
          apply hj.2
          rw [hused, Finset.mem_image]
          exact ⟨w, Finset.mem_filter.mpr ⟨hw, hxw⟩, heq.symm⟩
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [hirr] at huv
        · have : v ≠ u := fun h => hx (h ▸ hv')
          simp only [this, ite_true, ite_false]
          exact key v hv' huv
        · have : u ≠ v := fun h => hx (h ▸ hu')
          simp only [this, ite_true, ite_false]
          exact fun h => key u hu' (by rw [hsym]; exact huv) h.symm
        · have h1 : u ≠ x := fun h => hx (h ▸ hu')
          have h2 : v ≠ x := fun h => hx (h ▸ hv')
          simp only [h1, h2, ite_false]
          exact hc'p u hu' v hv' huv

  have main : ∀ m, ∀ S : Finset (Fin n), S.card = m →
      ∃ c : Fin n → ℕ, (∀ u ∈ S, c u < 2 * (S.card / k) + k) ∧
        ∀ u ∈ S, ∀ v ∈ S, adj u v = true → c u ≠ c v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro S hS
      by_cases hbig : ∃ a ∈ S, k ≤ (S.filter (fun u => adj a u = true)).card
      · obtain ⟨a, _, ha⟩ := hbig
        set N := S.filter (fun u => adj a u = true) with hN
        have hNS : N ⊆ S := Finset.filter_subset _ _
        have hcard := Finset.card_sdiff_add_card_eq_card hNS
        obtain ⟨c', hc'b, hc'p⟩ := ihm (S \ N).card (by omega) (S \ N) rfl
        obtain ⟨b, hb⟩ := hnb a
        have hdiv : (S \ N).card / k + 1 ≤ S.card / k := by
          rw [← Nat.add_div_right _ hk]
          exact Nat.div_le_div_right (by omega)
        refine ⟨fun u => if u ∈ N then (if b u then 0 else 1) else c' u + 2, ?_, ?_⟩
        · intro u hu
          by_cases huN : u ∈ N
          · simp only [huN, ite_true]
            have hpos : 0 < S.card / k := Nat.div_pos (by omega) hk
            split <;> omega
          · simp only [huN, ite_false]
            have := hc'b u (Finset.mem_sdiff.mpr ⟨hu, huN⟩)
            omega
        · intro u hu v hv huv
          by_cases huN : u ∈ N <;> by_cases hvN : v ∈ N
          · simp only [huN, hvN, ite_true]
            have hau := (Finset.mem_filter.mp huN).2
            have hav := (Finset.mem_filter.mp hvN).2
            have := hb u v hau hav huv
            cases hbu : b u <;> cases hbv : b v <;> simp_all
          · simp only [huN, hvN, ite_true, ite_false]
            split <;> omega
          · simp only [huN, hvN, ite_true, ite_false]
            split <;> omega
          · simp only [huN, hvN, ite_false]
            have := hc'p u (Finset.mem_sdiff.mpr ⟨hu, huN⟩) v
              (Finset.mem_sdiff.mpr ⟨hv, hvN⟩) huv
            omega
      · push Not at hbig
        obtain ⟨c, hcb, hcp⟩ := greedy S hbig
        exact ⟨c, fun u hu => by have := hcb u hu; omega, hcp⟩
  obtain ⟨c, hcb, hcp⟩ := main n Finset.univ (by simp)
  have hn : (Finset.univ : Finset (Fin n)).card = n := by simp
  refine ⟨fun u => ⟨c u, by have := hcb u (Finset.mem_univ u); rw [hn] at this; exact this⟩, ?_⟩
  intro u v huv h
  apply hcp u (Finset.mem_univ u) v (Finset.mem_univ v) huv
  exact congrArg Fin.val h
