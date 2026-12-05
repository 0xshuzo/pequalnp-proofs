import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25085_aux

theorem key (n : ℕ) (adj : Fin n → Fin n → Bool) (hirr : ∀ u, adj u u = false)
    (hsym : ∀ u v, adj u v = adj v u)
    (H : ∀ S I K : Finset (Fin n), S.Nonempty → I ⊆ S → K ⊆ S →
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) → (∀ v ∈ S, v ∉ I → ∃ u ∈ I, adj u v = true) →
      (∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) → (∀ v ∈ S, v ∉ K → ∃ u ∈ K, adj u v = false) →
      ∃ v, v ∈ I ∧ v ∈ K) :
    ∀ (k : ℕ) (S : Finset (Fin n)),
      (∀ s, s ⊆ S → (∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v = true) → s.card ≤ k) →
      ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ u ∈ S, ∀ v ∈ S, adj u v = true → c u ≠ c v := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    have hE : ∀ v ∈ S, False := by
      intro v hv
      have := hS {v} (Finset.singleton_subset_iff.mpr hv) (by
        intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab)
      simp at this
    exact ⟨fun _ => 0, fun v hv => (hE v hv).elim, fun u hu _ _ _ => (hE u hu).elim⟩
  | succ k ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨fun _ => 0, by simp [hSe], by simp [hSe]⟩
    let F := S.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, adj u v = false)
    obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card ⟨∅, by simp [F]⟩
    simp only [F, Finset.mem_filter, Finset.mem_powerset] at hIF hImax
    obtain ⟨hIS, hIind⟩ := hIF
    have hIdom : ∀ v ∈ S, v ∉ I → ∃ u ∈ I, adj u v = true := by
      intro v hv hvI
      by_contra hno
      push Not at hno
      have hno' : ∀ u ∈ I, adj u v = false := fun u hu => by simpa using hno u hu
      have hins := hImax (insert v I) ⟨Finset.insert_subset hv hIS, by
        intro a ha b hb
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hirr _
        · rw [hsym]; exact hno' b hb
        · exact hno' a ha
        · exact hIind a ha b hb⟩
      rw [Finset.card_insert_of_notMem hvI] at hins
      omega
    have hS' : ∀ s, s ⊆ S \ I → (∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v = true) → s.card ≤ k := by
      intro s hs hcl
      by_contra hlt
      push Not at hlt
      have hsS : s ⊆ S := hs.trans Finset.sdiff_subset
      let G := S.powerset.filter (fun K => s ⊆ K ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true)
      obtain ⟨K, hKG, hKmax⟩ := Finset.exists_max_image G Finset.card
        ⟨s, by simp only [G, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hsS, le_rfl, hcl⟩⟩
      simp only [G, Finset.mem_filter, Finset.mem_powerset] at hKG hKmax
      obtain ⟨hKS, hsK, hKcl⟩ := hKG
      have hKm : ∀ v ∈ S, v ∉ K → ∃ u ∈ K, adj u v = false := by
        intro v hv hvK
        by_contra hno
        push Not at hno
        have hno' : ∀ u ∈ K, adj u v = true := fun u hu => by simpa using hno u hu
        have hins := hKmax (insert v K) ⟨Finset.insert_subset hv hKS,
          hsK.trans (Finset.subset_insert _ _), by
          intro a ha b hb hab
          rw [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · rw [hsym]; exact hno' b hb
          · exact hno' a ha
          · exact hKcl a ha b hb hab⟩
        rw [Finset.card_insert_of_notMem hvK] at hins
        omega
      obtain ⟨x, hxI, hxK⟩ := H S I K hSne hIS hKS hIind hIdom hKcl hKm
      have hxs : x ∉ s := fun hx => (Finset.mem_sdiff.mp (hs hx)).2 hxI
      have hsub : insert x s ⊆ K := Finset.insert_subset hxK hsK
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hxs] at h1
      have h2 := hS K hKS hKcl
      omega
    obtain ⟨c', hc'lt, hc'p⟩ := ih (S \ I) hS'
    refine ⟨fun v => if v ∈ I then k else c' v, ?_, ?_⟩
    · intro v hv
      by_cases hvI : v ∈ I
      · simp [hvI]
      · simp only [hvI, ite_false]
        have := hc'lt v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
        omega
    · intro u hu v hv huv
      by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
      · rw [hIind u huI v hvI] at huv; exact absurd huv (by decide)
      · simp only [huI, hvI, ite_true, ite_false]
        have := hc'lt v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
        omega
      · simp only [huI, hvI, ite_true, ite_false]
        have := hc'lt u (Finset.mem_sdiff.mpr ⟨hu, huI⟩)
        omega
      · simp only [huI, hvI, ite_false]
        exact hc'p u (Finset.mem_sdiff.mpr ⟨hu, huI⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩) huv

end PEqualNP.Outside.L_lib_25085_aux

theorem PEqualNP.Outside.L_lib_25085 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
      (∀ S I K : Finset (Fin n), S.Nonempty → I ⊆ S → K ⊆ S →
        (∀ u ∈ I, ∀ v ∈ I, adj u v = false) → (∀ v ∈ S, v ∉ I → ∃ u ∈ I, adj u v = true) →
        (∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) → (∀ v ∈ S, v ∉ K → ∃ u ∈ K, adj u v = false) →
        ∃ v, v ∈ I ∧ v ∈ K) →
      ∀ k : ℕ, (∀ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v = true) → s.card ≤ k) →
        ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v := by
  intro n adj hirr hsym H k hk
  obtain ⟨c, hlt, hp⟩ := PEqualNP.Outside.L_lib_25085_aux.key n adj hirr hsym H k Finset.univ
    (fun s _ hs => hk s hs)
  refine ⟨fun v => ⟨c v, hlt v (Finset.mem_univ v)⟩, fun u v huv heq => ?_⟩
  exact hp u (Finset.mem_univ u) v (Finset.mem_univ v) huv (congrArg Fin.val heq)
