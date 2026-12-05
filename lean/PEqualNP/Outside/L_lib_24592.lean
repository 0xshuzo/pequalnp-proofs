import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24592_aux

def IsCl {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v = true

def IsInd {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, adj u v = false

theorem meet {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hp4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d → adj a b = true → adj b c = true →
      adj c d = true → (adj a c = true ∨ adj b d = true ∨ adj a d = true))
    (S I K : Finset (Fin n)) (hIS : I ⊆ S) (hKS : K ⊆ S)
    (hI : IsInd adj I) (hImax : ∀ v ∈ S, v ∉ I → ∃ i ∈ I, adj v i = true)
    (hK : IsCl adj K) (hKmax : ∀ v ∈ S, v ∉ K → ∃ w ∈ K, adj v w = false)
    (hKne : K.Nonempty) : ∃ x, x ∈ I ∧ x ∈ K := by
  classical
  by_contra hdis
  push_neg at hdis
  obtain ⟨k0, hk0⟩ := hKne
  have hk0I : k0 ∉ I := fun h => hdis k0 h hk0
  obtain ⟨j, hjI, _⟩ := hImax k0 (hKS hk0) hk0I
  obtain ⟨i, hiI, himax⟩ := Finset.exists_max_image I
    (fun x => (K.filter (fun w => adj x w = true)).card) ⟨j, hjI⟩
  obtain ⟨k, hkK, hik⟩ := hKmax i (hIS hiI) (hdis i hiI)
  obtain ⟨i', hi'I, hki'⟩ := hImax k (hKS hkK) (fun h => hdis k h hkK)
  have h1 : adj i' k = true := by rw [hsym]; exact hki'
  have hii' : i ≠ i' := by
    intro h
    rw [h, h1] at hik
    exact absurd hik (by decide)
  have hk' : ∃ k' ∈ K, adj i k' = true ∧ adj i' k' = false := by
    by_contra hno
    push_neg at hno
    have hss : K.filter (fun w => adj i w = true) ⊆ K.filter (fun w => adj i' w = true) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      have := hno w hw.1 hw.2
      simpa using this
    have hsub : K.filter (fun w => adj i w = true) ⊂ K.filter (fun w => adj i' w = true) := by
      rw [Finset.ssubset_iff_of_subset hss]
      refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨hkK, h1⟩
      · rw [Finset.mem_filter]; intro h; rw [hik] at h; exact absurd h.2 (by decide)
    have h2 := Finset.card_lt_card hsub
    have h3 := himax i' hi'I
    omega
  obtain ⟨k', hk'K, hik', hi'k'⟩ := hk'
  have hkk' : k' ≠ k := by
    intro h
    rw [h, hik] at hik'
    exact absurd hik' (by decide)
  have hk'k : adj k' k = true := hK k' hk'K k hkK hkk'
  have hiK : i ≠ k := by
    intro h
    apply hdis i hiI
    rw [h]; exact hkK
  have hk'i' : k' ≠ i' := by
    intro h
    apply hdis i' hi'I
    rw [← h]; exact hk'K
  rcases hp4 i k' k i' hiK hk'i' hii' hik' hk'k hki' with h | h | h
  · rw [hik] at h; exact absurd h (by decide)
  · rw [hsym, hi'k'] at h; exact absurd h (by decide)
  · rw [hI i hiI i' hi'I] at h; exact absurd h (by decide)

theorem color {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hirr : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hp4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d → adj a b = true → adj b c = true →
      adj c d = true → (adj a c = true ∨ adj b d = true ∨ adj a d = true)) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), (∀ s ⊆ S, IsCl adj s → s.card ≤ k) →
      ∃ c : Fin n → ℕ, (∀ u ∈ S, c u < k) ∧
        (∀ u ∈ S, ∀ v ∈ S, adj u v = true → c u ≠ c v) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    have hSe : ∀ u ∈ S, False := by
      intro u hu
      have h := hS {u} (Finset.singleton_subset_iff.2 hu) (by
        intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab)
      simp at h
    exact ⟨fun _ => 0, fun u hu => (hSe u hu).elim, fun u hu _ _ _ => (hSe u hu).elim⟩
  | succ k ih =>
    intro S hS
    obtain ⟨I, hImem, hIbest⟩ := Finset.exists_max_image
      (S.powerset.filter (fun T => IsInd adj T)) Finset.card
      ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset S, fun u hu => by simp at hu⟩⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hImem
    obtain ⟨hIS, hI⟩ := hImem
    have hImax : ∀ v ∈ S, v ∉ I → ∃ i ∈ I, adj v i = true := by
      intro v hv hvI
      by_contra hno
      push_neg at hno
      have hins : insert v I ∈ S.powerset.filter (fun T => IsInd adj T) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset hv hIS, ?_⟩
        intro a ha b hb
        rw [Finset.mem_insert] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · rw [ha, hb]; exact hirr v
        · rw [ha]; simpa using hno b hb
        · rw [hb, hsym]; simpa using hno a ha
        · exact hI a ha b hb
      have h4 := hIbest _ hins
      rw [Finset.card_insert_of_notMem hvI] at h4
      omega
    have hS' : ∀ s ⊆ S \ I, IsCl adj s → s.card ≤ k := by
      intro s hs hcl
      rcases s.eq_empty_or_nonempty with he | hne
      · rw [he]; simp
      have hsS : s ⊆ S := fun x hx => (Finset.mem_sdiff.1 (hs hx)).1
      obtain ⟨K, hKmem, hKbest⟩ := Finset.exists_max_image
        (S.powerset.filter (fun T => s ⊆ T ∧ IsCl adj T)) Finset.card
        ⟨s, by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hsS, Finset.Subset.refl _, hcl⟩⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hKmem
      obtain ⟨hKS, hsK, hK⟩ := hKmem
      have hKmax : ∀ v ∈ S, v ∉ K → ∃ w ∈ K, adj v w = false := by
        intro v hv hvK
        by_contra hno
        push_neg at hno
        have hins : insert v K ∈ S.powerset.filter (fun T => s ⊆ T ∧ IsCl adj T) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hv hKS, hsK.trans (Finset.subset_insert v K), ?_⟩
          intro a ha b hb hab
          rw [Finset.mem_insert] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) hab
          · rw [ha]; simpa using hno b hb
          · rw [hb, hsym]; simpa using hno a ha
          · exact hK a ha b hb hab
        have h4 := hKbest _ hins
        rw [Finset.card_insert_of_notMem hvK] at h4
        omega
      obtain ⟨x, hxI, hxK⟩ := meet adj hsym hp4 S I K hIS hKS hI hImax hK hKmax
        (Finset.Nonempty.mono hsK hne)
      have hxs : x ∉ s := fun h => (Finset.mem_sdiff.1 (hs h)).2 hxI
      have hlt : s.card < K.card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsK).2 ⟨x, hxK, hxs⟩)
      have hKle := hS K hKS hK
      omega
    obtain ⟨c, hcr, hcp⟩ := ih (S \ I) hS'
    refine ⟨fun u => if u ∈ I then k else c u, ?_, ?_⟩
    · intro u hu
      dsimp only
      by_cases huI : u ∈ I
      · rw [if_pos huI]; omega
      · rw [if_neg huI]
        have := hcr u (Finset.mem_sdiff.2 ⟨hu, huI⟩)
        omega
    · intro u hu v hv huv
      dsimp only
      by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
      · rw [hI u huI v hvI] at huv; exact absurd huv (by decide)
      · have := hcr v (Finset.mem_sdiff.2 ⟨hv, hvI⟩)
        rw [if_pos huI, if_neg hvI]; omega
      · have := hcr u (Finset.mem_sdiff.2 ⟨hu, huI⟩)
        rw [if_neg huI, if_pos hvI]; omega
      · rw [if_neg huI, if_neg hvI]
        exact hcp u (Finset.mem_sdiff.2 ⟨hu, huI⟩) v (Finset.mem_sdiff.2 ⟨hv, hvI⟩) huv

end PEqualNP.Outside.L_lib_24592_aux

theorem PEqualNP.Outside.L_lib_24592 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
  (∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d → adj a b = true → adj b c = true → adj c d = true →
    (adj a c = true ∨ adj b d = true ∨ adj a d = true)) →
  (∀ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v = true) → s.card ≤ k) →
  ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v := by
  intro n k adj hirr hsym hp4 hcl
  obtain ⟨c, hcr, hcp⟩ := PEqualNP.Outside.L_lib_24592_aux.color adj hirr hsym hp4 k
    Finset.univ (fun s _ hs => hcl s hs)
  exact ⟨fun u => ⟨c u, hcr u (Finset.mem_univ u)⟩, fun u v huv h =>
    hcp u (Finset.mem_univ u) v (Finset.mem_univ v) huv (congrArg Fin.val h)⟩
