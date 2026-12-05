
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24578 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y;
    ((∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ v ∈ S, c' v = π (c v)) ↔
     (∀ u ∈ S, ∀ v ∈ S,
        (∀ c : Fin n → Fin 3, P c → c u = c v) ∨ (∀ c : Fin n → Fin 3, P c → c u ≠ c v)))
  ) := by
  classical
  intro n adj S _ _ P
  constructor
  · intro H u hu v hv
    by_cases h : ∃ c : Fin n → Fin 3, P c ∧ c u = c v
    · obtain ⟨c, hc, hcuv⟩ := h
      left
      intro c' hc'
      obtain ⟨π, hπ⟩ := H c c' hc hc'
      rw [hπ u hu, hπ v hv, hcuv]
    · right
      intro c hc hcuv
      exact h ⟨c, hc, hcuv⟩
  · intro H c c' hc hc'
    have hk : ∀ u ∈ S, ∀ v ∈ S, c u = c v ↔ c' u = c' v := by
      intro u hu v hv
      rcases H u hu v hv with hl | hr
      · exact ⟨fun _ => hl c' hc', fun _ => hl c hc⟩
      · exact ⟨fun h => absurd h (hr c hc), fun h => absurd h (hr c' hc')⟩
    let f : Fin 3 → Fin 3 := fun i => if h : ∃ v ∈ S, c v = i then c' h.choose else i
    have hf : ∀ u ∈ S, f (c u) = c' u := by
      intro u hu
      have h : ∃ v ∈ S, c v = c u := ⟨u, hu, rfl⟩
      simp only [f, dif_pos h]
      obtain ⟨hw, hcw⟩ := h.choose_spec
      exact ((hk _ hw u hu).1 hcw)
    have hinj : Set.InjOn f (S.image c : Finset (Fin 3)) := by
      intro i hi j hj hij
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi hj
      obtain ⟨u, hu, rfl⟩ := hi
      obtain ⟨v, hv, rfl⟩ := hj
      rw [hf u hu, hf v hv] at hij
      exact (hk u hu v hv).2 hij
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin 3) (β := Fin 3)
      (t := Finset.univ) (by simp) (s := S.image c) (f := f) (by simp) hinj
    refine ⟨g.trans (Equiv.subtypeUnivEquiv (by simp)), fun v hv => ?_⟩
    have := hg (c v) (Finset.mem_image_of_mem c hv)
    simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
    rw [this, hf v hv]
