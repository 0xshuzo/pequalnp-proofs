import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24557 : (
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) →
    (∀ u v : Fin n, Relation.ReflTransGen (fun (x y : Fin n) => adj x y = true) u v) →
    (∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => adj v u = true)).card ≤ d + 1) →
    (∃ v : Fin n, (Finset.univ.filter (fun u : Fin n => adj v u = true)).card ≤ d) →
    ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u : Fin n => adj v u = true)).card ≤ d
  ) := by
  intro n d adj _hsym hconn hmax hmin S hS
  by_cases hall : ∀ w : Fin n, w ∈ S
  · obtain ⟨v, hv⟩ := hmin
    refine ⟨v, hall v, le_trans (Finset.card_le_card ?_) hv⟩
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  · rw [not_forall] at hall
    obtain ⟨t, ht⟩ := hall
    obtain ⟨s, hs⟩ := hS
    have cross : ∀ b, Relation.ReflTransGen (fun (x y : Fin n) => adj x y = true) s b →
        b ∉ S → ∃ x ∈ S, ∃ y, y ∉ S ∧ adj x y = true := by
      intro b hb
      induction hb with
      | refl => intro h; exact absurd hs h
      | @tail b c _ hbc ih =>
        intro hc
        by_cases hbS : b ∈ S
        · exact ⟨b, hbS, c, hc, hbc⟩
        · exact ih hbS
    obtain ⟨x, hx, y, hy, hxy⟩ := cross t (hconn s t) ht
    refine ⟨x, hx, ?_⟩
    have hsub : S.filter (fun u : Fin n => adj x u = true) ⊆
        (Finset.univ.filter (fun u : Fin n => adj x u = true)).erase y := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hy (h ▸ hu.1), hu.2⟩
    have hy' : y ∈ Finset.univ.filter (fun u : Fin n => adj x u = true) := by
      simp [hxy]
    have := Finset.card_erase_of_mem hy'
    have h2 := hmax x
    have h3 := Finset.card_le_card hsub
    omega
