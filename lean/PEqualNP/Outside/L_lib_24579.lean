import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24579

theorem perm_ext2 : ∀ (π σ : Equiv.Perm (Fin 3)) (a b : Fin 3), a ≠ b → π a = σ a → π b = σ b → π = σ := by
  decide

theorem perm_exists : ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
    ∃ π : Equiv.Perm (Fin 3), π a = a' ∧ π b = b' := by
  decide

end PEqualNP.Outside.L_lib_24579

theorem PEqualNP.Outside.L_lib_24579 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    adj u v = true →
    let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y;
    let Coh := fun S : Finset (Fin n) =>
      ∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w);
    ∃ B : Finset (Fin n), u ∈ B ∧ v ∈ B ∧ Coh B ∧
      ∀ S : Finset (Fin n), u ∈ S → v ∈ S → Coh S → S ⊆ B
  ) := by
  classical
  intro n adj u v hsym hirr huv P Coh
  have hpair : Coh {u, v} := by
    intro c c' hc hc'
    obtain ⟨π, h1, h2⟩ := PEqualNP.Outside.L_lib_24579.perm_exists (c u) (c v) (c' u) (c' v)
      (hc u v huv) (hc' u v huv)
    refine ⟨π, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact h1.symm
    · rw [Finset.mem_singleton.mp hw]; exact h2.symm
  refine ⟨Finset.univ.filter (fun w => ∃ S : Finset (Fin n), u ∈ S ∧ v ∈ S ∧ Coh S ∧ w ∈ S),
    ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨{u, v}, by simp, by simp, hpair, by simp⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨{u, v}, by simp, by simp, hpair, by simp⟩
  · intro c c' hc hc'
    obtain ⟨π, hπ⟩ := hpair c c' hc hc'
    refine ⟨π, fun w hw => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨S, huS, hvS, hS, hwS⟩ := hw
    obtain ⟨σ, hσ⟩ := hS c c' hc hc'
    have e : σ = π := PEqualNP.Outside.L_lib_24579.perm_ext2 σ π (c u) (c v) (hc u v huv)
      ((hσ u huS).symm.trans (hπ u (by simp))) ((hσ v hvS).symm.trans (hπ v (by simp)))
    rw [hσ w hwS, e]
  · intro S huS hvS hS w hwS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S, huS, hvS, hS, hwS⟩

