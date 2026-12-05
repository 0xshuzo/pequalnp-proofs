import Mathlib

namespace PEqualNP.Outside.L_lib_24743_aux

theorem free3 {α : Type} (F : Finset α) (c : α → Fin 3) (h : F.card ≤ 2) :
    ∃ col : Fin 3, ∀ u ∈ F, c u ≠ col := by
  have hlt : (F.image c).card < (Finset.univ : Finset (Fin 3)).card := by
    calc (F.image c).card ≤ F.card := Finset.card_image_le
      _ < 3 := by omega
      _ = (Finset.univ : Finset (Fin 3)).card := by simp
  obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨col, fun u hu he => hcol (he ▸ Finset.mem_image_of_mem c hu)⟩

def Good (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (r : Fin n → ℕ) (k : ℕ)
    (c : Fin n → Fin 3) : Prop :=
  ∀ u v, adj u v = true → (u ∈ S ∨ k ≤ r u) → (v ∈ S ∨ k ≤ r v) → c u ≠ c v

theorem step (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (r : Fin n → ℕ)
    (hsym : ∀ u v, adj u v = adj v u)
    (hr : ∀ u v, adj u v = true → r u ≠ r v)
    (hdeg : ∀ v, v ∉ S → (Finset.univ.filter fun u : Fin n => adj v u = true ∧ (u ∈ S ∨ r v < r u)).card ≤ 2)
    (k : ℕ) (c : Fin n → Fin 3) (hc : Good n adj S r (k + 1) c) :
    ∃ c' : Fin n → Fin 3, Good n adj S r k c' := by
  have hpick : ∀ v : Fin n, ∃ col : Fin 3, v ∉ S →
      ∀ u ∈ (Finset.univ.filter fun u : Fin n => adj v u = true ∧ (u ∈ S ∨ r v < r u)), c u ≠ col := by
    intro v
    by_cases hv : v ∉ S
    · obtain ⟨col, hcol⟩ := free3 _ c (hdeg v hv)
      exact ⟨col, fun _ => hcol⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose g hg using hpick
  refine ⟨fun u => if u ∉ S ∧ r u = k then g u else c u, ?_⟩
  intro u v huv hu hv
  by_cases nu : u ∉ S ∧ r u = k
  · by_cases nv : v ∉ S ∧ r v = k
    · exact absurd (nu.2.trans nv.2.symm) (hr u v huv)
    · simp only [nu, nv, ite_false]
      have hmem : v ∈ (Finset.univ.filter fun w : Fin n => adj u w = true ∧ (w ∈ S ∨ r u < r w)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨huv, ?_⟩
        by_cases hvS : v ∈ S
        · exact Or.inl hvS
        · right
          have h1 : k ≤ r v := hv.resolve_left hvS
          have h2 : r v ≠ k := fun h => nv ⟨hvS, h⟩
          omega
      exact fun he => hg u nu.1 v hmem he.symm
  · by_cases nv : v ∉ S ∧ r v = k
    · simp only [nu, nv, ite_false]
      have hvu : adj v u = true := by rw [hsym]; exact huv
      have hmem : u ∈ (Finset.univ.filter fun w : Fin n => adj v w = true ∧ (w ∈ S ∨ r v < r w)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hvu, ?_⟩
        by_cases huS : u ∈ S
        · exact Or.inl huS
        · right
          have h1 : k ≤ r u := hu.resolve_left huS
          have h2 : r u ≠ k := fun h => nu ⟨huS, h⟩
          omega
      exact hg v nv.1 u hmem
    · simp only [nu, nv, ite_false]
      apply hc u v huv
      · by_cases huS : u ∈ S
        · exact Or.inl huS
        · right
          have h1 : k ≤ r u := hu.resolve_left huS
          have h2 : r u ≠ k := fun h => nu ⟨huS, h⟩
          omega
      · by_cases hvS : v ∈ S
        · exact Or.inl hvS
        · right
          have h1 : k ≤ r v := hv.resolve_left hvS
          have h2 : r v ≠ k := fun h => nv ⟨hvS, h⟩
          omega

theorem all (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (r : Fin n → ℕ)
    (hsym : ∀ u v, adj u v = adj v u)
    (hr : ∀ u v, adj u v = true → r u ≠ r v)
    (hdeg : ∀ v, v ∉ S → (Finset.univ.filter fun u : Fin n => adj v u = true ∧ (u ∈ S ∨ r v < r u)).card ≤ 2)
    (c0 : Fin n → Fin 3) (h0 : ∀ u v, u ∈ S → v ∈ S → adj u v = true → c0 u ≠ c0 v) :
    ∀ m k, Finset.univ.sup r + 1 ≤ k + m → ∃ c : Fin n → Fin 3, Good n adj S r k c := by
  intro m
  induction m with
  | zero =>
    intro k hk
    refine ⟨c0, ?_⟩
    have hlt : ∀ w, ¬ k ≤ r w := by
      intro w hw
      have : r w ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ w)
      omega
    intro u v huv hu hv
    exact h0 u v (hu.resolve_right (hlt u)) (hv.resolve_right (hlt v)) huv
  | succ m ih =>
    intro k hk
    obtain ⟨c, hc⟩ := ih (k + 1) (by omega)
    exact step n adj S r hsym hr hdeg k c hc

end PEqualNP.Outside.L_lib_24743_aux

theorem PEqualNP.Outside.L_lib_24743 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (r : Fin n → ℕ),
  (∀ u v, adj u v = adj v u) →
  (∀ u v, adj u v = true → r u ≠ r v) →
  (∀ v, v ∉ S → (Finset.univ.filter fun u : Fin n => adj v u = true ∧ (u ∈ S ∨ r v < r u)).card ≤ 2) →
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
   ∃ c : Fin n → Fin 3, ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v) := by
  intro n adj S r hsym hr hdeg
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun u v _ _ huv => hc u v huv⟩
  · rintro ⟨c0, h0⟩
    obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_24743_aux.all n adj S r hsym hr hdeg c0 h0
      (Finset.univ.sup r + 1) 0 (by omega)
    exact ⟨c, fun u v huv => hc u v huv (Or.inr (Nat.zero_le _)) (Or.inr (Nat.zero_le _))⟩
