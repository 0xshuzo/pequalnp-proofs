import PEqualNP.Defs

namespace Grant1796022446.LaminarGuards

variable {V I Y : Type*} [DecidableEq V]

theorem private_guard (group : I → Finset V) (gate : I → Y → Prop)
    (need : V → Y → Prop)
    (reads : ∀ v, ∃ j, v ∈ group j)
    (nested : ∀ a b v, v ∈ group a → v ∈ group b →
      group a ⊆ group b ∨ group b ⊆ group a)
    (rep : ∀ v y, need v y ↔ ∀ j, v ∈ group j → gate j y)
    (dist : ∀ v w, v ≠ w → ∃ y, need v y ∧ ¬ need w y)
    (v : V) : ∃ j, group j = {v} := by
  classical
  obtain ⟨j₀,h₀⟩ := reads v
  have ex : ∃ n : Nat, ∃ j, v ∈ group j ∧ (group j).card = n :=
    ⟨_,j₀,h₀,rfl⟩
  obtain ⟨j,hv,hsize⟩ := Nat.find_spec ex
  refine ⟨j,Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hv)⟩
  intro w hw
  apply Finset.mem_singleton.mpr
  by_contra hne
  obtain ⟨y,wy,vy⟩ := dist w v hne
  apply vy
  apply (rep v y).mpr
  intro k hk
  apply (rep w y).mp wy k
  have mn : (group j).card ≤ (group k).card := by
    rw [hsize]
    exact Nat.find_min' ex ⟨k,hk,rfl⟩
  rcases nested j k v hv hk with h | h
  · exact h hw
  · have eq := Finset.eq_of_subset_of_card_le h mn
    exact eq.symm ▸ hw

theorem saturated {n : Nat} (group : Fin n → Finset (Fin n))
    (gate : Fin n → Y → Prop) (need : Fin n → Y → Prop)
    (reads : ∀ v, ∃ j, v ∈ group j)
    (nested : ∀ a b v, v ∈ group a → v ∈ group b →
      group a ⊆ group b ∨ group b ⊆ group a)
    (rep : ∀ v y, need v y ↔ ∀ j, v ∈ group j → gate j y)
    (dist : ∀ v w, v ≠ w → ∃ y, need v y ∧ ¬ need w y) :
    ∃ pick : Fin n → Fin n, Function.Bijective pick ∧
      ∀ v, group (pick v) = {v} ∧ ∀ y, need v y ↔ gate (pick v) y := by
  classical
  choose pick spec using private_guard group gate need reads nested rep dist
  have inj : Function.Injective pick := by
    intro a b h
    have eq : ({a} : Finset (Fin n)) = {b} := (spec a).symm.trans ((congrArg group h).trans (spec b))
    simpa using eq
  have surj : Function.Surjective pick := Finite.surjective_of_injective inj
  refine ⟨pick,⟨inj,surj⟩,fun v => ⟨spec v,?_⟩⟩
  intro y
  constructor
  · intro h
    exact (rep v y).mp h (pick v) (by simp [spec])
  · intro h
    apply (rep v y).mpr
    intro j hj
    obtain ⟨w,rfl⟩ := surj j
    have e : v = w := Finset.mem_singleton.mp ((spec w) ▸ hj)
    simpa [e] using h

end Grant1796022446.LaminarGuards
