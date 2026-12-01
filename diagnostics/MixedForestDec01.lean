import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.MixedForest

inductive Op where
  | join | meet | sub | revSub

variable {α : Type} [DecidableEq α]
abbrev Bank (α : Type) := Set (Finset α)

def mix (op : Op) (x y : Finset α) : Finset α :=
  match op with
  | .join => x ∪ y
  | .meet => x ∩ y
  | .sub => x \ y
  | .revSub => y \ x

/-- Signature values name wires. An earlier identical wire can be reused. -/
inductive Builds : Bank α → Nat → Bank α → Prop where
  | done {B T} (allTargets : T ⊆ B) : Builds B 0 T
  | gate {B T k} (op : Op) (x y : Finset α) (hx : x ∈ B) (hy : y ∈ B)
      (next : Builds (insert (mix op x y) B) k T) : Builds B (k+1) T

def cut (v : α) (s : Finset α) := s.erase v
def image (v : α) (T : Bank α) : Bank α := fun z => ∃ t ∈ T, cut v t = z
def keeps (v : α) (B D : Bank α) : Prop := ∀ s ∈ B, cut v s ∈ D

theorem cutMix (v : α) (op : Op) (x y : Finset α) :
    cut v (mix op x y) = mix op (cut v x) (cut v y) := by
  ext a
  cases op <;> simp [mix, cut, Finset.mem_erase] <;> tauto

private theorem keepStep {v : α} {B D : Bank α} (h : keeps v B D)
    (op : Op) (x y : Finset α) :
    keeps v (insert (mix op x y) B) (insert (mix op (cut v x) (cut v y)) D) := by
  intro s hs
  rcases Set.mem_insert_iff.mp hs with rfl | rest
  · exact Set.mem_insert_iff.mpr (Or.inl (cutMix v op x y))
  · exact Set.mem_insert_iff.mpr (Or.inr (h s rest))

theorem project {v : α} {B T : Bank α} {k : Nat} (p : Builds B k T) :
    ∀ D : Bank α, keeps v B D → ∃ k' ≤ k, Builds D k' (image v T) := by
  induction p with
  | done allTargets =>
    intro D h
    refine ⟨0, by omega, .done ?_⟩
    rintro s ⟨t, ht, rfl⟩
    exact h t (allTargets ht)
  | @gate B T k op x y hx hy next ih =>
    intro D h
    obtain ⟨j, hj, tail⟩ := ih _ (keepStep h op x y)
    exact ⟨j+1, by omega, .gate op _ _ (h x hx) (h y hy) tail⟩

private theorem zeroLeft {D : Bank α} (empty : ∅ ∈ D) {y : Finset α} (hy : y ∈ D)
    (op : Op) : mix op ∅ y ∈ D := by cases op <;> simp [mix, empty, hy]

private theorem zeroRight {D : Bank α} (empty : ∅ ∈ D) {x : Finset α} (hx : x ∈ D)
    (op : Op) : mix op x ∅ ∈ D := by cases op <;> simp [mix, empty, hx]

/-- Deleting a raw coordinate saves a binary step whenever an output contains
it together with another coordinate. Applies also if other outputs use mixed intermediates. -/
theorem payDeletion {v : α} {B T : Bank α} {k : Nat} (p : Builds B k T) :
    ∀ D : Bank α, keeps v B D → ∅ ∈ D →
    (∀ s ∈ B, v ∈ s → s = {v}) →
    (∃ t ∈ T, v ∈ t ∧ t ≠ {v}) →
    ∃ k' < k, Builds D k' (image v T) := by
  induction p with
  | done allTargets =>
    rintro D h empty raw ⟨t, ht, hv, unequal⟩
    exact (unequal (raw t (allTargets ht) hv)).elim
  | @gate B T k op x y hx hy next ih =>
    intro D h empty raw target
    by_cases read : v ∈ x ∨ v ∈ y
    · have cheap : cut v (mix op x y) ∈ D := by
        rw [cutMix]
        rcases read with readX | readY
        · have e : cut v x = ∅ := by simp [cut, raw x hx readX]
          rw [e]; exact zeroLeft empty (h y hy) op
        · have e : cut v y = ∅ := by simp [cut, raw y hy readY]
          rw [e]; exact zeroRight empty (h x hx) op
      have retain : keeps v (insert (mix op x y) B) D := by
        intro s hs
        rcases Set.mem_insert_iff.mp hs with rfl | rest
        · exact cheap
        · exact h s rest
      obtain ⟨j, hj, tail⟩ := project next D retain
      exact ⟨j, by omega, tail⟩
    · have xa : v ∉ x := fun bad => read (Or.inl bad)
      have ya : v ∉ y := fun bad => read (Or.inr bad)
      have unused : v ∉ mix op x y := by cases op <;> simp [mix, xa, ya]
      have extend : ∀ s ∈ insert (mix op x y) B, v ∈ s → s = {v} := by
        intro s hs hv
        rcases Set.mem_insert_iff.mp hs with rfl | rest
        · exact (unused hv).elim
        · exact raw s rest hv
      obtain ⟨j, hj, tail⟩ := ih _ (keepStep h op x y) (Set.mem_insert_iff.mpr (Or.inr empty)) extend target
      exact ⟨j+1, by omega, .gate op _ _ (h x hx) (h y hy) tail⟩

end PEqualNP.Outside.L_meta_9753.MixedForest
