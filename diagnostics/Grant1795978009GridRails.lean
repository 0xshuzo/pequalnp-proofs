import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18820

abbrev Ix := Fin 4 × Fin 4
abbrev Feature := Fin 4 ⊕ Fin 4

def cell (u : Ix) : Set Feature := {x | x = Sum.inl u.1 ∨ x = Sum.inr u.2}

private theorem choices (x : Fin 4) :
    ∃ y z : Fin 4, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
  fin_cases x <;> decide

private theorem left_fill (d : Ix → Set Feature)
    (bound : ∀ a, d a ⊆ cell a) (anti : ∀ a b : Ix, a ≠ b → ¬ d a ⊆ d b)
    (i j : Fin 4) : Sum.inl i ∈ d (i,j) := by
  by_contra missing
  obtain ⟨a,b,ha,hb,hab⟩ := choices i
  obtain ⟨k,_,hk,_,_⟩ := choices j
  have single : ∀ {x}, x ∈ d (i,j) → x = Sum.inr j := by
    intro x hx
    rcases bound _ hx with h | h
    · exact False.elim (missing (h ▸ hx))
    · exact h
  have noCol (u : Fin 4) (hu : u ≠ i) : Sum.inr j ∉ d (u,j) := by
    intro z
    apply anti (i,j) (u,j) (by intro e; exact hu (congrArg Prod.fst e).symm)
    intro x hx
    simpa only [single hx] using z
  have noRow (u : Fin 4) (hu : u ≠ i) : Sum.inl u ∉ d (u,k) := by
    intro z
    apply anti (u,j) (u,k) (by intro e; exact hk (congrArg Prod.snd e).symm)
    intro x hx
    rcases bound _ hx with h | h
    · simpa only [h] using z
    · exact False.elim (noCol u hu (h ▸ hx))
  have onlyK (u : Fin 4) (hu : u ≠ i) {x} (hx : x ∈ d (u,k)) : x = Sum.inr k := by
    rcases bound _ hx with h | h
    · exact False.elim (noRow u hu (h ▸ hx))
    · exact h
  by_cases mem : Sum.inr k ∈ d (b,k)
  · apply anti (a,k) (b,k) (by intro e; exact hab (congrArg Prod.fst e))
    intro x hx
    simpa only [onlyK a ha hx] using mem
  · apply anti (b,k) (a,k) (by intro e; exact hab (congrArg Prod.fst e).symm)
    intro x hx
    exact False.elim (mem (onlyK b hb hx ▸ hx))

private def rev : Feature → Feature
  | Sum.inl i => Sum.inr i
  | Sum.inr j => Sum.inl j

theorem fill (d : Ix → Set Feature) (bound : ∀ a, d a ⊆ cell a)
    (anti : ∀ a b : Ix, a ≠ b → ¬ d a ⊆ d b) (a : Ix) : d a = cell a := by
  obtain ⟨i,j⟩ := a
  let e : Ix → Set Feature := fun q => {x | rev x ∈ d (q.2,q.1)}
  have eb (q : Ix) : e q ⊆ cell q := by
    intro x hx
    have h := bound (q.2,q.1) hx
    cases x with
    | inl l => simpa [cell,rev] using h
    | inr l => simpa [cell,rev] using h
  have ea (u v : Ix) (h : u ≠ v) : ¬ e u ⊆ e v := by
    intro hh
    apply anti (u.2,u.1) (v.2,v.1) (fun he => h (congrArg Prod.swap he))
    intro x hx
    cases x with
    | inl a => exact hh (show Sum.inr a ∈ e u from hx)
    | inr a => exact hh (show Sum.inl a ∈ e u from hx)
  have left := left_fill d bound anti i j
  have right : Sum.inr j ∈ d (i,j) := left_fill e eb ea j i
  apply Set.Subset.antisymm (bound _)
  intro x hx
  rcases hx with h | h
  · simpa only [h] using left
  · simpa only [h] using right

theorem forced_ports (L R : Ix → Set Feature) (f : Set Feature → Prop)
    (mono : ∀ A B, A ⊆ B → f A → f B)
    (honest : ∀ a, L a ∪ R a ⊆ cell a)
    (correct : ∀ a b, f (L a ∪ R b) ↔ a ≠ b) (a : Ix) :
    L a = cell a ∧ R a = cell a := by
  let D := fun q => L q ∪ R q
  have sepL (u v : Ix) (hne : u ≠ v) : ¬ L u ⊆ D v := by
    intro h
    exact ((correct v v).1 (mono _ _ (Set.union_subset h Set.subset_union_right)
      ((correct u v).2 hne))) rfl
  have sepR (u v : Ix) (hne : u ≠ v) : ¬ R u ⊆ D v := by
    intro h
    exact ((correct v v).1 (mono _ _ (Set.union_subset Set.subset_union_left h)
      ((correct v u).2 (Ne.symm hne)))) rfl
  have sat := fill D honest (fun u v h sub => sepL u v h (Set.Subset.trans Set.subset_union_left sub))
  have both (T : Ix → Set Feature) (sub : ∀ q, T q ⊆ D q)
      (sep : ∀ u v, u ≠ v → ¬ T u ⊆ D v) : T a = cell a := by
    obtain ⟨i,j⟩ := a
    obtain ⟨k,_,hk,_,_⟩ := choices i
    obtain ⟨l,_,hl,_,_⟩ := choices j
    apply Set.Subset.antisymm ((sub _).trans (honest _))
    intro x hx
    by_contra missing
    rcases hx with h | h
    · subst x
      apply sep (i,j) (k,j) (by intro e; exact hk (congrArg Prod.fst e).symm)
      rw [sat]
      intro y hy
      rcases honest _ (sub _ hy) with h | h
      · exact False.elim (missing (h ▸ hy))
      · exact Or.inr h
    · subst x
      apply sep (i,j) (i,l) (by intro e; exact hl (congrArg Prod.snd e).symm)
      rw [sat]
      intro y hy
      rcases honest _ (sub _ hy) with h | h
      · exact Or.inl h
      · exact False.elim (missing (h ▸ hy))
  exact ⟨both L (fun _ => Set.subset_union_left) sepL,
    both R (fun _ => Set.subset_union_right) sepR⟩

end PEqualNP.Outside.L_meta_18820
