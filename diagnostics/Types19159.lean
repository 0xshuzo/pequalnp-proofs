import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19159

theorem classify {α β : Type} [Fintype α] [Fintype β] (f : α → β) :
    ∃ (m : ℕ) (strip : α → Fin m) (repr : Fin m → α),
    Function.Surjective strip ∧ (∀ i, strip (repr i) = i) ∧
    ∀ a b, strip a = strip b ↔ f a = f b := by
  classical
  let e := Fintype.equivFin (Set.range f)
  let strip := fun a : α => e ⟨f a,a,rfl⟩
  have onto : Function.Surjective strip := by
    intro i
    obtain ⟨a,ha⟩ := (e.symm i).property
    refine ⟨a,?_⟩
    change e _ = i
    calc
      e _ = e (e.symm i) := congrArg e (Subtype.ext ha)
      _ = i := e.apply_symm_apply i
  exact ⟨_,strip,fun i => (onto i).choose,onto,fun i => (onto i).choose_spec,
    fun a b => ⟨fun h => congrArg Subtype.val (e.injective h),
      fun h => congrArg e (Subtype.ext h)⟩⟩

theorem factor {n : ℕ} (A : Fin n → Fin n → Bool) :
    ∃ (r c : ℕ) (row : Fin n → Fin r) (col : Fin n → Fin c) (Q : Fin r → Fin c → Bool),
      Function.Surjective row ∧ Function.Surjective col ∧
      Function.Injective Q ∧ Function.Injective (fun v u => Q u v) ∧
      (∀ u v, Q (row u) (col v) = A u v) := by
  classical
  obtain ⟨r,row,rr,hro,hr,he⟩ := classify A
  obtain ⟨c,col,cc,hco,hc,hf⟩ := classify (fun v u => A u v)
  let Q := fun i j => A (rr i) (cc j)
  have fac : ∀ u v, Q (row u) (col v) = A u v := by
    intro u v
    have a := (he _ _).1 (hr (row u))
    have b := (hf _ _).1 (hc (col v))
    exact (congrFun a _).trans (congrFun b _)
  refine ⟨r,c,row,col,Q,hro,hco,?_,?_,fac⟩
  · intro i j h
    rw [← hr i, ← hr j]
    apply (he _ _).2
    funext v
    rw [← fac (rr i) v, ← fac (rr j) v, hr i, hr j]
    exact congrFun h _
  · intro i j h
    rw [← hc i, ← hc j]
    apply (hf _ _).2
    funext u
    change A u (cc i) = A u (cc j)
    rw [← fac u (cc i), ← fac u (cc j), hc i, hc j]
    exact congrFun h _

end PEqualNP.Outside.L_meta_19159
