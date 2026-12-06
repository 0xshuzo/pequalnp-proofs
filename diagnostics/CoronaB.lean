import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171441_aux.Corona
variable {k : ℕ}
def edge (u v : Fin k × Bool) : Bool :=
  if u.1 = v.1 then decide (u.2 ≠ v.2) else u.2 && v.2
def Module (s : Finset (Fin k × Bool)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ t ∉ s, edge x t = edge y t

private theorem force {s : Finset (Fin k × Bool)} (hs : Module s)
    {x y t} (hx : x ∈ s) (hy : y ∈ s) (ne : edge x t ≠ edge y t) : t ∈ s := by
  by_contra ht
  exact ne (hs _ hx _ hy _ ht)

private theorem matched {s : Finset (Fin k × Bool)} (hs : Module s) {i : Fin k}
    (a : (i,true) ∈ s) (b : (i,false) ∈ s) : s = Finset.univ := by
  have hubs (j : Fin k) : (j,true) ∈ s := by
    by_cases e : i = j
    · simpa [← e] using a
    · exact force hs a b (by simp [edge,e])
  apply Finset.eq_univ_of_forall
  rintro ⟨j,h⟩
  cases h with
  | true => exact hubs j
  | false =>
    by_cases e : i = j
    · simpa [← e] using b
    · exact force hs (hubs j) (hubs i) (by simp [edge,e])

theorem prime {s : Finset (Fin k × Bool)} (hs : Module s)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) : s = Finset.univ := by
  rcases x with ⟨i,p⟩
  rcases y with ⟨j,q⟩
  by_cases e : i = j
  · subst j
    cases p <;> cases q <;> first | exact (ne rfl).elim | exact matched hs hx hy | exact matched hs hy hx
  · have er : j ≠ i := fun z => e z.symm
    cases p with
    | true => exact matched hs hx (force hs hx hy (by cases q <;> simp [edge,e,er]))
    | false =>
      cases q with
      | false => exact matched hs (force hs hx hy (by simp [edge,e,er])) hx
      | true => exact matched hs hy (force hs hy hx (by simp [edge,e,er]))

def swap (π : Equiv.Perm (Fin k)) (v : Fin k × Bool) := (π v.1,v.2)
theorem swapEdges (π : Equiv.Perm (Fin k)) (x y : Fin k × Bool) :
    edge (swap π x) (swap π y) = edge x y := by
  change (if π x.1 = π y.1 then decide (x.2 ≠ y.2) else x.2 && y.2) =
    (if x.1 = y.1 then decide (x.2 ≠ y.2) else x.2 && y.2)
  rw [π.injective.eq_iff]
theorem nonTwins {i j : Fin k} (h : i ≠ j) :
    edge (i,false) (i,true) ≠ edge (j,false) (i,true) := by simp [edge,h,h.symm]

end PEqualNP.Outside.L_meta_171441_aux.Corona
