import PEqualNP.Defs
namespace LocalPort
variable {V : Type}
def graph (F : V → V → Prop) (x : Set V) : Prop := ∃ a∈x, ∃ b∈x, F a b
def known (s : Set (Set V)) (x : Set V) : Prop := ∃ a∈s, a⊆x

theorem exactGuard (F : V → V → Prop) (A B : Set (Set V)) :
    (∀ x, known A x → known B x → graph F x) ↔
      (∀ a∈A, ∀ b∈B, graph F (a∪b)) := by
  constructor
  · intro h a ha b hb
    exact h (a∪b) ⟨a,ha,Set.subset_union_left⟩ ⟨b,hb,Set.subset_union_right⟩
  · rintro h x ⟨a,ha,ax⟩ ⟨b,hb,bx⟩
    obtain ⟨p,hp,l,hl,e⟩ := h a ha b hb
    exact ⟨p,hp.elim (fun h => ax h) (fun h => bx h),l,hl.elim (fun h => ax h) (fun h => bx h),e⟩

theorem physical (F : V → V → Prop) (a b : Set V → Prop)
    (ma : Monotone a) (mb : Monotone b) (safe : ∀ x,a x → b x → graph F x) :
    ∀ u v, a u → b v → graph F (u∪v) := by
  intro u v hu hv
  exact safe _ (ma Set.subset_union_left hu) (mb Set.subset_union_right hv)

theorem oppositePins (F : V → V → Prop) (sym : ∀ x y, F x y → F y x)
    (loopless : ∀ x, ¬F x x) {s t : V} (union : graph F (({s} : Set V)∪{t})) :
    F s t := by
  obtain ⟨p,hp,l,hl,e⟩ := union
  simp only [Set.mem_union,Set.mem_singleton_iff] at hp hl
  rcases hp with rfl|rfl <;> rcases hl with rfl|rfl
  · exact (loopless _ e).elim
  · exact e
  · exact sym _ _ e
  · exact (loopless _ e).elim
end LocalPort
