import PEqualNP.Defs

namespace PEqualNP.Outside.FormReplay9829
abbrev V := Fin 24
abbrev X := V → Bool
abbrev F := Finset (Finset V)
def holds (f : F) (x : X) : Prop :=
  ∃ a ∈ f, ∀ i ∈ a, x i = true
instance (f : F) (x : X) : Decidable (holds f x) := by unfold holds; infer_instance
def ev (f : F) (x : X) := decide (holds f x)

def pin (f : F) (p : V) (b : Bool) : F :=
  (f.filter (fun a => b = true ∨ p ∉ a)).image (fun a => a.erase p)

theorem pinEval (f : F) (p : V) (b : Bool) (x : X) :
    ev (pin f p b) x = ev f (Function.update x p b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev, decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨mem,active⟩ := Finset.mem_filter.mp hs
    refine ⟨s,mem,?_⟩
    intro i hi
    by_cases e : i=p
    · subst i
      simpa using active.resolve_right (fun h => h hi)
    · simpa [Function.update_of_ne e] using vals i (Finset.mem_erase.mpr ⟨e,hi⟩)
  · rintro ⟨s,hs,vals⟩
    refine ⟨s.erase p,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,?_⟩,rfl⟩,?_⟩
    · by_cases h : p∈s
      · exact Or.inl (by simpa using vals p h)
      · exact Or.inr h
    · intro i hi
      obtain ⟨ne,isin⟩ := Finset.mem_erase.mp hi
      simpa [Function.update_of_ne ne] using vals i isin

def rename (f : F) (σ : V → V) : F := f.image (fun a => a.image σ)

theorem renameEval (f : F) (σ : V → V) (x : X) :
    ev (rename f σ) x = ev f (x ∘ σ) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨p,hp,fun i hi => vals (σ i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
  · rintro ⟨a,ha,vals⟩
    refine ⟨a.image σ,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact vals j hj

def raw (f : F) := f.biUnion id

theorem agree (f : F) (x y : X) (eqn : ∀ i ∈ raw f, x i = y i) : ev f x = ev f y := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    exact ⟨a,ha,fun i hi => (eqn i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)).symm.trans (vals i hi)⟩
  · rintro ⟨a,ha,vals⟩
    exact ⟨a,ha,fun i hi => (eqn i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)).trans (vals i hi)⟩

end PEqualNP.Outside.FormReplay9829
