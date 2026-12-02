import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.RawMasks
variable {V J : Type} [DecidableEq V]
def hit (A x : Finset V) := ∃ v∈A,v∈x
def rect (A B x : Finset V) := hit A x ∧ hit B x
def clean (M x : Finset V) := ∀ v∈x,v∉M
theorem project {f : Finset V→Prop} (up : ∀ ⦃s t⦄,s⊆t → f s → f t)
    (A B M : J→Finset V)
    (rep : ∀ x,f x ↔ ∃ j,rect (A j) (B j) x ∧ clean (M j) x) :
    ∀ x, f x ↔ ∃ j,rect (A j \ M j) (B j \ M j) x := by
  intro x
  constructor
  · intro hx
    obtain ⟨j,⟨⟨u,au,xu⟩,⟨v,bv,xv⟩⟩,clr⟩ := (rep x).mp hx
    exact ⟨j,⟨u,Finset.mem_sdiff.mpr ⟨au,clr _ xu⟩,xu⟩,⟨v,Finset.mem_sdiff.mpr ⟨bv,clr _ xv⟩,xv⟩⟩
  · rintro ⟨j,⟨u,hu,xu⟩,⟨v,hv,xv⟩⟩
    obtain ⟨au,mu⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨bv,mv⟩ := Finset.mem_sdiff.mp hv
    apply up (t:=x) (s:=x \ M j) Finset.sdiff_subset
    exact (rep _).mpr ⟨j,⟨⟨u,au,Finset.mem_sdiff.mpr ⟨xu,mu⟩⟩,⟨v,bv,Finset.mem_sdiff.mpr ⟨xv,mv⟩⟩⟩,
      fun a ha => (Finset.mem_sdiff.mp ha).2⟩
end PEqualNP.Outside.L_meta_9755.RawMasks
