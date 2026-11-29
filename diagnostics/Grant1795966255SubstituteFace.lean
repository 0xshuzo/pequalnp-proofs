import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9753.SubstituteFace
variable {X : Type} [Preorder X]
def Inc (f : X → Prop) := ∀ ⦃x y⦄, x ≤ y → f x → f y
/-- Increase-only continuation in its raw inputs and in the sole pivot
rail, which can have arbitrary fanout through that continuation. -/
def Mono (D : X → Prop → Prop) := ∀ ⦃x y p q⦄, x ≤ y → (p → q) → D x p → D y q

theorem replace {f : X → Prop} {pos neg : X → Prop}
    (lower : ∀ x, f x → ∃ z, pos z ∧ z ≤ x ∧ f z)
    (upper : ∀ x, ¬f x → ∃ z, neg z ∧ x ≤ z ∧ ¬f z)
    (D : X → Prop → Prop) (increasing : Mono D) (b h : X → Prop)
    (monoH : Inc h) (eq : ∀ x, D x (¬b x) ↔ f x)
    (lo : ∀ x, pos x → ¬b x → h x)
    (hi : ∀ x, neg x → h x → ¬b x) :
    ∀ x, D x (h x) ↔ f x := by
  classical
  intro x
  constructor
  · intro dx
    by_contra fx
    obtain ⟨z,nz,xz,fz⟩ := upper x fx
    exact fz ((eq z).mp (increasing xz (fun hx => hi z nz (monoH xz hx)) dx))
  · intro fx
    obtain ⟨z,pz,zx,fz⟩ := lower x fx
    exact increasing zx (fun nz => monoH zx (lo z pz nz)) ((eq z).mpr fz)
end PEqualNP.Outside.L_meta_9753.SubstituteFace
