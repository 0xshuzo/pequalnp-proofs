import PEqualNP.Defs
namespace Research9755.RailCatalogue
abbrev Code := Fin 8
abbrev Col := Fin 4
abbrev Label := Fin 5
def fs : Label → Nat := ![8,10,12,14,15]
def role (r : Fin 3) (s : Label) : Bool :=
 if r=0 then decide (s.val=4)
 else if r=1 then decide (s.val=1 ∨ s.val=3 ∨ s.val=4)
 else decide (s.val=2 ∨ s.val=3 ∨ s.val=4)
def dec (d : Nat) (p : Code) (c : Col) := d.testBit (4*p.val+c.val)
def slice (d : Nat) (p : Code) (s : Label) := ∀ c : Col, dec d p c=(fs s).testBit c.val
instance (d : Nat) (p : Code) (s : Label) : Decidable (slice d p s) := by
 unfold slice; infer_instance
def catalog : Fin 36 → Nat := ![4207471304,4209690824,4209703112,4209703624,4210617032,4210748104,4238929064,4243368104,4243388584,4243389608,4244171944,4244434088,4272606344,4272618632,4272618664,4274825864,4274846344,4274846408,4277849224,4277849288,4277861624,4277971592,4277971624,4277992184,4289260712,4289391784,4291357384,4291619528,4293576904,4293577928,4293590984,4293699752,4293700264,4293722024,4294961864,4294962344]
def identifying (d : Nat) (i j : Fin 3) : Prop :=
 ∀ p : Code, ∀ s : Label, slice d p s → p.val.testBit i.val = role j s
instance (d : Nat) (i j : Fin 3) : Decidable (identifying d i j) := by
 unfold identifying; infer_instance
set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
theorem finiteRail : ∀ k : Fin 36, ∃ i j : Fin 3, identifying (catalog k) i j := by decide +kernel
theorem actualRail {Z : Type} (k : Fin 36) (codes : Z → Code) (labels : Z → Label)
 (rep : ∀ z c,dec (catalog k) (codes z) c=(fs (labels z)).testBit c.val) :
 ∃ i j : Fin 3, ∀ z, (codes z).val.testBit i.val=role j (labels z) := by
 obtain ⟨i,j,h⟩ := finiteRail k
 exact ⟨i,j,fun z=>h (codes z) (labels z) (rep z)⟩
end Research9755.RailCatalogue
