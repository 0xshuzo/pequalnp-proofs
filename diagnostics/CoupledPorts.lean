import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.CoupledPorts

variable {S I : Type}
def below (x y : I → Prop) := ∀ i, x i → y i
def mono (f : (I → Prop) → Prop) := ∀ x y, below x y → f x → f y
def extend (port : S → I → Prop) (b : S → Prop) (x : I → Prop) :=
  ∃ s,b s ∧ below (port s) x

theorem extendMono (port : S → I → Prop) (b : S → Prop) : mono (extend port b) := by
  rintro x y xy ⟨s,bs,sx⟩
  exact ⟨s,bs,fun i h => xy i (sx i h)⟩

theorem sampleValue (port : S → I → Prop) (b : S → Prop)
    (respect : ∀ s t, below (port s) (port t) → b s → b t) (s : S) :
    extend port b (port s) ↔ b s := by
  constructor
  · rintro ⟨t,bt,ts⟩
    exact respect t s ts bt
  · exact fun h => ⟨s,h,fun _ x => x⟩

noncomputable def rankBits (a b : Prop) : Bool × Bool := by
  classical
  exact (decide a,decide b)

def cornerClauses (port : S → I → Prop) (legal : S → Bool × Bool → Prop)
    (left right : S → Prop) :=
  (∀ s t, below (port s) (port t) → left s → left t) ∧
  (∀ s t, below (port s) (port t) → right s → right t) ∧
  ∀ s a b, ¬legal s (a,b) → (rankBits (left s) (right s)).1 ≠ a ∨
    (rankBits (left s) (right s)).2 ≠ b

theorem twoOutputs (port : S → I → Prop) (legal : S → Bool × Bool → Prop) :
    (∃ f g, mono f ∧ mono g ∧ ∀ s, legal s (rankBits (f (port s)) (g (port s)))) ↔
    ∃ left right, cornerClauses port legal left right := by
  classical
  constructor
  · rintro ⟨f,g,mf,mg,ok⟩
    refine ⟨fun s => f (port s),fun s => g (port s),
      fun s t h => mf _ _ h,fun s t h => mg _ _ h,?_⟩
    intro s a b bad
    by_contra miss
    push_neg at miss
    have eq : rankBits (f (port s)) (g (port s))=(a,b) := Prod.ext miss.1 miss.2
    exact bad (eq ▸ ok s)
  · rintro ⟨left,right,hl,hr,avoid⟩
    refine ⟨extend port left,extend port right,extendMono _ _,extendMono _ _,?_⟩
    intro s
    rw [propext (sampleValue port left hl s),propext (sampleValue port right hr s)]
    by_contra miss
    rcases avoid s _ _ miss with h|h <;> exact h rfl

end PEqualNP.Outside.L_meta_9743.CoupledPorts
