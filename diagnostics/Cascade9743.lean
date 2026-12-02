import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.Cascade9743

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

noncomputable def bit (p : Prop) : Bool := by
  classical
  exact decide p

variable {J : Type}

theorem cascade (p : S → I → Prop) (q : S → Bool → J → Prop)
    (legal : S → Bool → Bool → Prop) :
    (∃ f g, mono f ∧ mono g ∧ ∀ s,
      legal s (bit (f (p s))) (bit (g (q s (bit (f (p s))))))) ↔
    ∃ left right : S → Prop,
      (∀ s t, below (p s) (p t) → left s → left t) ∧
      (∀ s t, below (q s (bit (left s))) (q t (bit (left t))) → right s → right t) ∧
      ∀ s, legal s (bit (left s)) (bit (right s)) := by
  constructor
  · rintro ⟨f,g,mf,mg,ok⟩
    exact ⟨fun s => f (p s),fun s => g (q s (bit (f (p s)))),
      fun s t h => mf _ _ h,fun s t h => mg _ _ h,ok⟩
  · rintro ⟨left,right,hl,hr,ok⟩
    let ctx := fun s => q s (bit (left s))
    refine ⟨extend p left,extend ctx right,extendMono _ _,extendMono _ _,?_⟩
    intro s
    rw [propext (sampleValue p left hl s)]
    change legal s (bit (left s)) (bit (extend ctx right (ctx s)))
    rw [propext (sampleValue ctx right hr s)]
    exact ok s

theorem rejectedClass (samples : Set S) (legal : S → Bool → Bool → Prop)
    (bank : Set (S → Bool → Bool)) (a a' : S → Bool)
    (bad : ∀ b ∈ bank, ∃ s ∈ samples, ¬legal s (a s) (b s (a s)))
    (agreement : ∀ s ∈ samples, a' s = a s) :
    ¬∃ b ∈ bank, ∀ s, legal s (a' s) (b s (a' s)) := by
  rintro ⟨b,hb,ok⟩
  obtain ⟨s,hs,miss⟩ := bad b hb
  exact miss (by simpa only [agreement s hs] using ok s)

end PEqualNP.Outside.L_meta_9743.Cascade9743
