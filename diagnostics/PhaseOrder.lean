import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.PhaseOrder

variable {X I Y : Type} [Preorder X]
def orderedDecoder (D : (I → Prop) → Y → Prop) := ∀ {a b : I → Prop}, (∀ i, a i → b i) →
  ∀ y, D a y → D b y
def orderedEnc (F : X → Prop → I → Prop) := ∀ {a b : X} {c d : Prop},
  a ≤ b → (c → d) → ∀ i, F a c i → F b d i

theorem test (f : X → Y → Prop)
    (profiles : ∀ a b, (a ≤ b ↔ ∀ y, f a y → f b y)) :
    (∃ (h : X → Prop) (F : X → Prop → I → Prop) (D : (I → Prop) → Y → Prop),
      Monotone h ∧ orderedEnc F ∧ orderedDecoder D ∧ ∀ a y, f a y ↔ D (F a (¬h a)) y)
    ↔ ∃ (h : X → Prop) (E : X → I → Prop), Monotone h ∧
      (∀ a b, a ≤ b → (h a ↔ h b) → ∀ i, E a i → E b i) ∧
      (∀ a b, (∀ i, E a i → E b i) → a ≤ b) := by
  classical
  constructor
  · rintro ⟨h,F,D,up,ef,dd,reads⟩
    refine ⟨h,fun a => F a (¬h a),up,?_,?_⟩
    · intro a b ab same
      exact ef ab (fun no hb => no (same.mpr hb))
    · intro a b sep
      exact (profiles a b).mpr (fun y p => (reads b y).mpr (dd sep y ((reads a y).mp p)))
  · rintro ⟨h,E,up,front,reflects⟩
    let F (x : X) (s : Prop) (i : I) := ∃ a, a ≤ x ∧ E a i ∧ ((¬h a) → s)
    let D (w : I → Prop) (y : Y) := ∃ a, f a y ∧ ∀ i, E a i → w i
    have agrees (x : X) (i : I) : F x (¬h x) i ↔ E x i := by
      constructor
      · rintro ⟨a,ax,p,k⟩
        have same : h a ↔ h x := ⟨up ax,fun yes => by by_contra no; exact k no yes⟩
        exact front a x ax same i p
      · exact fun p => ⟨x,le_rfl,p,id⟩
    refine ⟨h,F,D,up,?_,?_,?_⟩
    · intro x y b c xy bc i
      rintro ⟨a,ax,e,k⟩
      exact ⟨a,ax.trans xy,e,fun yes => bc (k yes)⟩
    · intro v w vw y
      rintro ⟨a,p,k⟩
      exact ⟨a,p,fun i pr => vw i (k i pr)⟩
    · intro a y
      constructor
      · exact fun p => ⟨a,p,fun i v => (agrees a i).mpr v⟩
      · rintro ⟨b,p,k⟩
        exact (profiles b a).mp (reflects b a (fun i v => (agrees a i).mp (k i v))) y p

end PEqualNP.Outside.L_meta_9806.PhaseOrder
