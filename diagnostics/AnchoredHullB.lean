import PEqualNP.Defs

namespace AnchoredHull

variable {R C K : Type} (blank : R → C → Prop)

def Legal (a : R → Prop) (b : C → Prop) : Prop :=
  ∀ i j, a i → b j → blank i j

def Holds {V : Type} (free old new : V → Prop) : Prop :=
  ∀ v, ¬free v → (new v ↔ old v)

def CanHold (oldR freeR needR : R → Prop) (oldC freeC needC : C → Prop) : Prop :=
  (∀ i, needR i → ¬freeR i → oldR i) ∧
  (∀ j, needC j → ¬freeC j → oldC j) ∧
  (∀ i j, needR i → oldC j → ¬freeC j → blank i j) ∧
  (∀ i j, oldR i → ¬freeR i → needC j → blank i j) ∧
  (∀ i j, needR i → needC j → blank i j)

theorem slot_iff (a u p : R → Prop) (b w q : C → Prop) (orig : Legal blank a b) :
    (∃ x y, Holds u a x ∧ Holds w b y ∧ Legal blank x y ∧
      (∀ i, p i → x i) ∧ (∀ j, q j → y j)) ↔ CanHold blank a u p b w q := by
  constructor
  · rintro ⟨x,y,hx,hy,hlegal,hp,hq⟩
    exact ⟨fun i hi hu => (hx i hu).mp (hp i hi),
      fun j hj hw => (hy j hw).mp (hq j hj),
      fun i j hi hj hw => hlegal i j (hp i hi) ((hy j hw).mpr hj),
      fun i j hi hu hj => hlegal i j ((hx i hu).mpr hi) (hq j hj),
      fun i j hi hj => hlegal i j (hp i hi) (hq j hj)⟩
  · rintro ⟨pr,pc,nr,nc,both⟩
    refine ⟨fun i => (a i ∧ ¬u i) ∨ p i, fun j => (b j ∧ ¬w j) ∨ q j, ?_, ?_, ?_,
      fun _ hi => Or.inr hi, fun _ hj => Or.inr hj⟩
    · intro i hi
      exact ⟨fun h => h.elim And.left (fun e => pr i e hi), fun e => Or.inl ⟨e,hi⟩⟩
    · intro j hj
      exact ⟨fun h => h.elim And.left (fun e => pc j e hj), fun e => Or.inl ⟨e,hj⟩⟩
    · intro i j hi hj
      rcases hi with ⟨hai,hu⟩ | hp <;> rcases hj with ⟨hbj,hw⟩ | hq
      · exact orig i j hai hbj
      · exact nc i j hai hu hq
      · exact nr i j hp hbj hw
      · exact both i j hp hq

theorem simultaneous (a : K → R → Prop) (b : K → C → Prop)
    (u : R → Prop) (w : C → Prop) (orig : ∀ s, Legal blank (a s) (b s)) :
    (∃ (x : K → R → Prop) (y : K → C → Prop), (∀ s, Holds u (a s) (x s) ∧ Holds w (b s) (y s) ∧ Legal blank (x s) (y s)) ∧
      (∀ i j, blank i j → ∃ s, x s i ∧ y s j)) ↔
    (∃ take : K → R → C → Prop, (∀ i j, blank i j → ∃ s, take s i j) ∧
      ∀ s, CanHold blank (a s) u (fun i => ∃ j, take s i j) (b s) w (fun j => ∃ i, take s i j)) := by
  constructor
  · rintro ⟨x,y,H,cover⟩
    refine ⟨fun s i j => x s i ∧ y s j, cover, ?_⟩
    intro s
    apply (slot_iff blank _ _ _ _ _ _ (orig s)).mp
    exact ⟨x s,y s,(H s).1,(H s).2.1,(H s).2.2,
      fun i h => by obtain ⟨j,hi,_⟩ := h; exact hi,
      fun j h => by obtain ⟨i,_,hj⟩ := h; exact hj⟩
  · rintro ⟨take,cover,H⟩
    have rooms := fun s => (slot_iff blank _ _ _ _ _ _ (orig s)).mpr (H s)
    choose x y hx hy hl hr hc using rooms
    refine ⟨x,y,fun s => ⟨hx s,hy s,hl s⟩,?_⟩
    intro i j hij
    obtain ⟨s,hs⟩ := cover i j hij
    exact ⟨s,hr s i ⟨j,hs⟩,hc s j ⟨i,hs⟩⟩

end AnchoredHull
