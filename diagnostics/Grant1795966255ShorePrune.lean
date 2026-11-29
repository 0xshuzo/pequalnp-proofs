import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.L_meta_9753.ControlInterval
variable {X : Type} [Preorder X]
def Up (p : X → Prop) := ∀ ⦃x y⦄, x ≤ y → p x → p y
def works (target off on ctrl : X → Prop) := ∀ x, target x ↔ (ctrl x ∧ on x) ∨ (¬ctrl x ∧ off x)
def mismatch (target run : X → Prop) (x : X) := ¬(target x ↔ run x)
def possible (target off on : X → Prop) :=
  ∀ x y, mismatch target off x → mismatch target on y → ¬x ≤ y

theorem need {f p q c : X → Prop} (w : works f p q c) {x : X} :
    (mismatch f p x → c x) ∧ (mismatch f q x → ¬c x) := by
  classical
  constructor
  · intro bad
    by_contra h
    exact bad (by simpa [h] using w x)
  · intro bad h
    exact bad (by simpa [h] using w x)

theorem interval (f p q : X → Prop) :
    (∃ c, Up c ∧ works f p q c) ↔ possible f p q := by
  classical
  constructor
  · rintro ⟨c,inc,w⟩ x y hp hq le
    exact (need w).2 hq (inc le ((need w).1 hp))
  · intro ok
    let c := fun y => ∃ x, x ≤ y ∧ mismatch f p x
    refine ⟨c,?_,?_⟩
    · intro x y le
      rintro ⟨a,ax,bad⟩
      exact ⟨a,ax.trans le,bad⟩
    · intro x
      by_cases hx : c x
      · have same : f x ↔ q x := by
          by_contra bad
          obtain ⟨a,le,off⟩ := hx
          exact ok a x off bad le
        simpa [hx] using same
      · have same : f x ↔ p x := by
          by_contra bad
          exact hx ⟨x,le_rfl,bad⟩
        simpa [hx] using same

/-- A signed supplier may depend on all raw coordinates. A negative port
guarded by g is inert whenever its every active state extends a target-zero
state with g already true. -/
theorem inert {f g b : X → Prop} (inc : Up b)
    (legal : ∀ x, g x → ¬b x → f x)
    (down : ∀ x, g x → ∃ y, y ≤ x ∧ g y ∧ ¬f y) :
    ∀ x, g x → b x := by
  classical
  intro x gx
  obtain ⟨y,yx,gy,fy⟩ := down x gx
  apply inc yx
  by_contra by0
  exact fy (legal y gy by0)

end PEqualNP.Outside.L_meta_9753.ControlInterval

namespace PEqualNP.Outside.L_meta_9753.ShorePrune
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 14
abbrev X := V → Bool
def edgeList : List (Fin 14 × Fin 14) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def goal (x : X) := edgeList.any (fun e => x e.1 && x e.2)
def edgeListN : List (Nat × Nat) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
theorem sameEdges : edgeList.map (fun e => (e.1.val,e.2.val))=edgeListN := by decide
theorem meaning (x : X) :
    goal x=true ↔ ∃ u v : Fin 14, (u.val,v.val) ∈ edgeListN ∧ x u=true ∧ x v=true := by
  rw [goal,List.any_eq_true,←sameEdges]
  constructor
  · rintro ⟨⟨u,v⟩,h,hv⟩
    exact ⟨u,v,List.mem_map.mpr ⟨(u,v),h,rfl⟩,(Bool.and_eq_true_iff.mp hv).1,(Bool.and_eq_true_iff.mp hv).2⟩
  · rintro ⟨u,v,hm,hu,hv⟩
    obtain ⟨⟨a,b⟩,hab,z⟩ := List.mem_map.mp hm
    have au : a=u := Fin.ext (congrArg Prod.fst z)
    have bv : b=v := Fin.ext (congrArg Prod.snd z)
    subst a; subst b
    exact ⟨(u,v),hab,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩


def trim (r : Bool) (x : X) : X := fun i =>
  if (decide (i.val < 7) == r) then x i else false
theorem trimLe (r : Bool) (x : X) : trim r x ≤ x := by
  intro i
  by_cases h : (decide (i.val < 7) == r)=true
  · simp [trim,h]
  · simp [trim,h]

theorem onlyShore (r : Bool) (x : X) : ¬ goal (trim r x)=true := by
  intro g
  obtain ⟨u,v,e,hu,hv⟩ := (meaning _).mp g
  have ok : ∀ a ∈ edgeListN, a.1 < 7 ∧ 7 ≤ a.2 := by decide
  obtain ⟨lu,rv⟩ := ok _ e
  have nv : ¬v.val < 7 := by omega
  cases r <;> simp [trim,lu,nv] at hu hv

/-- Each guard can be any function of one full shore. Its negated partner
may be any increasing function of both shores, shared without restrictions. -/
theorem reduce {I : Type} (C : Circuit) (side : I → Bool) (guard bad : I → X → Prop)
    (localGuard : ∀ i x, guard i x → guard i (trim (side i) x))
    (increasing : ∀ i, ControlInterval.Up (bad i))
    (correct : ∀ x, goal x=true ↔ C.eval (List.ofFn x)=true ∨ ∃ i, guard i x ∧ ¬bad i x) :
    ∀ x, C.eval (List.ofFn x)=true ↔ goal x=true := by
  intro x
  constructor
  · exact fun h => (correct x).mpr (Or.inl h)
  · intro h
    rcases (correct x).mp h with base | ⟨i,g,nb⟩
    · exact base
    · exfalso
      apply nb
      apply ControlInterval.inert (f:=fun y => goal y=true) (increasing i)
        (fun y gy nby => (correct y).mpr (Or.inr ⟨i,gy,nby⟩))
        (fun y gy => ⟨trim (side i) y,trimLe _ _,localGuard i y gy,onlyShore _ _⟩) x g

theorem physical {I : Type} (C : Circuit) (ok : Monotone2 C) (side : I → Bool)
    (guard bad : I → X → Prop)
    (localGuard : ∀ i x, guard i x → guard i (trim (side i) x))
    (increasing : ∀ i, ControlInterval.Up (bad i))
    (correct : ∀ x, goal x=true ↔ C.eval (List.ofFn x)=true ∨ ∃ i, guard i x ∧ ¬bad i x) :
    27 ≤ C.size := by
  have pure := reduce C side guard bad localGuard increasing correct
  exact PEqualNP.Outside.L_meta_971 C ok (fun x => (pure x).trans (meaning x))
end PEqualNP.Outside.L_meta_9753.ShorePrune
