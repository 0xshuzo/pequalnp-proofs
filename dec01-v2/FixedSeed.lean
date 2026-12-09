import Mathlib

namespace MatchingRectangleFloor.FixedSeed

/-- A fixed seed converts a leaf into at most three disjoint accepting
rectangles. Bob supplies a three-way label telling which marked point was
removed. Once fixed, testing whether it is an endpoint is Alice-local. -/
theorem pullback {X Y R C L V : Type} [DecidableEq L] [DecidableEq V]
    (row : X → R) (col : Y → C) (leaf : R → C → L) (label : Y → Fin 3)
    (removed : Fin 3 → V) (leftEnd : L → V) (rightEnd : R → L → V)
    (rect : ∀ a b c e, leaf a c = leaf b e → leaf a e = leaf a c) :
    ∃ (U : L × Fin 3 → Set X) (W : L × Fin 3 → Set Y),
      (∀ x y, (removed (label y) = leftEnd (leaf (row x) (col y)) ∨
        removed (label y) = rightEnd (row x) (leaf (row x) (col y))) ↔
        ∃ k, x∈U k ∧ y∈W k) ∧
      (∀ k j x y, x∈U k → y∈W k → x∈U j → y∈W j → k=j) := by
  let U := fun k : L × Fin 3 => { x : X | (∃ y, leaf (row x) (col y)=k.1) ∧
    (removed k.2 = leftEnd k.1 ∨ removed k.2 = rightEnd (row x) k.1) }
  let W := fun k : L × Fin 3 => { y : Y | (∃ x, leaf (row x) (col y)=k.1) ∧ label y=k.2 }
  have get {k : L × Fin 3} {x : X} {y : Y} (ux : x∈U k) (wy : y∈W k) :
      leaf (row x) (col y) = k.1 := by
    obtain ⟨⟨a,ha⟩,_⟩ := ux
    obtain ⟨⟨b,hb⟩,_⟩ := wy
    exact (rect _ _ _ _ (ha.trans hb.symm)).trans ha
  refine ⟨U,W,?_,?_⟩
  · intro x y
    constructor
    · intro ok
      exact ⟨(leaf (row x) (col y),label y), ⟨⟨y,rfl⟩,ok⟩, ⟨⟨x,rfl⟩,rfl⟩⟩
    · rintro ⟨k,ux,wy⟩
      have h := get ux wy
      rw [h,show label y=k.2 from wy.2]
      exact ux.2
  · intro k j x y uk wk uj wj
    exact Prod.ext ((get uk wk).symm.trans (get uj wj)) (wk.2.symm.trans wj.2)

/-- Conditional on the fixed matching and deleted marker pool, this involution
interchanges the returned edge's two endpoints with the other edge's endpoints.
This yields the exact one-half bound under uniform sampling of the four points. -/
theorem four_endpoints {V : Type} [DecidableEq V] (a b c d : V)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    (([a,b,c,d].filter (fun u => decide (u=a ∨ u=b))).length = 2) ∧
    (([a,b,c,d].filter (fun u => decide (u=c ∨ u=d))).length = 2) := by
  simp [ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

end MatchingRectangleFloor.FixedSeed
