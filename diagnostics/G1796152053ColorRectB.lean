import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025_color
open Classical
noncomputable section
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
abbrev Rect (R C : Type) := Finset R × Finset C
variable (M : R → C → Bool)
abbrev Flag := {x : R × C // M x.1 x.2 = false}

def Covers (k : Nat) : Prop :=
  ∃ L : List (Rect R C), L.length ≤ k ∧
    (∀ a ∈ L, ∀ i ∈ a.1, ∀ j ∈ a.2, M i j = false) ∧
    ∀ i j, M i j = false → ∃ a ∈ L, i ∈ a.1 ∧ j ∈ a.2

def CompatibleColor (k : Nat) : Prop :=
  ∃ c : Flag M → Fin k, ∀ x y, c x = c y → M x.val.1 y.val.2 = false

private def fiber {k : Nat} (f : Flag M → Fin k) (t : Fin k) : Finset (Flag M) :=
  Finset.univ.filter (fun x => f x=t)

private def fiberBox {k : Nat} (f : Flag M → Fin k) (t : Fin k) : Rect R C :=
  ((fiber M f t).image (fun x => x.val.1),(fiber M f t).image (fun x => x.val.2))

theorem cover_iff_color (k : Nat) : Covers M k ↔ CompatibleColor M k := by
  classical
  constructor
  · rintro ⟨L,hl,legal,complete⟩
    have find (x : Flag M) : ∃ t : Fin L.length, x.val.1 ∈ (L.get t).1 ∧ x.val.2 ∈ (L.get t).2 := by
      obtain ⟨a,ma,hi,hj⟩ := complete _ _ x.property
      obtain ⟨t,mt⟩ := List.mem_iff_get.mp ma
      exact ⟨t,mt.symm ▸ hi,mt.symm ▸ hj⟩
    choose slots mem using find
    refine ⟨fun x => (slots x).castLE hl,?_⟩
    intro x y he
    have same : slots x=slots y := Fin.ext (congrArg (fun z : Fin k => z.val) he)
    exact legal _ (List.get_mem L _) _ (mem x).1 _ (same.symm ▸ (mem y).2)
  · rintro ⟨f,valid⟩
    refine ⟨List.ofFn (fiberBox M f),by simp,?_,?_⟩
    · intro a ha i hi j hj
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
      exact valid x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · intro i j zero
      let x : Flag M := ⟨(i,j),zero⟩
      have m : x ∈ fiber M f (f x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      refine ⟨fiberBox M f (f x),List.mem_ofFn.mpr ⟨f x,rfl⟩,?_,?_⟩
      · exact Finset.mem_image.mpr ⟨x,m,rfl⟩
      · exact Finset.mem_image.mpr ⟨x,m,rfl⟩

def board (i : Fin 25) (j : Fin 30) : Bool := (([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : List Nat).getD i.val 0).testBit j.val

theorem physical_fifteen : Covers board 15 ↔ CompatibleColor board 15 := cover_iff_color _ _

end
end PEqualNP.Outside.L_meta_10025_color

