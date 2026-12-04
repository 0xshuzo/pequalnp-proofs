import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9348.MajorityRepair

section
variable {R C : Type} [DecidableEq R] [DecidableEq C]

/-- The Boolean majority commutes with cyclic relabeling and with complement. -/
def majority (a b c : Bool) := (a && b) || (b && c) || (c && a)
private theorem rotate (a b c : Bool) : majority b c a = majority a b c := by
  cases a <;> cases b <;> cases c <;> decide
private theorem opposite (a b c d e f : Bool) (x : a≠d) (y : b≠e) (z : c≠f) :
    majority a b c ≠ majority d e f := by
  revert x y z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def step (g : R→R) (h : C→C) (x : R×C) := (g x.1,h x.2)

def Inside (T : Finset (R×C)) (L : Bool→Finset R) (P : Bool→Finset C) :=
  ∀ x∈T, ∃ b, x.1∈L b ∧ x.2∈P b

def Legal (E : R→C→Prop) (L : Bool→Finset R) (P : Bool→Finset C) :=
  ∀ b, ∀ r∈L b, ∀ c∈P b, E r c

/-- Any two unrestricted repairs of a threefold-invariant residual board may be replaced by
    individually invariant repairs. Empty rectangles are allowed. -/
theorem symmetrize (E : R→C→Prop) (T : Finset (R×C)) (g : R→R) (h : C→C)
    (g3 : ∀ r, g (g (g r))=r) (h3 : ∀ c, h (h (h c))=c)
    (edges : ∀ r c, E (g r) (h c) ↔ E r c)
    (stable : ∀ x∈T, step g h x∈T) (L : Bool→Finset R) (P : Bool→Finset C)
    (covers : Inside T L P) (legal : Legal E L P) :
    ∃ (A : Bool→Finset R) (B : Bool→Finset C), Inside T A B ∧ Legal E A B ∧
       (∀ b r, g r∈A b ↔ r∈A b) ∧ (∀ b c, h c∈B b ↔ c∈B b) := by
  classical
  let move := step g h
  have cycle (x : R×C) : move (move (move x))=x := by
    apply Prod.ext
    · exact g3 x.1
    · exact h3 x.2
  let colour (x : R×C) : Bool := if x.1∈L true ∧ x.2∈P true then true else false
  have owned (x : R×C) (hx : x∈T) : x.1∈L (colour x) ∧ x.2∈P (colour x) := by
    by_cases hit : x.1∈L true ∧ x.2∈P true
    · simpa [colour,hit] using hit
    · obtain ⟨b,hr,hc⟩:=covers x hx
      cases b with
      | false =>
        simp only [colour,if_neg hit]
        exact ⟨hr,hc⟩
      | true => exact False.elim (hit ⟨hr,hc⟩)
  have diff (x y : R×C) (hx : x∈T) (hy : y∈T) (bad : ¬ E x.1 y.2) : colour x≠colour y := by
    intro eq
    exact bad (legal _ _ (owned x hx).1 _ (eq ▸ (owned y hy).2))
  let vote (x : R×C) := majority (colour x) (colour (move x)) (colour (move (move x)))
  have fixed (x : R×C) : vote (move x)=vote x := by
    change majority _ _ (colour (move (move (move x)))) = _
    rw [cycle]
    exact rotate _ _ _
  have cross (x y : R×C) (hx : x∈T) (hy : y∈T) (v : vote x=vote y) : E x.1 y.2 := by
    by_contra bad
    have no1 : ¬E (move x).1 (move y).2 := fun z => bad ((edges _ _).mp z)
    have no2 : ¬E (move (move x)).1 (move (move y)).2 := fun z => no1 ((edges _ _).mp z)
    exact opposite _ _ _ _ _ _ (diff x y hx hy bad)
      (diff _ _ (stable x hx) (stable y hy) no1)
      (diff _ _ (stable _ (stable x hx)) (stable _ (stable y hy)) no2) v
  let cls (b : Bool) := T.filter (fun x => vote x=b)
  let A (b : Bool) := (cls b).image Prod.fst
  let B (b : Bool) := (cls b).image Prod.snd
  have stay (b : Bool) (x : R×C) (hx : x∈cls b) : move x∈cls b := by
    obtain ⟨mem,eq⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨stable x mem,(fixed x).trans eq⟩
  have astep (b : Bool) (r : R) (hr : r∈A b) : g r∈A b := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hr
    exact Finset.mem_image_of_mem Prod.fst (stay b x hx)
  have bstep (b : Bool) (c : C) (hc : c∈B b) : h c∈B b := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem Prod.snd (stay b x hx)
  refine ⟨A,B,?_,?_,?_,?_⟩
  · intro x hx
    have mem : x∈cls (vote x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
    exact ⟨vote x,Finset.mem_image_of_mem Prod.fst mem,Finset.mem_image_of_mem Prod.snd mem⟩
  · intro b r hr c hc
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hr
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hc
    obtain ⟨mx,vx⟩:=Finset.mem_filter.mp hx
    obtain ⟨my,vy⟩:=Finset.mem_filter.mp hy
    exact cross x y mx my (vx.trans vy.symm)
  · intro b r
    exact ⟨fun k=>g3 r ▸ astep b _ (astep b _ k),astep b r⟩
  · intro b c
    exact ⟨fun k=>h3 c ▸ bstep b _ (bstep b _ k),bstep b c⟩

end
end PEqualNP.Outside.L_meta_9348.MajorityRepair
