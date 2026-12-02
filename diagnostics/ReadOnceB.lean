import PEqualNP.Defs
namespace Dec02.ReadOnce
inductive F (α : Type) where
| var (x : α)
| either (l r : F α)
| both (l r : F α)
deriving Repr
variable {α : Type} [DecidableEq α]
def pins : F α → Finset α
| .var a => {a}
| .either l r | .both l r => pins l ∪ pins r
def clean : F α → Prop
| .var _ => True
| .either l r | .both l r => clean l ∧ clean r ∧ Disjoint (pins l) (pins r)
def eval : F α → Finset α → Prop
| .var a, p => a∈p
| .either l r,p => eval l p ∨ eval r p
| .both l r,p => eval l p ∧ eval r p
def units : F α → Finset α
| .var a => {a}
| .either l r => units l ∪ units r
| .both _ _ => ∅
abbrev Box (α : Type) := Finset α × Finset α
def parts : F α → List (Box α)
| .var _ => []
| .either l r => parts l ++ parts r
| .both l r => [(units l,units r)]
theorem unit_subset : ∀ f : F α, units f⊆pins f
| .var _ => fun _ h => h
| .either l r => Finset.union_subset_union (unit_subset l) (unit_subset r)
| .both _ _ => Finset.empty_subset _
theorem part_subset (f : F α) : ∀ p∈parts f, p.1∪p.2 ⊆ pins f := by
  induction f with
  | var a => simp [parts]
  | either l r il ir =>
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact (il _ h).trans Finset.subset_union_left
    · exact (ir _ h).trans Finset.subset_union_right
  | both l r _ _ =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Finset.union_subset_union (unit_subset l) (unit_subset r)
theorem frame (f : F α) (S T : Finset α) (h : ∀ x∈pins f, x∈S ↔ x∈T) : eval f S ↔ eval f T := by
  induction f with
  | var a => exact h a (by simp [pins])
  | either l r il ir =>
    exact or_congr (il (fun x hx=>h x (Finset.mem_union_left _ hx))) (ir (fun x hx=>h x (Finset.mem_union_right _ hx)))
  | both l r il ir =>
    exact and_congr (il (fun x hx=>h x (Finset.mem_union_left _ hx))) (ir (fun x hx=>h x (Finset.mem_union_right _ hx)))
theorem empty (f : F α) : ¬eval f ∅ := by induction f <;> simp_all [eval]
theorem one (f : F α) (hf : clean f) (x : α) : eval f {x} ↔ x∈units f := by
  induction f with
  | var a => simp [eval,units,eq_comm]
  | either l r il ir => simpa [eval,units,il hf.1,ir hf.2.1]
  | both l r il ir =>
    simp only [eval,units,Finset.notMem_empty,false_iff,il hf.1,ir hf.2.1]
    constructor
    · intro h
      exact Finset.disjoint_left.mp hf.2.2 (unit_subset l h.1) (unit_subset r h.2)
    · exact False.elim
theorem sees (f : F α) (x y : α) (h : eval f {x,y}) : x∈pins f ∨ y∈pins f := by
  by_contra! h'
  apply empty f
  apply (frame f {x,y} ∅ ?_).mp h
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
  rintro (rfl | rfl) <;> tauto
theorem drop (f : F α) (x y : α) (hy : y∉pins f) : eval f {x,y} ↔ eval f {x} := by
  apply frame
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · exact False.elim (hy hz)
  · exact Or.inl
def cross (p : Box α) (x y : α) := (x∈p.1 ∧ y∈p.2) ∨ (y∈p.1 ∧ x∈p.2)
theorem two (f : F α) (hf : clean f) (x y : α) :
    eval f {x,y} ↔ x∈units f ∨ y∈units f ∨ ∃ p∈parts f, cross p x y := by
  induction f with
  | var a => simp [eval,units,parts,eq_comm]
  | either l r il ir =>
    simp only [eval,units,parts,Finset.mem_union,List.mem_append,il hf.1,ir hf.2.1]
    aesop
  | both l r il ir =>
    simp only [eval,units,parts,Finset.notMem_empty,false_or,List.mem_singleton,exists_eq_left,cross]
    have dis := Finset.disjoint_left.mp hf.2.2
    have swap : ({x,y} : Finset α)={y,x} := Finset.pair_comm x y
    constructor
    · rintro ⟨hl,hr⟩
      rcases sees l x y hl with hx | hy
      · have xr : x∉pins r := fun h=>dis hx h
        have yr := (sees r x y hr).resolve_left xr
        have yl : y∉pins l := fun h=>dis h yr
        exact Or.inl ⟨(one l hf.1 x).mp ((drop l x y yl).mp hl),
          (one r hf.2.1 y).mp ((drop r y x xr).mp (swap ▸ hr))⟩
      · have yr : y∉pins r := fun h=>dis hy h
        have xr := (sees r x y hr).resolve_right yr
        have xl : x∉pins l := fun h=>dis h xr
        exact Or.inr ⟨(one l hf.1 y).mp ((drop l y x xl).mp (swap ▸ hl)),
          (one r hf.2.1 x).mp ((drop r x y yr).mp hr)⟩
    · rintro (⟨xl,yr⟩ | ⟨yl,xr⟩)
      · have hyl : y∉pins l := fun h=>dis h (unit_subset r yr)
        have hxr : x∉pins r := fun h=>dis (unit_subset l xl) h
        exact ⟨(drop l x y hyl).mpr ((one l hf.1 x).mpr xl),
          swap.symm ▸ (drop r y x hxr).mpr ((one r hf.2.1 y).mpr yr)⟩
      · have hxl : x∉pins l := fun h=>dis h (unit_subset r xr)
        have hyr : y∉pins r := fun h=>dis (unit_subset l yl) h
        exact ⟨swap.symm ▸ (drop l y x hxl).mpr ((one l hf.1 y).mpr yl),
          (drop r x y hyr).mpr ((one r hf.2.1 x).mpr xr)⟩
theorem packing (f : F α) (hf : clean f) :
    (∀ p∈parts f, Disjoint p.1 p.2 ∧ Disjoint (units f) (p.1∪p.2)) ∧
    (parts f).Pairwise (fun p q => Disjoint (p.1∪p.2) (q.1∪q.2)) := by
  induction f with
  | var _ => simp [parts]
  | both l r il ir =>
    constructor
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      constructor
      · exact Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp hf.2.2 (unit_subset l hx) (unit_subset r hy)
      · simp [units]
    · simp [parts]
  | either l r il ir =>
    obtain ⟨hl,pl⟩ := il hf.1
    obtain ⟨hr,pr⟩ := ir hf.2.1
    have d := Finset.disjoint_left.mp hf.2.2
    constructor
    · intro p hp
      rcases List.mem_append.mp hp with x | x
      · refine ⟨(hl p x).1,Finset.disjoint_left.mpr ?_⟩
        intro a ua pa
        rcases Finset.mem_union.mp ua with t | t
        · exact Finset.disjoint_left.mp (hl p x).2 t pa
        · exact d (part_subset l p x pa) (unit_subset r t)
      · refine ⟨(hr p x).1,Finset.disjoint_left.mpr ?_⟩
        intro a ua pa
        rcases Finset.mem_union.mp ua with t | t
        · exact d (unit_subset l t) (part_subset r p x pa)
        · exact Finset.disjoint_left.mp (hr p x).2 t pa
    · apply List.pairwise_append.mpr
      refine ⟨pl,pr,?_⟩
      intro p hp q hq
      exact Finset.disjoint_left.mpr fun a hx hy => d (part_subset l p hp hx) (part_subset r q hq hy)
end Dec02.ReadOnce
