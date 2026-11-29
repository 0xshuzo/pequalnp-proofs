import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.PortSeparation
variable {V : Type} [DecidableEq V]

/-- An interior and an exterior assignment are active subsets of vertices. -/
def edge (G : V → V → Prop) (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, G a b

theorem threeCodes {α β : Type} (f : α→β→Prop) (a b c : α)
    (ab : ∃y, ¬(f a y ↔ f b y)) (ac : ∃y, ¬(f a y ↔ f c y)) (bc : ∃y, ¬(f b y ↔ f c y))
    (code : α→Bool) (readout : Bool→β→Prop) : ¬∀x y, f x y ↔ readout (code x) y := by
  intro works
  have diff (x z : α) (h : ∃y,¬(f x y ↔ f z y)) : code x≠code z := by
    rintro eq
    obtain ⟨y,bad⟩ := h
    apply bad
    rw [works x y,works z y,eq]
  have h1 := diff a b ab
  have h2 := diff a c ac
  have h3 := diff b c bc
  have pigeon : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact pigeon _ _ _ h1 h2 h3

theorem tripleCannot {G : V→V→Prop} (symm : ∀ a b,G a b→G b a) (noLoop : ∀a,¬G a a)
    (I : Finset V) (crossing : ∃ a ∈ I, ∃ z ∉ I,G a z)
    (twins : ∀ a b : V, a≠b → ∃z,¬(G a z ↔ G b z))
    (nonisolated : ∀a,∃z,G a z) (two : ∃ a ∈ I, ∃ b ∈ I,a≠b) :
    ¬∃enc : Finset V→Bool, ∃dec : Bool→Finset V→Prop,
        ∀ A ⊆ I, ∀Y : Finset V, Disjoint I Y → (edge G (A∪Y) ↔ dec (enc A) Y) := by
  classical
  rintro ⟨enc,dec,works⟩
  let Inner := {A : Finset V // A⊆I}
  let Outer := {Y : Finset V // Disjoint I Y}
  let f (A : Inner) (Y : Outer) := edge G (A.val∪Y.val)
  let zero : Inner := ⟨∅,Finset.empty_subset _⟩
  let nilY : Outer := ⟨∅,by simp⟩
  let one (a : V) (h : a∈I) : Inner := ⟨{a},by simpa⟩
  let ext (z : V) (h : z∉I) : Outer := ⟨{z},by simpa⟩
  have singleton (a : V) : ¬edge G {a} := by simpa [edge] using noLoop a
  have pair (a b : V) : edge G {a,b} ↔ G a b := by
    simp [edge,noLoop]
    exact symm b a
  have zsingle (z : V) (h : z∉I) : ¬f zero (ext z h) := by
    simpa [f,zero,ext] using singleton z
  have ones (a z : V) (aI : a∈I) (zI : z∉I) : f (one a aI) (ext z zI) ↔ G a z := by
    simpa [f,one,ext] using pair a z
  have coded : ∀ A Y, f A Y ↔ dec (enc A.val) Y.val :=
    fun A Y=>works A.val A.property Y.val Y.property
  by_cases has : edge G I
  · obtain ⟨z,zi,v,vi,adj⟩ := crossing
    let whole : Inner := ⟨I,Finset.Subset.rfl⟩
    have no0 : ¬f zero nilY := by simp [f,zero,nilY,edge]
    have one0 : ¬f (one z zi) nilY := by simpa [f,one,nilY] using singleton z
    have yesI : f whole nilY := by simpa [f,whole,nilY] using has
    exact threeCodes f zero (one z zi) whole
      ⟨ext v vi,fun eq=>zsingle _ vi (eq.mpr ((ones _ _ zi vi).mpr adj))⟩
      ⟨nilY,fun eq=>no0 (eq.mpr yesI)⟩ ⟨nilY,fun eq=>one0 (eq.mpr yesI)⟩
      (fun A=>enc A.val) (fun b Y=>dec b Y.val) coded
  · have outside (a z : V) (aI : a∈I) (h : G a z) : z∉I := fun zI=>has ⟨a,aI,z,zI,h⟩
    obtain ⟨a,ai,b,bi,ab⟩ := two
    obtain ⟨x,ax⟩ := nonisolated a
    obtain ⟨y,byy⟩ := nonisolated b
    obtain ⟨z,nz⟩ := twins a b ab
    have zout : z∉I := by
      intro zi
      apply nz
      exact ⟨fun h=>False.elim (outside a z ai h zi),fun h=>False.elim (outside b z bi h zi)⟩
    exact threeCodes f zero (one a ai) (one b bi)
      ⟨ext x (outside a x ai ax),fun eq=>zsingle x (outside a x ai ax) (eq.mpr ((ones a x ai (outside a x ai ax)).mpr ax))⟩
      ⟨ext y (outside b y bi byy),fun eq=>zsingle y (outside b y bi byy) (eq.mpr ((ones b y bi (outside b y bi byy)).mpr byy))⟩
      ⟨ext z zout,fun eq=>nz ((ones _ _ ai zout).symm.trans (eq.trans (ones _ _ bi zout)))⟩
      (fun A=>enc A.val) (fun b Y=>dec b Y.val) coded

abbrev P := Fin 14
def rows : Array Nat := #[1024,8832,12544,6272,11264,5632,2816,10,68,98,49,88,44,22]
def G (a b : P) : Prop := (rows[a.val]?.getD 0).testBit b.val = true
instance (a b : P) : Decidable (G a b) := by unfold G; infer_instance
theorem boardSymmetric : ∀ a b : P,G a b→G b a := by decide +kernel
theorem boardSimple : ∀a : P,¬G a a := by decide +kernel
theorem boardDistinct : ∀a b : P,a≠b→∃z,¬(G a z ↔ G b z) := by decide +kernel
theorem boardTotal : ∀a : P,∃z,G a z := by decide +kernel
theorem boardCut (I : Finset P) (crossing : ∃ a ∈ I, ∃ z ∉ I,G a z) (two : ∃ a ∈ I, ∃ b ∈ I,a≠b) :
    ¬∃enc : Finset P→Bool, ∃dec : Bool→Finset P→Prop,
        ∀ A ⊆ I, ∀Y : Finset P, Disjoint I Y → (edge G (A∪Y) ↔ dec (enc A) Y) :=
  tripleCannot boardSymmetric boardSimple I crossing boardDistinct boardTotal two

end PEqualNP.Outside.L_meta_9806.PortSeparation
