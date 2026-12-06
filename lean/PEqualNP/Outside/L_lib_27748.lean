import PEqualNP.Defs

/- Every parent row must occur in an unsatisfiable fold. The bound of 22 rows
therefore permits each parent exactly once. Sixteen source variables have at
most one copy, by the checked binary split colorings. The remaining variable
has four occurrences, and each copy needs two distinct occurrences. Thus a
minimally unsatisfiable fold uses at most 18 copies and is never square. -/

namespace PEqualNP.Outside.L_lib_27748

def original : List (List Nat) :=
[
  [0, 2, 4],
  [2, 6, 8],
  [4, 8, 10],
  [12, 14, 16],
  [14, 18, 20],
  [22, 16, 24],
  [0, 26, 24],
  [6, 4, 12],
  [26, 8, 14],
  [28, 30, 20],
  [30, 12, 24],
  [2, 12, 18],
  [6, 14, 22],
  [4, 22, 20],
  [8, 16, 32],
  [0, 28, 32],
  [0, 8, 12],
  [4, 30, 16],
  [4, 14, 32],
  [8, 18, 24],
  [6, 10, 20],
  [26, 30, 32]
]

def erasedWitness : List Nat := [93032, 103578, 103563, 101913, 96358, 81250, 116978, 10061, 101163, 76649, 121058, 103577, 104619, 102571, 100121, 93033, 101105, 70883, 60203, 101603, 103595, 109355]

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

def packedWitness : List (List Nat) :=
[
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [60, 104, 24, 90, 24, 102, 102, 60, 66, 102, 24, 102, 24, 66, 66, 60, 102, 22],
  [3386565082774175604, 2567882983760414148, 8355201653006807088, 9007055218705104702, 72199431046365312, 4810076217175376706, 6632830317469184058, 2590541351461244868, 8938620918049681470, 6655577381949585978, 3246159681578938548, 5980924709108252874, 2590541351461244868, 6632830685393530938, 5764695851889459210, 2590541719385591748, 8355201651053023182, 868170383847968718],
  [30126, 8184, 8196, 23332, 1632, 24570, 26646, 22506, 11316, 25638, 11220, 21546, 7128, 10260, 3120, 22506, 23514, 9434],
  [9187078601314467582, 3094723851646750548, 36258103998218496, 3421257405684342516, 9200853690993347072, 6835706517215427450, 5804366430984122634, 8117492741115798798, 1103557109464238832, 6871894200099257082, 2387647921010328708, 6835706482587253626, 2423765287520126340, 36258079839027456, 36258103998218496, 9187113939299008254, 9187342648992595710, 22518345861428734],
  [6, 6, 0, 6, 0, 4, 0, 6, 0, 0, 6, 0, 6, 0, 0, 6, 6, 2],
  [2063228766, 101032032, 1027456188, 2046402462, 1120027458, 101081184, 1254796460, 126345696, 1027456188, 2016943134, 2063228766, 1111638594, 96838560, 1027456188, 84254880, 1120027458, 1254773586, 892687186],
  [1598029050, 771751860, 817890060, 1598029050, 1354760970, 792722676, 545259780, 2143353856, 239074416, 1581251706, 1086325506, 2134899966, 566231940, 541064196, 541064196, 1602223866, 2143290366, 4129790],
  [30126, 2640, 16380, 30126, 28686, 3504, 2640, 10836, 32512, 30126, 21066, 19890, 2640, 4080, 4080, 30126, 20490, 254],
  [36, 66, 90, 60, 60, 66, 66, 36, 24, 112, 36, 66, 126, 90, 90, 36, 102, 14],
  [16380, 20466, 16386, 16380, 0, 32766, 28686, 4080, 12300, 12300, 32512, 28686, 20466, 28686, 16386, 4080, 32766, 254],
  [66, 36, 90, 66, 90, 36, 60, 66, 36, 90, 60, 112, 36, 60, 66, 66, 60, 14],
  [19890, 12300, 20466, 20466, 29646, 12300, 12300, 29070, 3696, 20466, 3120, 12300, 32512, 3696, 29262, 29070, 15420, 254],
  [60, 126, 0, 60, 66, 126, 66, 66, 60, 60, 0, 126, 0, 112, 66, 126, 126, 14],
  [6, 0, 0, 6, 0, 6, 6, 0, 6, 6, 0, 6, 0, 6, 4, 0, 6, 2],
  [32190, 8184, 8196, 29070, 576, 24570, 20082, 3120, 29070, 29070, 11892, 21450, 3120, 29646, 0, 32512, 32766, 254],
  [4080, 32766, 28686, 4080, 8196, 24570, 20490, 28686, 4080, 4080, 28686, 4080, 28686, 24570, 23610, 12276, 32512, 254]
]

def selectorTable : List (List Nat) :=
[
  [],
  [2],
  [10, 12],
  [170, 204, 240],
  [43690, 52428, 61680, 65280],
  [2863311530, 3435973836, 4042322160, 4278255360, 4294901760],
  [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
]

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

def literalValue (A : Nat → Bool) (lit : Nat) : Bool :=
  A (lit / 2) != (lit % 2 == 1)

def nae (F : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
    literalValue A ((F.getD c []).getD p 0) ≠ literalValue A ((F.getD c []).getD q 0)

def erasedColor (c v : Nat) : Bool := (erasedWitness.getD c 0).testBit v

@[simp] theorem original_length : original.length = 22 := rfl

theorem checkedErased :
    ∀ c d : Fin 22, d ≠ c →
      ∃ p q : Fin (original.getD d.val []).length,
        literalValue (erasedColor c.val) ((original.getD d.val []).getD p.val 0) ≠
        literalValue (erasedColor c.val) ((original.getD d.val []).getD q.val 0) := by
  decide +kernel

theorem original_minimal (c : Nat) (inC : c < original.length) :
    ∃ A : Nat → Bool, ∀ d : Nat, d < original.length → d ≠ c → nae original A d := by
  refine ⟨erasedColor c,?_⟩
  intro d inD diff
  obtain ⟨p,q,ne⟩ := checkedErased ⟨c,by simpa using inC⟩ ⟨d,by simpa using inD⟩
    (fun eq => diff (congrArg Fin.val eq))
  exact ⟨p.val,p.isLt,q.val,q.isLt,ne⟩

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

def imageLiteral (f : Nat → Nat) (lit : Nat) : Nat :=
  2 * (f (lit / 2) / 2) + (f (lit / 2) % 2 + lit % 2) % 2

theorem image_var (f : Nat → Nat) (lit : Nat) :
    imageLiteral f lit / 2 = f (lit / 2) / 2 := by
  unfold imageLiteral
  omega

theorem image_parity (f : Nat → Nat) (lit : Nat) :
    imageLiteral f lit % 2 = (f (lit / 2) % 2 + lit % 2) % 2 := by
  unfold imageLiteral
  omega

def pullColor (f : Nat → Nat) (A : Nat → Bool) : Nat → Bool :=
  fun v => A (f v / 2) != (f v % 2 == 1)

theorem pull_literal (f : Nat → Nat) (A : Nat → Bool) (lit : Nat) :
    literalValue (pullColor f A) lit = literalValue A (imageLiteral f lit) := by
  simp only [literalValue,pullColor,image_var,image_parity]
  have left : f (lit / 2) % 2 = 0 ∨ f (lit / 2) % 2 = 1 := by omega
  have right : lit % 2 = 0 ∨ lit % 2 = 1 := by omega
  rcases left with h|h <;> rcases right with h'|h' <;>
    cases A (f (lit / 2) / 2) <;> simp [h,h']

theorem map_read {L R : List Nat} {g : Nat → Nat} (same : L.map g = R)
    (q : Nat) (hq : q < R.length) : g (L.getD q 0) = R.getD q 0 := by
  have hL : q < L.length := by simpa [← same] using hq
  rw [← same,List.getD_eq_getElem (L.map g) 0 (by simpa using hL),
    List.getD_eq_getElem L 0 hL,List.getElem_map]

theorem map_read_left {L R : List Nat} {g : Nat → Nat} (same : L.map g = R)
    (q : Nat) (hq : q < L.length) : g (L.getD q 0) = R.getD q 0 :=
  map_read same q (by simpa [← same] using hq)

theorem nae_pulled {Cp F : List (List Nat)} {f : Nat → Nat} {A : Nat → Bool}
    {c d : Nat} (same : (Cp.getD c []).map (imageLiteral f) = F.getD d [])
    (good : nae F A d) : nae Cp (pullColor f A) c := by
  have length : (Cp.getD c []).length = (F.getD d []).length := by
    rw [← same,List.length_map]
  obtain ⟨p,hp,q,hq,different⟩ := good
  refine ⟨p,by rwa [length],q,by rwa [length],?_⟩
  rw [pull_literal,pull_literal,map_read same p hp,map_read same q hq]
  exact different

def FoldOnto (Cp F : List (List Nat)) (f : Nat → Nat) : Prop :=
  ∀ c : Nat, c < Cp.length → ∃ d : Nat, d < F.length ∧ (Cp.getD c []).map (imageLiteral f) = F.getD d []

def BadNAE (Cp : List (List Nat)) : Prop := ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < Cp.length → nae Cp A c


structure ParentRows (Cp : List (List Nat)) (f : Nat → Nat) where
  parent : Fin Cp.length → Fin 22
  onto : Function.Surjective parent
  map_row : ∀ c : Fin Cp.length, (Cp.getD c.val []).map (imageLiteral f) = original.getD (parent c).val []

theorem nonempty_parent_rows {Cp : List (List Nat)} {f : Nat → Nat}
    (onto : FoldOnto Cp original f) (bad : BadNAE Cp) : Nonempty (ParentRows Cp f) := by
  classical
  have choice (c : Fin Cp.length) :
      ∃ d : Fin 22, (Cp.getD c.val []).map (imageLiteral f) = original.getD d.val [] := by
    obtain ⟨d,hd,h⟩ := onto _ c.isLt
    exact ⟨⟨d,by simpa using hd⟩,h⟩
  let parent (c : Fin Cp.length) : Fin 22 := Classical.choose (choice c)
  have mapped (c : Fin Cp.length) :
      (Cp.getD c.val []).map (imageLiteral f) = original.getD (parent c).val [] :=
    Classical.choose_spec (choice c)
  have surj : Function.Surjective parent := by
    intro d
    by_contra notUsed
    obtain ⟨A,colors⟩ := original_minimal d.val (by simp)
    apply bad
    refine ⟨pullColor f A,fun c hc => ?_⟩
    let src : Fin Cp.length := ⟨c,hc⟩
    have diff : (parent src).val ≠ d.val := fun eq => notUsed ⟨src,Fin.ext eq⟩
    exact nae_pulled (mapped src) (colors _ (by simp) diff)
  exact ⟨⟨parent,surj,mapped⟩⟩

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

def incident (v : Nat) : List (Fin 22) :=
  (List.finRange 22).filter fun c => (original.getD c.val []).any fun l => l / 2 == v

def packedBit (v tag index : Nat) : Bool :=
  ((packedWitness.getD v []).getD index 0).testBit tag

def splitValue (v tag : Nat) (c : Fin 22) (lit : Nat) : Bool :=
  let clone := lit / 2 == v && tag.testBit ((incident v).idxOf c)
  packedBit v tag (if clone then 17 else lit / 2) != (lit % 2 == 1)

theorem original_row_length : ∀ c : Fin 22, (original.getD c.val []).length = 3 := by decide +kernel

def GoodSource (v : Nat) : Prop := v ≠ 0

instance (v : Nat) : Decidable (GoodSource v) := by
  unfold GoodSource
  infer_instance

def HasAllSplitColorings : Prop :=
  ∀ (v : Fin 17), GoodSource v.val → ∀ (tag : Fin (2 ^ (incident v.val).length)),
    0 < tag.val → tag.val+1 < 2 ^ (incident v.val).length → ∀ c : Fin 22,
    ∃ p q : Fin (original.getD c.val []).length,
      splitValue v.val tag.val c ((original.getD c.val []).getD p.val 0) ≠
        splitValue v.val tag.val c ((original.getD c.val []).getD q.val 0)

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

theorem incident_nodup (v : Nat) : (incident v).Nodup :=
  (List.nodup_finRange 22).filter _

theorem incident_iff (v : Nat) (c : Fin 22) :
    c ∈ incident v ↔ ∃ p : Fin (original.getD c.val []).length, (original.getD c.val []).getD p.val 0 / 2 = v := by
  simp only [incident,List.mem_filter,List.mem_finRange,true_and,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨lit,hlit,eq⟩
    obtain ⟨p,hbound,hp⟩ := List.getElem_of_mem hlit
    exact ⟨⟨p,by assumption⟩,by
      rw [List.getD_eq_getElem _ _ (by assumption),hp,eq]⟩
  · rintro ⟨p,hp⟩
    exact ⟨_,by simpa only [List.getD_eq_getElem _ _ p.isLt] using List.getElem_mem p.isLt,hp⟩

theorem original_variables : ∀ (c : Fin 22) (p : Fin (original.getD c.val []).length),
    (original.getD c.val []).getD p.val 0 / 2 < 17 := by decide +kernel

theorem original_unique : ∀ (c : Fin 22) (p q : Fin (original.getD c.val []).length),
    (original.getD c.val []).getD p.val 0 / 2 = (original.getD c.val []).getD q.val 0 / 2 → p = q := by
  decide +kernel

theorem tagOfSide (v : Nat) (side : Fin 22 → Bool) :
    ∃ tag : Fin (2 ^ (incident v).length),
      ∀ c ∈ incident v, tag.val.testBit ((incident v).idxOf c) = side c := by
  let bits := (incident v).map side
  let result := BitVec.ofBoolListLE bits
  refine ⟨⟨result.toNat,by simpa [bits] using result.isLt⟩,?_⟩
  intro c hc
  let i := (incident v).idxOf c
  have inside : i < (incident v).length := List.idxOf_lt_length_iff.mpr hc
  have inBits : i < bits.length := by simpa [bits] using inside
  change result.toNat.testBit i = side c
  rw [show result.toNat.testBit i = result.getLsbD i from rfl,BitVec.getLsbD_ofBoolListLE]
  change ((incident v).map side).getD i false = side c
  rw [List.getD_eq_getElem _ _ inBits,List.getElem_map]
  congr 1
  exact List.idxOf_get (l := incident v) inside

theorem tagProper {v : Nat} (tag : Fin (2 ^ (incident v).length))
    (picked : ∃ c ∈ incident v, tag.val.testBit ((incident v).idxOf c) = true)
    (omitted : ∃ c ∈ incident v, tag.val.testBit ((incident v).idxOf c) = false) :
    0 < tag.val ∧ tag.val + 1 < 2 ^ (incident v).length := by
  obtain ⟨_,_,on⟩ := picked
  obtain ⟨c,hc,off⟩ := omitted
  constructor
  · by_contra! h
    rw [show tag.val = 0 by omega] at on
    simp at on
  · by_contra! h
    have htag : tag.val < 2 ^ (incident v).length := tag.isLt
    rw [show tag.val = 2 ^ (incident v).length - 1 by omega,
      Nat.testBit_two_pow_sub_one,decide_eq_true (List.idxOf_lt_length_iff.mpr hc)] at off
    contradiction


theorem normalized_literal (B : Nat → Bool) (f : Nat → Nat) (lit : Nat) :
    literalValue (fun v => B v != (f v % 2 == 1)) lit =
      (B (lit / 2) != (imageLiteral f lit % 2 == 1)) := by
  rw [image_parity]
  have left : f (lit / 2) % 2 = 0 ∨ f (lit / 2) % 2 = 1 := by omega
  have right : lit % 2 = 0 ∨ lit % 2 = 1 := by omega
  rcases left with h|h <;> rcases right with h'|h' <;>
    cases hB : B (lit / 2) <;> simp_all [literalValue]

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

def AllCopiesUsed (Cp : List (List Nat)) : Prop :=
  ∀ v : Nat, v < Cp.length →
    ∃ c : Nat, c < Cp.length ∧
      ∃ p : Nat, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v

def CopyRange (Cp : List (List Nat)) : Prop :=
  ∀ c : Nat, c < Cp.length → ∀ p : Nat, p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 < Cp.length

def MinimalNAE (Cp : List (List Nat)) : Prop :=
  ∀ c : Nat, c < Cp.length → ∃ A : Nat → Bool, ∀ d : Nat, d < Cp.length → d ≠ c → nae Cp A d

namespace ParentRows

variable {Cp : List (List Nat)} {f : Nat → Nat} (R : ParentRows Cp f)

include R in
theorem length (c : Fin Cp.length) : (Cp.getD c.val []).length = 3 := by
  have size := congrArg List.length (R.map_row c)
  simpa only [List.length_map,original_row_length] using size

def literal (_R : ParentRows Cp f) (c : Fin Cp.length) (p : Fin 3) : Nat := (Cp.getD c.val []).getD p.val 0

def copy (c : Fin Cp.length) (p : Fin 3) : Nat := R.literal c p / 2

def source (c : Fin Cp.length) (p : Fin 3) : Nat := (original.getD (R.parent c).val []).getD p.val 0

theorem image (c : Fin Cp.length) (p : Fin 3) : imageLiteral f (R.literal c p) = R.source c p :=
  map_read_left (R.map_row c) p.val (by rw [R.length c]; exact p.isLt)

theorem imageCopy (c : Fin Cp.length) (p : Fin 3) : R.source c p / 2 = f (R.copy c p) / 2 := by
  rw [← R.image c p,image_var]
  rfl

theorem copyRange (range : CopyRange Cp) (c : Fin Cp.length) (p : Fin 3) : R.copy c p < Cp.length :=
  range c.val c.isLt p.val (by rw [R.length c]; exact p.isLt)

theorem sourceRange (c : Fin Cp.length) (p : Fin 3) : R.source c p / 2 < 17 := by
  exact original_variables (R.parent c) (p.cast (original_row_length _).symm)

theorem singleSource (c : Fin Cp.length) (p q : Fin 3) (same : f (R.copy c p) / 2 = f (R.copy c q) / 2) :
    p = q := by
  have sourceSame : R.source c p / 2 = R.source c q / 2 := by rwa [R.imageCopy,R.imageCopy]
  have eq := original_unique (R.parent c) (p.cast (original_row_length _).symm)
    (q.cast (original_row_length _).symm) sourceSame
  exact Fin.ext (congrArg (fun z : Fin (original.getD (R.parent c).val []).length => z.val) eq)

def uses (a : Nat) (c : Fin Cp.length) : Prop := ∃ p : Fin 3, R.copy c p = a

theorem used (all : AllCopiesUsed Cp) (a : Fin Cp.length) : ∃ c, R.uses a.val c := by
  obtain ⟨c,hc,p,hp,eq⟩ := all a.val a.isLt
  let c' : Fin Cp.length := ⟨c,hc⟩
  have fits : p < 3 := by rwa [← R.length c']
  exact ⟨c',⟨⟨p,fits⟩,eq⟩⟩

theorem source_of_copy {a : Nat} {c : Fin Cp.length} (has : R.uses a c) : f a / 2 < 17 := by
  obtain ⟨p,eq⟩ := has
  rw [← eq,← R.imageCopy]
  exact R.sourceRange c p

theorem incidence {a : Nat} {c : Fin Cp.length} (has : R.uses a c) : R.parent c ∈ incident (f a / 2) := by
  obtain ⟨p,eq⟩ := has
  have sourceEq := R.imageCopy c p
  rw [eq] at sourceEq
  exact (incident_iff _ _).mpr ⟨p.cast (original_row_length _).symm,sourceEq⟩

theorem uses_iff {a : Nat} {c : Fin Cp.length} (p : Fin 3) (same : f (R.copy c p) / 2 = f a / 2) :
    R.uses a c ↔ R.copy c p = a := by
  constructor
  · rintro ⟨q,there⟩
    obtain rfl := R.singleSource c p q (same.trans (by rw [there]))
    exact there
  · exact fun eq => ⟨p,eq⟩

noncomputable def representative (d : Fin 22) : Fin Cp.length := Function.surjInv R.onto d

theorem representative_parent (d : Fin 22) : R.parent (R.representative d) = d := Function.rightInverse_surjInv R.onto d

theorem representative_injective : Function.Injective R.representative :=
  (show Function.RightInverse R.representative R.parent from R.representative_parent).injective

noncomputable def extra : Finset (Fin Cp.length) := by
  classical
  exact Finset.univ \ Finset.univ.image R.representative

theorem extra_card : R.extra.card = Cp.length-22 := by
  classical
  unfold extra
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ R.representative_injective]
  simp

theorem eq_representative_unless_extra (c : Fin Cp.length) (notExtra : c ∉ R.extra) :
    c = R.representative (R.parent c) := by
  classical
  have inImage : c ∈ Finset.univ.image R.representative := by
    by_contra no
    exact notExtra (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩)
  obtain ⟨d,_,eq⟩ := Finset.mem_image.mp inImage
  rw [← eq,R.representative_parent]

theorem unique_without_extra (checkedSplit : HasAllSplitColorings) (used : AllCopiesUsed Cp) (bad : BadNAE Cp)
    (a b : Fin Cp.length) (maps : f a.val / 2 = f b.val / 2) (good : GoodSource (f a.val / 2))
    (clean : ∀ c ∈ R.extra, R.parent c ∉ incident (f a.val / 2)) :
    a = b := by
  classical
  by_contra distinct
  obtain ⟨ca,usesA⟩ := R.used used a
  obtain ⟨cb,usesB⟩ := R.used used b
  let v : Fin 17 := ⟨f a.val / 2,R.source_of_copy usesA⟩
  let side (d : Fin 22) : Bool := decide (R.uses a.val (R.representative d))
  have representativeOn (c : Fin Cp.length) (inRow : R.parent c ∈ incident v.val) :
      c = R.representative (R.parent c) := R.eq_representative_unless_extra c (fun extra => clean c extra inRow)
  have aIncident : R.parent ca ∈ incident v.val := R.incidence usesA
  have bIncident : R.parent cb ∈ incident v.val := by
    change R.parent cb ∈ incident (f a.val / 2)
    rw [maps]
    exact R.incidence usesB
  have aTag : side (R.parent ca) = true := by
    unfold side
    rw [← representativeOn ca aIncident]
    exact decide_eq_true usesA
  have bTag : side (R.parent cb) = false := by
    unfold side
    rw [← representativeOn cb bIncident]
    apply decide_eq_false
    intro also
    obtain ⟨p,hp⟩ := usesB
    have equal := (R.uses_iff p (by rw [hp,← maps])).mp also
    exact distinct (Fin.ext (equal.symm.trans hp))
  obtain ⟨tag,tagRead⟩ := tagOfSide v.val side
  have interior := tagProper tag ⟨_,aIncident,(tagRead _ aIncident).trans aTag⟩
    ⟨_,bIncident,(tagRead _ bIncident).trans bTag⟩
  let core (u : Nat) := packedBit v.val tag.val (if u = a.val then 17 else f u / 2)
  let color (u : Nat) := core u != (f u % 2 == 1)
  have actual (c : Fin Cp.length) (p : Fin 3) :
      literalValue color (R.literal c p) = splitValue v.val tag.val (R.parent c) (R.source c p) := by
    change literalValue (fun u => core u != (f u % 2 == 1)) (R.literal c p) = _
    rw [normalized_literal,R.image c p]
    change (core (R.copy c p) != ((R.source c p) % 2 == 1)) =
      splitValue v.val tag.val (R.parent c) (R.source c p)
    simp only [splitValue,R.imageCopy,core]
    by_cases same : f (R.copy c p) / 2 = v.val
    · have seen : R.parent c ∈ incident v.val := by
        rw [← same]
        exact R.incidence ⟨p,rfl⟩
      have reads : tag.val.testBit ((incident v.val).idxOf (R.parent c)) = decide (R.uses a.val c) := by
        rw [tagRead _ seen]
        unfold side
        rw [← representativeOn c seen]
      rw [same,beq_self_eq_true,Bool.true_and,reads]
      by_cases isA : R.copy c p = a.val
      · rw [ite_eq_left isA,decide_eq_true ((R.uses_iff p same).mpr isA)]
        rfl
      · rw [ite_eq_right isA,decide_eq_false (fun has => isA ((R.uses_iff p same).mp has))]
        rfl
    · have notA : R.copy c p ≠ a.val := fun eq => same (by rw [eq])
      have beqFalse : (f (R.copy c p) / 2 == v.val) = false := by simpa using same
      rw [ite_eq_right notA,beqFalse,Bool.false_and]
      rfl
  apply bad
  refine ⟨color,?_⟩
  intro i hi
  let c : Fin Cp.length := ⟨i,hi⟩
  obtain ⟨p,q,h⟩ := checkedSplit v good tag interior.1 interior.2 (R.parent c)
  let p' := p.cast (original_row_length _)
  let q' := q.cast (original_row_length _)
  have truth : literalValue color (R.literal c p') ≠ literalValue color (R.literal c q') := by
    rw [actual c p',actual c q']
    exact h
  refine ⟨p'.val,by rw [R.length c]; exact p'.isLt,q'.val,by rw [R.length c]; exact q'.isLt,truth⟩

end ParentRows

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

open ParentRows

variable {Cp : List (List Nat)} {f : Nat → Nat}

theorem ParentRows.two_occurrences (R : ParentRows Cp f) (all : AllCopiesUsed Cp)
    (bad : BadNAE Cp) (minimal : MinimalNAE Cp) (u : Fin Cp.length) :
    ∃ c d : Fin Cp.length, c ≠ d ∧ R.uses u.val c ∧ R.uses u.val d := by
  classical
  by_contra missing
  obtain ⟨c,p,occurs⟩ := R.used all u
  have absent (d : Fin Cp.length) (diff : d ≠ c) : ¬ R.uses u.val d :=
    fun there => missing ⟨c,d,diff.symm,⟨p,occurs⟩,there⟩
  obtain ⟨A,works⟩ := minimal c.val c.isLt
  let q : Fin 3 := if p.val = 0 then 1 else 0
  have qDiff : q ≠ p := by
    intro eq
    have vals := congrArg Fin.val eq
    by_cases zero : p.val = 0 <;> simp [q,zero] at vals
    exact zero vals.symm
  have other : R.copy c q ≠ u.val := by
    intro equal
    apply qDiff
    exact R.singleSource c q p (by rw [equal,occurs])
  let target := !literalValue A (R.literal c q)
  let A' (v : Nat) : Bool := if v = u.val then target != (R.literal c p % 2 == 1) else A v
  have changed : literalValue A' (R.literal c p) = target := by
    change (A' (R.copy c p) != (R.literal c p % 2 == 1)) = target
    rw [occurs]
    unfold A'
    simp only [ite_true]
    cases target <;> cases (R.literal c p % 2 == 1) <;> decide
  have kept (d : Fin Cp.length) (pos : Fin 3) (none : R.copy d pos ≠ u.val) :
      literalValue A' (R.literal d pos) = literalValue A (R.literal d pos) := by
    change (A' (R.copy d pos) != _) = (A (R.copy d pos) != _)
    simp [A',none]
  apply bad
  refine ⟨A',?_⟩
  intro d inD
  by_cases same : d = c.val
  · subst d
    refine ⟨p.val,by rw [R.length c]; exact p.isLt,q.val,by rw [R.length c]; exact q.isLt,?_⟩
    change literalValue A' (R.literal c p) ≠ literalValue A' (R.literal c q)
    rw [changed,kept c q other]
    exact Bool.not_ne_self _
  · let d' : Fin Cp.length := ⟨d,inD⟩
    let no := absent d' (fun eq => same (congrArg Fin.val eq))
    obtain ⟨i,hi,j,hj,ne⟩ := works d inD same
    let i' : Fin 3 := ⟨i,by rwa [← R.length d']⟩
    let j' : Fin 3 := ⟨j,by rwa [← R.length d']⟩
    refine ⟨i,hi,j,hj,?_⟩
    change literalValue A' (R.literal d' i') ≠ literalValue A' (R.literal d' j')
    rw [kept d' i' (fun hit => no ⟨i',hit⟩),kept d' j' (fun hit => no ⟨j',hit⟩)]
    exact ne

end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

def sourceDegree (v : Fin 17) : Nat := (incident v.val).length
def copyCapacity (v : Fin 17) : Nat :=
  if GoodSource v.val then 1 else max 1 ((sourceDegree v) / 2)

private theorem capacity_sum : (∑ v : Fin 17, copyCapacity v) = 18 := by
  decide +kernel

namespace ParentRows

variable {Cp : List (List Nat)} {f : Nat → Nat} (R : ParentRows Cp f)

noncomputable def copies (_R : ParentRows Cp f) (v : Fin 17) : Finset (Fin Cp.length) :=
  Finset.univ.filter (fun u => f u.val / 2 = v.val)

noncomputable def incidentExtras (v : Fin 17) : Finset (Fin Cp.length) := by
  classical exact R.extra.filter (fun c => R.parent c ∈ incident v.val)

theorem count_occurrences (all : AllCopiesUsed Cp) (bad : BadNAE Cp) (minimal : MinimalNAE Cp)
    (v : Fin 17) : 2*(R.copies v).card ≤ sourceDegree v+(R.incidentExtras v).card := by
  classical
  let rows := (Finset.univ : Finset (Fin Cp.length)).filter (fun c => R.parent c ∈ incident v.val)
  have twoPerCopy (a : ↥(R.copies v)) : ∃ c d : Fin Cp.length, c ≠ d ∧
      R.uses a.val.val c ∧ R.uses a.val.val d :=
    R.two_occurrences all bad minimal a.val
  choose first second apart knownFirst knownSecond using twoPerCopy
  let take (p : ↥(R.copies v) × Fin 2) : Fin Cp.length :=
    if p.2 = 0 then first p.1 else second p.1
  have occurs (p : ↥(R.copies v) × Fin 2) : R.uses p.1.val.val (take p) := by
    by_cases tag : p.2 = 0
    · simpa only [take,ite_eq_left tag] using knownFirst p.1
    · simpa only [take,ite_eq_right tag] using knownSecond p.1
  have origin (a : ↥(R.copies v)) : f a.val.val / 2 = v.val := (Finset.mem_filter.mp a.property).2
  have hit (p : ↥(R.copies v) × Fin 2) : take p ∈ rows := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,origin p.1 ▸ R.incidence (occurs p)⟩
  have takeInj : Function.Injective take := by
    rintro ⟨a,t⟩ ⟨b,s⟩ equal
    obtain ⟨p,hp⟩ := occurs (a,t)
    obtain ⟨q,hq⟩ := occurs (b,s)
    rw [← equal] at hq
    have position := R.singleSource (take (a,t)) p q (by rw [hp,hq,origin a,origin b])
    rw [position] at hp
    have sameCopy : a = b := Subtype.ext (Fin.ext (hp.symm.trans hq))
    subst b
    refine Prod.ext ?_ ?_
    · rfl
    by_cases firstT : t = 0 <;> by_cases firstS : s = 0
    · exact firstT.trans firstS.symm
    · exact False.elim (apart a (by simpa only [take,ite_eq_left firstT,ite_eq_right firstS] using equal))
    · exact False.elim (apart a (by simpa only [take,ite_eq_right firstT,ite_eq_left firstS] using equal.symm))
    · apply Fin.ext
      have tPos : t.val ≠ 0 := fun zero => firstT (Fin.ext zero)
      have sPos : s.val ≠ 0 := fun zero => firstS (Fin.ext zero)
      have tBound := t.isLt
      have sBound := s.isLt
      change t.val = s.val
      omega
  let within (p : ↥(R.copies v) × Fin 2) : ↥rows := ⟨take p,hit p⟩
  have lower := Fintype.card_le_of_injective within (fun _ _ eq => takeInj (congrArg Subtype.val eq))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,Nat.mul_comm] at lower
  have withinSets : rows ⊆ ((incident v.val).toFinset.image R.representative) ∪ R.incidentExtras v := by
    intro c present
    have seen := (Finset.mem_filter.mp present).2
    by_cases extra : c ∈ R.extra
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨extra,seen⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨R.parent c,List.mem_toFinset.mpr seen,(R.eq_representative_unless_extra c extra).symm⟩)
  have upper := (Finset.card_le_card withinSets).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ R.representative_injective,List.toFinset_card_of_nodup (incident_nodup _)] at upper
  exact lower.trans upper


theorem copies_bound (checkedSplit : HasAllSplitColorings) (all : AllCopiesUsed Cp)
    (bad : BadNAE Cp) (minimal : MinimalNAE Cp) (bound : Cp.length ≤ 22) (v : Fin 17) :
    (R.copies v).card ≤ copyCapacity v := by
  classical
  have seen : 22 ≤ Cp.length := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective R.parent R.onto
  have nothing : R.extra = ∅ := Finset.card_eq_zero.mp (by rw [R.extra_card]; omega)
  by_cases good : GoodSource v.val
  · rw [copyCapacity, ite_eq_left good]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have left : f a.val / 2 = v.val := (Finset.mem_filter.mp ha).2
    have right : f b.val / 2 = v.val := (Finset.mem_filter.mp hb).2
    apply R.unique_without_extra checkedSplit all bad a b (left.trans right.symm)
      (by rwa [left])
    intro c extra
    simp [nothing] at extra
  · have noExtra : (R.incidentExtras v).card = 0 := by simp [incidentExtras,nothing]
    have total := R.count_occurrences all bad minimal v
    rw [noExtra, Nat.add_zero] at total
    rw [copyCapacity, ite_eq_right good]
    exact (show (R.copies v).card ≤ sourceDegree v / 2 by omega).trans (Nat.le_max_right ..)

theorem sum_copies (all : AllCopiesUsed Cp) : (∑ v : Fin 17, (R.copies v).card) = Cp.length := by
  classical
  let source (u : Fin Cp.length) : Fin 17 :=
    ⟨f u.val / 2,by
      obtain ⟨c,has⟩ := R.used all u
      exact R.source_of_copy has⟩
  have sums := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin Cp.length))) (t := (Finset.univ : Finset (Fin 17)))
    (f := source) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ,Fintype.card_fin] at sums
  apply Eq.trans ?_ sums.symm
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg Finset.card
  ext u
  simp only [copies,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro eq
    apply Fin.ext
    exact eq
  · intro eq
    exact congrArg Fin.val eq


include R in
theorem no_small_square (checkedSplit : HasAllSplitColorings) (all : AllCopiesUsed Cp)
    (bad : BadNAE Cp) (minimal : MinimalNAE Cp) (bound : Cp.length ≤ 22) : False := by
  classical
  have seen : 22 ≤ Cp.length := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective R.parent R.onto
  have size : Cp.length ≤ 18 := calc
    _ = ∑ v : Fin 17, (R.copies v).card := (R.sum_copies all).symm
    _ ≤ ∑ v : Fin 17, copyCapacity v :=
      Finset.sum_le_sum (fun v _ => R.copies_bound checkedSplit all bad minimal bound v)
    _ = _ := capacity_sum
  omega

end ParentRows
end PEqualNP.Outside.L_lib_27748

namespace PEqualNP.Outside.L_lib_27748

private def selector (d i : Nat) : Nat := (selectorTable.getD d []).getD i 0
private def ones (d : Nat) : Nat := 2^(2^d)-1
private def interior (d : Nat) : Nat := ones d ^^^ (1 ||| 2^(2^d-1))

private def packedLiteral (v : Fin 17) (c : Fin 22) (lit : Nat) : Nat :=
  let d := (incident v.val).length
  let cols := packedWitness.getD v.val []
  let old := cols.getD (lit/2) 0
  let pick := selector d ((incident v.val).idxOf c)
  let bits := if lit/2 = v.val then ((ones d ^^^ pick) &&& old) ||| (pick &&& cols.getD 17 0) else old
  if lit % 2 = 1 then bits ^^^ ones d else bits

private def packedClause (v : Fin 17) (c : Fin 22) : Nat :=
  let row := original.getD c.val []
  let a := packedLiteral v c (row.getD 0 0)
  (a ^^^ packedLiteral v c (row.getD 1 0)) ||| (a ^^^ packedLiteral v c (row.getD 2 0))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem checkedColumns (v : Fin 17) : GoodSource v.val → ∀ c : Fin 22,
    packedClause v c &&& interior (incident v.val).length = interior (incident v.val).length := by
  fin_cases v <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem selectorData (d : Fin 7) : ∀ (i : Fin d.val),
    selector d.val i.val =
      (BitVec.ofBoolListLE ((List.finRange (2^d.val)).map fun b => b.val.testBit i.val)).toNat := by
  fin_cases d <;> decide +kernel

private theorem checkedSelector (d : Fin 7) (i : Fin d.val) (tag : Fin (2^d.val)) :
    (selector d.val i.val).testBit tag.val = tag.val.testBit i.val := by
  rw [selectorData]
  let bits := (List.finRange (2^d.val)).map fun b => b.val.testBit i.val
  change (BitVec.ofBoolListLE bits).getLsbD tag.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  have inside : tag.val < bits.length := by simpa [bits] using tag.isLt
  rw [List.getD_eq_getElem _ _ inside]
  simp [bits]

private theorem degree_range : ∀ v : Fin 17, (incident v.val).length < 7 := by decide +kernel

private theorem ones_at (d : Nat) (tag : Fin (2^d)) : (ones d).testBit tag.val = true := by
  rw [ones,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true tag.isLt

private theorem interior_at (d : Nat) (tag : Fin (2^d)) (pos : 0 < tag.val) (mid : tag.val+1 < 2^d) :
    (interior d).testBit tag.val = true := by
  rw [interior,Nat.testBit_xor,Nat.testBit_or,ones_at d tag]
  have first : (1 : Nat).testBit tag.val = false := by
    simpa only [pow_zero] using (Nat.testBit_two_pow_of_ne (n := 0) (m := tag.val) (by omega))
  have last : (2^(2^d-1) : Nat).testBit tag.val = false :=
    Nat.testBit_two_pow_of_ne (by omega)
  simp [first,last]

private theorem value_at (v : Fin 17) (tag : Fin (2^(incident v.val).length))
    (c : Fin 22) (p : Fin (original.getD c.val []).length) :
    (packedLiteral v c ((original.getD c.val []).getD p.val 0)).testBit tag.val =
      splitValue v.val tag.val c ((original.getD c.val []).getD p.val 0) := by
  let lit := (original.getD c.val []).getD p.val 0
  let cols := packedWitness.getD v.val []
  let idx := (incident v.val).idxOf c
  let d := (incident v.val).length
  change (packedLiteral v c lit).testBit tag.val = splitValue v.val tag.val c lit
  have full := ones_at d tag
  have compared :
      (if lit/2 = v.val then
        ((ones d ^^^ selector d idx) &&& cols.getD (lit/2) 0) |||
          (selector d idx &&& cols.getD 17 0)
        else cols.getD (lit/2) 0).testBit tag.val =
        packedBit v.val tag.val (if lit/2 == v.val && tag.val.testBit idx then 17 else lit/2) := by
    by_cases same : lit/2 = v.val
    · have appears : c ∈ incident v.val := (incident_iff _ _).mpr ⟨p,same⟩
      have low : idx < d := List.idxOf_lt_length_iff.mpr appears
      have selectorBit := checkedSelector ⟨d,degree_range v⟩ ⟨idx,low⟩ tag
      change (selector d idx).testBit tag.val = tag.val.testBit idx at selectorBit
      rw [ite_eq_left same,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,full,selectorBit]
      cases on : tag.val.testBit idx <;> simp [packedBit,cols,on,same]
    · simp [same,packedBit,cols]
  have complete : (ones (incident v.val).length).testBit tag.val = true := ones_at _ tag
  by_cases parity : lit % 2 = 1
  · simp only [packedLiteral,ite_eq_left parity,Nat.testBit_xor,complete,splitValue]
    rw [compared]
    cases h : packedBit v.val tag.val (if lit/2 == v.val && tag.val.testBit idx then 17 else lit/2) <;>
      simp [h,parity]
  · simp only [packedLiteral,ite_eq_right parity,splitValue]
    rw [compared]
    cases h : packedBit v.val tag.val (if lit/2 == v.val && tag.val.testBit idx then 17 else lit/2) <;>
      simp [h,parity]

theorem checkedSplit : HasAllSplitColorings := by
  intro v good tag pos mid c
  have proofBits := congrArg (fun x : Nat => x.testBit tag.val) (checkedColumns v good c)
  have inside := interior_at (incident v.val).length tag pos mid
  simp only [Nat.testBit_and,inside,Bool.and_true] at proofBits
  let p : Fin (original.getD c.val []).length := ⟨0,by rw [original_row_length]; decide⟩
  let q : Fin (original.getD c.val []).length := ⟨1,by rw [original_row_length]; decide⟩
  let r : Fin (original.getD c.val []).length := ⟨2,by rw [original_row_length]; decide⟩
  simp only [packedClause,Nat.testBit_or,Nat.testBit_xor] at proofBits
  change (((packedLiteral v c ((original.getD c.val []).getD p.val 0)).testBit tag.val ^^
         (packedLiteral v c ((original.getD c.val []).getD q.val 0)).testBit tag.val) ||
        ((packedLiteral v c ((original.getD c.val []).getD p.val 0)).testBit tag.val ^^
         (packedLiteral v c ((original.getD c.val []).getD r.val 0)).testBit tag.val)) = true at proofBits
  rw [value_at v tag c p,value_at v tag c q,value_at v tag c r] at proofBits
  rcases Bool.or_eq_true_iff.mp proofBits with left|right
  · exact ⟨p,q,by simpa using left⟩
  · exact ⟨p,r,by simpa using right⟩

end PEqualNP.Outside.L_lib_27748

open PEqualNP.Outside.L_lib_27748 in

theorem PEqualNP.Outside.L_lib_27748 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [12, 14, 16], [14, 18, 20], [22, 16, 24], [0, 26, 24], [6, 4, 12], [26, 8, 14], [28, 30, 20], [30, 12, 24], [2, 12, 18], [6, 14, 22], [4, 22, 20], [8, 16, 32], [0, 28, 32], [0, 8, 12], [4, 30, 16], [4, 14, 32], [8, 18, 24], [6, 10, 20], [26, 30, 32]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 22) := by
  intro promised
  obtain ⟨Cp,f,⟨⟨range,used⟩,bad,minimal,onto⟩,bound⟩ := promised original rfl
  change AllCopiesUsed Cp at used
  change BadNAE Cp at bad
  change MinimalNAE Cp at minimal
  change FoldOnto Cp original f at onto
  obtain ⟨rows⟩ := nonempty_parent_rows onto bad
  exact rows.no_small_square checkedSplit used bad minimal bound
