import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18187.Sym
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
private def autChunk0 : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,1,3,2,4,7,6,5],[0,2,1,3,5,4,6,7],[0,2,3,1,5,7,6,4],[0,3,1,2,7,4,6,5],[0,3,2,1,7,5,6,4],[6,4,5,7,1,2,0,3],[6,4,7,5,1,3,0,2],[6,5,4,7,2,1,0,3],[6,5,7,4,2,3,0,1],[6,7,4,5,3,1,0,2],[6,7,5,4,3,2,0,1]]
def aut (i : Nat) : (List Nat) := autChunk0.getD (i%24) []
def positive : List Nat := [17,18,33,36,66,68,72,129,136]
def negative : List Nat := [15,28,42,56,65,134,148,162,240]
def edgeProbes : List (Nat × Nat × Nat) := [(17,1,16),(18,2,16),(33,1,32),(36,4,32),(66,2,64),(68,4,64),(72,8,64),(129,1,128),(136,8,128)]

def collision (a b : Nat) := edgeProbes.any fun (e,u,v) =>
  a.testBit e && b.testBit e && ((!a.testBit u && !b.testBit u) || (!a.testBit v && !b.testBit v))
def pack (b : Nat → Bool) : List (Nat) → Nat
  | [] => 0
  | i :: is => Nat.bit (b i) (pack b is)

theorem packbit (b : Nat → Bool) : ∀ (l : List (Nat)) (j : Nat),
    (pack b l).testBit j = (l.map b).getD j false
  | [], j => by simp [pack]
  | i::is, 0 => by simp [pack]
  | i::is, j+1 => by simp [pack,Nat.testBit_bit_succ,packbit b is j]

theorem packop (d : Bool) (a b : Nat → Bool) (l : List (Nat)) :
    pack (fun i => if d then a i && b i else a i || b i) l =
      if d then pack a l &&& pack b l else pack a l ||| pack b l := by
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.testBit_or,packbit]
    by_cases h : j<l.length
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]
      rfl


def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def obs (rs : List Nat) (v : Nat) := pack (fun i => v.testBit i) rs
def backward (g : Nat) : Nat := [0,1,2,4,3,5,6,7,8,10,9,11].getD g 0
def row (g j : Nat) := (aut g).zipIdx.foldl (fun a (v : Nat × Nat) =>
  if j.testBit v.2 then a ||| (1<<<v.1) else a) 0
def low (g w : Nat) := pack (fun i => w.testBit (row g i)) (List.range 256)
def ren (g w : Nat) := low g w ||| ((w >>> 256) <<< 256)
theorem read_low (g w i : Nat) (h : i<256) : (low g w).testBit i=w.testBit (row g i) := by
  simp [low,packbit,h]
theorem after_low (g w i : Nat) (h : 256 ≤ i) : (low g w).testBit i=false := by
  rw [low,packbit,List.getD_eq_default _ _ (by simpa using h)]
theorem read_ren (g w i : Nat) : (ren g w).testBit i = if i<256 then w.testBit (row g i) else w.testBit i := by
  by_cases hi : i<256
  · simp [ren,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,hi,read_low g w i hi,show ¬ 256 ≤ i by omega]
  · have hh : 256 ≤ i := by omega
    simp [ren,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,hi,hh,after_low g w i hh]
set_option maxRecDepth 8192 in
theorem domain_facts : ∀ (g : Fin 12), backward g.val<12 ∧
    (∀ i : Fin 256, row g.val i.val<256 ∧ row (backward g.val) (row g.val i.val)=i.val ∧
      row g.val (row (backward g.val) i.val)=i.val) := by decide +kernel
theorem left_inverse {g : Nat} (hg : g<12) (w : Nat) : ren (backward g) (ren g w)=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [read_ren]
  by_cases h : i<256
  · have iv := domain_facts ⟨g,hg⟩
    have rev := domain_facts ⟨_,iv.1⟩
    rw [if_pos h,read_ren,if_pos (rev.2 ⟨i,h⟩).1,(iv.2 ⟨i,h⟩).2.2]
  · rw [if_neg h,read_ren,if_neg h]
theorem inj {g : Nat} (hg : g<12) : Function.Injective (ren g) := by
  intro a b e
  simpa only [left_inverse hg] using congrArg (ren (backward g)) e
theorem hom (g : Nat) (d : Bool) (a b : Nat) : ren g (conj d a b)=conj d (ren g a) (ren g b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> by_cases hi : i<256 <;>
    simp only [conj,Bool.false_eq_true,if_false,if_true,Nat.testBit_and,Nat.testBit_or,read_ren,hi] <;> rfl
def orientEdge (g : Nat) (s t : Nat × Nat × Nat) : Bool :=
  (row g t.1==s.1) && ((row g t.2.1==s.2.1 && row g t.2.2==s.2.2) ||
  (row g t.2.1==s.2.2 && row g t.2.2==s.2.1))
set_option maxRecDepth 4096 in
theorem edgeImages : ∀ g : Fin 12, edgeProbes.all (fun s => edgeProbes.any (orientEdge g.val s)) = true := by decide +kernel
theorem edgeRange : ∀ x∈edgeProbes, x.1<256 ∧ x.2.1<256 ∧ x.2.2<256 := by decide
theorem event_image {g : Nat} (hg : g<12) {a b : Nat} (h : collision a b=true) :
    collision (ren g a) (ren g b)=true := by
  obtain ⟨⟨e,u,v⟩,em,ea⟩ := List.any_eq_true.mp h
  obtain ⟨⟨f,x,y⟩,fm,me⟩ := List.any_eq_true.mp (List.all_eq_true.mp (edgeImages ⟨g,hg⟩) _ em)
  obtain ⟨f0,x0,y0⟩ := edgeRange _ fm
  apply List.any_eq_true.mpr
  refine ⟨(f,x,y),fm,?_⟩
  simp only [Prod.mk.injEq,orientEdge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at me
  obtain ⟨fe,side⟩ := me
  change ((ren g a).testBit f && (ren g b).testBit f && ((!(ren g a).testBit x && !(ren g b).testBit x) ||
    (!(ren g a).testBit y && !(ren g b).testBit y)))=true
  simp only [read_ren,if_pos f0,if_pos x0,if_pos y0,fe]
  rcases side with ⟨xx,yy⟩|⟨xx,yy⟩
  · simpa only [xx,yy] using ea
  · simp only [xx,yy,Bool.or_comm] at *
    exact ea
theorem event_eq {g : Nat} (hg : g<12) (a b : Nat) :
    collision (ren g a) (ren g b)=collision a b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have v := event_image (domain_facts ⟨g,hg⟩).1 h
    simpa only [left_inverse hg] using v
  · exact event_image hg
set_option maxRecDepth 8192 in
theorem input_output : ∀ g : Fin 12, ren g.val goal=goal ∧
    (((aut g.val).map (fun j => raws.getD j 0)).map (ren g.val))=raws := by decide +kernel
end PEqualNP.Outside.L_meta_18187.Sym
