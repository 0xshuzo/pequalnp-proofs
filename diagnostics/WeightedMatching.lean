import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.Weighted
open scoped BigOperators
def edges : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def perms : Array (Array Nat) := #[#[7,6,19,0,4,5,2,12,8,14,17,10,11,9,13,1,15,16,18,3],#[7,6,19,2,4,12,5,3,13,9,10,11,8,0,14,15,16,1,17,18],#[0,6,7,2,3,12,11,14,8,9,17,10,19,18,13,15,16,1,4,5],#[7,18,1,8,11,5,6,3,4,9,15,10,17,13,14,0,12,16,2,19],#[17,1,2,10,9,4,5,7,13,16,6,11,8,0,19,15,12,3,14,18],#[0,8,19,3,9,10,2,12,7,16,6,11,17,18,14,1,15,13,4,5],#[7,6,9,8,3,10,11,12,4,14,17,16,19,18,13,0,15,1,2,5],#[17,6,1,2,9,5,11,3,7,14,10,16,8,0,19,15,12,13,4,18],#[17,8,19,0,4,5,6,7,13,16,10,18,12,9,14,11,15,1,2,3],#[17,8,2,10,3,4,6,12,15,5,9,7,11,13,14,0,16,1,18,19],#[0,6,1,8,3,12,13,7,4,5,10,16,11,9,14,15,2,17,18,19],#[17,18,1,0,9,10,11,6,7,5,15,16,8,12,13,14,2,3,4,19],#[0,18,1,8,9,10,2,7,13,5,6,16,11,12,19,14,15,17,4,3],#[5,8,7,10,11,1,2,12,4,9,6,16,17,18,19,0,15,13,14,3],#[17,8,9,0,11,5,2,7,4,14,6,10,12,13,19,1,15,16,18,3],#[0,6,2,8,3,4,5,12,7,14,10,18,11,9,13,1,15,16,17,19],#[5,1,2,0,4,12,13,6,8,9,10,7,17,18,19,11,16,3,14,15],#[7,8,2,10,4,12,5,3,15,14,6,11,19,9,13,0,16,1,17,18],#[17,18,2,10,4,1,11,3,7,8,6,16,12,9,19,0,15,13,14,5],#[0,1,7,3,4,12,11,6,15,5,9,18,8,13,10,14,16,17,2,19],#[5,6,2,3,11,1,13,7,4,9,10,18,8,0,19,14,12,16,17,15],#[0,1,9,8,3,4,2,12,7,5,6,16,19,13,10,11,15,17,14,18],#[0,8,1,2,4,5,6,12,7,9,10,16,11,18,19,14,15,13,17,3],#[17,6,1,10,3,4,5,7,13,9,15,11,8,0,19,14,12,16,2,18],#[5,8,7,0,4,1,11,3,13,9,6,10,17,12,19,14,2,16,18,15],#[5,8,19,3,11,4,13,6,7,14,17,18,12,9,10,0,16,1,2,15],#[5,6,19,8,9,4,2,3,7,16,10,11,12,0,14,1,15,13,17,18],#[17,1,2,3,9,10,6,14,7,8,15,11,12,18,19,0,16,13,4,5],#[17,18,9,2,11,5,13,3,7,16,6,10,8,12,14,0,15,1,4,19],#[0,1,2,8,3,12,13,6,7,5,9,10,11,18,19,14,16,17,4,15],#[17,1,9,8,3,5,6,7,4,14,15,11,19,12,10,0,16,13,2,18],#[0,1,7,8,9,10,2,3,4,5,6,16,11,13,19,15,12,17,14,18],#[0,6,9,8,4,1,11,3,15,5,17,7,19,13,10,14,12,16,2,18],#[7,1,2,0,9,4,5,3,8,14,6,18,19,12,10,11,16,13,17,15],#[0,8,7,2,9,1,5,14,13,16,6,18,19,12,10,11,15,17,4,3],#[7,1,9,8,4,10,2,6,13,5,17,11,19,0,14,15,12,16,18,3],#[0,6,19,3,11,12,5,7,15,16,17,10,8,9,14,1,2,13,4,18],#[5,8,9,10,11,1,2,14,13,16,6,7,17,18,19,0,12,3,4,15],#[0,18,1,10,11,12,5,3,8,14,6,7,17,9,13,15,2,16,4,19],#[5,6,19,0,9,4,2,14,7,8,15,16,11,18,10,1,12,13,17,3],#[17,8,2,10,3,5,11,12,7,9,6,18,19,0,14,1,16,13,4,15],#[17,18,19,10,9,1,5,7,4,8,6,16,11,12,13,0,2,3,14,15]]
def inv : Array (Array Nat) := #[#[3,15,6,19,4,5,1,0,8,13,11,12,7,14,9,16,17,10,18,2],#[13,17,3,7,4,6,1,0,12,9,10,11,5,8,14,15,16,18,19,2],#[0,17,3,4,18,19,1,2,8,9,11,6,5,14,7,15,16,10,13,12],#[15,2,18,7,8,5,6,0,3,9,11,4,16,13,14,10,17,12,1,19],#[13,1,2,17,5,6,10,7,12,4,3,11,16,8,18,15,9,0,19,14],#[0,15,6,3,18,19,10,8,1,4,5,11,7,17,14,16,9,12,13,2],#[15,17,18,4,8,19,1,0,3,2,5,6,7,14,9,16,11,10,13,12],#[13,2,3,7,18,5,1,8,12,4,10,6,16,17,9,15,11,0,19,14],#[3,17,18,19,4,5,6,7,1,13,10,15,12,8,14,16,9,0,11,2],#[15,17,2,4,5,9,6,11,1,10,3,12,7,13,14,8,16,0,18,19],#[0,2,16,4,8,9,1,7,3,13,10,12,5,6,14,15,11,17,18,19],#[3,2,16,17,18,9,7,8,12,4,5,6,13,14,15,10,11,0,1,19],#[0,2,6,19,18,9,10,7,3,4,5,12,13,8,15,16,11,17,1,14],#[15,5,6,19,8,0,10,2,1,9,3,4,7,17,18,16,11,12,13,14],#[3,15,6,19,8,5,10,7,1,2,11,4,12,13,9,16,17,0,18,14],#[0,15,2,4,5,6,1,8,3,13,10,12,7,14,9,16,17,18,11,19],#[3,1,2,17,4,0,7,11,8,9,10,15,5,6,18,19,16,12,13,14],#[15,17,2,7,4,6,10,0,1,13,3,11,5,14,9,8,16,18,19,12],#[15,5,2,7,4,19,10,8,9,13,3,6,12,17,18,16,11,0,1,14],#[0,1,18,3,4,9,7,2,12,10,14,6,5,13,15,8,16,17,11,19],#[13,5,2,3,8,0,1,7,12,9,10,4,16,6,15,19,17,18,11,14],#[0,1,6,4,5,9,10,8,3,2,14,15,7,13,18,16,11,17,19,12],#[0,2,3,19,4,5,6,8,1,9,10,12,7,17,15,16,11,18,13,14],#[13,2,18,4,5,6,1,7,12,9,3,11,16,8,15,10,17,0,19,14],#[3,5,16,7,4,0,10,2,1,9,11,6,13,8,15,19,17,12,18,14],#[15,17,18,3,5,0,7,8,1,13,14,4,12,6,9,19,16,10,11,2],#[13,15,6,7,5,0,1,8,3,4,10,11,12,17,14,16,9,18,19,2],#[15,1,2,3,18,19,6,8,9,4,5,11,12,17,7,10,16,0,13,14],#[15,17,3,7,18,5,10,8,12,2,11,4,13,6,14,16,9,0,1,19],#[0,1,2,4,18,9,7,8,3,10,11,12,5,6,15,19,16,17,13,14],#[15,1,18,4,8,5,6,7,3,2,14,11,13,17,9,10,16,0,19,12],#[0,1,6,7,8,9,10,2,3,4,5,12,16,13,18,15,11,17,19,14],#[0,5,18,7,4,9,1,11,3,2,14,6,16,13,15,8,17,10,19,12],#[3,1,2,7,5,6,10,0,8,4,14,15,13,17,9,19,16,18,11,12],#[0,5,3,19,18,6,10,2,1,4,14,15,13,8,7,16,9,17,11,12],#[13,1,6,19,4,9,7,0,3,2,5,11,16,8,14,15,17,10,18,12],#[0,15,16,3,18,6,1,7,12,13,11,4,5,17,14,8,9,10,19,2],#[15,5,6,17,18,0,10,11,1,2,3,4,16,8,7,19,9,12,13,14],#[0,2,16,7,18,6,10,11,8,13,3,4,5,14,9,15,17,12,1,19],#[3,15,6,19,5,0,1,8,9,4,14,12,16,17,7,10,11,18,13,2],#[13,15,2,4,18,5,10,8,1,9,3,6,7,17,14,19,16,0,11,12],#[15,5,16,17,8,6,10,7,9,4,3,12,13,14,18,19,11,0,1,2]]
def weights : Array Nat := #[11,2,10,27,5,7,6,11,18,11,5,15,2,7,5,6,10,5,2,17,5,8,5,7,16,11,5,9,1,8,12,4,10,9,5,13,14,12,8,15,6,6]

def edge (r c : Nat) := (edges[r]!).testBit c
def pick (k r : Nat) := (perms[k]!)[r]!
def rev (k c : Nat) := (inv[k]!)[c]!
def individual (k r c : Nat) := edge (rev k c) (pick k r)
def proper (k : Nat) := (List.range 20).all fun r =>
  let c := pick k r
  c < 20 && rev k c == r && edge r c && pick k (rev k r) == r
def cost (flag : Nat → Bool) : Nat :=
  (List.range 42).foldl (fun a k => a + (if flag k then weights[k]! else 0)) 0
def cell (u : Nat) : Bool :=
  let r := u/20
  let c := u%20
  decide (cost (fun k => pick k r == c) ≤ 110) &&
    (edge r c || decide (cost (fun k => individual k r c) ≤ 130))
def blockCells (b : Nat) := (List.range 4).all fun x => cell (4*b+x)
theorem allWeight : cost (fun _ => true) = 371 := by decide
theorem matching_0 : proper 0=true := by decide
theorem matching_1 : proper 1=true := by decide
theorem matching_2 : proper 2=true := by decide
theorem matching_3 : proper 3=true := by decide
theorem matching_4 : proper 4=true := by decide
theorem matching_5 : proper 5=true := by decide
theorem matching_6 : proper 6=true := by decide
theorem matching_7 : proper 7=true := by decide
theorem matching_8 : proper 8=true := by decide
theorem matching_9 : proper 9=true := by decide
theorem matching_10 : proper 10=true := by decide
theorem matching_11 : proper 11=true := by decide
theorem matching_12 : proper 12=true := by decide
theorem matching_13 : proper 13=true := by decide
theorem matching_14 : proper 14=true := by decide
theorem matching_15 : proper 15=true := by decide
theorem matching_16 : proper 16=true := by decide
theorem matching_17 : proper 17=true := by decide
theorem matching_18 : proper 18=true := by decide
theorem matching_19 : proper 19=true := by decide
theorem matching_20 : proper 20=true := by decide
theorem matching_21 : proper 21=true := by decide
theorem matching_22 : proper 22=true := by decide
theorem matching_23 : proper 23=true := by decide
theorem matching_24 : proper 24=true := by decide
theorem matching_25 : proper 25=true := by decide
theorem matching_26 : proper 26=true := by decide
theorem matching_27 : proper 27=true := by decide
theorem matching_28 : proper 28=true := by decide
theorem matching_29 : proper 29=true := by decide
theorem matching_30 : proper 30=true := by decide
theorem matching_31 : proper 31=true := by decide
theorem matching_32 : proper 32=true := by decide
theorem matching_33 : proper 33=true := by decide
theorem matching_34 : proper 34=true := by decide
theorem matching_35 : proper 35=true := by decide
theorem matching_36 : proper 36=true := by decide
theorem matching_37 : proper 37=true := by decide
theorem matching_38 : proper 38=true := by decide
theorem matching_39 : proper 39=true := by decide
theorem matching_40 : proper 40=true := by decide
theorem matching_41 : proper 41=true := by decide
theorem cells_0 : blockCells 0=true := by decide
theorem cells_1 : blockCells 1=true := by decide
theorem cells_2 : blockCells 2=true := by decide
theorem cells_3 : blockCells 3=true := by decide
theorem cells_4 : blockCells 4=true := by decide
theorem cells_5 : blockCells 5=true := by decide
theorem cells_6 : blockCells 6=true := by decide
theorem cells_7 : blockCells 7=true := by decide
theorem cells_8 : blockCells 8=true := by decide
theorem cells_9 : blockCells 9=true := by decide
theorem cells_10 : blockCells 10=true := by decide
theorem cells_11 : blockCells 11=true := by decide
theorem cells_12 : blockCells 12=true := by decide
theorem cells_13 : blockCells 13=true := by decide
theorem cells_14 : blockCells 14=true := by decide
theorem cells_15 : blockCells 15=true := by decide
theorem cells_16 : blockCells 16=true := by decide
theorem cells_17 : blockCells 17=true := by decide
theorem cells_18 : blockCells 18=true := by decide
theorem cells_19 : blockCells 19=true := by decide
theorem cells_20 : blockCells 20=true := by decide
theorem cells_21 : blockCells 21=true := by decide
theorem cells_22 : blockCells 22=true := by decide
theorem cells_23 : blockCells 23=true := by decide
theorem cells_24 : blockCells 24=true := by decide
theorem cells_25 : blockCells 25=true := by decide
theorem cells_26 : blockCells 26=true := by decide
theorem cells_27 : blockCells 27=true := by decide
theorem cells_28 : blockCells 28=true := by decide
theorem cells_29 : blockCells 29=true := by decide
theorem cells_30 : blockCells 30=true := by decide
theorem cells_31 : blockCells 31=true := by decide
theorem cells_32 : blockCells 32=true := by decide
theorem cells_33 : blockCells 33=true := by decide
theorem cells_34 : blockCells 34=true := by decide
theorem cells_35 : blockCells 35=true := by decide
theorem cells_36 : blockCells 36=true := by decide
theorem cells_37 : blockCells 37=true := by decide
theorem cells_38 : blockCells 38=true := by decide
theorem cells_39 : blockCells 39=true := by decide
theorem cells_40 : blockCells 40=true := by decide
theorem cells_41 : blockCells 41=true := by decide
theorem cells_42 : blockCells 42=true := by decide
theorem cells_43 : blockCells 43=true := by decide
theorem cells_44 : blockCells 44=true := by decide
theorem cells_45 : blockCells 45=true := by decide
theorem cells_46 : blockCells 46=true := by decide
theorem cells_47 : blockCells 47=true := by decide
theorem cells_48 : blockCells 48=true := by decide
theorem cells_49 : blockCells 49=true := by decide
theorem cells_50 : blockCells 50=true := by decide
theorem cells_51 : blockCells 51=true := by decide
theorem cells_52 : blockCells 52=true := by decide
theorem cells_53 : blockCells 53=true := by decide
theorem cells_54 : blockCells 54=true := by decide
theorem cells_55 : blockCells 55=true := by decide
theorem cells_56 : blockCells 56=true := by decide
theorem cells_57 : blockCells 57=true := by decide
theorem cells_58 : blockCells 58=true := by decide
theorem cells_59 : blockCells 59=true := by decide
theorem cells_60 : blockCells 60=true := by decide
theorem cells_61 : blockCells 61=true := by decide
theorem cells_62 : blockCells 62=true := by decide
theorem cells_63 : blockCells 63=true := by decide
theorem cells_64 : blockCells 64=true := by decide
theorem cells_65 : blockCells 65=true := by decide
theorem cells_66 : blockCells 66=true := by decide
theorem cells_67 : blockCells 67=true := by decide
theorem cells_68 : blockCells 68=true := by decide
theorem cells_69 : blockCells 69=true := by decide
theorem cells_70 : blockCells 70=true := by decide
theorem cells_71 : blockCells 71=true := by decide
theorem cells_72 : blockCells 72=true := by decide
theorem cells_73 : blockCells 73=true := by decide
theorem cells_74 : blockCells 74=true := by decide
theorem cells_75 : blockCells 75=true := by decide
theorem cells_76 : blockCells 76=true := by decide
theorem cells_77 : blockCells 77=true := by decide
theorem cells_78 : blockCells 78=true := by decide
theorem cells_79 : blockCells 79=true := by decide
theorem cells_80 : blockCells 80=true := by decide
theorem cells_81 : blockCells 81=true := by decide
theorem cells_82 : blockCells 82=true := by decide
theorem cells_83 : blockCells 83=true := by decide
theorem cells_84 : blockCells 84=true := by decide
theorem cells_85 : blockCells 85=true := by decide
theorem cells_86 : blockCells 86=true := by decide
theorem cells_87 : blockCells 87=true := by decide
theorem cells_88 : blockCells 88=true := by decide
theorem cells_89 : blockCells 89=true := by decide
theorem cells_90 : blockCells 90=true := by decide
theorem cells_91 : blockCells 91=true := by decide
theorem cells_92 : blockCells 92=true := by decide
theorem cells_93 : blockCells 93=true := by decide
theorem cells_94 : blockCells 94=true := by decide
theorem cells_95 : blockCells 95=true := by decide
theorem cells_96 : blockCells 96=true := by decide
theorem cells_97 : blockCells 97=true := by decide
theorem cells_98 : blockCells 98=true := by decide
theorem cells_99 : blockCells 99=true := by decide
def Separated {R C : Type} (A : R → C → Prop) (P : R → C) : Prop :=
  ∀ ⦃r s⦄, r ≠ s → A r (P s) → A s (P r) → False

theorem pair_safe {R C : Type} (A D F : R → C → Prop) (P : R → C)
    (one : Separated (fun r c => A r c ∨ D r c) P)
    (two : Separated (fun r c => A r c ∨ F r c) P)
    (cross : ∀ ⦃r s⦄, r ≠ s → D r (P s) → F s (P r) → False) :
    Separated (fun r c => A r c ∨ D r c ∨ F r c) P := by
  intro r s rs h g
  rcases h with a | d | f
  · rcases g with b | e | g
    · exact one rs (Or.inl a) (Or.inl b)
    · exact one rs (Or.inl a) (Or.inr e)
    · exact two rs (Or.inl a) (Or.inr g)
  · rcases g with b | e | g
    · exact one rs (Or.inr d) (Or.inl b)
    · exact one rs (Or.inr d) (Or.inr e)
    · exact cross rs d g
  · rcases g with b | e | g
    · exact two rs (Or.inr f) (Or.inl b)
    · exact cross (Ne.symm rs) e f
    · exact two rs (Or.inr f) (Or.inr g)



/-- When the two off-diagonal cells of a matching rectangle are precisely the
two additions d and e, the matching necessarily uses (d.1,e.2). -/
theorem cross_cell {R C : Type} (P : R → C) {r s : R} {d e : R × C}
    (first : (r,P s)=d) (second : (s,P r)=e) : P d.1=e.2 := by
  have hr : r=d.1 := congrArg Prod.fst first
  have hc : P r=e.2 := congrArg Prod.snd second
  exact hr ▸ hc

/-- Once a matching is separated in the original board, a single new cell
can only cause a collision through its inverse column and matched row. -/
theorem single_add {R C : Type} (A : R → C → Prop) (P : R → C)
    (base : Separated A P) (inj : Function.Injective P) (d : R × C) (u : R)
    (invEq : P u = d.2) (safe : ¬ A u (P d.1)) :
    Separated (fun r c => A r c ∨ (r,c)=d) P := by
  intro r s rs left right
  have side {i j : R} (h : (i,P j)=d) (a : A j (P i)) : False := by
    have eqI : i=d.1 := congrArg Prod.fst h
    have eqJ : j=u := inj ((congrArg Prod.snd h).trans invEq.symm)
    exact safe (by simpa [eqI,eqJ] using a)
  rcases left with a | h
  · rcases right with b | g
    · exact base rs a b
    · exact side g a
  · rcases right with b | g
    · exact side h b
    · exact rs ((congrArg Prod.fst h).trans (congrArg Prod.fst g).symm)

theorem choose_matching {K : Type} [Fintype K] (w : K → Nat)
    (a b c : K → Bool) (total : (∑ k, w k) = 371)
    (left : (∑ k, if a k then w k else 0) ≤ 130)
    (right : (∑ k, if b k then w k else 0) ≤ 130)
    (one : (∑ k, if c k then w k else 0) ≤ 110) :
    ∃ k, a k=false ∧ b k=false ∧ c k=false := by
  classical
  by_contra none_
  have pt (k : K) : w k ≤ (if a k then w k else 0) +
      (if b k then w k else 0) + (if c k then w k else 0) := by
    have ng : ¬(a k=false ∧ b k=false ∧ c k=false) := fun h => none_ ⟨k,h⟩
    cases ha : a k <;> cases hb : b k <;> cases hc : c k <;> simp_all <;> omega
  have sumle := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => pt k)
  simp only [Finset.sum_add_distrib] at sumle
  omega

/-- The individual guards exclude rectangles using only one added edge. The
single crossed cell excludes the remaining rectangle using both additions. -/
theorem combine {R C : Type} (A : R → C → Prop) (P : R → C) (d e : R × C)
    (first : Separated (fun r c => A r c ∨ (r,c)=d) P)
    (second : Separated (fun r c => A r c ∨ (r,c)=e) P)
    (avoid : P d.1 ≠ e.2) :
    Separated (fun r c => A r c ∨ (r,c)=d ∨ (r,c)=e) P := by
  exact pair_safe A (fun r c => (r,c)=d) (fun r c => (r,c)=e) P first second
    (fun _ hd he => avoid (cross_cell P hd he))

end PEqualNP.Outside.L_meta_9838.Weighted
