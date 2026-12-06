import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_lib_26134_aux

abbrev Formula := List (List Nat)
abbrev Assign := Nat → Bool

def naive (F : Formula) (A : Assign) (c : Nat) : Prop :=
  ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def evalLit (A : Assign) (l : Nat) : Bool := A (l/2) != (l%2 == 1)

def sat (F : Formula) (A : Assign) (c : Nat) : Bool :=
  let C := F.getD c []
  C.any (evalLit A) && C.any (fun l => !(evalLit A l))

theorem satIff (F : Formula) (A : Assign) (c : Nat) :
    sat F A c = true ↔ naive F A c := by
  unfold sat naive
  simp only [Bool.and_eq_true,List.any_eq_true,Bool.not_eq_true',List.mem_iff_getElem]
  constructor
  · rintro ⟨⟨_,⟨p,hp,rfl⟩,yes⟩,⟨_,⟨q,hq,rfl⟩,no⟩⟩
    refine ⟨p,hp,q,hq,?_⟩
    change evalLit A ((F.getD c []).getD p 0) ≠ evalLit A ((F.getD c []).getD q 0)
    rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq,yes,no]
    decide
  · rintro ⟨p,hp,q,hq,e⟩
    have hp' : evalLit A (F.getD c [])[p] = (A ((F.getD c []).getD p 0 / 2) !=
        ((F.getD c []).getD p 0 % 2 == 1)) := by rw [List.getD_eq_getElem _ _ hp]; rfl
    have hq' : evalLit A (F.getD c [])[q] = (A ((F.getD c []).getD q 0 / 2) !=
        ((F.getD c []).getD q 0 % 2 == 1)) := by rw [List.getD_eq_getElem _ _ hq]; rfl
    rw [←hp',←hq'] at e
    cases a : evalLit A (F.getD c [])[p] <;> cases b : evalLit A (F.getD c [])[q]
    · exact (e (a.trans b.symm)).elim
    · exact ⟨⟨_,⟨q,hq,rfl⟩,b⟩,⟨_,⟨p,hp,rfl⟩,a⟩⟩
    · exact ⟨⟨_,⟨p,hp,rfl⟩,a⟩,⟨_,⟨q,hq,rfl⟩,b⟩⟩
    · exact (e (a.trans b.symm)).elim

def vars (F : Formula) (S : Finset Nat) : Finset Nat :=
  S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image
    (fun p => (F.getD c []).getD p 0 / 2))

def squareBad (F : Formula) : Prop :=
  ∃ X : Finset Nat, X ⊆ Finset.range F.length ∧
    (¬ ∃ A : Assign, ∀ c ∈ X, naive F A c) ∧
    ∀ Y : Finset Nat, Y ⊆ X → Y.card ≤ (vars F Y).card

def mergeCode (u v s l : Nat) : Nat :=
  if l/2 = v then 2*u+(l%2+s)%2 else l

def merge (u v s : Nat) (F : Formula) : Formula := F.map (List.map (mergeCode u v s))

def packed (X : Finset Nat) : Nat := ∑ j ∈ X, 2^j
def unpack (count mask : Nat) : Finset Nat := (Finset.range count).filter (fun j => mask.testBit j = true)

def certified (F : Formula) (X : Finset Nat) (entry : Nat) : Bool :=
  if entry < 64 then decide (∀ c ∈ X, sat F entry.testBit c = true)
  else
    let S := unpack F.length (entry-64)
    decide (S ⊆ X ∧ (vars F S).card < S.card)

theorem noSquareOfCert (F : Formula) (data : List Nat)
    (h : ∀ X ∈ (Finset.range F.length).powerset, certified F X (data.getD (packed X) 0) = true) :
    ¬ squareBad F := by
  rintro ⟨X,sub,bad,small⟩
  have check := h X (Finset.mem_powerset.mpr sub)
  let b := data.getD (packed X) 0
  change certified F X b = true at check
  by_cases inRange : b < 64
  · simp only [certified,ite_eq_left inRange,decide_eq_true_eq] at check
    exact bad ⟨b.testBit,fun c mc => (satIff F b.testBit c).mp (check c mc)⟩
  · simp only [certified,ite_eq_right inRange,decide_eq_true_eq] at check
    exact (not_le_of_gt check.2) (small _ check.1)

def bounded (n : Nat) (F : Formula) : Prop :=
  ∀ c < F.length, ∀ p < (F.getD c []).length, (F.getD c []).getD p 0 / 2 < n

def minimal (F : Formula) : Prop :=
  ∀ c < F.length, ∃ A : Assign, ∀ d, d < F.length → d ≠ c → naive F A d

theorem clauseMerge (F : Formula) (u v s c : Nat) :
    (merge u v s F).getD c [] = (F.getD c []).map (mergeCode u v s) := by
  unfold merge
  exact List.getD_map (l := F) (d := []) (n := c) (List.map (mergeCode u v s))

theorem codeMerge (F : Formula) (u v s c p : Nat) (hp : p < (F.getD c []).length) :
    ((merge u v s F).getD c []).getD p 0 = mergeCode u v s ((F.getD c []).getD p 0) := by
  rw [clauseMerge, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    List.getD_eq_getElem _ _ hp]

theorem codeVar (u v s l : Nat) :
    mergeCode u v s l / 2 = if l/2 = v then u else l/2 := by
  unfold mergeCode
  split_ifs <;> omega

theorem mergedLength (F : Formula) (u v s : Nat) : (merge u v s F).length = F.length := by
  simp [merge]

theorem unchanged {F : Formula} {n u v s : Nat} (bound : bounded n F) (outside : n ≤ v) :
    merge u v s F = F := by
  unfold merge
  conv_rhs => rw [←List.map_id F]
  apply List.map_congr_left
  intro C mem
  obtain ⟨c,hc,rfl⟩ := List.mem_iff_getElem.mp mem
  change (F[c]).map (mergeCode u v s) = F[c]
  rw [←List.getD_eq_getElem _ [] hc]
  generalize eC : F.getD c [] = C
  conv_rhs => rw [←List.map_id C]
  apply List.map_congr_left
  intro l tracked
  obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp tracked
  have p' : p < (F.getD c []).length := eC.symm ▸ hp
  have small := bound c hc p p'
  rw [eC,List.getD_eq_getElem _ _ hp] at small
  change mergeCode u v s C[p] = C[p]
  unfold mergeCode
  rw [ite_eq_right (by omega)]

theorem satCongr {F : Formula} {n c : Nat} {A B : Assign}
    (bound : bounded n F) (hc : c < F.length) (same : ∀ i < n, A i = B i) :
    sat F A c = sat F B c := by
  have vals (l : Nat) (mem : l ∈ F.getD c []) : evalLit A l = evalLit B l := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have small := bound c hc j hj
    rw [List.getD_eq_getElem _ _ hj] at small
    unfold evalLit
    rw [same _ small]
  have anyEq (f g : Nat → Bool) (pair : ∀ l ∈ F.getD c [], f l = g l) :
      (F.getD c []).any f = (F.getD c []).any g := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    exact ⟨fun ⟨l,h,x⟩ => ⟨l,h,(pair l h).symm.trans x⟩,
      fun ⟨l,h,x⟩ => ⟨l,h,(pair l h).trans x⟩⟩
  change ((F.getD c []).any (evalLit A) && (F.getD c []).any (fun l => !(evalLit A l))) =
    ((F.getD c []).any (evalLit B) && (F.getD c []).any (fun l => !(evalLit B l)))
  rw [anyEq _ _ vals,anyEq _ _ (fun l loc => congrArg Bool.not (vals l loc))]

theorem freshSat {F : Formula} {u v n c : Nat} (bound : bounded n F) (outside : n ≤ u)
    (hc : c < F.length) {A : Assign} (ok : naive F A c) :
    naive (merge u v 0 F) (fun i => if i = u then A v else A i) c := by
  obtain ⟨p,hp,q,hq,e⟩ := ok
  have h (j : Nat) (jlt : j < (F.getD c []).length) :
      evalLit (fun i => if i = u then A v else A i) (((merge u v 0 F).getD c []).getD j 0) =
        evalLit A ((F.getD c []).getD j 0) := by
    rw [codeMerge F u v 0 c j jlt]
    let l := (F.getD c []).getD j 0
    change evalLit _ (mergeCode u v 0 l) = evalLit A l
    have small : l/2 < n := bound c hc j jlt
    by_cases hv : l/2 = v
    · have par : (mergeCode u v 0 l) % 2 = l % 2 := by
        simp [mergeCode,hv]
      simp [evalLit,codeVar,hv,par]
    · have nu : l/2 ≠ u := by omega
      simp [evalLit,mergeCode,hv,nu]
  refine ⟨p,by rw [clauseMerge,List.length_map]; exact hp,q,by rw [clauseMerge,List.length_map]; exact hq,?_⟩
  change evalLit (fun i => if i = u then A v else A i) (((merge u v 0 F).getD c []).getD p 0) ≠
    evalLit (fun i => if i = u then A v else A i) (((merge u v 0 F).getD c []).getD q 0)
  rw [h p hp,h q hq]
  exact e

theorem mergedVarCard {F : Formula} {u v s n : Nat} (bound : bounded n F)
    (X : Finset Nat) (sub : X ⊆ Finset.range (merge u v s F).length) :
    (vars (merge u v s F) X).card ≤ n := by
  let rename (i : Nat) := if i = v then u else i
  have inc : vars (merge u v s F) X ⊆ (Finset.range n).image rename := by
    intro t mt
    obtain ⟨c,hc,info⟩ := Finset.mem_biUnion.mp mt
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp info
    have cp : c < F.length := by simpa [mergedLength] using Finset.mem_range.mp (sub hc)
    have pp := Finset.mem_range.mp hp
    rw [clauseMerge,List.length_map] at pp
    refine Finset.mem_image.mpr ⟨(F.getD c []).getD p 0 / 2,Finset.mem_range.mpr (bound c cp p pp),?_⟩
    rw [codeMerge F u v s c p pp,codeVar] at e
    exact e
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp))

theorem freshNoSquare {F : Formula} {u v n : Nat} (bound : bounded n F)
    (minl : minimal F) (outside : n ≤ u) (len : F.length = n+1) :
    ¬ squareBad (merge u v 0 F) := by
  rintro ⟨X,sub,bad,small⟩
  have upper := (small X (fun _ h => h)).trans (mergedVarCard bound X sub)
  have proper : X ⊂ Finset.range F.length := by
    have sub' : X ⊆ Finset.range F.length := by simpa [mergedLength] using sub
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub',fun e => ?_⟩
    rw [e,Finset.card_range,len] at upper
    omega
  obtain ⟨c,mc,nc⟩ := Finset.exists_of_ssubset proper
  obtain ⟨A,hA⟩ := minl c (Finset.mem_range.mp mc)
  refine bad ⟨fun i => if i = u then A v else A i,fun d md => ?_⟩
  have dd : d < F.length := by simpa [mergedLength] using Finset.mem_range.mp (sub md)
  exact freshSat bound outside dd (hA d dd (fun e => nc (e ▸ md)))

def sample : Formula := [[0, 2, 4], [2, 5, 7, 9], [0, 3, 9, 10], [2, 6, 10], [4, 9, 11], [0, 5, 6, 11], [0, 7, 8]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair01 : ¬ squareBad (merge 0 1 1 sample) :=
  noSquareOfCert _ [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 16, 16, 0, 0, 190, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair02 : ¬ squareBad (merge 0 2 1 sample) :=
  noSquareOfCert _ [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9, 9, 3, 3, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 18, 18, 3, 3, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9, 9, 3, 3, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 18, 18, 3, 3, 190, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair03 : ¬ squareBad (merge 0 3 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 5, 5, 2, 2, 5, 5, 0, 2, 0, 18, 0, 2, 0, 20, 2, 2, 18, 18, 2, 2, 23, 127, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 5, 5, 2, 2, 5, 5, 0, 2, 0, 18, 0, 2, 0, 20, 2, 2, 18, 18, 2, 2, 23, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair04 : ¬ squareBad (merge 0 4 1 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 7, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 7, 13, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 8, 127, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 7, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 7, 13, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 8, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair05 : ¬ squareBad (merge 0 5 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 2, 0, 4, 1, 1, 1, 1, 2, 2, 6, 6, 0, 1, 0, 1, 0, 2, 0, 10, 1, 1, 1, 1, 2, 2, 7, 10, 0, 1, 0, 1, 0, 2, 0, 4, 1, 1, 1, 1, 2, 2, 6, 6, 0, 1, 0, 1, 0, 2, 0, 10, 1, 1, 1, 1, 2, 2, 7, 10, 0, 1, 0, 1, 0, 2, 0, 4, 1, 1, 1, 1, 2, 2, 6, 6, 0, 1, 0, 1, 0, 2, 0, 11, 1, 1, 1, 1, 2, 2, 7, 159, 0, 1, 0, 1, 0, 2, 0, 4, 1, 1, 1, 1, 2, 2, 6, 6, 0, 1, 0, 1, 0, 2, 0, 11, 1, 1, 1, 1, 2, 2, 7, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair10 : ¬ squareBad (merge 1 0 1 sample) :=
  noSquareOfCert _ [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 10, 10, 2, 2, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 18, 18, 2, 2, 190, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair12 : ¬ squareBad (merge 1 2 1 sample) :=
  noSquareOfCert _ [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 2, 2, 10, 10, 2, 2, 10, 10, 2, 2, 10, 10, 2, 2, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 2, 2, 10, 10, 2, 2, 10, 10, 2, 2, 10, 10, 2, 2, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 9, 9, 2, 2, 9, 9, 2, 2, 11, 11, 2, 2, 11, 11, 2, 2, 11, 11, 2, 2, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 9, 9, 2, 2, 9, 9, 2, 2, 16, 16, 2, 2, 16, 16, 2, 2, 18, 18, 2, 2, 190, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair13 : ¬ squareBad (merge 1 3 1 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 0, 2, 0, 4, 0, 2, 0, 4, 0, 2, 0, 4, 0, 2, 0, 18, 0, 2, 0, 19, 0, 2, 0, 18, 0, 2, 0, 19, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 5, 5, 2, 2, 5, 5, 2, 2, 5, 5, 2, 2, 5, 5, 2, 2, 16, 18, 2, 2, 16, 183, 2, 2, 16, 18, 2, 2, 16, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair14 : ¬ squareBad (merge 1 4 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 9, 9, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 9, 9, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 13, 13, 13, 13, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 15, 189, 15, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair15 : ¬ squareBad (merge 1 5 1 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 6, 0, 1, 0, 1, 0, 2, 0, 6, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 6, 0, 1, 0, 1, 0, 2, 0, 6, 0, 1, 0, 1, 0, 2, 0, 183, 0, 1, 0, 1, 0, 2, 0, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair20 : ¬ squareBad (merge 2 0 1 sample) :=
  noSquareOfCert _ [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 18, 18, 2, 2, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 22, 22, 2, 2, 190, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair21 : ¬ squareBad (merge 2 1 1 sample) :=
  noSquareOfCert _ [0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 13, 13, 0, 0, 13, 13, 0, 0, 16, 16, 0, 0, 20, 20, 0, 0, 16, 16, 0, 0, 190, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair23 : ¬ squareBad (merge 2 3 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 4, 4, 2, 2, 4, 4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 19, 19, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 4, 4, 2, 2, 4, 4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 19, 19, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 5, 5, 2, 2, 5, 5, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 23, 159, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 5, 5, 2, 2, 5, 5, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 23, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair24 : ¬ squareBad (merge 2 4 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 7, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 7, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 7, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 7, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 15, 175, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 15, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair25 : ¬ squareBad (merge 2 5 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 4, 4, 2, 2, 4, 4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 4, 4, 2, 2, 4, 4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 5, 5, 2, 2, 7, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 5, 5, 2, 2, 7, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 4, 4, 2, 2, 4, 4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 4, 4, 2, 2, 4, 4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 5, 5, 2, 2, 7, 175, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 5, 5, 2, 2, 7, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair30 : ¬ squareBad (merge 3 0 0 sample) :=
  noSquareOfCert _ [0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 8, 0, 2, 0, 8, 2, 2, 8, 8, 2, 2, 8, 8, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 18, 0, 2, 0, 20, 2, 2, 18, 18, 2, 2, 30, 127, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 8, 0, 2, 0, 8, 2, 2, 8, 8, 2, 2, 8, 8, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 18, 0, 2, 0, 20, 2, 2, 18, 18, 2, 2, 30, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair31 : ¬ squareBad (merge 3 1 1 sample) :=
  noSquareOfCert _ [0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 8, 9, 0, 0, 8, 9, 0, 0, 8, 9, 0, 0, 8, 9, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 8, 16, 0, 0, 8, 17, 0, 0, 8, 16, 0, 0, 8, 17, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 16, 16, 0, 0, 24, 183, 0, 0, 16, 16, 0, 0, 24, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair32 : ¬ squareBad (merge 3 2 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 8, 2, 2, 8, 8, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 19, 19, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 8, 2, 2, 8, 8, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 19, 19, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 9, 9, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 27, 159, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 9, 9, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 27, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair34 : ¬ squareBad (merge 3 4 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 9, 2, 2, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 10, 2, 2, 8, 127, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 9, 2, 2, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 10, 2, 2, 8, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair35 : ¬ squareBad (merge 3 5 1 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 13, 0, 1, 0, 1, 0, 2, 0, 13, 0, 1, 0, 1, 0, 2, 0, 183, 0, 1, 0, 1, 0, 2, 0, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair40 : ¬ squareBad (merge 4 0 1 sample) :=
  noSquareOfCert _ [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 8, 2, 2, 6, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 12, 2, 2, 6, 12, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 18, 18, 2, 2, 24, 127, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 8, 2, 2, 6, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 8, 8, 2, 2, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 12, 2, 2, 6, 12, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 18, 18, 2, 2, 24, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair41 : ¬ squareBad (merge 4 1 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 8, 9, 8, 9, 8, 9, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 8, 9, 8, 9, 8, 9, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 8, 12, 8, 12, 8, 12, 8, 12, 0, 1, 0, 1, 0, 1, 0, 1, 8, 16, 8, 16, 8, 17, 8, 17, 0, 1, 0, 1, 0, 1, 0, 1, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 13, 13, 13, 13, 13, 13, 13, 13, 0, 1, 0, 1, 0, 1, 0, 1, 16, 16, 16, 16, 29, 189, 29, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair42 : ¬ squareBad (merge 4 2 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 9, 2, 2, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 9, 2, 2, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 10, 2, 2, 8, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 10, 2, 2, 8, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 9, 9, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 9, 9, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 27, 175, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 27, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair43 : ¬ squareBad (merge 4 3 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 16, 17, 2, 2, 16, 17, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 16, 18, 2, 2, 16, 127, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 16, 17, 2, 2, 16, 17, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 16, 18, 2, 2, 16, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair45 : ¬ squareBad (merge 4 5 1 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 12, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 1, 0, 2, 0, 12, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 4, 0, 1, 0, 1, 0, 2, 0, 11, 0, 1, 0, 1, 0, 2, 0, 175, 0, 1, 0, 1, 0, 2, 0, 11, 0, 1, 0, 1, 0, 2, 0, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair50 : ¬ squareBad (merge 5 0 0 sample) :=
  noSquareOfCert _ [0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 10, 0, 2, 0, 10, 2, 2, 8, 10, 2, 2, 8, 10, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 10, 0, 2, 0, 10, 2, 2, 8, 10, 2, 2, 8, 10, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 18, 0, 2, 0, 20, 2, 2, 18, 18, 2, 2, 24, 159, 0, 2, 0, 4, 0, 2, 0, 4, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 0, 18, 0, 2, 0, 20, 2, 2, 18, 18, 2, 2, 24, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair51 : ¬ squareBad (merge 5 1 1 sample) :=
  noSquareOfCert _ [0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 9, 9, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 16, 16, 0, 0, 29, 183, 0, 0, 16, 16, 0, 0, 29, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair52 : ¬ squareBad (merge 5 2 0 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 9, 2, 2, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 9, 2, 2, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 10, 2, 2, 8, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 10, 2, 2, 8, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 9, 9, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 9, 9, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 24, 175, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 24, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair53 : ¬ squareBad (merge 5 3 1 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 16, 18, 16, 18, 16, 20, 16, 183, 16, 18, 16, 18, 16, 20, 16, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pair54 : ¬ squareBad (merge 5 4 1 sample) :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 2, 0, 2, 0, 4, 0, 4, 2, 2, 2, 2, 8, 9, 8, 9, 0, 2, 0, 2, 0, 4, 0, 4, 2, 2, 2, 2, 8, 9, 8, 9, 0, 2, 0, 2, 0, 4, 0, 4, 2, 2, 2, 2, 8, 12, 8, 175, 0, 2, 0, 2, 0, 4, 0, 4, 2, 2, 2, 2, 8, 12, 8, 127] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem noSquareOriginal : ¬ squareBad sample :=
  noSquareOfCert _ [0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 9, 2, 2, 8, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 8, 10, 2, 2, 8, 10, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 9, 9, 2, 2, 9, 9, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 6, 6, 2, 2, 6, 6, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 18, 18, 2, 2, 24, 191] (by decide)

theorem sampleWell :
    ∀ c : Fin 7, 2 ≤ (sample.getD c.val []).length ∧
      (∀ p : Fin (sample.getD c.val []).length,
        (sample.getD c.val []).getD p.val 0 / 2 < 6 ∧
        (∀ q : Fin p.val, (sample.getD c.val []).getD q.val 0 / 2 ≠
          (sample.getD c.val []).getD p.val 0 / 2)) := by decide

theorem sampleBound : bounded 6 sample := by
  intro c hc p hp
  exact ((sampleWell ⟨c,hc⟩).2 ⟨p,hp⟩).1

theorem sampleUses :
    ∀ v : Fin 6, ∃ c : Fin 7, ∃ p : Fin (sample.getD c.val []).length,
      (sample.getD c.val []).getD p.val 0 / 2 = v.val := by decide

theorem sampleBad : ¬ ∃ A : Assign, ∀ c, c < sample.length → naive sample A c := by
  have verified :
      ∀ B : Fin 6 → Bool, ∃ c : Fin 7,
        sat sample (fun i => B (Fin.ofNat 6 i)) c.val = false := by decide
  rintro ⟨A,good⟩
  let B : Fin 6 → Bool := fun i => A i.val
  obtain ⟨c,hc⟩ := verified B
  have e : ∀ i < 6, A i = B (Fin.ofNat 6 i) := by
    intro i hi
    change A i = A (i%6)
    rw [Nat.mod_eq_of_lt hi]
  have ss := (satIff sample A c.val).mpr (good c.val c.isLt)
  rw [satCongr sampleBound c.isLt e,hc] at ss
  contradiction

def removedWord (c : Nat) : Nat := ([24,2,18,1,6,9,10] : List Nat).getD c 0

theorem sampleMinimal : minimal sample := by
  have verified : ∀ c d : Fin 7, d ≠ c →
      sat sample (removedWord c.val).testBit d.val = true := by decide
  intro c hc
  refine ⟨(removedWord c).testBit,fun d hd ne => (satIff _ _ _).mp ?_⟩
  exact verified ⟨c,hc⟩ ⟨d,hd⟩ (fun h => ne (congrArg Fin.val h))

theorem sampleMerges (u v : Nat) (ne : u ≠ v) :
    ¬ (squareBad (merge u v 0 sample) ∧ squareBad (merge u v 1 sample)) := by
  intro squares
  by_cases hv : v < 6
  · by_cases hu : u < 6
    · interval_cases u <;> interval_cases v
      all_goals
        first
        | exact ne rfl
        | exact pair01 squares.2
        | exact pair02 squares.2
        | exact pair03 squares.1
        | exact pair04 squares.2
        | exact pair05 squares.1
        | exact pair10 squares.2
        | exact pair12 squares.2
        | exact pair13 squares.2
        | exact pair14 squares.1
        | exact pair15 squares.2
        | exact pair20 squares.2
        | exact pair21 squares.2
        | exact pair23 squares.1
        | exact pair24 squares.1
        | exact pair25 squares.1
        | exact pair30 squares.1
        | exact pair31 squares.2
        | exact pair32 squares.1
        | exact pair34 squares.1
        | exact pair35 squares.2
        | exact pair40 squares.2
        | exact pair41 squares.1
        | exact pair42 squares.1
        | exact pair43 squares.1
        | exact pair45 squares.2
        | exact pair50 squares.1
        | exact pair51 squares.2
        | exact pair52 squares.1
        | exact pair53 squares.2
        | exact pair54 squares.2
    · exact freshNoSquare sampleBound sampleMinimal (by omega) rfl squares.1
  · exact noSquareOriginal ((unchanged sampleBound (by omega) : merge u v 0 sample = sample) ▸ squares.1)

end PEqualNP.Outside.L_lib_26134_aux

open PEqualNP.Outside.L_lib_26134_aux

theorem PEqualNP.Outside.L_lib_26134 : (
  ∃ (Cl : List (List ℕ)) (n : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
      S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
    let z0 : List (List ℕ) → Prop := fun F =>
      ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
        ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
    let mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
      F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
    let gt : ℕ → List (List ℕ) → Prop := fun T =>
      Nat.rec (motive := fun _ => List (List ℕ) → Prop) (fun F => z0 F)
        (fun _ ih F => z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ ih (mg u v 0 F) ∧ ih (mg u v 1 F)) T
    n ≤ 7 ∧
    (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
       (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
          (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
    (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
    bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
    ¬ gt 1 Cl
  ) := by
  exact ⟨sample,6,by
    change 6 ≤ 7 ∧
      (∀ c : Nat, c < sample.length → 2 ≤ (sample.getD c []).length ∧
        (∀ p : Nat, p < (sample.getD c []).length → (sample.getD c []).getD p 0 / 2 < 6 ∧
          (∀ q : Nat, q < p → (sample.getD c []).getD q 0 / 2 ≠ (sample.getD c []).getD p 0 / 2))) ∧
      (∀ v : Nat, v < 6 → ∃ c : Nat, c < sample.length ∧ ∃ p : Nat,
        p < (sample.getD c []).length ∧ (sample.getD c []).getD p 0 / 2 = v) ∧
      (¬ ∃ A : Assign, ∀ c, c < sample.length → naive sample A c) ∧ minimal sample ∧
      sample.length = 6+1 ∧
      ¬ (squareBad sample ∨ ∃ u v : Nat, u ≠ v ∧
        squareBad (merge u v 0 sample) ∧ squareBad (merge u v 1 sample))
    refine ⟨by decide,?_,?_,sampleBad,sampleMinimal,rfl,?_⟩
    · intro c hc
      have facts := sampleWell ⟨c,hc⟩
      exact ⟨facts.1,fun p hp => ⟨(facts.2 ⟨p,hp⟩).1,fun q hq => (facts.2 ⟨p,hp⟩).2 ⟨q,hq⟩⟩⟩
    · intro v hv
      obtain ⟨c,p,h⟩ := sampleUses ⟨v,hv⟩
      exact ⟨c.val,c.isLt,p.val,p.isLt,h⟩
    · rintro (h | ⟨u,v,ne,h0,h1⟩)
      · exact noSquareOriginal h
      · exact sampleMerges u v ne ⟨h0,h1⟩⟩
