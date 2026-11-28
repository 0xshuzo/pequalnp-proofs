import Mathlib
import PEqualNP.Defs

namespace Atlas18601
abbrev Pt := Fin 7
def lines : List ℕ := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]
def block (w : ℕ) : Finset Pt := Finset.univ.filter (fun i => w.testBit i.val)
def comp (a b : ℕ) : Bool :=
  let z := a &&& b
  z &&& (z-1) == 0
def grow (xs : List ℕ) (t : ℕ) := xs.all fun q => decide (q<t) && comp q t
def level : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (level k).flatMap fun xs => ((lines.filter (grow xs)).map fun t => t::xs)
def shapes : Array (List ℕ) := #[[97,82,76,52,42,25,7],[97,84,74,50,44,25,7],[98,81,76,52,41,26,7],[100,81,74,50,41,28,7],[98,84,73,49,44,26,7],[100,82,73,49,42,28,7],[97,82,76,56,38,21,11],[97,88,70,50,44,21,11],[98,81,76,56,37,22,11],[104,81,70,50,37,28,11],[98,88,69,49,44,22,11],[104,82,69,49,38,28,11],[97,84,74,56,38,19,13],[97,88,70,52,42,19,13],[98,84,73,56,37,19,14],[112,73,70,42,37,28,19],[98,88,69,52,41,19,14],[112,74,69,41,38,28,19],[100,81,74,56,35,22,13],[104,81,70,52,35,26,13],[100,82,73,56,35,21,14],[112,73,70,44,35,26,21],[104,82,69,52,35,25,14],[112,74,69,44,35,25,22],[100,88,67,49,42,22,13],[104,84,67,49,38,26,13],[100,88,67,50,41,21,14],[112,76,67,41,38,26,21],[104,84,67,50,37,25,14],[112,76,67,42,37,25,22]]
def maps : Array (List Pt) := #[[0,1,3,2,5,6,4],[0,1,3,2,6,5,4],[0,1,3,2,4,6,5],[0,1,3,2,6,4,5],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6],[0,1,2,3,5,6,4],[0,1,2,3,6,5,4],[0,1,2,3,4,6,5],[0,1,2,3,6,4,5],[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,2,4,5,6,3],[0,1,2,4,6,5,3],[0,1,2,4,3,6,5],[0,1,2,4,6,3,5],[0,1,2,4,3,5,6],[0,1,2,4,5,3,6],[0,1,2,5,4,6,3],[0,1,2,5,6,4,3],[0,1,2,5,3,6,4],[0,1,2,5,6,3,4],[0,1,2,5,3,4,6],[0,1,2,5,4,3,6],[0,1,2,6,4,5,3],[0,1,2,6,5,4,3],[0,1,2,6,3,5,4],[0,1,2,6,5,3,4],[0,1,2,6,3,4,5],[0,1,2,6,4,3,5]]
def perm (i : Fin 30) (v : Pt) : Pt := (maps[i.val]!).getD v.val 0
def word (i : Fin 30) : List ℕ := shapes[i.val]!
def cols (p : Pt → Pt) : Finset (Finset Pt) := Finset.univ.image fun j : Pt =>
  ({p j,p (j+1),p (j+3)} : Finset Pt)
def covered (xs : List ℕ) := (List.finRange 30).any fun i => xs==word i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem lookup : ∀i : Fin 30, Function.Injective (perm i) ∧
    (word i).toFinset.image block = cols (perm i) := by decide +kernel
theorem compatible : ∀a∈lines, ∀b∈lines, comp a b = true ↔ ((block a) ∩ (block b)).card≤1 := by decide +kernel
theorem listAll : ∀S : Finset Pt, S.card=3 → ∃w∈lines, block w=S := by decide +kernel
theorem injAll : ∀a∈lines,∀b∈lines,block a=block b → a=b := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem catalog : (level 7).all covered = true := by decide +kernel

theorem pack (S : Finset Nat) (words : ∀a∈S,a∈lines)
    (pw : ∀a∈S,∀b∈S,a≠b → comp a b=true) :
    ∃xs∈level S.card,xs.toFinset=S := by
  classical
  induction S using Finset.strongInductionOn with
  | h S ih =>
    by_cases ne : S.Nonempty
    · let m := S.max' ne
      have hm : m∈S := Finset.max'_mem _ _
      let R := S.erase m
      have sub : R ⊂ S := Finset.erase_ssubset hm
      obtain ⟨xs,hxs,eq⟩ := ih R sub
        (fun a ha => words _ (Finset.mem_of_mem_erase ha))
        (fun a ha b hb diff => pw _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb) diff)
      have growyes : grow xs m=true := by
        apply List.all_eq_true.mpr
        intro q hq
        have mem : q∈R := eq ▸ (List.mem_toFinset.mpr hq)
        obtain ⟨diff,inS⟩ := Finset.mem_erase.mp mem
        have lt : q<m := lt_of_le_of_ne (Finset.le_max' _ _ inS) diff
        simp [lt,pw _ inS _ hm diff]
      have count : S.card=R.card+1 := (Finset.card_erase_add_one hm).symm
      refine ⟨m::xs,?_,?_⟩
      · rw [count,level]
        apply List.mem_flatMap.mpr
        exact ⟨xs,hxs,List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨words m hm,growyes⟩,rfl⟩⟩
      · simpa [eq,R,Finset.insert_erase hm]
    · have e := Finset.not_nonempty_iff_eq_empty.mp ne
      subst S
      exact ⟨[],by decide,by simp⟩

theorem rigidity (F : Finset (Finset Pt)) (seven : F.card=7)
    (three : ∀a∈F,a.card=3) (linear : ∀a∈F,∀b∈F,a≠b → (a∩b).card≤1) :
    ∃p : Pt→Pt,Function.Injective p ∧ F=cols p := by
  classical
  let code (a : Finset Pt) := if h:a∈F then Classical.choose (listAll a (three a h)) else 0
  have spec (a : Finset Pt) (h:a∈F) : code a∈lines ∧ block (code a)=a := by
    simpa [code,h] using Classical.choose_spec (listAll a (three a h))
  let S := F.image code
  have inj : Set.InjOn code (↑F) := by
    intro a ha b hb eq
    exact (spec a ha).2.symm.trans ((congrArg block eq).trans (spec b hb).2)
  have ct : S.card=7 := (Finset.card_image_of_injOn inj).trans seven
  have words (w) (h:w∈S) : w∈lines := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (spec _ ha).1
  have pw (w) (hw:w∈S) (v) (hv:v∈S) (neq:w≠v) : comp w v=true := by
    apply (compatible w (words _ hw) v (words _ hv)).mpr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    rw [(spec a ha).2,(spec b hb).2]
    exact linear a ha b hb (fun e => neq (congrArg code e))
  obtain ⟨xs,occ,eq⟩ := pack S words pw
  rw [ct] at occ
  obtain ⟨i,_,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp catalog xs occ)
  have eqWord : xs=word i := beq_iff_eq.mp found
  refine ⟨perm i,(lookup i).1,?_⟩
  rw [←(lookup i).2,←eqWord,eq]
  ext a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨code a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,(spec a ha).2⟩
  · intro ha
    obtain ⟨_,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    rwa [(spec b hb).2]
end Atlas18601
