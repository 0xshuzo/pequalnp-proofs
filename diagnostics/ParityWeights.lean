import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.KW
set_option maxRecDepth 16384
abbrev A := Fin 14
abbrev B := Fin 15
def positives : Array Nat := #[17,33,6,66,12,132,24,264,528,160,288,320,576,640]
def negatives : Array Nat := #[50,69,104,116,139,201,208,276,387,402,523,548,554,771,773]
def costs : Array Int := #[2,18,0,18,5,16,2,2,4,40,0,0,-32,5,16,2,18,2,18,5,16,0,0,0,-32,4,2,40,5,16,18,2,0,18,0,-32,0,2,5,16,5,2,16,4,40,18,2,2,18,4,40,2,0,5,16,5,0,16,0,-32,-9,9,5,32,0,32,-5,0,-13,-19,9,5,18,-2,18,-9,9,-5,32,0,32,5,5,9,18,-13,0,-19,-2,18,9,-9,5,32,9,18,5,0,-2,18,0,-5,32,-13,-19,0,0,0,-32,15,17,0,0,15,17,15,0,17,15,17,9,-9,-5,32,-13,-19,0,5,-2,18,0,5,32,9,18,9,-9,5,32,9,18,5,-5,0,32,-2,0,18,-13,-19,9,-9,0,32,-13,-19,-5,5,0,32,-2,5,18,9,18,-9,9,0,32,-2,18,5,5,9,18,-13,-5,-19,0,32,-9,9,5,32,-2,18,0,-5,-13,-19,9,5,18,0,32,0,0,0,-32,15,17,0,0,15,17,15,0,17,15,17]
def tags : Array Nat := #[0,0,0,0,0,16392,0,0,520,20488,32,4096,552,21032]
def weight (a : A) (b : B) := costs.getD (15*a.val+b.val) 0
def mark (a : A) (b : B) : Int := if (tags.getD a.val 0).testBit b.val then 1 else 0
def prow (i : Fin 10) (a : A) := (positives.getD a.val 0).testBit i.val
def ncol (i : Fin 10) (b : B) := !(negatives.getD b.val 0).testBit i.val
def ps (i : Fin 10) := Finset.univ.filter (fun a : A => prow i a=true)
def ns (i : Fin 10) := Finset.univ.filter (fun b : B => ncol i b=true)
def cell (X : Finset A) (j : B) : Int × Int := (∑ i ∈ X, 2*weight i j, ∑ i ∈ X, mark i j)
def pick (b : Int) (t : Int × Int) := if b%2=0 then t.1 else t.2
def grow (k m : Int) (t : Int × Int) :=
  (max t.1 (k+pick m t),max t.2 (k+pick (1+m) t))
def cap : List (Int × Int) → Int × Int
  | [] => (0,1)
  | h::t => grow h.1 h.2 (cap t)
theorem drop_bound (b k m : Int) (t : Int × Int) : pick b t ≤ pick b (grow k m t) := by
  by_cases h : b%2=0 <;> simp only [pick,h,if_true,if_false,grow] <;> exact le_max_left _ _
theorem take_bound (b k m : Int) (t : Int × Int) :
    k + pick (b+m) t ≤ pick b (grow k m t) := by
  by_cases h : b%2=0
  · have e : (b+m)%2 = m%2 := by omega
    simpa only [pick,h,if_true,grow,e] using (le_max_right t.1 (k+pick m t))
  · have e : (b+m)%2 = (1+m)%2 := by omega
    simpa only [pick,h,if_false,grow,e] using (le_max_right t.2 (k+pick (1+m) t))
theorem selected {J : Type} (f : J → Int × Int) (s : J → Bool) (l : List J) (b : Int) :
    (l.map (fun j => if s j then (f j).1 else 0)).sum +
    (b+(l.map (fun j => if s j then (f j).2 else 0)).sum)%2 ≤ pick b (cap (l.map f)) := by
  induction l generalizing b with
  | nil => simp [cap,pick]; split <;> omega
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,cap]
    cases h : s j
    · simp only [h,Bool.false_eq_true,if_false,zero_add]
      exact (ih b).trans (drop_bound _ _ _ _)
    · simp only [h,if_true]
      have h1 := ih (b+(f j).2)
      have h2 := take_bound b (f j).1 (f j).2 (cap (l.map f))
      rw [←Int.add_assoc b (f j).2]
      omega

def capCell (i : Fin 10) (X : Finset A) (j : B) := if ncol i j then cell X j else (0,0)
def capRow (i : Fin 10) (X : Finset A) := (cap (List.ofFn (capCell i X))).1
def rejected (i : Fin 10) := (ps i).powerset.filter (fun X => 128 < capRow i X)
theorem row0 : (rejected 0).card=0 := by decide +kernel
theorem row1 : (rejected 1).card=0 := by decide +kernel
theorem row2 : (rejected 2).card=0 := by decide +kernel
theorem row3 : (rejected 3).card=0 := by decide +kernel
theorem row4 : (rejected 4).card=0 := by decide +kernel
theorem row5 : (rejected 5).card=0 := by decide +kernel
theorem row6 : (rejected 6).card=0 := by decide +kernel
theorem row7 : (rejected 7).card=0 := by decide +kernel
theorem row8 : (rejected 8).card=0 := by decide +kernel
theorem row9 : (rejected 9).card=0 := by decide +kernel
theorem allRows (i : Fin 10) : (rejected i).card=0 := by
  fin_cases i <;> first
  | exact row0
  | exact row1
  | exact row2
  | exact row3
  | exact row4
  | exact row5
  | exact row6
  | exact row7
  | exact row8
  | exact row9

theorem rowBudget (i : Fin 10) (X : Finset A) (sub : X ⊆ ps i) : capRow i X ≤ 128 := by
  by_contra! bad
  have hit : X ∈ rejected i := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,bad⟩
  have pos := Finset.card_pos.mpr ⟨X,hit⟩
  rw [allRows] at pos
  omega
def total (v : A → B → Int) (X : Finset A) (Y : Finset B) := ∑ j ∈ Y,∑ i ∈ X,v i j
def score (X : Finset A) (Y : Finset B) := total (fun a b => 2*weight a b) X Y + (total mark X Y)%2
theorem root : score Finset.univ Finset.univ = 2433 := by decide +kernel
end PEqualNP.Outside.L_meta_9755.KW
