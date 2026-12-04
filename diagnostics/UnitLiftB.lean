import PEqualNP.Defs

namespace UnitRush
open PEqualNP.ProofComplexity Finset
abbrev A := Fin 4 × Fin 3
abbrev B := Fin 5 × Fin 4
def pin (z : A) : B := (z.1.succ,z.2.succ)
def tr (z : A×Bool) : B×Bool := (pin z.1,z.2)
theorem inj : Function.Injective tr := by decide +kernel
def debt : B×Bool := ((0,0),false)
theorem fresh (z : A×Bool) : debt ≠ tr z := by
  have h : ∀ a : A×Bool, debt ≠ tr a := by decide +kernel
  exact h z

def pair (i j : Fin 4) (h : Fin 3) : Clause A := {((i,h),false),((j,h),false)}
def row (r : Fin 4) : Clause A := univ.image (fun h : Fin 3 => ((r,h),true))
def pairs : Finset (Clause A) := (univ.filter (fun q : Fin 4×Fin 4×Fin 3 => q.1≠q.2.1)).image
  (fun q => pair q.1 q.2.1 q.2.2)
def lift (C : Clause A) : Clause B := if C∈pairs then C.image tr else insert debt (C.image tr)
def bigRow (r : Fin 4) : Clause B := univ.image (fun h : Fin 4 => ((r.succ,h),true))
def hit (r : Fin 4) : Clause B := {debt,((r.succ,0),false)}
def seeds : List (Clause B) := (List.finRange 4).map bigRow ++ (List.finRange 4).map hit

theorem pairAx {c : Clause A} (h : c∈pairs) : lift c∈PHP 5 4 := by
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp h
  have ne := (Finset.mem_filter.mp hq).2
  rw [lift,if_pos h,← e]
  refine Or.inr ⟨q.1.succ,q.2.1.succ,q.2.2.succ,?_,?_⟩
  · intro eq
    exact ne (Fin.succ_inj.mp eq)
  · simp [pair,tr,pin]
theorem positiveNotPair {p : Clause A} {w : A} (pos : (w,true)∈p) : p∉pairs := by
  intro h
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
  simpa [pair] using pos
theorem contains {p : Clause A} {u : A×Bool} (h : u∈p) : tr u∈lift p := by
  have m : tr u∈p.image tr := Finset.mem_image_of_mem _ h
  unfold lift
  split
  · exact m
  · exact Finset.mem_insert_of_mem m

theorem images {p n e : Clause A} {w : A} (hp : (w,true)∈p) (hn : (w,false)∈n)
    (out : e=p.erase (w,true)∪n.erase (w,false)) (freshOut : e∉pairs) :
    IsResolvent (lift p) (lift n) (lift e) := by
  refine ⟨pin w,contains hp,contains hn,?_⟩
  have pp := positiveNotPair hp
  have hx := fresh (w,true)
  have hy := fresh (w,false)
  change lift e = (lift p).erase (tr (w,true)) ∪ (lift n).erase (tr (w,false))
  unfold lift
  rw [if_neg pp,if_neg freshOut,out,Finset.image_union,Finset.image_erase inj,Finset.image_erase inj]
  by_cases cn : n∈pairs
  · rw [if_pos cn]
    ext t
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert]
    by_cases h : t=debt
    · subst t
      simp [hx,hy]
    · simp [h]
  · rw [if_neg cn]
    ext t
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert]
    by_cases h : t=debt
    · subst t
      simp [hx,hy]
    · simp [h]

theorem start : IsDerivation (PHP 5 4) seeds := by
  have allmem : ∀ c∈seeds,c∈PHP 5 4 := by
    intro c h
    rcases List.mem_append.mp h with l|r
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
      exact Or.inl ⟨i.succ,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
      exact Or.inr ⟨0,i.succ,0,by fin_cases i <;> decide,rfl⟩
  have go (l : List (Clause B)) (h : ∀c∈l,c∈PHP 5 4) : IsDerivation (PHP 5 4) l := by
    induction l with
    | nil => exact IsDerivation.nil
    | cons c t ih => exact IsDerivation.ax (ih (fun d m => h d (List.mem_cons_of_mem _ m))) (h _ List.mem_cons_self)
  exact go _ allmem

theorem rowJoin (i : Fin 4) : IsResolvent (bigRow i) (hit i) (lift (row i)) := by
  refine ⟨(i.succ,0),?_,?_,?_⟩ <;> fin_cases i <;> decide +kernel

theorem build {p : List (Clause A)} (der : IsDerivation (PHP 4 3) p) :
    IsDerivation (PHP 5 4) (p.map lift ++ seeds) := by
  induction der with
  | nil => exact start
  | @ax t c _ hc ih =>
    rcases hc with ⟨i,rfl⟩|⟨i,j,h,ne,rfl⟩
    · apply IsDerivation.res ih _ _ (rowJoin i)
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp,rfl⟩))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp,rfl⟩))
    · apply IsDerivation.ax ih
      apply pairAx
      exact Finset.mem_image.mpr ⟨(i,j,h),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩
  | @res t p n e _ mp mn rule ih =>
    by_cases he : e∈pairs
    · exact IsDerivation.ax ih (pairAx he)
    · obtain ⟨w,hp,hn,eq⟩ := rule
      apply IsDerivation.res ih _ _ (images hp hn eq he)
      · exact List.mem_append_left _ (List.mem_map_of_mem mp)
      · exact List.mem_append_left _ (List.mem_map_of_mem mn)

theorem liftUnit {p : List (Clause A)} (ref : IsRefutation (PHP 4 3) p) :
    ∃ q : List (Clause B), IsDerivation (PHP 5 4) q ∧ {debt}∈q ∧ q.length=p.length+8 := by
  refine ⟨p.map lift ++ seeds,build ref.1,?_,by simp [seeds]⟩
  have h := List.mem_map_of_mem (f:=lift) ref.2
  have eq : lift ∅ = {debt} := by decide +kernel
  exact List.mem_append_left _ (eq ▸ h)
end UnitRush
