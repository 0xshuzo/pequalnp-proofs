import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Reverse
def frameWord (v : ℕ) := v.bits.flatMap (fun b=>[true,b])++[false]
theorem frameZero : frameWord 0=[false] := by decide
theorem singleton_frames {α : Type*} (l : List α) :
    (l.flatMap (fun _=>[false]))=List.replicate l.length false := by
  induction l with
  | nil=>rfl
  | cons a t ih=>simp [ih,List.replicate_succ]

theorem keep_last {ℓ k : Nat} (time : ℓ=k+1) (z : Fin ℓ→Nat)
    (low : ∀ i : Fin ℓ,i.val<k → z i=0) :
    (List.finRange ℓ).flatMap (fun i=>frameWord (z i)) =
      List.replicate k false ++ frameWord (z ⟨k,by omega⟩) := by
  let top : Fin ℓ := ⟨k,by omega⟩
  let f (i : Nat) := if i=k then frameWord (z top) else [false]
  have rewriteEntry (v : Fin ℓ) : frameWord (z v)=f v.val := by
    by_cases h : v.val=k
    · have eq : v=top := Fin.ext h
      simp [f,h,eq,top]
    · have lt := v.isLt
      rw [low v (by omega),frameZero]
      simp [f,h]
  have numbers : (List.finRange ℓ).map Fin.val = List.range ℓ := by
    apply List.ext_getElem <;> simp
  have early : (List.range k).flatMap f=List.replicate k false := by
    have e : (List.range k).flatMap f=(List.range k).flatMap (fun _=>[false]) := by
      apply List.flatMap_congr
      intro i hi
      have h := List.mem_range.mp hi
      simp [f,Nat.ne_of_lt h]
    rw [e,singleton_frames,List.length_range]
  calc
    _ = ((List.finRange ℓ).map Fin.val).flatMap f := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      exact fun i _=>rewriteEntry i
    _ = _ := by
      have rangeEq : List.range ℓ = List.range k ++ [k] := by rw [time,List.range_succ]
      rw [numbers,rangeEq,List.flatMap_append,early]
      simp [f,top]

theorem drop_prefix (u v w tail : List Bool) :
    (u++v++(w++tail)).drop (u.length+v.length+w.length)=tail := by
  have eq : u++v++(w++tail)=(u++v++w)++tail := by simp [List.append_assoc]
  rw [eq,←List.length_append,←List.length_append]
  simp
end PEqualNP.Outside.L_meta_33605.Reverse
