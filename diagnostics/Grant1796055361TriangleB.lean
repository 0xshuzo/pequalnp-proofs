import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10009.Triangle
abbrev V := Fin 31
abbrev K := Fin 12
abbrev Box := Finset V × Finset V
def rows : List Nat := [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def blank (i j : V) := !((rows.getD i.val 0).testBit j.val)
def x (i : K) : V := (#[3, 4, 7, 8, 9, 11, 12, 13, 17, 18, 19, 30] : Array V)[i.val]!
def y (i : K) : V := (#[9, 30, 27, 28, 4, 0, 1, 20, 21, 22, 26, 5] : Array V)[i.val]!
def tag (v : Fin 5 → Bool) : Fin 10 :=
  let n := (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) + (if v 3 then 8 else 0) + (if v 4 then 16 else 0)
  (#[0, 0, 7, 0, 4, 4, 7, 0, 2, 2, 9, 2, 6, 4, 7, 0, 1, 1, 8, 1, 5, 5, 8, 1, 3, 3, 9, 2, 6, 4, 7, 0] : Array (Fin 10))[n]!

theorem crown : ∀ i j : K, blank (x i) (y j) = decide (i≠j) := by decide +kernel
theorem chain : ∀u v : Fin 5 → Bool,tag u=tag v →
    (∀i,u i=true → v i=true) ∨ (∀i,v i=true → u i=true) := by decide +kernel
def Legal (b : Box) := ∀ p∈b.1,∀ l∈b.2,blank p l=true
def owns (b : Box) (i j : K) := x i∈b.1 ∧ y j∈b.2
def skip (p : K) (i : Fin 11) : K :=
  if h : i.val<p.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
theorem skipNe : ∀ p i, skip p i≠p := by decide +kernel
theorem skipInj : ∀ p i j, skip p i=skip p j → i=j := by decide +kernel

theorem missedAway (B : Fin 5 → Box) (ok : ∀t,Legal (B t)) (p : K) :
    ∃ i j : K, i≠p ∧ j≠p ∧ i≠j ∧ ∀ t, ¬owns (B t) i j := by
  classical
  by_contra none
  have cover (a b : Fin 11) (h : a≠b) : ∃t, owns (B t) (skip p a) (skip p b) := by
    by_contra missing
    apply none
    exact ⟨_,_,skipNe _ _,skipNe _ _,fun eq => h (skipInj _ _ _ eq), fun t h' => missing ⟨t,h'⟩⟩
  let f (a : Fin 11) (t : Fin 5) := decide (x (skip p a) ∈ (B t).1)
  let c (a : Fin 11) := tag (f a)
  have incomparable (a b : Fin 11) (h : a≠b) : ¬∀ t,f a t=true → f b t=true := by
    intro le
    obtain ⟨t,ha,hb⟩ := cover a b h
    have yes : f a t = true := by simpa [f] using ha
    have same : x (skip p b) ∈ (B t).1 := by simpa [f] using le t yes
    have bad := ok t _ same _ hb
    simpa [crown] using bad
  have inj : Function.Injective c := by
    intro a b eq
    by_contra ne
    rcases chain (f a) (f b) eq with le | le
    · exact incomparable a b ne le
    · exact incomparable b a (Ne.symm ne) le
  have bad := Fintype.card_le_of_injective c inj
  simp at bad

theorem twoPrivate (B : Fin 5 → Box) (D : Box) (ok : ∀t,Legal (B t)) (safe : Legal D)
    (cover : ∀ i j : K, i≠j → (∃t,owns (B t) i j) ∨ owns D i j) :
    ∃ i j u v : K, i≠j ∧ u≠v ∧ i≠u ∧ i≠v ∧ j≠u ∧ j≠v ∧
      owns D i j ∧ owns D u v ∧ (∀t,¬owns (B t) i j) ∧ (∀t,¬owns (B t) u v) := by
  classical
  let M (i j : K) := i≠j ∧ ∀ t, ¬owns (B t) i j
  have all (i j : K) (h : M i j) : owns D i j := by
    rcases cover i j h.1 with ⟨t,ht⟩|ht
    · exact (h.2 t ht).elim
    · exact ht
  have unequal (i j u v : K) (h : M i j) (k : M u v) : i≠v := by
    rintro rfl
    have z := safe _ (all _ _ h).1 _ (all _ _ k).2
    simpa [crown] using z
  have doneIf (i j u v : K) (h : M i j) (k : M u v) (rows : i≠u) (cols : j≠v) :
      i≠j ∧ u≠v ∧ i≠u ∧ i≠v ∧ j≠u ∧ j≠v ∧
      owns D i j ∧ owns D u v ∧ (∀t,¬owns (B t) i j) ∧ (∀t,¬owns (B t) u v) :=
    ⟨h.1,k.1,rows,unequal _ _ _ _ h k,(unequal _ _ _ _ k h).symm,cols,all _ _ h,all _ _ k,h.2,k.2⟩
  obtain ⟨i,j,_,_,ij,h⟩ := missedAway B ok 0
  obtain ⟨u,v,ui,_,uv,k⟩ := missedAway B ok i
  have hij : M i j := ⟨ij,h⟩
  have huv : M u v := ⟨uv,k⟩
  by_cases vj : v=j
  · obtain ⟨r,s,_,sj,rs,z⟩ := missedAway B ok j
    have hrs : M r s := ⟨rs,z⟩
    by_cases ri : r=i
    · exact ⟨u,v,r,s,doneIf _ _ _ _ huv hrs (by simpa [ri] using ui) (by simpa [vj] using sj.symm)⟩
    · exact ⟨i,j,r,s,doneIf _ _ _ _ hij hrs (Ne.symm ri) sj.symm⟩
  · exact ⟨i,j,u,v,doneIf _ _ _ _ hij huv ui.symm (Ne.symm vj)⟩
end PEqualNP.Outside.L_meta_10009.Triangle
