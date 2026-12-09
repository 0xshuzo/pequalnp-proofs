import Mathlib

namespace MatchingRectangleFloor.EdgeExchange

/-- For two disjoint uncovered edges of an involutive matching, there is
a ground relabeling interchanging the edges, commuting with the whole
matching and fixing the entire deleted-marker record. -/
theorem exchange {V : Type} [DecidableEq V] (f : Equiv.Perm V)
    (inv : ∀ z, f (f z) = z) (q : V → Bool) (a b c d : V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (fab : f a = b) (fcd : f c = d)
    (qa : q a = false) (qb : q b = false) (qc : q c = false) (qd : q d = false) :
    ∃ h : Equiv.Perm V, h a = c ∧ h b = d ∧ h c = a ∧ h d = b ∧
      (∀ z, f (h z) = h (f z)) ∧ (∀ z, q (h z) = q z) := by
  let h := (Equiv.swap a c).trans (Equiv.swap b d)
  have fba : f b = a := fab ▸ inv a
  have fdc : f d = c := fcd ▸ inv c
  have ha : h a = c := by simp [h,Equiv.swap_apply_of_ne_of_ne bc.symm cd]
  have hb : h b = d := by simp [h,Equiv.swap_apply_of_ne_of_ne ab.symm bc]
  have hc : h c = a := by simp [h,Equiv.swap_apply_of_ne_of_ne ab ad]
  have hd : h d = b := by simp [h,Equiv.swap_apply_of_ne_of_ne ad.symm cd.symm]
  have fixed (z : V) (xa : z ≠ a) (xb : z ≠ b) (xc : z ≠ c) (xd : z ≠ d) : h z = z := by
    simp [h,Equiv.swap_apply_of_ne_of_ne xa xc,Equiv.swap_apply_of_ne_of_ne xb xd]
  refine ⟨h,ha,hb,hc,hd,?_,?_⟩
  · intro z
    by_cases za : z = a
    · simp [za,ha,hb,fab,fcd]
    by_cases zb : z = b
    · simp [zb,hb,ha,fba,fdc]
    by_cases zc : z = c
    · simp [zc,hc,hd,fab,fcd]
    by_cases zd : z = d
    · simp [zd,hd,hc,fba,fdc]
    have za' : f z ≠ a := fun e => zb (f.injective (e.trans fba.symm))
    have zb' : f z ≠ b := fun e => za (f.injective (e.trans fab.symm))
    have zc' : f z ≠ c := fun e => zd (f.injective (e.trans fdc.symm))
    have zd' : f z ≠ d := fun e => zc (f.injective (e.trans fcd.symm))
    rw [fixed z za zb zc zd, fixed (f z) za' zb' zc' zd']
  · intro z
    by_cases za : z = a
    · simp [za,ha,qa,qc]
    by_cases zb : z = b
    · simp [zb,hb,qb,qd]
    by_cases zc : z = c
    · simp [zc,hc,qa,qc]
    by_cases zd : z = d
    · simp [zd,hd,qb,qd]
    rw [fixed z za zb zc zd]

/-- If relabeling the equally likely seeds exchanges the two possible
returned-edge events, their counts agree, regardless of the selector. -/
theorem equal_hits {S : Type} [Fintype S] (p : S → Bool) (e : Equiv.Perm S)
    (flip : ∀ s, p (e s) = !(p s)) :
    2*(Finset.univ.filter (fun s => p s = true)).card = Fintype.card S := by
  let good := Finset.univ.filter (fun s => p s = true)
  let bad := Finset.univ.filter (fun s => ¬ p s = true)
  have cut : good.card+bad.card = Fintype.card S := by
    simpa [good,bad] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun s => p s = true))
  let tr := Equiv.subtypeEquiv e (p:=fun s => p s = true) (q:=fun s => ¬p s = true)
    (by intro s; rw [flip]; cases p s <;> decide)
  have eq := Fintype.card_congr tr
  have gc : Fintype.card {s // p s = true} = good.card := by simp [good,Fintype.card_subtype]
  have bc : Fintype.card {s // ¬p s = true} = bad.card := by simp [bad,Fintype.card_subtype]
  rw [gc,bc] at eq
  change 2*good.card = _
  omega

end MatchingRectangleFloor.EdgeExchange
