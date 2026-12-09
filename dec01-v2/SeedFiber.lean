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

namespace MatchingRectangleFloor.SeedFiber

/-- Raw sockets are relabeled by s; the observations contain the physical matching
and the retained marker set. The erased raw marker itself is not recorded. -/
abbrev Compatible {I V : Type} (f₀ : Equiv.Perm I) (q₀ : I → Bool)
    (f : Equiv.Perm V) (q : V → Bool) (s : I ≃ V) :=
  (∀ i, s (f₀ i) = f (s i)) ∧ ∀ i, q (s i) = q₀ i

abbrev Fiber {I V : Type} (f₀ : Equiv.Perm I) (q₀ : I → Bool)
    (f : Equiv.Perm V) (q : V → Bool) :=
  {s : I ≃ V // Compatible f₀ q₀ f q s}

def matching {I V : Type} (f₀ : Equiv.Perm I) (s : I ≃ V) : Equiv.Perm V :=
  (s.symm.trans f₀).trans s

def retained {I V : Type} (q₀ : I → Bool) (s : I ≃ V) : V → Bool :=
  fun v => q₀ (s.symm v)

theorem observation {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool} (s : Fiber f₀ q₀ f q) :
    matching f₀ s.val = f ∧ retained q₀ s.val = q := by
  constructor
  · ext v
    change s.val (f₀ (s.val.symm v)) = f v
    rw [s.property.1, s.val.apply_symm_apply]
  · funext v
    change q₀ (s.val.symm v) = q v
    rw [← s.property.2, s.val.apply_symm_apply]

private theorem post_mem {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool} (h : Equiv.Perm V)
    (comm : ∀ v, f (h v) = h (f v)) (fixq : ∀ v, q (h v) = q v)
    (s : I ≃ V) :
    Compatible f₀ q₀ f q s ↔ Compatible f₀ q₀ f q (s.trans h) := by
  constructor
  · rintro ⟨cf,cq⟩
    constructor
    · intro i
      change h (s (f₀ i)) = f (h (s i))
      rw [cf, comm]
    · intro i
      change q (h (s i)) = q₀ i
      rw [fixq, cq]
  · rintro ⟨cf,cq⟩
    constructor
    · intro i
      apply h.injective
      exact (cf i).trans (comm (s i))
    · intro i
      exact (fixq (s i)).symm.trans (cq i)

/-- Reindex the *actual* finite fiber by postcomposition of public relabelings. -/
def fiberAction {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool}
    (h : Equiv.Perm V) (comm : ∀ v, f (h v) = h (f v)) (fixq : ∀ v, q (h v) = q v) :
    Equiv.Perm (Fiber f₀ q₀ f q) :=
  Equiv.subtypeEquiv
    ({ toFun := fun s : I ≃ V => s.trans h
       invFun := fun s : I ≃ V => s.trans h.symm
       left_inv := by intro s; ext i; simp
       right_inv := by intro s; ext i; simp } : Equiv.Perm (I ≃ V))
    (p := Compatible f₀ q₀ f q) (q := Compatible f₀ q₀ f q)
    (post_mem h comm fixq)

theorem deleted_image {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool}
    (h : Equiv.Perm V) (comm : ∀ v, f (h v) = h (f v)) (fixq : ∀ v, q (h v) = q v)
    (s : Fiber f₀ q₀ f q) (u : I) :
    ((fiberAction h comm fixq) s).val u = h (s.val u) := rfl

/-- The selected edge uses only the actual matching and retained markers. -/
def hit {I V : Type} [DecidableEq V] (pick : Equiv.Perm V → (V → Bool) → V)
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (u : I) (s : I ≃ V) : Bool :=
  let f := matching f₀ s
  let j := pick f (retained q₀ s)
  decide (s u = j ∨ s u = f j)

/-- In a fiber with exactly two possible uncovered real edges, a matched
erased marker hits the chosen one on exactly half the relabelings. -/
theorem conditional_half {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (u : I)
    (f : Equiv.Perm V) (q : V → Bool) (inv : ∀ v, f (f v) = v)
    (pick : Equiv.Perm V → (V → Bool) → V) (a b c d : V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (fab : f a = b) (fcd : f c = d) (chosen : pick f q = a)
    (qa : q a = false) (qb : q b = false) (qc : q c = false) (qd : q d = false)
    (paired : f₀ u ≠ u) (raw_free : q₀ u = false) (mate_free : q₀ (f₀ u) = false)
    (uncovered : ∀ v, f v ≠ v → q v = false → q (f v) = false →
       v = a ∨ v = b ∨ v = c ∨ v = d) :
    2 * (Finset.univ.filter (fun s : Fiber f₀ q₀ f q => hit pick f₀ q₀ u s.val = true)).card =
      Fintype.card (Fiber f₀ q₀ f q) := by
  obtain ⟨h, ha,hb,hc,hd,comm,fixq⟩ :=
    EdgeExchange.exchange f inv q a b c d ab ac ad bc bd cd fab fcd qa qb qc qd
  let e : Equiv.Perm (Fiber f₀ q₀ f q) := fiberAction h comm fixq
  have hit_eq (s : Fiber f₀ q₀ f q) :
      hit pick f₀ q₀ u s.val = decide (s.val u = a ∨ s.val u = b) := by
    obtain ⟨fm, qm⟩ := observation s
    simp only [hit, fm, qm, chosen, fab]
  apply EdgeExchange.equal_hits (fun s : Fiber f₀ q₀ f q => hit pick f₀ q₀ u s.val) e
  intro s
  rw [hit_eq, hit_eq]
  have lifted : (e s).val u = h (s.val u) := rfl
  rw [lifted]
  have moved : f (s.val u) ≠ s.val u := by
    rw [← s.property.1]
    exact fun eq => paired (s.val.injective eq)
  have both : q (f (s.val u)) = false := by
    rw [← s.property.1, s.property.2, mate_free]
  have whereU := uncovered (s.val u) moved ((s.property.2 u).trans raw_free) both
  rcases whereU with w | w | w | w <;>
    simp [w,ha,hb,hc,hd,ac.symm,ad.symm,bc.symm,bd.symm]

end MatchingRectangleFloor.SeedFiber
