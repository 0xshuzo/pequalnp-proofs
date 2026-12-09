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
  have ha : h a = c := by simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm bc) cd]
  have hb : h b = d := by simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm ab) bc]
  have hc : h c = a := by simp [h,Equiv.swap_apply_of_ne_of_ne ab ad]
  have hd : h d = b := by simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm ad) (Ne.symm cd)]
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
    simp [w,ha,hb,hc,hd,(Ne.symm ac),(Ne.symm ad),(Ne.symm bc),(Ne.symm bd)]

end MatchingRectangleFloor.SeedFiber

namespace MatchingRectangleFloor.SeedFiber
open Finset

theorem compatible_iff_observed {I V : Type} (f₀ : Equiv.Perm I) (q₀ : I → Bool)
    (f : Equiv.Perm V) (q : V → Bool) (s : I ≃ V) :
    Compatible f₀ q₀ f q s ↔ (matching f₀ s, retained q₀ s) = (f,q) := by
  constructor
  · intro hs
    have result := observation (⟨s,hs⟩ : Fiber f₀ q₀ f q)
    exact Prod.ext result.1 result.2
  · intro hs
    have hf : matching f₀ s = f := congrArg Prod.fst hs
    have hq : retained q₀ s = q := congrArg Prod.snd hs
    constructor
    · intro i
      rw [← hf]
      simp [matching]
    · intro i
      rw [← hq]
      simp [retained]

/-- Summation over the actual observation image eliminates the conditioning.
Only inhabited fibers require a bound; a fixed raw bit-string pair and deletion
index correspond to fixed f₀,q₀ and u in this signature. -/
theorem sum_conditioned {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (test : (I ≃ V) → Bool)
    (half : ∀ s₀ : I ≃ V,
      let F := Fiber f₀ q₀ (matching f₀ s₀) (retained q₀ s₀)
      2 * (Finset.univ.filter (fun t : F => test t.val = true)).card = Fintype.card F) :
    2 * (Finset.univ.filter (fun s : I ≃ V => test s = true)).card = Fintype.card (I ≃ V) := by
  classical
  let obs (s : I ≃ V) := (matching f₀ s, retained q₀ s)
  let all : Finset (I ≃ V) := univ
  let good := all.filter (fun s => test s = true)
  let visible := all.image obs
  have gsum := Finset.card_eq_sum_card_fiberwise (f := obs) (s := good) (t := visible)
    (fun s hs => Finset.mem_image_of_mem obs (Finset.mem_filter.mp hs).1)
  have asum := Finset.card_eq_sum_card_fiberwise (f := obs) (s := all) (t := visible)
    (fun s hs => Finset.mem_image_of_mem obs hs)
  change 2 * good.card = _
  calc
    2 * good.card = ∑ z ∈ visible, 2 * (good.filter (fun s => obs s = z)).card := by
      rw [gsum, Finset.mul_sum]
    _ = ∑ z ∈ visible, (all.filter (fun s => obs s = z)).card := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨s₀,_,rfl⟩ := Finset.mem_image.mp hz
      let F := Fiber f₀ q₀ (matching f₀ s₀) (retained q₀ s₀)
      have same (s : I ≃ V) :
          Compatible f₀ q₀ (matching f₀ s₀) (retained q₀ s₀) s ↔ obs s = obs s₀ :=
        compatible_iff_observed .. 
      let totalEquiv : F ≃ {s : I ≃ V // obs s = obs s₀} :=
        Equiv.subtypeEquivRight same
      let acceptedEquiv : {t : F // test t.val = true} ≃
          {s : I ≃ V // test s = true ∧ obs s = obs s₀} :=
        { toFun := fun t => ⟨t.val.val, t.property,(same _).mp t.val.property⟩
          invFun := fun s => ⟨⟨s.val,(same _).mpr s.property.2⟩,s.property.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hg := Fintype.card_congr acceptedEquiv
      simp only [Fintype.card_subtype] at hg
      have ha : Fintype.card F = (all.filter (fun s => obs s = obs s₀)).card :=
        (Fintype.card_congr totalEquiv).trans (Fintype.card_subtype _)
      have step := half s₀
      change 2 * (univ.filter (fun t : F => test t.val = true)).card = Fintype.card F at step
      rw [hg] at step
      simpa only [good, all, Finset.filter_filter] using step.trans ha
    _ = all.card := asum.symm
    _ = Fintype.card (I ≃ V) := Finset.card_univ

end MatchingRectangleFloor.SeedFiber

namespace MatchingRectangleFloor.SeedFiber
open Finset

/-- Fixed raw inputs and fixed matched deletion, summed over all relabelings.
The only geometry supplied here is on raw sockets: exactly two disjoint
edges are uncovered. The physical selector is arbitrary subject to validity. -/
theorem half_of_raw_edges {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (inv₀ : ∀ i, f₀ (f₀ i) = i)
    (u A B C D : I)
    (ab₀ : A ≠ B) (ac₀ : A ≠ C) (ad₀ : A ≠ D)
    (bc₀ : B ≠ C) (bd₀ : B ≠ D) (cd₀ : C ≠ D)
    (abf : f₀ A = B) (cdf : f₀ C = D)
    (a₀ : q₀ A = false) (b₀ : q₀ B = false) (c₀ : q₀ C = false) (d₀ : q₀ D = false)
    (paired : f₀ u ≠ u) (raw_free : q₀ u = false) (mate_free : q₀ (f₀ u) = false)
    (raw_cover : ∀ i, f₀ i ≠ i → q₀ i = false → q₀ (f₀ i) = false →
        i = A ∨ i = B ∨ i = C ∨ i = D)
    (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : ∀ s : I ≃ V, let f := matching f₀ s; let q := retained q₀ s
      let j := pick f q; f j ≠ j ∧ q j = false ∧ q (f j) = false) :
    2 * (univ.filter (fun s : I ≃ V => hit pick f₀ q₀ u s = true)).card = Fintype.card (I ≃ V) := by
  apply sum_conditioned f₀ q₀ (hit pick f₀ q₀ u)
  intro s
  let f := matching f₀ s
  let q := retained q₀ s
  have hs : Compatible f₀ q₀ f q s := (compatible_iff_observed f₀ q₀ f q s).mpr rfl
  have inv : ∀ v, f (f v) = v := by
    intro v
    obtain ⟨i,rfl⟩ := s.surjective v
    rw [← hs.1, ← hs.1, inv₀]
  have lift (i j : I) (h : f₀ i = j) : f (s i) = s j :=
    (hs.1 i).symm.trans (congrArg s h)
  have fab := lift A B abf
  have fba := lift B A (abf ▸ inv₀ A)
  have fcd := lift C D cdf
  have fdc := lift D C (cdf ▸ inv₀ C)
  have qa := (hs.2 A).trans a₀
  have qb := (hs.2 B).trans b₀
  have qc := (hs.2 C).trans c₀
  have qd := (hs.2 D).trans d₀
  have ab := fun e : s A = s B => ab₀ (s.injective e)
  have ac := fun e : s A = s C => ac₀ (s.injective e)
  have ad := fun e : s A = s D => ad₀ (s.injective e)
  have bc := fun e : s B = s C => bc₀ (s.injective e)
  have bd := fun e : s B = s D => bd₀ (s.injective e)
  have cd := fun e : s C = s D => cd₀ (s.injective e)
  have cover : ∀ v, f v ≠ v → q v = false → q (f v) = false →
      v = s A ∨ v = s B ∨ v = s C ∨ v = s D := by
    intro v hn hq hqf
    obtain ⟨i,rfl⟩ := s.surjective v
    have nd : f₀ i ≠ i := fun e => hn (lift i i e)
    have hi := raw_cover i nd ((hs.2 i).symm.trans hq)
      ((hs.2 (f₀ i)).symm.trans ((congrArg q (hs.1 i)).trans hqf))
    rcases hi with e | e | e | e
    · exact Or.inl (congrArg s e)
    · exact Or.inr (Or.inl (congrArg s e))
    · exact Or.inr (Or.inr (Or.inl (congrArg s e)))
    · exact Or.inr (Or.inr (Or.inr (congrArg s e)))
  obtain ⟨vj, qj, qfj⟩ := valid s
  rcases cover _ vj qj qfj with chosen | chosen | chosen | chosen
  · exact conditional_half f₀ q₀ u f q inv pick (s A) (s B) (s C) (s D)
      ab ac ad bc bd cd fab fcd chosen qa qb qc qd paired raw_free mate_free cover
  · apply conditional_half f₀ q₀ u f q inv pick (s B) (s A) (s C) (s D)
      (Ne.symm ab) bc bd ac ad cd fba fcd chosen qb qa qc qd paired raw_free mate_free
    intro v hn hv hw
    have h := cover v hn hv hw
    tauto
  · apply conditional_half f₀ q₀ u f q inv pick (s C) (s D) (s A) (s B)
      cd (Ne.symm ac) (Ne.symm bc) (Ne.symm ad) (Ne.symm bd) ab fcd fab chosen qc qd qa qb paired raw_free mate_free
    intro v hn hv hw
    have h := cover v hn hv hw
    tauto
  · apply conditional_half f₀ q₀ u f q inv pick (s D) (s C) (s A) (s B)
      (Ne.symm cd) (Ne.symm ad) (Ne.symm bd) (Ne.symm ac) (Ne.symm bc) ab fdc fab chosen qd qc qa qb paired raw_free mate_free
    intro v hn hv hw
    have h := cover v hn hv hw
    tauto

end MatchingRectangleFloor.SeedFiber


namespace MatchingRectangleFloor.TripleSockets

def alice (x : Bool) : Fin 3 := if x then 2 else 0
def bob (y : Bool) : Fin 3 := if y then 2 else 1
def mate (x : Bool) : Equiv.Perm (Fin 3) := if x then Equiv.swap 0 1 else Equiv.swap 1 2

theorem atoms : (∀ x t, mate x (mate x t) = t) ∧
    (∀ x t, mate x t = t ↔ t = alice x) ∧
    (∀ x y, alice x = bob y ↔ x = true ∧ y = true) ∧
    (∀ x y t, mate x t ≠ t → ((bob y = t ∨ bob y = mate x t) ↔ ¬ (x = true ∧ y = true))) := by
  decide

variable {K : Type} [DecidableEq K]

def matching (x : K → Bool) : Equiv.Perm (K × Fin 3) :=
  { toFun := fun p => (p.1,mate (x p.1) p.2)
    invFun := fun p => (p.1,mate (x p.1) p.2)
    left_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _)
    right_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _) }

def pool (y : K → Bool) (r : K) (p : K × Fin 3) := p.1 = r ∨ p.2 ≠ bob (y p.1)

theorem exposed (x y : K → Bool) (r : K) (p : K × Fin 3)
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    p.1 = r ∨ x p.1 = true ∧ y p.1 = true := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  by_cases jr : j = r
  · exact Or.inl jr
  · right
    change j = r ∨ t ≠ bob (y j) at u
    change j = r ∨ mate (x j) t ≠ bob (y j) at v
    by_contra miss
    rcases (atoms.2.2.2 (x j) (y j) t act).mpr miss with a|b
    · exact (u.resolve_left jr) a.symm
    · exact (v.resolve_left jr) b.symm

/-- The deletion is accepted on an exposed edge exactly when that edge's
triple is the deleted one and the deleted triple is not a shared bit. -/
theorem accepts (x y : K → Bool) (r : K) (p : K × Fin 3) (edge : matching x p ≠ p) :
    ((r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p) ↔
      p.1 = r ∧ ¬ (x r = true ∧ y r = true) := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  change (((r,bob (y r)) = (j,t)) ∨ ((r,bob (y r)) = (j,mate (x j) t))) ↔ _
  by_cases jr : j = r
  · subst j
    simpa [Prod.mk.injEq] using atoms.2.2.2 (x r) (y r) t act
  · simp [Prod.mk.injEq,jr,Ne.symm jr]

theorem disjoint_forces_accept (x y : K → Bool) (r : K) (p : K × Fin 3)
    (disj : ∀ i, ¬ (x i = true ∧ y i = true))
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    (r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p := by
  apply (accepts x y r p edge).mpr
  exact ⟨(exposed x y r p edge u v).resolve_right (disj _), disj _⟩

end MatchingRectangleFloor.TripleSockets

namespace MatchingRectangleFloor.RawEdges
open TripleSockets
variable {K : Type} [DecidableEq K]

def record (y : K → Bool) (r : K) (z : K × Fin 3) : Bool :=
  decide (z.1 ≠ r ∧ z.2 = bob (y z.1))

theorem free (y : K → Bool) (r : K) (z : K × Fin 3) :
    record y r z = false ↔ pool y r z := by
  by_cases a : z.1=r <;> by_cases b : z.2=bob (y z.1) <;> simp [record,pool,a,b]

/-- Every nontrivial edge in a triple consists of z and its mate, whatever
endpoint z is chosen. -/
theorem classified : ∀ x (z t : Fin 3), mate x z ≠ z → mate x t ≠ t →
    t = z ∨ t = mate x z := by decide

/-- On a unique-intersection input and a deletion away from the intersection,
supply the raw four-edge-endpoint inputs of SeedFiber.half_of_raw_edges. -/
theorem exactly_two (x y : K → Bool) (r s : K) (rs : r ≠ s)
    (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    let f := matching x; let q := record y r; let u := (r,bob (y r))
    ∃ B C D : K × Fin 3, u ≠ B ∧ u ≠ C ∧ u ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      f u = B ∧ f C = D ∧ q u = false ∧ q B = false ∧ q C = false ∧ q D = false ∧
      ∀ p, f p ≠ p → q p = false → q (f p) = false → p=u ∨ p=B ∨ p=C ∨ p=D := by
  let f := matching x
  let q := record y r
  let u := (r,bob (y r))
  let C := (s,(1:Fin 3))
  change ∃ B C' D, u ≠ B ∧ u ≠ C' ∧ u ≠ D ∧ B ≠ C' ∧ B ≠ D ∧ C' ≠ D ∧
    f u = B ∧ f C' = D ∧ q u = false ∧ q B = false ∧ q C' = false ∧ q D = false ∧ _
  have bad : ¬ (x r = true ∧ y r = true) := fun h => rs ((one r).mp h)
  obtain ⟨xs,ys⟩ := (one s).mpr rfl
  have actR : mate (x r) (bob (y r)) ≠ bob (y r) := by
    intro eq
    exact bad ((atoms.2.2.1 _ _).mp ((atoms.2.1 _ _).mp eq).symm)
  have actS : mate (x s) 1 ≠ 1 := by rw [xs]; decide
  have same (p : K × Fin 3) : (f p).1=p.1 := rfl
  refine ⟨f u,C,f C,?_,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro h; exact actR (congrArg Prod.snd h).symm
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact actS (congrArg Prod.snd h).symm
  · exact (free y r _).mpr (Or.inl rfl)
  · exact (free y r _).mpr (Or.inl rfl)
  · apply (free y r _).mpr
    right
    change (1:Fin 3) ≠ bob (y s)
    rw [ys]; decide
  · apply (free y r _).mpr
    right
    change mate (x s) 1 ≠ bob (y s)
    rw [xs,ys]; decide
  · intro p active qa qb
    have e := exposed x y r p active ((free y r p).mp qa) ((free y r (f p)).mp qb)
    rcases p with ⟨j,t⟩
    have act : mate (x j) t ≠ t := fun h => active (Prod.ext rfl h)
    rcases e with jr | common
    · change j=r at jr
      subst j
      rcases classified (x r) (bob (y r)) t actR act with h|h
      · exact Or.inl (Prod.ext rfl h)
      · exact Or.inr (Or.inl (Prod.ext rfl h))
    · have eq := (one j).mp common
      subst j
      rcases classified (x s) 1 t actS act with h|h
      · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))

end MatchingRectangleFloor.RawEdges

namespace MatchingRectangleFloor.UniqueInput
open Finset
variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]

abbrev Seed (K V : Type) := K × Fin 3 ≃ V

def accepts (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (r : K) (e : Seed K V) : Bool :=
  SeedFiber.hit pick (TripleSockets.matching x) (RawEdges.record y r)
    (r,TripleSockets.bob (y r)) e

abbrev Valid (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V) :=
  ∀ r (e : Seed K V), let f := SeedFiber.matching (TripleSockets.matching x) e
    let q := SeedFiber.retained (RawEdges.record y r) e
    let j := pick f q; f j ≠ j ∧ q j = false ∧ q (f j) = false

theorem away (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V) (valid : Valid x y pick)
    (r s : K) (rs : r ≠ s) (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    2 * (univ.filter (fun e : Seed K V => accepts x y pick r e = true)).card =
      Fintype.card (Seed K V) := by
  let f := TripleSockets.matching x
  let q := RawEdges.record y r
  let u := (r,TripleSockets.bob (y r))
  have inv (i : K × Fin 3) : f (f i) = i := by
    rcases i with ⟨j,t⟩
    exact Prod.ext rfl (TripleSockets.atoms.1 (x j) t)
  obtain ⟨B,C,D,ab,ac,ad,bc,bd,cd,fab,fcd,qa,qb,qc,qd,cover⟩ :=
    RawEdges.exactly_two x y r s rs one
  change 2 * (univ.filter (fun e : Seed K V => SeedFiber.hit pick f q u e = true)).card = _
  apply SeedFiber.half_of_raw_edges f q inv u u B C D ab ac ad bc bd cd fab fcd qa qb qc qd
  · intro eq
    exact ab (eq.symm.trans fab)
  · exact qa
  · exact fab ▸ qb
  · exact cover
  · exact valid r

theorem at_intersection (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (s : K) (xs : x s = true) (ys : y s = true)
    (e : Seed K V) : accepts x y pick s e = false := by
  let f₀ := TripleSockets.matching x
  let q₀ := RawEdges.record y s
  let u := (s,TripleSockets.bob (y s))
  let f := SeedFiber.matching f₀ e
  let j := pick f (SeedFiber.retained q₀ e)
  have fixed : f₀ u = u := by
    change (s,TripleSockets.mate (x s) (TripleSockets.bob (y s))) = (s,TripleSockets.bob (y s))
    rw [xs,ys]
    exact congrArg (fun t : Fin 3 => (s,t)) (by decide : TripleSockets.mate true (TripleSockets.bob true) = TripleSockets.bob true)
  have fixed' : f (e u) = e u := by
    change e (f₀ (e.symm (e u))) = e u
    rw [e.symm_apply_apply, fixed]
  have active : f j ≠ j := (valid s e).1
  have no : ¬ (e u = j ∨ e u = f j) := by
    rintro (eq | eq)
    · exact active (by simpa only [eq] using fixed')
    · have h : e u = j := f.injective (fixed'.trans eq)
      exact active (by simpa only [h] using fixed')
  change decide (e u = j ∨ e u = f j) = false
  simp [no]

/-- At fixed input with its unique intersection s, the exact number of accepting
(index, relabeling) pairs, written as a sum over indices, is (k-1)|Seed|/2. -/
theorem one_intersection (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (s : K)
    (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    2 * (∑ r : K, (univ.filter (fun e : Seed K V => accepts x y pick r e = true)).card) =
      (Fintype.card K-1) * Fintype.card (Seed K V) := by
  let tally (r : K) := (univ.filter (fun e : Seed K V => accepts x y pick r e = true)).card
  change 2 * (∑ r, tally r) = _
  obtain ⟨xs,ys⟩ := (one s).mpr rfl
  have zero : tally s = 0 := by simp [tally,at_intersection x y pick valid s xs ys]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), zero, Nat.add_zero, Finset.mul_sum]
  calc
    _ = ∑ _r ∈ (univ.erase s), Fintype.card (Seed K V) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact away x y pick valid r s (Finset.ne_of_mem_erase hr) one
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ s)]

end MatchingRectangleFloor.UniqueInput

namespace MatchingRectangleFloor.UniqueInput
open Finset
variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]

theorem disjoint (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (disj : ∀ i, ¬ (x i = true ∧ y i = true))
    (r : K) (e : Seed K V) : accepts x y pick r e = true := by
  let f₀ := TripleSockets.matching x
  let q₀ := RawEdges.record y r
  let f := SeedFiber.matching f₀ e
  let q := SeedFiber.retained q₀ e
  let j := pick f q
  let p := e.symm j
  have ep : e p = j := e.apply_symm_apply j
  have mate : e (f₀ p) = f j := rfl
  obtain ⟨active, qj, qfj⟩ := valid r e
  have active₀ : f₀ p ≠ p := fun h => active (mate.symm.trans ((congrArg e h).trans ep))
  have free_p : q₀ p = false := qj
  have free_mate : q₀ (f₀ p) = false := by
    change q₀ (e.symm (e (f₀ p))) = false at qfj
    simpa only [e.symm_apply_apply] using qfj
  obtain h | h := TripleSockets.disjoint_forces_accept x y r p disj active₀
    ((RawEdges.free y r p).mp free_p) ((RawEdges.free y r (f₀ p)).mp free_mate)
  · change decide (_ ∨ _) = true
    exact decide_eq_true (Or.inl ((congrArg e h).trans ep))
  · change decide (_ ∨ _) = true
    exact decide_eq_true (Or.inr ((congrArg e h).trans mate))

theorem pair_count (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (s : K) (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    2 * (univ.filter (fun z : K × Seed K V => accepts x y pick z.1 z.2 = true)).card =
      (Fintype.card K-1) * Fintype.card (Seed K V) := by
  simpa only [Finset.card_filter, Fintype.sum_prod_type] using one_intersection x y pick valid s one

end MatchingRectangleFloor.UniqueInput


namespace MatchingRectangleFloor.SeedAverage
open Finset

/-- Per-input exact counting for the matching reduction gives a single
public seed working simultaneously for the entire unique-input distribution. -/
theorem deterministic_seed {S X : Type} [Fintype S] [Nonempty S] (unique : Finset X)
    (accept : S → X → Bool)
    (half : ∀ x∈unique, 2*(univ.filter (fun s => accept s x = true)).card ≤ Fintype.card S) :
    ∃ s, 2*(unique.filter (fun x => accept s x = true)).card ≤ unique.card := by
  by_contra h
  push_neg at h
  have large : Fintype.card S*unique.card <
      ∑ s, 2*(unique.filter (fun x => accept s x = true)).card := by
    have := Finset.sum_lt_sum_of_nonempty (s:=univ) Finset.univ_nonempty (fun s _ => h s)
    simpa [Nat.mul_comm] using this
  have small : (∑ x∈unique,2*(univ.filter (fun s => accept s x = true)).card) ≤
      Fintype.card S*unique.card := by
    have := sum_le_sum (s:=unique) (fun x hx => half x hx)
    simpa [Nat.mul_comm] using this
  have same : (∑ s, 2*(unique.filter (fun x => accept s x = true)).card) =
      ∑ x∈unique, 2*(univ.filter (fun s => accept s x = true)).card := by
    simp only [card_filter,mul_sum]
    rw [sum_comm]
  omega

end MatchingRectangleFloor.SeedAverage

namespace MatchingRectangleFloor.UniqueInput
open Finset
variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
  [Nonempty K] [Nonempty (Seed K V)]

/-- The test labels may represent distinct inputs or repeated copies of the same input.
One fixed seed accepts all disjoint boards on which the selector is valid, and
at most half the selected multiset of uniquely intersecting boards. -/
theorem one_seed {X : Type} (sample : Finset X) (left right : X → K → Bool)
    (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : ∀ a ∈ sample, Valid (left a) (right a) pick)
    (one : ∀ a ∈ sample, ∃ s, ∀ i, (left a i = true ∧ right a i = true) ↔ i=s) :
    ∃ z : K × Seed K V,
      (∀ (x y : K → Bool), Valid x y pick → (∀ i, ¬ (x i = true ∧ y i = true)) →
          accepts x y pick z.1 z.2 = true) ∧
      2 * (sample.filter (fun a => accepts (left a) (right a) pick z.1 z.2 = true)).card ≤ sample.card := by
  let test (z : K × Seed K V) (a : X) := accepts (left a) (right a) pick z.1 z.2
  obtain ⟨z,hz⟩ := SeedAverage.deterministic_seed sample test (by
    intro a ha
    obtain ⟨s,hs⟩ := one a ha
    change 2 * (univ.filter (fun z : K × Seed K V => accepts (left a) (right a) pick z.1 z.2 = true)).card ≤ _
    rw [pair_count (left a) (right a) pick (valid a ha) s hs,Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  exact ⟨z,fun x y hv hd => disjoint x y pick hv hd z.1 z.2,hz⟩

end MatchingRectangleFloor.UniqueInput
