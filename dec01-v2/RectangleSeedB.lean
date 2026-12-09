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

namespace MatchingRectangleFloor.MatchBoard
open Finset TripleSockets
variable {K : Type} [DecidableEq K] [Fintype K]

def retained (y : K → Bool) (r : K) : Finset (K × Fin 3) :=
  (univ.erase r).image (fun j => (j,bob (y j)))

theorem retained_card (y : K → Bool) (r : K) :
    (retained y r).card + 1 = Fintype.card K := by
  have inj : Function.Injective (fun j => (j,bob (y j))) := fun _ _ h => congrArg Prod.fst h
  have pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [retained,card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem pool_mem (y : K → Bool) (r : K) (z : K × Fin 3) :
    z∈(retained y r)ᶜ ↔ pool y r z := by
  rcases z with ⟨j,t⟩
  by_cases jr : j = r <;> by_cases jt : t = bob (y j) <;>
    simp_all [pool,retained,Prod.mk.injEq,eq_comm]

theorem pool_card (y : K → Bool) (r : K) :
    ((retained y r)ᶜ).card = 2*Fintype.card K+1 := by
  have hr := retained_card y r
  rw [card_compl,Fintype.card_prod,Fintype.card_fin]
  omega

def fixed_equiv (x : K → Bool) : {p // matching x p = p} ≃ K where
  toFun p := p.val.1
  invFun j := ⟨(j,alice (x j)),Prod.ext rfl ((atoms.2.1 _ _).mpr rfl)⟩
  left_inv := by
    rintro ⟨⟨j,t⟩,h⟩
    apply Subtype.ext
    change (j,alice (x j)) = (j,t)
    exact Prod.ext rfl (((atoms.2.1 _ _).mp (congrArg Prod.snd h)).symm)
  right_inv := by intro j; rfl

/-- A raw involution and the same involution after a public relabeling
have equally many fixed points. Completion can thus be chosen as a function
of the physical f alone, avoiding a seed-dependent splitting of the fiber. -/
def fixed_transport {R V : Type} (e : R ≃ V) (m : Equiv.Perm R) (f : Equiv.Perm V)
    (commute : ∀ r, e (m r) = f (e r)) : {r // m r = r} ≃ {v // f v = v} where
  toFun r := ⟨e r, (commute r).symm.trans (congrArg e r.property)⟩
  invFun v := ⟨e.symm v, e.injective (by rw [commute,e.apply_symm_apply]; exact v.property)⟩
  left_inv := by intro r; apply Subtype.ext; simp
  right_inv := by intro v; apply Subtype.ext; simp

/-- Transport the exact crossing hypothesis and answer along an arbitrary
public ground equivalence, in particular from the padded board into Fin m. -/
theorem relabel_game {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {L : Type} (e : U ≃ V)
    (leaf : Equiv.Perm V → Finset V × Finset V → L) (ans : L → V)
    (rect : ∀ a b (p q : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
      q.1.card+q.2.card=Fintype.card V+1 → leaf a p=leaf b q → leaf a q=leaf a p)
    (answer : ∀ a (p : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
        ans (leaf a p)∈p.1 ∧ a (ans (leaf a p))∈p.2) :
    ∃ (l : Equiv.Perm U → Finset U × Finset U → L) (s : L → U),
      (∀ a b (p q : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        q.1.card+q.2.card=Fintype.card U+1 → l a p=l b q → l a q=l a p) ∧
      (∀ a (p : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        s (l a p)∈p.1 ∧ a (s (l a p))∈p.2) := by
  let c (p : Finset U × Finset U) := (p.1.map e.toEmbedding,p.2.map e.toEmbedding)
  let t (a : Equiv.Perm U) := (e.symm.trans a).trans e
  have hc (p : Finset U × Finset U) (v : p.1.card+p.2.card=Fintype.card U+1) :
      (c p).1.card+(c p).2.card=Fintype.card V+1 := by
    simpa [c,← Fintype.card_congr e] using v
  refine ⟨fun a p => leaf (t a) (c p),fun i => e.symm (ans i),?_,?_⟩
  · intro a b p q hp hq eq
    exact rect _ _ _ _ (hc p hp) (hc q hq) eq
  · intro a p hp
    obtain ⟨x,y⟩ := answer (t a) (c p) (hc p hp)
    obtain ⟨z,hz,he⟩ := mem_map.mp x
    have link : e.symm (ans (leaf (t a) (c p))) = z := by rw [← he]; simp
    change e.symm (ans (leaf (t a) (c p))) ∈ p.1 ∧ a (e.symm (ans (leaf (t a) (c p)))) ∈ p.2
    rw [link]
    refine ⟨hz,?_⟩
    obtain ⟨z',hz',e'⟩ := mem_map.mp y
    have eq : z' = a z := e.injective (by simpa [t,link] using e')
    exact eq ▸ hz'

end MatchingRectangleFloor.MatchBoard

namespace MatchingRectangleFloor.PhysicalPairing
open Finset
variable {R D P : Type} [DecidableEq R]
abbrev V (R D P : Type) := R ⊕ (D ⊕ P)

/-- Pair the fixed points of the real involution to the dummies, and keep
all padding points fixed. The choice of g can depend on the real matching alone. -/
def hop (f : Equiv.Perm R) (g : {z // f z = z} ≃ D) : V R D P → V R D P
  | .inl r => if h : f r = r then .inr (.inl (g ⟨r,h⟩)) else .inl (f r)
  | .inr (.inl d) => .inl (g.symm d).val
  | .inr (.inr p) => .inr (.inr p)

theorem twice (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) (z : V R D P) : hop f g (hop f g z) = z := by
  rcases z with r | d
  · by_cases eq : f r = r
    · simp [hop,eq]
    · have h : f (f r) ≠ f r := fun t => eq (f.injective t)
      simp [hop,eq,Ne.symm eq,hinv]
  · rcases d with d|p
    · simp [hop,(g.symm d).property]
    · rfl

def permutation (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) : Equiv.Perm (V R D P) :=
  { toFun := hop f g, invFun := hop f g, left_inv := twice f hinv g, right_inv := twice f hinv g }

/-- The actual two sets queried on the two shores. U is the real pool left
after removing the retained markers. -/
def left [Fintype P] (U : Finset R) (w : R) : Finset (V R D P) :=
  (U.erase w).disjSum ((∅ : Finset D).disjSum (univ : Finset P))
def right (U : Finset R) : Finset (V R D P) := U.disjSum (∅ : Finset (D ⊕ P))

theorem exact_shores [Fintype P] (U : Finset R) (w : R) (hw : w∈U)
    (k : ℕ) (u : U.card = 2*k+1) :
    (left (D:=D) (P:=P) U w).card + (right (D:=D) (P:=P) U).card =
      4*k+Fintype.card P+1 := by
  simp [left,right,Finset.card_erase_of_mem hw,u]
  <;> omega

/-- Every valid returned index and its mate are real uncovered points of a
nontrivial real edge. Dummy edges and padding fixed points cannot be returned. -/
theorem valid_edge [Fintype P] (f : Equiv.Perm R) (g : {z // f z = z} ≃ D)
    (U : Finset R) (w : R) (z : V R D P)
    (hz : z∈left U w) (hy : hop f g z∈right U) :
    ∃ r : R, z = Sum.inl r ∧ f r ≠ r ∧ r∈U ∧ f r∈U := by
  rcases z with r|d
  · have l : r∈U.erase w := by simpa [left] using hz
    by_cases h : f r = r
    · simp [hop,h,right] at hy
    · have y : f r∈U := by simpa [hop,h,right] using hy
      exact ⟨r,rfl,h,(mem_erase.mp l).2,y⟩
  · rcases d with d|p
    · simp [left] at hz
    · simp [hop,right] at hy

end MatchingRectangleFloor.PhysicalPairing

namespace MatchingRectangleFloor.PhysicalSelector
open Finset PhysicalPairing
variable {R D P : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype D] [Fintype P]
variable {L : Type}

noncomputable def row (f : Equiv.Perm R) : Equiv.Perm (V R D P) := by
  classical
  exact if h : (∀ r, f (f r)=r) ∧ Fintype.card {r // f r = r} = Fintype.card D then
    permutation f h.1 (Fintype.equivOfCardEq h.2) else Equiv.refl _

def pool (q : R → Bool) : Finset R := univ.filter (fun r => q r = false)

noncomputable def w (q : R → Bool) : R := by
  classical
  exact if h : (pool q).Nonempty then h.choose else Classical.choice inferInstance

theorem mem_w (q : R → Bool) (h : (pool q).Nonempty) : w q∈pool q := by
  simpa [w,h] using h.choose_spec

noncomputable def col (q : R → Bool) : Finset (V R D P) × Finset (V R D P) :=
  (left (pool q) (w q),right (pool q))

/-- The selected real endpoint is computed just from the physical real
matching and marker record. The original leaf map and ans are fixed.
The same selector therefore works on every labeling in a conditional fiber. -/
noncomputable def pick
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool) : R :=
  match ans (leaf (row f) (col q)) with
  | .inl r => r
  | .inr _ => Classical.choice inferInstance

theorem valid
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool)
    (inv : ∀ r, f (f r)=r) (gcard : Fintype.card {r // f r=r} = Fintype.card D)
    (k : ℕ) (u : (pool q).card=2*k+1)
    (answer : ∀ π (b : Finset (V R D P) × Finset (V R D P)),
      b.1.card+b.2.card = 4*k+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2) :
    let j := pick leaf ans f q
    (ans (leaf (row f) (col q)) = Sum.inl j) ∧ f j ≠ j ∧ q j = false ∧ q (f j)=false := by
  classical
  have nonempty : (pool q).Nonempty := card_pos.mp (by omega)
  have both := answer (row f) (col q)
    (exact_shores (D:=D) (P:=P) (pool q) (w q) (mem_w q nonempty) k u)
  let z := ans (leaf (row f) (col q))
  have hz : z∈left (pool q) (w q) := both.1
  let g : {r // f r=r} ≃ D := Fintype.equivOfCardEq gcard
  have hy : hop f g z ∈ right (pool q) := by
    have h := both.2
    change row f z∈right (pool q) at h
    simpa [row,show (∀ r, f (f r)=r) ∧ Fintype.card {r // f r=r} = Fintype.card D from ⟨inv,gcard⟩,
      permutation,g] using h
  obtain ⟨r,er,act,qr,qf⟩ := valid_edge f g (pool q) (w q) z hz hy
  have sel : pick leaf ans f q = r := by
    have eq : ans (leaf (row f) (col q)) = Sum.inl r := er
    simp [pick,eq]
  dsimp only
  rw [sel]
  exact ⟨er,act,(mem_filter.mp qr).2,(mem_filter.mp qf).2⟩

end MatchingRectangleFloor.PhysicalSelector

namespace MatchingRectangleFloor.BoardInput
open Finset
variable {K V P L : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype P]
abbrev Board (K V P : Type) := PhysicalPairing.V V K P

/-- An arbitrary valid answer function on the padded board yields the fixed
physical selector, valid on all original bit inputs and all public seeds. -/
theorem valid (leaf : Equiv.Perm (Board K V P) → Finset (Board K V P) × Finset (Board K V P) → L)
    (ans : L → Board K V P)
    (answer : ∀ π (b : Finset (Board K V P) × Finset (Board K V P)),
      b.1.card+b.2.card = 4*Fintype.card K+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2)
    (x y : K → Bool) (r : K) (e : K×Fin 3 ≃ V) :
    let f := (e.symm.trans (TripleSockets.matching x)).trans e
    let q := fun i => RawEdges.record y r (e.symm i)
    let j := PhysicalSelector.pick leaf ans f q
    (ans (leaf (PhysicalSelector.row f) (PhysicalSelector.col q))=Sum.inl j) ∧
      f j ≠ j ∧ q j = false ∧ q (f j)=false := by
  classical
  let m := TripleSockets.matching x
  let f := (e.symm.trans m).trans e
  let q := fun i => RawEdges.record y r (e.symm i)
  have tr (z : K×Fin 3) : e (m z)=f (e z) := by simp [f]
  have invol (z : K×Fin 3) : m (m z)=z := by
    rcases z with ⟨i,t⟩
    exact Prod.ext rfl (TripleSockets.atoms.1 _ _)
  have inv (v : V) : f (f v)=v := by
    obtain ⟨z,rfl⟩ := e.surjective v
    rw [← tr, ← tr,invol]
  have gcard : Fintype.card {v // f v=v}=Fintype.card K := by
    have card := Fintype.card_congr (MatchBoard.fixed_transport e m f tr)
    exact card.symm.trans (Fintype.card_congr (MatchBoard.fixed_equiv x))
  have eq : PhysicalSelector.pool q = ((MatchBoard.retained y r)ᶜ).map e.toEmbedding := by
    ext v
    obtain ⟨z,rfl⟩ := e.surjective v
    simp [q,PhysicalSelector.pool,RawEdges.free]
    simpa only [Finset.mem_compl] using (MatchBoard.pool_mem y r z).symm
  have u : (PhysicalSelector.pool q).card=2*Fintype.card K+1 := by
    rw [eq,card_map,MatchBoard.pool_card]
  exact PhysicalSelector.valid leaf ans f q inv gcard _ u answer

end MatchingRectangleFloor.BoardInput



namespace MatchingRectangleFloor.FixedSeed

/-- A fixed seed converts a leaf into at most three disjoint accepting
rectangles. Bob supplies a three-way label telling which marked point was
removed. Once fixed, testing whether it is an endpoint is Alice-local. -/
theorem pullback {X Y R C L V : Type} [DecidableEq L] [DecidableEq V]
    (row : X → R) (col : Y → C) (leaf : R → C → L) (label : Y → Fin 3)
    (removed : Fin 3 → V) (leftEnd : L → V) (rightEnd : R → L → V)
    (rect : ∀ a b c e, leaf a c = leaf b e → leaf a e = leaf a c) :
    ∃ (U : L × Fin 3 → Set X) (W : L × Fin 3 → Set Y),
      (∀ x y, (removed (label y) = leftEnd (leaf (row x) (col y)) ∨
        removed (label y) = rightEnd (row x) (leaf (row x) (col y))) ↔
        ∃ k, x∈U k ∧ y∈W k) ∧
      (∀ k j x y, x∈U k → y∈W k → x∈U j → y∈W j → k=j) := by
  let U := fun k : L × Fin 3 => { x : X | (∃ y, leaf (row x) (col y)=k.1) ∧
    (removed k.2 = leftEnd k.1 ∨ removed k.2 = rightEnd (row x) k.1) }
  let W := fun k : L × Fin 3 => { y : Y | (∃ x, leaf (row x) (col y)=k.1) ∧ label y=k.2 }
  have get {k : L × Fin 3} {x : X} {y : Y} (ux : x∈U k) (wy : y∈W k) :
      leaf (row x) (col y) = k.1 := by
    obtain ⟨⟨a,ha⟩,_⟩ := ux
    obtain ⟨⟨b,hb⟩,_⟩ := wy
    exact (rect _ _ _ _ (ha.trans hb.symm)).trans ha
  refine ⟨U,W,?_,?_⟩
  · intro x y
    constructor
    · intro ok
      exact ⟨(leaf (row x) (col y),label y), ⟨⟨y,rfl⟩,ok⟩, ⟨⟨x,rfl⟩,rfl⟩⟩
    · rintro ⟨k,ux,wy⟩
      have h := get ux wy
      rw [h,show label y=k.2 from wy.2]
      exact ux.2
  · intro k j x y uk wk uj wj
    exact Prod.ext ((get uk wk).symm.trans (get uj wj)) (wk.2.symm.trans wj.2)

/-- Conditional on the fixed matching and deleted marker pool, this involution
interchanges the returned edge's two endpoints with the other edge's endpoints.
This yields the exact one-half bound under uniform sampling of the four points. -/
theorem four_endpoints {V : Type} [DecidableEq V] (a b c d : V)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    (([a,b,c,d].filter (fun u => decide (u=a ∨ u=b))).length = 2) ∧
    (([a,b,c,d].filter (fun u => decide (u=c ∨ u=d))).length = 2) := by
  simp [ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

end MatchingRectangleFloor.FixedSeed

namespace MatchingRectangleFloor.RectangleSeed
open Finset BoardInput
variable {K V P L : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype V] [DecidableEq V] [Nonempty V] [Fintype P]
  [Nonempty (UniqueInput.Seed K V)] [DecidableEq L]

theorem column_size (y : K → Bool) (r : K) (e : UniqueInput.Seed K V) :
    let q := SeedFiber.retained (RawEdges.record y r) e
    let b := PhysicalSelector.col (D:=K) (P:=P) q
    b.1.card+b.2.card = 4*Fintype.card K+Fintype.card P+1 := by
  classical
  let q := SeedFiber.retained (RawEdges.record y r) e
  have eq : PhysicalSelector.pool q = ((MatchBoard.retained y r)ᶜ).map e.toEmbedding := by
    ext v
    obtain ⟨z,rfl⟩ := e.surjective v
    simp [q,SeedFiber.retained,PhysicalSelector.pool,RawEdges.free]
    simpa only [Finset.mem_compl] using (MatchBoard.pool_mem y r z).symm
  have u : (PhysicalSelector.pool q).card=2*Fintype.card K+1 := by
    rw [eq,card_map,MatchBoard.pool_card]
  have ne : (PhysicalSelector.pool q).Nonempty := card_pos.mp (by omega)
  exact PhysicalPairing.exact_shores _ _ (PhysicalSelector.mem_w q ne) _ u

/-- On any finite sample of uniquely intersecting inputs, an arbitrary valid matching
leaf partition induces at most three pairwise disjoint accepting rectangles per leaf.
Every disjoint input is accepted, and at most half the unique sample is accepted. -/
theorem rectangles {X : Type} (sample : Finset X) (left right : X → K → Bool)
    (one : ∀ a ∈ sample, ∃ s, ∀ i, (left a i = true ∧ right a i = true) ↔ i=s)
    (leaf : Equiv.Perm (Board K V P) → Finset (Board K V P) × Finset (Board K V P) → L)
    (ans : L → Board K V P)
    (rect : ∀ a b (p q : Finset (Board K V P) × Finset (Board K V P)),
      p.1.card+p.2.card = 4*Fintype.card K+Fintype.card P+1 →
      q.1.card+q.2.card = 4*Fintype.card K+Fintype.card P+1 →
      leaf a p=leaf b q → leaf a q=leaf a p)
    (answer : ∀ π (b : Finset (Board K V P) × Finset (Board K V P)),
      b.1.card+b.2.card = 4*Fintype.card K+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2) :
    ∃ (hit : (K → Bool) → (K → Bool) → Bool) (U W : L × Fin 3 → Set (K → Bool)),
      (∀ x y, (∀ i, ¬ (x i = true ∧ y i = true)) → hit x y = true) ∧
      2 * (sample.filter (fun a => hit (left a) (right a) = true)).card ≤ sample.card ∧
      (∀ x y, hit x y = true ↔ ∃ k, x∈U k ∧ y∈W k) ∧
      (∀ k j x y, x∈U k → y∈W k → x∈U j → y∈W j → k=j) := by
  classical
  let pick := PhysicalSelector.pick leaf ans
  have valid (x y : K → Bool) : UniqueInput.Valid x y pick := fun r e =>
    (BoardInput.valid leaf ans answer x y r e).2
  obtain ⟨⟨r,e⟩,all,half⟩ := UniqueInput.one_seed sample left right pick (fun a _ => valid _ _) one
  let f (x : K → Bool) := SeedFiber.matching (TripleSockets.matching x) e
  let q (y : K → Bool) := SeedFiber.retained (RawEdges.record y r) e
  let board (y : K → Bool) := PhysicalSelector.col (D:=K) (P:=P) (q y)
  let ell (x y : K → Bool) := leaf (PhysicalSelector.row (f x)) (board y)
  let endpoint (l : L) : V := match ans l with
    | .inl v => v
    | .inr _ => Classical.choice inferInstance
  let erased (t : Fin 3) := e (r,t)
  let tag (y : K → Bool) := TripleSockets.bob (y r)
  have cross (a b c d : K → Bool) (h : ell a c = ell b d) : ell a d = ell a c :=
    rect _ _ _ _ (column_size (P:=P) c r e) (column_size (P:=P) d r e) h
  obtain ⟨U,W,hits,dj⟩ := FixedSeed.pullback (id : (K → Bool) → _) (id : (K → Bool) → _)
    ell tag erased endpoint (fun x l => f x (endpoint l)) cross
  refine ⟨fun x y => UniqueInput.accepts x y pick r e,U,W,fun x y h => all x y (valid x y) h,half,?_,dj⟩
  intro x y
  have ep : endpoint (ell x y) = pick (f x) (q y) := by
    have lift := (BoardInput.valid leaf ans answer x y r e).1
    change ans (ell x y) = Sum.inl (pick (f x) (q y)) at lift
    dsimp only [endpoint]
    rw [lift]
  simp only [UniqueInput.accepts,SeedFiber.hit,decide_eq_true_eq]
  have h := hits x y
  change (erased (tag y) = endpoint (ell x y) ∨ erased (tag y) = f x (endpoint (ell x y))) ↔ _ at h
  rw [ep] at h
  exact h

end MatchingRectangleFloor.RectangleSeed
