import PEqualNP.Defs
namespace FiberContraction9341
abbrev W := BitVec 168
def subW (a b : W) := (a &&& b) = a
instance (a b : W) : Decidable (subW a b) := by unfold subW; infer_instance
structure Bounds where
  lo : W
  hi : W
structure Fiber where
  mask : W
  domain : List W
def admits (d : Bounds) (x : W) := subW d.lo x ∧ subW x d.hi
def agrees (f : Fiber) (x : W) := (x &&& f.mask) ∈ f.domain
def good (d : Bounds) (m p : W) := decide (subW (d.lo &&& m) p ∧ subW p d.hi)
def meet : List W → W
  | [] => ~~~(0 : W)
  | p :: ps => p &&& meet ps
def joinW : List W → W
  | [] => 0
  | p :: ps => p ||| joinW ps
private theorem env1Bits : ∀ (a : Bool) (b : Bool) (c : Bool), (((a && b) && a) = (a && b)) ∧ ((a && (a || c)) = a) := by decide +kernel
private theorem env1 (a b c : W) : (((a &&& b) &&& a) = (a &&& b)) ∧ ((a &&& (a ||| c)) = a) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (env1Bits (a.getLsbD j) (b.getLsbD j) (c.getLsbD j)).1
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (env1Bits (a.getLsbD j) (b.getLsbD j) (c.getLsbD j)).2
private theorem env2Bits : ∀ (a : Bool) (b : Bool) (p : Bool) (c : Bool), ((b && p) = b) → ((p && c) = p) → (((a && b) && p) = (a && b)) ∧ ((p && (a || c)) = p) := by decide +kernel
private theorem env2 (a b p c : W) (h0 : ((b &&& p) = b)) (h1 : ((p &&& c) = p)) : (((a &&& b) &&& p) = (a &&& b)) ∧ ((p &&& (a ||| c)) = p) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have b0 := congrArg (fun t : W => t.getLsbD j) h0
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b0
    have b1 := congrArg (fun t : W => t.getLsbD j) h1
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b1
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (env2Bits (a.getLsbD j) (b.getLsbD j) (p.getLsbD j) (c.getLsbD j) b0 b1).1
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have b0 := congrArg (fun t : W => t.getLsbD j) h0
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b0
    have b1 := congrArg (fun t : W => t.getLsbD j) h1
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b1
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (env2Bits (a.getLsbD j) (b.getLsbD j) (p.getLsbD j) (c.getLsbD j) b0 b1).2
private theorem okBits : ∀ (l : Bool) (x : Bool) (u : Bool) (m : Bool), ((l && x) = l) → ((x && u) = x) → (((l && m) && (x && m)) = (l && m)) ∧ (((x && m) && u) = (x && m)) := by decide +kernel
private theorem ok (l x u m : W) (h0 : ((l &&& x) = l)) (h1 : ((x &&& u) = x)) : (((l &&& m) &&& (x &&& m)) = (l &&& m)) ∧ (((x &&& m) &&& u) = (x &&& m)) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have b0 := congrArg (fun t : W => t.getLsbD j) h0
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b0
    have b1 := congrArg (fun t : W => t.getLsbD j) h1
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b1
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (okBits (l.getLsbD j) (x.getLsbD j) (u.getLsbD j) (m.getLsbD j) b0 b1).1
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have b0 := congrArg (fun t : W => t.getLsbD j) h0
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b0
    have b1 := congrArg (fun t : W => t.getLsbD j) h1
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b1
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (okBits (l.getLsbD j) (x.getLsbD j) (u.getLsbD j) (m.getLsbD j) b0 b1).2
private theorem newBoundsBits : ∀ (l : Bool) (x : Bool) (u : Bool) (m : Bool) (a : Bool) (b : Bool), ((l && x) = l) → ((x && u) = x) → ((a && (x && m)) = a) → (((x && m) && b) = (x && m)) → (((l || (a && m)) && x) = (l || (a && m))) ∧ ((x && (u && (b || (!m)))) = x) := by
  intro l x u m a b
  cases l <;> cases x <;> cases u <;> cases m <;> cases a <;> cases b <;> decide
private theorem newBounds (l x u m a b : W) (h0 : ((l &&& x) = l)) (h1 : ((x &&& u) = x)) (h2 : ((a &&& (x &&& m)) = a)) (h3 : (((x &&& m) &&& b) = (x &&& m))) : (((l ||| (a &&& m)) &&& x) = (l ||| (a &&& m))) ∧ ((x &&& (u &&& (b ||| (~~~m)))) = x) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have b0 := congrArg (fun t : W => t.getLsbD j) h0
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b0
    have b1 := congrArg (fun t : W => t.getLsbD j) h1
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b1
    have b2 := congrArg (fun t : W => t.getLsbD j) h2
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b2
    have b3 := congrArg (fun t : W => t.getLsbD j) h3
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b3
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (newBoundsBits (l.getLsbD j) (x.getLsbD j) (u.getLsbD j) (m.getLsbD j) (a.getLsbD j) (b.getLsbD j) b0 b1 b2 b3).1
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have b0 := congrArg (fun t : W => t.getLsbD j) h0
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b0
    have b1 := congrArg (fun t : W => t.getLsbD j) h1
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b1
    have b2 := congrArg (fun t : W => t.getLsbD j) h2
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b2
    have b3 := congrArg (fun t : W => t.getLsbD j) h3
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b3
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (newBoundsBits (l.getLsbD j) (x.getLsbD j) (u.getLsbD j) (m.getLsbD j) (a.getLsbD j) (b.getLsbD j) b0 b1 b2 b3).2
private theorem throughBits : ∀ (a : Bool) (x : Bool) (b : Bool), ((a && x) = a) → ((x && b) = x) → ((a && b) = a) := by decide +kernel
private theorem through (a x b : W) (h0 : ((a &&& x) = a)) (h1 : ((x &&& b) = x)) : ((a &&& b) = a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have b0 := congrArg (fun t : W => t.getLsbD j) h0
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b0
  have b1 := congrArg (fun t : W => t.getLsbD j) h1
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] at b1
  simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (throughBits (a.getLsbD j) (x.getLsbD j) (b.getLsbD j) b0 b1)
private theorem lockedBits : ∀ (x : Bool) (m : Bool), (((x && m) && x) = (x && m)) ∧ ((x && ((x && m) || (!m))) = x) := by decide +kernel
private theorem locked (x m : W) : (((x &&& m) &&& x) = (x &&& m)) ∧ ((x &&& ((x &&& m) ||| (~~~m))) = x) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (lockedBits (x.getLsbD j) (m.getLsbD j)).1
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using (lockedBits (x.getLsbD j) (m.getLsbD j)).2
theorem envelope (p : W) (ps : List W) (mem : p ∈ ps) :
    subW (meet ps) p ∧ subW p (joinW ps) := by
  induction ps with
  | nil => simp at mem
  | cons a t ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst a
      simp only [meet, joinW, subW]
      exact env1 _ _ _
    · obtain ⟨l,r⟩ := ih h
      unfold subW at l r ⊢
      simp only [meet, joinW]
      exact env2 _ _ _ _ l r
def step (d : Bounds) (f : Fiber) : Bounds :=
  let ps := f.domain.filter (good d f.mask)
  ⟨d.lo ||| (meet ps &&& f.mask), d.hi &&& (joinW ps ||| ~~~f.mask)⟩
theorem keep (d : Bounds) (f : Fiber) (x : W) (h : admits d x) (p : agrees f x) :
    admits (step d f) x := by
  obtain ⟨l,u⟩ := h
  have ok : good d f.mask (x &&& f.mask) = true := by
    apply decide_eq_true
    unfold subW at *
    exact ok _ _ _ _ l u
  have mem : (x &&& f.mask) ∈ f.domain.filter (good d f.mask) := List.mem_filter.mpr ⟨p,ok⟩
  obtain ⟨lower,upper⟩ := envelope _ _ mem
  change subW (d.lo ||| (meet _ &&& f.mask)) x ∧ subW x (d.hi &&& (joinW _ ||| ~~~f.mask))
  unfold subW at *
  exact newBounds _ _ _ _ _ _ l u lower upper
def walk (fs : List Fiber) (d : Bounds) := fs.foldl step d
theorem walks (fs : List Fiber) (d : Bounds) (x : W) (h : admits d x)
    (p : ∀ f ∈ fs, agrees f x) : admits (walk fs d) x := by
  induction fs generalizing d with
  | nil => exact h
  | cons f fs ih =>
    exact ih (step d f) (keep d f x h (p f (by simp))) (fun g hg => p g (by simp [hg]))
def dead (d : Bounds) := decide (¬subW d.lo d.hi)
theorem sound (fs : List Fiber) (d : Bounds) (x : W) (h : admits d x)
    (p : ∀ f ∈ fs, agrees f x) (closed : dead (walk fs d) = true) : False := by
  have z := walks fs d x h p
  obtain ⟨l,u⟩ := z
  have neg := of_decide_eq_true closed
  apply neg
  unfold subW at *
  exact through _ _ _ l u
def lock (f : Fiber) (p : W) : Bounds := ⟨p, p ||| ~~~f.mask⟩
theorem starts (f : Fiber) (x : W) : admits (lock f (x &&& f.mask)) x := by
  unfold admits lock subW
  exact locked _ _
theorem rootExclusion (f : Fiber) (fs : List Fiber)
    (allDead : ∀ p ∈ f.domain, dead (walk fs (lock f p)) = true) :
    ¬ ∃ x, agrees f x ∧ ∀ t ∈ fs, agrees t x := by
  rintro ⟨x,hx,hs⟩
  exact sound fs _ x (starts f x) hs (allDead _ hx)
end FiberContraction9341
