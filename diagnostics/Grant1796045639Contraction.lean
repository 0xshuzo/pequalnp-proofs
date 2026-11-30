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
theorem envelope (p : W) (ps : List W) (mem : p ∈ ps) :
    subW (meet ps) p ∧ subW p (joinW ps) := by
  induction ps with
  | nil => simp at mem
  | cons a t ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst a
      simp only [meet, joinW, subW]
      bv_decide
    · obtain ⟨l,r⟩ := ih h
      unfold subW at l r ⊢
      simp only [meet, joinW]
      bv_decide
def step (d : Bounds) (f : Fiber) : Bounds :=
  let ps := f.domain.filter (good d f.mask)
  ⟨d.lo ||| (meet ps &&& f.mask), d.hi &&& (joinW ps ||| ~~~f.mask)⟩
theorem keep (d : Bounds) (f : Fiber) (x : W) (h : admits d x) (p : agrees f x) :
    admits (step d f) x := by
  obtain ⟨l,u⟩ := h
  have ok : good d f.mask (x &&& f.mask) = true := by
    apply decide_eq_true
    unfold subW at *
    bv_decide
  have mem : (x &&& f.mask) ∈ f.domain.filter (good d f.mask) := List.mem_filter.mpr ⟨p,ok⟩
  obtain ⟨lower,upper⟩ := envelope _ _ mem
  change subW (d.lo ||| (meet _ &&& f.mask)) x ∧ subW x (d.hi &&& (joinW _ ||| ~~~f.mask))
  unfold subW at *
  bv_decide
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
  bv_decide
def lock (f : Fiber) (p : W) : Bounds := ⟨p, p ||| ~~~f.mask⟩
theorem starts (f : Fiber) (x : W) : admits (lock f (x &&& f.mask)) x := by
  unfold admits lock subW
  bv_decide
theorem rootExclusion (f : Fiber) (fs : List Fiber)
    (allDead : ∀ p ∈ f.domain, dead (walk fs (lock f p)) = true) :
    ¬ ∃ x, agrees f x ∧ ∀ t ∈ fs, agrees t x := by
  rintro ⟨x,hx,hs⟩
  exact sound fs _ x (starts f x) hs (allDead _ hx)
end FiberContraction9341
