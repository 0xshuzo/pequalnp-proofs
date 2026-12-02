import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_18539
namespace Builder
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2


theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp


theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD (i : ℕ) false = x i := by simp


def Bld (n : ℕ) (F : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ m, n ≤ m → ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length ≤ s ∧
    out < m + gs.length ∧ ∀ w : List Bool, w.length = m →
      (wiresFrom gs w).getD out false = F (fun i => w.getD i false)

theorem bld_mono {n : ℕ} {F : (Fin n → Bool) → Bool} {s s' : ℕ} (h : Bld n F s) (hs : s ≤ s') :
    Bld n F s' := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, le_trans len hs, ho, ev⟩

theorem bld_congr {n : ℕ} {F H : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s)
    (e : ∀ x, F x = H x) : Bld n H s := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, len, ho, fun w hw => by rw [ev w hw, e]⟩

theorem bld_var {n : ℕ} (i : Fin n) : Bld n (fun x => x i) 0 := by
  intro m hm
  refine ⟨[], i, by simp, le_rfl, by simp; omega, ?_⟩
  intro w _
  simp [wiresFrom]

theorem bld_bin {n : ℕ} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (c : Bool → Bool → Bool) (hc : ∀ a b, op.eval [a, b] = c a b)
    {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1) (h2 : Bld n H s2) :
    Bld n (fun x => c (F x) (H x)) (s1 + s2 + 1) := by
  intro m hm
  obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ := h1 m hm
  obtain ⟨gs2, o2, ok2, len2, ho2, ev2⟩ := h2 (m + gs1.length) (by omega)
  refine ⟨gs1 ++ gs2 ++ [⟨op, [o1, o2]⟩], m + gs1.length + gs2.length, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact ok1 g hg
    · exact ok2 g hg
    · subst hg; rcases hop with h | h <;> simp [Ok, h]
  · simp; omega
  · simp; omega
  · intro w hw
    rw [wiresFrom_append, wiresFrom_append]
    set v := wiresFrom gs1 w with hv
    have lv : v.length = m + gs1.length := by rw [hv, length_wiresFrom, hw]
    set u := wiresFrom gs2 v with hu
    have lu : u.length = m + gs1.length + gs2.length := by rw [hu, length_wiresFrom, lv]
    have step : wiresFrom [⟨op, [o1, o2]⟩] u
        = u ++ [op.eval ([o1, o2].map fun i => u.getD i false)] := rfl
    rw [step, ← lu, getD_snoc_eq]
    simp only [List.map_cons, List.map_nil, hc]
    have e1 : u.getD o1 false = F (fun i => w.getD i false) := by
      rw [hu, getD_wiresFrom _ _ _ (by omega), hv, ev1 w hw]
    have e2 : u.getD o2 false = H (fun i => w.getD i false) := by
      rw [hu, ev2 v lv]
      congr 1
      funext i
      rw [hv, getD_wiresFrom _ _ _ (by have := i.2; omega)]
    rw [e1, e2]

theorem bld_or {n : ℕ} {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x || H x) (s1 + s2 + 1) :=
  bld_bin GateOp.or (Or.inr rfl) (· || ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_and {n : ℕ} {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x && H x) (s1 + s2 + 1) :=
  bld_bin GateOp.and (Or.inl rfl) (· && ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_hasCircuitSize {n : ℕ} {F : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s) :
    HasCircuitSize n F s := by
  obtain ⟨gs, out, ok, len, _, ev⟩ := h n le_rfl
  refine ⟨⟨gs, out⟩, ok, len, ?_⟩
  intro x
  have e := ev (List.ofFn x) (by simp)
  simp only [Circuit.eval, wires_eq, e]
  congr 1
  funext i
  exact getD_ofFn x i


end Builder
end PEqualNP.Outside.L_meta_18539
namespace PEqualNP.Outside.L_meta_18539.Builder
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def shift (n m i : Nat) := if i<n then i else m+(i-n)
def moved (n m : Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map (shift n m)⟩
def Preserved (n m : Nat) (a w : List Bool) := n≤a.length ∧ w.length=m+(a.length-n) ∧
  ∀ i,a.getD i false=w.getD (shift n m i) false
theorem injectShift {n m} (hn : n≤m) : Function.Injective (shift n m) := by
  intro i j
  simp only [shift]
  split <;> split <;> omega
theorem getDother {α} (w : List α) (s d : α) (i : Nat) (ne : i≠w.length) :
    (w++[s]).getD i d=w.getD i d := by
  by_cases lt : i<w.length
  · exact List.getD_append _ _ _ _ lt
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]
theorem stepMove {n m} (hn : n≤m) (g : Gate) {a w : List Bool} (h : Preserved n m a w) :
    Preserved n m (a++[g.op.eval (g.inputs.map fun i => a.getD i false)])
      (w++[(moved n m g).op.eval ((moved n m g).inputs.map fun i => w.getD i false)]) := by
  obtain ⟨ha,hw,eq⟩ := h
  have E : (moved n m g).op.eval ((moved n m g).inputs.map fun i => w.getD i false)=
      g.op.eval (g.inputs.map fun i => a.getD i false) := by
    simp only [moved,List.map_map,Function.comp_def,eq]
  rw [E]
  have next : shift n m a.length = w.length := by simp [shift,Nat.not_lt.mpr ha,hw]
  refine ⟨by simp; omega,by simp; omega,?_⟩
  intro i
  by_cases ne : i=a.length
  · subst i
    rw [next,getD_snoc_eq,getD_snoc_eq]
  · have other : shift n m i ≠ w.length := fun bad => ne (injectShift hn (bad.trans next.symm))
    rw [getDother _ _ _ _ ne,getDother _ _ _ _ other,eq]
theorem tapeMove {n m} (hn : n≤m) (gs : List Gate) (a w : List Bool) (h : Preserved n m a w) :
    Preserved n m (wiresFrom gs a) (wiresFrom (gs.map (moved n m)) w) := by
  induction gs generalizing a w with
  | nil => exact h
  | cons g gs ih => exact ih _ _ (stepMove hn g h)

theorem portable {n : Nat} {f : (Fin n → Bool) → Bool} {s : Nat}
    (can : HasCircuitSize n f s) (nonzero : ∃ x,f x=true) : Bld n f s := by
  obtain ⟨C,ok,sz,spec⟩ := can
  have valid : C.output<n+C.gates.length := by
    by_contra! bad
    obtain ⟨x,hx⟩ := nonzero
    have ch := spec x
    change (wiresFrom C.gates (List.ofFn x)).getD C.output false=f x at ch
    rw [List.getD_eq_default _ _ (by simpa [length_wiresFrom] using bad),hx] at ch
    contradiction
  intro m hn
  refine ⟨C.gates.map (moved n m),shift n m C.output,?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    simpa [Ok,moved] using ok q hq
  · simpa only [Circuit.size,List.length_map] using sz
  · simp only [List.length_map,shift]
    split <;> omega
  · intro w hw
    let x (i : Fin n) := w.getD i.val false
    have init : Preserved n m (List.ofFn x) w := by
      refine ⟨by simp,by simp [hw],?_⟩
      intro i
      by_cases hi : i<n
      · simp [x,shift,hi]
      · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp [shift,hi,hw])]
    exact ((tapeMove hn C.gates _ w init).2.2 C.output).symm.trans (spec x)

theorem bldNot {n s} {f : (Fin n → Bool) → Bool} (h : Bld n f s) :
    Bld n (fun x => !f x) (s+1) := by
  intro m hn
  obtain ⟨gs,o,ok,len,valid,out⟩ := h m hn
  refine ⟨gs++[⟨.not,[o]⟩],m+gs.length,?_,by simp; omega,by simp,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with e|e
    · exact ok g e
    · obtain rfl := List.mem_singleton.mp e
      simp [Ok]
  · intro w hw
    rw [wiresFrom_append]
    change ((wiresFrom gs w)++[((GateOp.not).eval [(wiresFrom gs w).getD o false])]).getD (m+gs.length) false=_
    rw [show m+gs.length=(wiresFrom gs w).length by simp [length_wiresFrom,hw],getD_snoc_eq,out w hw]
    simp [GateOp.eval]

theorem dualUpper {n a b} {f g : (Fin n → Bool) → Bool}
    (cf : HasCircuitSize n (fun x => !f x) a) (cg : HasCircuitSize n (fun x => !g x) b)
    (nf : ∃ x,f x=false) (ng : ∃ x,g x=false) : HasCircuitSize n (fun x => f x || g x) (a+b+2) := by
  obtain ⟨x,hx⟩ := nf
  obtain ⟨y,hy⟩ := ng
  have p := portable cf ⟨x,by simp [hx]⟩
  have q := portable cg ⟨y,by simp [hy]⟩
  have joint := bldNot (bld_and p q)
  exact bld_hasCircuitSize (bld_congr joint (by intro z; cases f z <;> cases g z <;> rfl))

theorem polarityNecessary {n} (f g : (Fin n → Bool) → Bool) (negF : ∃ x,f x=false) (negG : ∃ x,g x=false)
    (direct : ∀ s, HasCircuitSize n (fun x => f x || g x) s →
      ∃ u v, u+v+1≤s ∧ HasCircuitSize n f u ∧ HasCircuitSize n g v)
    {a b} (p : HasCircuitSize n (fun x => !f x) a) (q : HasCircuitSize n (fun x => !g x) b) :
    HasCircuitSize n f a ∨ HasCircuitSize n g b := by
  obtain ⟨u,v,budget,hf,hg⟩ := direct _ (dualUpper p q negF negG)
  by_cases h : u≤a
  · obtain ⟨C,ok,cost,ev⟩ := hf
    exact Or.inl ⟨C,ok,cost.trans h,ev⟩
  · obtain ⟨C,ok,cost,ev⟩ := hg
    exact Or.inr ⟨C,ok,cost.trans (by omega),ev⟩

end PEqualNP.Outside.L_meta_18539.Builder
namespace PEqualNP.Outside.L_meta_18539.Builder
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
private theorem edgeOn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graphFun G ∅ x=true ↔ ∃ a b, G.Adj a b ∧ x a=true ∧ x b=true := by simp [graphFun]

theorem eitherPositive (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (direct : ∀ s, HasCircuitSize n (graphFun (G ⊔ H) ∅) s →
      ∃ u v, u+v+1≤s ∧ HasCircuitSize n (graphFun G ∅) u ∧ HasCircuitSize n (graphFun H ∅) v)
    {a b} (p : HasCircuitSize n (fun x => !graphFun G ∅ x) a)
    (q : HasCircuitSize n (fun x => !graphFun H ∅ x) b) :
    HasCircuitSize n (graphFun G ∅) a ∨ HasCircuitSize n (graphFun H ∅) b := by
  have eq : graphFun (G ⊔ H) ∅=fun x => graphFun G ∅ x || graphFun H ∅ x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [edgeOn,Bool.or_eq_true]
    constructor
    · rintro ⟨i,j,(e|e),xi,xj⟩
      · exact Or.inl ⟨i,j,e,xi,xj⟩
      · exact Or.inr ⟨i,j,e,xi,xj⟩
    · rintro (⟨i,j,e,xi,xj⟩|⟨i,j,e,xi,xj⟩)
      · exact ⟨i,j,Or.inl e,xi,xj⟩
      · exact ⟨i,j,Or.inr e,xi,xj⟩
  rw [eq] at direct
  exact polarityNecessary _ _ ⟨fun _ => false,by simp [graphFun]⟩
    ⟨fun _ => false,by simp [graphFun]⟩ direct p q
end PEqualNP.Outside.L_meta_18539.Builder
