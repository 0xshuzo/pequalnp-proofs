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
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat}
abbrev BFun (n : Nat) := (Fin n → Bool) → Bool
abbrev graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : BFun n := graphFun G ∅
def shore (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) := decide (∃ j, G.Adj i j)
def restrictB (P : Fin n → Bool) (x : Fin n → Bool) (i : Fin n) := P i && x i
theorem holds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graph G x = true ↔ ∃ a b, G.Adj a b ∧ x a=true ∧ x b=true := by simp [graph,graphFun]
theorem splitMask (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (apart : ∀ i j k, G.Adj i j → ¬ H.Adj i k) :
    (∀ i, ¬ (shore G i=true ∧ shore H i=true)) ∧
    (∀ x, graph (G ⊔ H) (restrictB (shore G) x) = graph G x) ∧
    (∀ x, graph (G ⊔ H) (restrictB (shore H) x) = graph H x) := by
  have div (i : Fin n) : ¬(shore G i=true ∧ shore H i=true) := by
    simp only [shore,decide_eq_true_eq]
    rintro ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    exact apart i j k hj hk
  refine ⟨div,?_,?_⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [holds, holds]
    simp only [restrictB,Bool.and_eq_true] 
    constructor
    · rintro ⟨a,b,(ab|ab),⟨ga,xa⟩,gb,xb⟩
      · exact ⟨a,b,ab,xa,xb⟩
      · exact (div a ⟨ga,decide_eq_true ⟨b,ab⟩⟩).elim
    · rintro ⟨a,b,ab,xa,xb⟩
      exact ⟨a,b,Or.inl ab,⟨decide_eq_true ⟨b,ab⟩,xa⟩,decide_eq_true ⟨a,ab.symm⟩,xb⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [holds, holds]
    simp only [restrictB,Bool.and_eq_true]
    constructor
    · rintro ⟨a,b,(ab|ab),⟨ha,xa⟩,hb,xb⟩
      · exact (div a ⟨decide_eq_true ⟨b,ab⟩,ha⟩).elim
      · exact ⟨a,b,ab,xa,xb⟩
    · rintro ⟨a,b,ab,xa,xb⟩
      exact ⟨a,b,Or.inr ab,⟨decide_eq_true ⟨b,ab⟩,xa⟩,decide_eq_true ⟨a,ab.symm⟩,xb⟩
theorem nonconstant (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edge : ∃ a b, G.Adj a b) : graph G (fun _ => true) ≠ graph G (fun _ => false) := by
  obtain ⟨a,b,e⟩ := edge
  have T := (holds G (fun _ => true)).2 ⟨a,b,e,rfl,rfl⟩
  simp [T,graph,graphFun]
inductive Tree (n : Nat) where
  | raw (i : Fin n)
  | bin (isOr : Bool) (l r : Tree n)
def opB (o a b : Bool) := bif o then a || b else a && b
def Tree.val : Tree n → BFun n
  | .raw i,x => x i
  | .bin o l r,x => opB o (l.val x) (r.val x)
def Tree.cost : Tree n → Nat
  | .raw _ => 0
  | .bin _ l r => l.cost+r.cost+1
def fuse (o : Bool) : Option (Tree n) → Option (Tree n) → Option (Tree n)
  | some l,some r => some (.bin o l r)
  | l,none => bif o then l else none
  | none,r => bif o then r else none
def Tree.cut (P : Fin n → Bool) : Tree n → Option (Tree n)
  | .raw i => bif P i then some (.raw i) else none
  | .bin o l r => fuse o (l.cut P) (r.cut P)
def mass : Option (Tree n) → Nat | none => 0 | some t => t.cost+1
def resVal : Option (Tree n) → BFun n | none,_ => false | some t,x => t.val x
theorem fuse_price (o : Bool) (a b : Option (Tree n)) :
    mass (fuse o a b) ≤ mass a+mass b := by
  cases a <;> cases b <;> cases o <;> simp [fuse,mass,Tree.cost] <;> omega
theorem fuse_sem (o : Bool) (a b : Option (Tree n)) (x : Fin n → Bool) :
    resVal (fuse o a b) x = opB o (resVal a x) (resVal b x) := by
  cases a <;> cases b <;> cases o <;> simp [fuse,resVal,Tree.val,opB]
theorem cut_sem (p : Fin n → Bool) (t : Tree n) (x : Fin n → Bool) :
    resVal (t.cut p) x = t.val (restrictB p x) := by
  induction t with
  | raw i => cases hp:p i <;> simp [Tree.cut,Tree.val,restrictB,hp,resVal]
  | bin o a b ha hb => simp only [Tree.cut,Tree.val,fuse_sem,ha,hb]
theorem both_price (p q : Fin n → Bool) (apart : ∀ i, ¬ (p i=true ∧ q i=true)) (t : Tree n) :
    mass (t.cut p)+mass (t.cut q) ≤ t.cost+1 := by
  induction t with
  | raw i =>
    have d := apart i
    cases hp:p i <;> cases hq:q i <;> simp_all [Tree.cut,Tree.cost,mass]
  | bin o a b ha hb =>
    have l := fuse_price o (a.cut p) (b.cut p)
    have r := fuse_price o (a.cut q) (b.cut q)
    simp only [Tree.cut,Tree.cost]
    omega
theorem buildTree (t : Tree n) : Builder.Bld n t.val t.cost := by
  induction t with
  | raw i => exact Builder.bld_var i
  | bin o a b ha hb =>
    cases o
    · exact Builder.bld_and ha hb
    · exact Builder.bld_or ha hb
theorem extract (P : Fin n → Bool) (t : Tree n) (f : BFun n)
    (spec : ∀ x, t.val (restrictB P x)=f x) (live : f (fun _ => true) ≠ f (fun _ => false)) :
    ∃ a, t.cut P=some a ∧ HasCircuitSize n f a.cost := by
  have h (x) := (cut_sem P t x).trans (spec x)
  cases eq : t.cut P with
  | none =>
    exfalso
    apply live
    rw [←h,←h,eq]
    rfl
  | some a =>
    refine ⟨a,rfl,Builder.bld_hasCircuitSize (Builder.bld_congr (buildTree a) ?_)⟩
    intro x
    simpa only [eq,resVal] using h x
theorem formula_split (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (apart : ∀ i j k, G.Adj i j → ¬ H.Adj i k)
    (eg : ∃ a b,G.Adj a b) (eh : ∃ a b,H.Adj a b)
    (t : Tree n) (s : Nat) (small : t.cost ≤ s) (spec : ∀ x, t.val x=graph (G⊔H) x) :
    ∃ u v, u+v+1 ≤ s ∧ HasCircuitSize n (graph G) u ∧ HasCircuitSize n (graph H) v := by
  obtain ⟨disj,one,two⟩ := splitMask G H apart
  obtain ⟨a,ha,ca⟩ := extract (shore G) t _ (fun x => (spec _).trans (one x)) (nonconstant G eg)
  obtain ⟨b,hb,cb⟩ := extract (shore H) t _ (fun x => (spec _).trans (two x)) (nonconstant H eh)
  have k := both_price _ _ disj t
  simp only [ha,hb,mass] at k
  exact ⟨_,_,by omega,ca,cb⟩
end PEqualNP.Outside.L_meta_18539
