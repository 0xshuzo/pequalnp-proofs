import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Pair8953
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

end Builder
end Pair8953
namespace Pair8953.Builder
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : Nat}

def atWire (C : Circuit) (x : Fin n → Bool) (i : Fin (n+C.size)) : Bool :=
  (C.wires (List.ofFn x)).getD i.val false

theorem fromBank (C : Circuit) (hC : FanInTwo C)
    {F : (Fin (n+C.size) → Bool) → Bool} {k : Nat} (hF : Bld (n+C.size) F k) :
    HasCircuitSize n (fun x => F (atWire C x)) (C.size+k) := by
  obtain ⟨gs,j,ok,len,_,ev⟩ := hF (n+C.size) le_rfl
  refine ⟨⟨C.gates ++ gs,j⟩,?_,?_,?_⟩
  · intro g hg
    change g ∈ C.gates ++ gs at hg
    rcases List.mem_append.mp hg with ha|hb
    · exact hC g ha
    · exact ok g hb
  · change (C.gates ++ gs).length ≤ C.gates.length + k
    rw [List.length_append]
    exact Nat.add_le_add_left len _
  · intro x
    change (wiresFrom (C.gates ++ gs) (List.ofFn x)).getD j false = _
    rw [wiresFrom_append]
    exact ev (wiresFrom C.gates (List.ofFn x)) (by simp [length_wiresFrom,Circuit.size])

-- The residual answer, both endpoints, one completed arm and the two
-- raw inputs of the remaining arm are physical wire indices in D.
def oneTap {m : Nat} (r u v a c d : Fin m) (x : Fin m → Bool) :=
  x r || ((x u && x a) || (x v && (x u || (x c || x d))))

theorem oneTapCost {m : Nat} (r u v a c d : Fin m) : Bld m (oneTap r u v a c d) 6 :=
  bld_or (bld_var r) (bld_or (bld_and (bld_var u) (bld_var a))
    (bld_and (bld_var v) (bld_or (bld_var u) (bld_or (bld_var c) (bld_var d)))))

def twoTaps {m : Nat} (r u v a b : Fin m) (x : Fin m → Bool) :=
  x r || ((x u && x a) || (x v && (x u || x b)))

theorem twoTapsCost {m : Nat} (r u v a b : Fin m) : Bld m (twoTaps r u v a b) 5 :=
  bld_or (bld_var r) (bld_or (bld_and (bld_var u) (bld_var a))
    (bld_and (bld_var v) (bld_or (bld_var u) (bld_var b))))

theorem obstruct (D : Circuit) (hD : FanInTwo D) (G : (Fin n → Bool) → Bool)
    (s : Nat) (minimal : ∀ k, HasCircuitSize n G k → s ≤ k)
    (r u v a c d : Fin (n+D.size))
    (ok : ∀ x, oneTap r u v a c d (atWire D x) = G x) : s < D.size+7 := by
  have small := fromBank D hD (oneTapCost r u v a c d)
  have eqn : (fun x => oneTap r u v a c d (atWire D x)) = G := funext ok
  rw [eqn] at small
  have := minimal _ small
  omega

end Pair8953.Builder
