import PEqualNP.Defs
namespace Supplier9829
abbrev V := Fin 24
abbrev X := V → Bool
def goal (x : X) : Bool := (x 0 && x 15) || (x 0 && x 21) || (x 0 && x 23) || (x 1 && x 16) || (x 1 && x 22) || (x 2 && x 13) || (x 2 && x 17) || (x 2 && x 23) || (x 3 && x 13) || (x 3 && x 14) || (x 3 && x 18) || (x 4 && x 14) || (x 4 && x 15) || (x 4 && x 19) || (x 5 && x 13) || (x 5 && x 15) || (x 5 && x 16) || (x 5 && x 20) || (x 6 && x 14) || (x 6 && x 16) || (x 6 && x 17) || (x 6 && x 21) || (x 7 && x 15) || (x 7 && x 17) || (x 7 && x 18) || (x 7 && x 22) || (x 8 && x 16) || (x 8 && x 18) || (x 8 && x 19) || (x 8 && x 23) || (x 9 && x 17) || (x 9 && x 19) || (x 9 && x 20) || (x 10 && x 18) || (x 10 && x 20) || (x 10 && x 21) || (x 11 && x 13) || (x 11 && x 19) || (x 11 && x 21) || (x 11 && x 22) || (x 12 && x 14) || (x 12 && x 20) || (x 12 && x 22) || (x 12 && x 23)
def rest (r : X) : Bool := (r 0 && r 15) || (r 0 && r 21) || (r 0 && r 23) || (r 2 && r 13) || (r 2 && r 17) || (r 2 && r 23) || (r 3 && r 13) || (r 3 && r 14) || (r 3 && r 18) || (r 4 && r 14) || (r 4 && r 15) || (r 4 && r 19) || (r 5 && r 13) || (r 5 && r 15) || (r 5 && r 20) || (r 6 && r 14) || (r 6 && r 17) || (r 6 && r 21) || (r 7 && r 15) || (r 7 && r 17) || (r 7 && r 18) || (r 8 && r 18) || (r 8 && r 19) || (r 8 && r 23) || (r 9 && r 17) || (r 9 && r 19) || (r 9 && r 20) || (r 10 && r 18) || (r 10 && r 20) || (r 10 && r 21) || (r 11 && r 13) || (r 11 && r 19) || (r 11 && r 21) || (r 12 && r 14) || (r 12 && r 20) || (r 12 && r 23)
def U (r : X) : Bool := r 5 || r 6 || r 8
def Vv (r : X) : Bool := r 7 || r 11 || r 12


open PEqualNP.CircuitLowerBounds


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



open PEqualNP.MetaComplexity
def suffix (n h u v : Nat) : List Gate :=
  [⟨.or,[1,u]⟩, ⟨.or,[1,v]⟩, ⟨.and,[n,16]⟩, ⟨.and,[n+1,22]⟩,
   ⟨.or,[n+2,n+3]⟩, ⟨.or,[h,n+4]⟩]
theorem evalSix (w : List Bool) (h u v : ℕ) (hh : h < w.length) (hu : u < w.length)
    (hv : v < w.length) (h1 : 1 < w.length) (h16 : 16 < w.length) (h22 : 22 < w.length) :
    (wiresFrom (suffix w.length h u v) w).getD (w.length + 5) false =
    (w.getD h false || (((w.getD 1 false || w.getD u false) && w.getD 16 false) ||
                         ((w.getD 1 false || w.getD v false) && w.getD 22 false))) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < w.length → (w ++ t)[i]?.getD false = w[i]?.getD false := by
    intro t i hi
    rw [List.getElem?_append_left hi]
  simp [suffix,wiresFrom,GateOp.eval,A _ _ hh,A _ _ hu,A _ _ hv,A _ _ h1,A _ _ h16,A _ _ h22]

theorem dist (a b c : Bool) : ((a || b) && c) = ((a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> decide
theorem ports (x : X) :
    (rest x || (((x 1 || U x) && x 16) || ((x 1 || Vv x) && x 22))) = goal x := by
  unfold goal rest U Vv
  simp only [dist]
  ac_rfl
theorem finish (C : Circuit) (h u v : Nat) (legal : FanInTwo C) (cap : C.size ≤ 47)
    (hh : h < 24+C.gates.length) (hu : u < 24+C.gates.length) (hv : v < 24+C.gates.length)
    (heavy : ∀ x : X, (C.wires (List.ofFn x)).getD h false = rest x)
    (coeff : ∀ x : X, rest x = false →
       (C.wires (List.ofFn x)).getD u false = U x ∧ (C.wires (List.ofFn x)).getD v false = Vv x) :
    HasCircuitSize 24 goal 53 := by
  let n := 24+C.gates.length
  let D : Circuit := ⟨C.gates ++ suffix n h u v,n+5⟩
  refine ⟨D,?_,?_,?_⟩
  · intro g hg
    change g ∈ C.gates ++ suffix n h u v at hg
    rcases List.mem_append.mp hg with old | added
    · exact legal g old
    · simp only [suffix,List.mem_cons,List.not_mem_nil,or_false] at added
      rcases added with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · change (C.gates ++ suffix n h u v).length ≤ 53
    have kc : C.gates.length ≤ 47 := cap
    simp only [suffix,List.length_append,List.length_cons,List.length_nil] <;> omega
  · intro x
    let w := C.wires (List.ofFn x)
    have ln : w.length = n := by
      change (wiresFrom C.gates (List.ofFn x)).length = _
      simp [length_wiresFrom,n]
    have pin (j : V) : w.getD j.val false = x j := by
      change (wiresFrom C.gates (List.ofFn x)).getD j.val false = _
      rw [getD_wiresFrom C.gates _ _ (by simpa using j.isLt)]
      rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
      rw [List.getElem_ofFn]
    have h1 : 1 < w.length := by rw [ln]; dsimp [n]; omega
    have h16 : 16 < w.length := by rw [ln]; dsimp [n]; omega
    have h22 : 22 < w.length := by rw [ln]; dsimp [n]; omega
    change (wiresFrom (C.gates ++ suffix n h u v) (List.ofFn x)).getD (n+5) false = _
    rw [wiresFrom_append]
    change (wiresFrom (suffix n h u v) w).getD (n+5) false = _
    rw [← ln,evalSix w h u v (by simpa [ln,n] using hh) (by simpa [ln,n] using hu) (by simpa [ln,n] using hv) h1 h16 h22]
    have p1 : w.getD 1 false = x 1 := pin 1
    have p16 : w.getD 16 false = x 16 := pin 16
    have p22 : w.getD 22 false = x 22 := pin 22
    have hp : w.getD h false = rest x := heavy x
    rw [p1,p16,p22,hp,← ports x]
    cases hr : rest x with
    | true => simp
    | false =>
      obtain ⟨pu,pv⟩ := coeff x hr
      change w.getD u false = _ at pu
      change w.getD v false = _ at pv
      rw [pu,pv]
end Supplier9829
