import PEqualNP.Defs
namespace PEqualNP.Outside.Forward137050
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

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def shift (hole raw k : ℕ) : ℕ := if k = hole then raw else if k < hole then k else k-1

def rename (hole raw : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (shift hole raw)⟩

private def val (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun k => w.getD k false)

private def Related (hole raw : ℕ) (a b : List Bool) : Prop :=
  ∀ k, a.getD k false = b.getD (shift hole raw k) false

private theorem start (w : List Bool) (raw : ℕ) (hr : raw < w.length) :
    Related w.length raw (w ++ [w.getD raw false]) w := by
  intro k
  by_cases h : k = w.length
  · subst k
    simp [shift]
  · rw [getD_snoc_ne _ _ _ _ h]
    by_cases hl : k < w.length
    · simp [shift,h,hl]
    · have hp : w.length ≤ k-1 := by omega
      simp only [shift,if_neg h,if_neg hl]
      rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ hp]

private theorem sameGate {hole raw : ℕ} {a b : List Bool}
    (rel : Related hole raw a b) (g : Gate) :
    val g a = val (rename hole raw g) b := by
  simp only [val,rename,List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun k _ => rel k)

private theorem next {hole raw : ℕ} {a b : List Bool} (v : Bool)
    (hr : raw < hole) (ht : hole ≤ b.length) (hl : a.length = b.length+1)
    (rel : Related hole raw a b) :
    Related hole raw (a++[v]) (b++[v]) := by
  intro k
  by_cases hk : k = a.length
  · subst k
    have h : shift hole raw a.length = b.length := by
      have ne : a.length ≠ hole := by omega
      have ge : ¬ a.length < hole := by omega
      simp only [shift,if_neg ne,if_neg ge]
      omega
    rw [h,getD_snoc_eq,getD_snoc_eq]
  · have h : shift hole raw k ≠ b.length := by
      by_cases eq : k=hole
      · simpa [shift,eq] using (show raw ≠ b.length by omega)
      · by_cases lt : k<hole
        · simpa [shift,eq,lt] using (show k ≠ b.length by omega)
        · simpa [shift,eq,lt] using (show k-1 ≠ b.length by omega)
    rw [getD_snoc_ne _ _ _ _ hk,getD_snoc_ne _ _ _ _ h]
    exact rel k

private theorem suffix (hole raw : ℕ) (hr : raw < hole)
    (gs : List Gate) (a b : List Bool) (ht : hole ≤ b.length)
    (hl : a.length = b.length+1) (rel : Related hole raw a b) :
    ∃ t : List Bool, wiresFrom gs a = a ++ t ∧
      wiresFrom (gs.map (rename hole raw)) b = b ++ t ∧
      Related hole raw (a++t) (b++t) := by
  induction gs generalizing a b with
  | nil => exact ⟨[],by simp [wiresFrom],by simp [wiresFrom],by simpa using rel⟩
  | cons g gs ih =>
    let v := val g a
    have hv : val (rename hole raw g) b = v := (sameGate rel g).symm
    obtain ⟨t,ha,hb,hh⟩ := ih (a++[v]) (b++[v]) (by simp;omega)
       (by simp;omega) (next v hr ht hl rel)
    refine ⟨v::t,?_,?_,by simpa [List.append_assoc] using hh⟩
    · change wiresFrom gs (a++[v]) = a++v::t
      simpa [List.append_assoc] using ha
    · change wiresFrom (gs.map (rename hole raw)) (b++[val (rename hole raw g) b]) = b++v::t
      rw [hv]
      simpa [List.append_assoc] using hb

private theorem readOr (w : List Bool) (a b : ℕ) :
    wiresFrom [⟨.or,[a,b]⟩] w = w++[w.getD a false || w.getD b false] := by
  simp [wiresFrom,GateOp.eval,List.getD]

def oldCircuit (pre post : List Gate) (raw p out : ℕ) : Circuit :=
  ⟨pre ++ [⟨.or,[raw,p]⟩] ++ post,out⟩

def forward (n : ℕ) (pre post : List Gate) (raw p out : ℕ) : Circuit :=
  let hole := n + pre.length
  ⟨pre ++ post.map (rename hole raw) ++ [⟨.or,[p,shift hole raw out]⟩],
        hole+post.length⟩

theorem gate_count (n : ℕ) (pre post : List Gate) (raw p out : ℕ) :
    (forward n pre post raw p out).size = (oldCircuit pre post raw p out).size := by
  simp [forward,oldCircuit,Circuit.size]

/-- An OR at a raw input can be moved to the output, even across a signed, shared suffix,
when its other operand implies the old output on every input. When that operand is false,
the old and new suffixes have exactly the same wire values. -/
theorem forward_correct (x : List Bool) (pre post : List Gate) (raw p out : ℕ)
    (hr : raw < x.length + pre.length) (hp : p < x.length+pre.length)
    (guard : (wiresFrom pre x).getD p false = true →
      (oldCircuit pre post raw p out).eval x = true) :
    (forward x.length pre post raw p out).eval x =
      (oldCircuit pre post raw p out).eval x := by
  let w := wiresFrom pre x
  let q := w.length
  have hw : w.length = x.length+pre.length := length_wiresFrom pre x
  let b := wiresFrom (post.map (rename q raw)) w
  have hb : b.length = q+post.length := by simpa only [b,q,List.length_map] using length_wiresFrom (post.map (rename q raw)) w
  have bp : b.getD p false = w.getD p false :=
    getD_wiresFrom _ _ _ (by omega)
  have hf : (forward x.length pre post raw p out).eval x =
      (b.getD p false || b.getD (shift q raw out) false) := by
    change (wiresFrom _ x).getD _ false = _
    simp only [forward]
    rw [wiresFrom_append,wiresFrom_append,←hw,readOr]
    change (b++[b.getD p false || b.getD (shift q raw out) false]).getD (q+post.length) false = _
    rw [←hb,getD_snoc_eq]
  rw [hf,bp]
  cases h : w.getD p false with
  | true => simp [guard h]
  | false =>
    simp only [Bool.false_or]
    obtain ⟨t,ha,hb',rel⟩ := suffix q raw (by omega) post
      (w++[w.getD raw false]) w (by rfl) (by simp) (start w raw (by omega))
    have ho : (oldCircuit pre post raw p out).eval x =
        (wiresFrom post (w++[w.getD raw false])).getD out false := by
      change (wiresFrom _ x).getD out false = _
      simp only [oldCircuit]
      rw [wiresFrom_append,wiresFrom_append,readOr]
      change (wiresFrom post (w++[w.getD raw false || w.getD p false])).getD out false = _
      rw [h,Bool.or_false]
    rw [ho,ha]
    change (wiresFrom (post.map (rename q raw)) w).getD (shift q raw out) false = _
    rw [hb']
    exact (rel out).symm

end PEqualNP.Outside.Forward137050
