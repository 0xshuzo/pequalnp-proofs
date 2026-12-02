import PEqualNP.Defs
namespace PlaneOrdered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

end PlaneOrdered
namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev Board := Finset V × Finset V
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
def independent (z : Board) := ∀ p ∈ z.1, ∀ l ∈ z.2, ¬Inc p l
def hit (z : Board) := ∃ p ∈ z.1, ∃ l ∈ z.2, Inc p l
def vec (z : Board) (i : Fin 26) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val ∈ z.1) else decide (Fin.ofNat 13 i.val ∈ z.2)
def tap (C : Circuit) (i : Nat) (z : Board) := (C.wires (List.ofFn (vec z))).getD i false
def positives (C : Circuit) (i j : Nat) := ∀ p l : V, Inc p l →
  tap C i ({p},{l})=true ∧ tap C j ({p},{l})=true
def negatives (C : Circuit) (i j : Nat) := ∀ z, Maximal independent z →
  tap C i z=false ∨ tap C j z=false
end Plane
namespace Plane.Terminal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Lower (s : Nat) := ∀ {C : Circuit} {i j : Nat}, Monotone2 C →
  positives C i j → negatives C i j → s≤C.size
def Host (pre : List Gate) (g : Gate) (post : List Gate) (o : Nat) : Circuit := ⟨pre++g::post,o⟩
def Prep (pre : List Gate) : Circuit := ⟨pre,0⟩
def stamp (pre : List Gate) := 26+pre.length
lemma earlier {pre g post o i} (hi : i<stamp pre) (z : Board) :
    tap (Host pre g post o) i z=tap (Prep pre) i z := by
  apply PlaneOrdered.wf_prefix
  simpa only [List.length_ofFn] using hi
lemma terminal {pre g post o} (z : Board) :
    tap (Host pre g post o) (stamp pre) z=g.op.eval (g.inputs.map fun i => tap (Prep pre) i z) := by
  change (PlaneOrdered.wf (pre++g::post) (List.ofFn (vec z))).getD (stamp pre) false=_
  have eq : pre++g::post=(pre++[g])++post := by simp
  rw [eq,PlaneOrdered.wf_prefix,PlaneOrdered.wf_snoc]
  · have len : (PlaneOrdered.wf pre (List.ofFn (vec z))).length=stamp pre := by simp [PlaneOrdered.wf_len,stamp]
    rw [←len,PlaneOrdered.getD_snoc_eq];rfl
  · simp [stamp]
lemma prepMono {pre g post o} (hm : Monotone2 (Host pre g post o)) : Monotone2 (Prep pre) := by
  intro v hv
  exact hm v (List.mem_append_left _ hv)

theorem surplus {s pre g post o b p}
    (low : Lower s) (hm : Monotone2 (Host pre g post o))
    (pos : positives (Prep pre) b p) (neg : negatives (Prep pre) b p) :
    s+1≤(Host pre g post o).size := by
  have count:=low (prepMono hm) pos neg
  change s≤pre.length at count
  simp [Host,Circuit.size];omega

end Plane.Terminal
namespace Plane.Terminal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem orAlternative {s pre post o b p q} (low : Lower s)
    (hm : Monotone2 (Host pre ⟨.or,[p,q]⟩ post o)) (hb : b<stamp pre)
    (hp : positives (Host pre ⟨.or,[p,q]⟩ post o) b (stamp pre))
    (hn : negatives (Host pre ⟨.or,[p,q]⟩ post o) b (stamp pre)) :
    s+1 ≤ (Host pre ⟨.or,[p,q]⟩ post o).size ∨
    ∃ a l a' l' : V, Inc a l ∧ Inc a' l' ∧ (a,l)≠(a',l') ∧
      tap (Prep pre) p ({a},{l})=false ∧ tap (Prep pre) q ({a},{l})=true ∧
      tap (Prep pre) p ({a'},{l'})=true ∧ tap (Prep pre) q ({a'},{l'})=false := by
  classical
  have flags (a l : V) (ed : Inc a l) := hp a l ed
  simp only [earlier hb,terminal,List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,
    id_eq,Bool.or_false,Bool.or_eq_true] at flags
  have neg (z : Board) (hz : Maximal independent z) := hn z hz
  simp only [earlier hb,terminal,List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,
    id_eq,Bool.or_false,Bool.or_eq_false_iff] at neg
  have np : negatives (Prep pre) b p := by
    intro z hz
    rcases neg z hz with h|h
    · exact Or.inl h
    · exact Or.inr h.1
  have nq : negatives (Prep pre) b q := by
    intro z hz
    rcases neg z hz with h|h
    · exact Or.inl h
    · exact Or.inr h.2
  by_cases fp : ∀ a l : V, Inc a l → tap (Prep pre) p ({a},{l})=true
  · exact Or.inl (surplus low hm (fun a l ed=>⟨(flags a l ed).1,fp a l ed⟩) np)
  by_cases fq : ∀ a l : V, Inc a l → tap (Prep pre) q ({a},{l})=true
  · exact Or.inl (surplus low hm (fun a l ed=>⟨(flags a l ed).1,fq a l ed⟩) nq)
  push_neg at fp fq
  obtain ⟨a,l,h,e⟩:=fp
  obtain ⟨a',l',h',e'⟩:=fq
  have p0 : tap (Prep pre) p ({a},{l})=false := by cases b : tap (Prep pre) p ({a},{l}) <;> simp_all
  have q0 : tap (Prep pre) q ({a'},{l'})=false := by cases b : tap (Prep pre) q ({a'},{l'}) <;> simp_all
  have q1 : tap (Prep pre) q ({a},{l})=true := (flags a l h).2.resolve_left (by simp [p0])
  have p1 : tap (Prep pre) p ({a'},{l'})=true := (flags a' l' h').2.resolve_right (by simp [q0])
  refine Or.inr ⟨a,l,a',l',h,h',?_,p0,q1,p1,q0⟩
  rintro eq
  cases eq
  contradiction
end Plane.Terminal
