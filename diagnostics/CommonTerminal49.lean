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
abbrev Scalar (s : Nat) := ∀ (C : Circuit) (w : Nat), Monotone2 C → 26≤w →
  (∀ a l : V, Inc a l → tap C w ({a},{l})=true) →
  (∀ z,Maximal independent z → tap C w z=false) → s≤C.size
def commonNet (pre : List Gate) (c a b : Nat) : Circuit :=
  Host (pre++[⟨.and,[a,b]⟩]) ⟨.or,[c,stamp pre]⟩ [] (stamp (pre++[⟨.and,[a,b]⟩]))
lemma commonSize (pre c a b) : (commonNet pre c a b).size=pre.length+2 := by simp [commonNet,Host,Circuit.size];omega
lemma commonMono {pre c a b} (hm : Monotone2 (Prep pre)) : Monotone2 (commonNet pre c a b) := by
  intro g hg
  have mem : g∈(pre++[⟨.and,[a,b]⟩])++[⟨.or,[c,stamp pre]⟩] := hg
  rcases List.mem_append.mp mem with left|right
  · rcases List.mem_append.mp left with h|h
    · exact hm g h
    · obtain rfl:=List.mem_singleton.mp h
      exact ⟨Or.inl rfl,Nat.le_refl 2⟩
  · obtain rfl:=List.mem_singleton.mp right
    exact ⟨Or.inr rfl,Nat.le_refl 2⟩
lemma commonEval {pre c a b} (hc : c<stamp pre) (z : Board) :
    tap (commonNet pre c a b) (commonNet pre c a b).output z=
    ((tap (Prep pre) c z || tap (Prep pre) a z) && (tap (Prep pre) c z || tap (Prep pre) b z)) := by
  let ab : Gate := ⟨.and,[a,b]⟩
  change tap (Host (pre++[ab]) ⟨.or,[c,stamp pre]⟩ [] _) (stamp (pre++[ab])) z=_
  rw [terminal]
  change ((tap (Prep (pre++[ab])) c z) || ((tap (Prep (pre++[ab])) (stamp pre) z) || false))=_
  have eqc : tap (Prep (pre++[ab])) c z=tap (Prep pre) c z :=
    earlier (g:=ab) (post:=[]) (o:=0) hc z
  have eqa : tap (Prep (pre++[ab])) (stamp pre) z = (tap (Prep pre) a z && (tap (Prep pre) b z && true)) :=
    terminal (pre:=pre) (g:=ab) (post:=[]) (o:=0) z
  rw [eqc,eqa]
  cases tap (Prep pre) c z <;> cases tap (Prep pre) a z <;> cases tap (Prep pre) b z <;> rfl
/-- If two OR factors share a physical prefix wire, the last two paid slots can
compute their meet by distributivity. The original tap fanouts are unrestricted. -/
theorem commonTransfer {s i j c a b : Nat} {C : Circuit} {pre : List Gate} (low : Scalar s)
    (room : pre.length+2≤C.size) (hm : Monotone2 (Prep pre)) (hc : c<stamp pre)
    (hp : positives C i j) (hn : negatives C i j)
    (hi : ∀ z,tap C i z=(tap (Prep pre) c z || tap (Prep pre) a z))
    (hj : ∀ z,tap C j z=(tap (Prep pre) c z || tap (Prep pre) b z)) : s≤C.size := by
  let D:=commonNet pre c a b
  have hit (z : Board) : tap D D.output z = (tap C i z && tap C j z) := by
    rw [hi,hj]
    exact commonEval hc z
  have bound : s≤D.size := by
    apply low D D.output (commonMono hm) (by change 26≤stamp (pre++[_]);simp [stamp])
    · intro p l h
      rw [hit,Bool.and_eq_true]; exact hp p l h
    · intro z hz
      rw [hit]
      rcases hn z hz with h|h <;> simp [h]
  exact (by simpa only [D,commonSize] using bound : s≤pre.length+2) |>.trans room
end Plane.Terminal
