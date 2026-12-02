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
namespace Plane.FanoutAlias
open PEqualNP.CircuitLowerBounds PlaneOrdered
def rd (s : List Bool) (i : Nat) := s.getD i false
def gate (g : Gate) (s : List Bool) := g.op.eval (g.inputs.map (rd s))
def remap (k a i : Nat) := if i<k then i else if i=k then a else i-1
def rename (k a : Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map (remap k a)⟩
def Agree (k a : Nat) (orig cut : List Bool) := ∀ i,rd orig i=rd cut (remap k a i)
lemma rd_snoc (s : List Bool) (v : Bool) (i : Nat) :
    rd (s++[v]) i = if i=s.length then v else rd s i := by
  rcases lt_trichotomy i s.length with h|h|h
  · rw [if_neg (by omega)];exact getD_snoc_lt _ _ _ h
  · subst i;rw [if_pos rfl];exact getD_snoc_eq _ _
  · rw [if_neg (by omega)];unfold rd;rw [getD_snoc_gt _ _ _ h,List.getD_eq_default _ _ (by omega)]
lemma agreeInit (w : List Bool) (a : Nat) : Agree w.length a (w++[rd w a]) w := by
  intro i
  rw [rd_snoc]
  rcases lt_trichotomy i w.length with h|h|h
  · simp [remap,h,show i≠w.length by omega]
  · subst i;simp [remap]
  · have ho : w.length≤i-1 := by omega
    simp only [remap,if_neg (show ¬i<w.length by omega),if_neg (show i≠w.length by omega)]
    unfold rd;rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ ho]
lemma agreeSnoc {k a : Nat} {s t : List Bool} (gap : s.length=t.length+1) (low : a<k) (valid : k≤t.length)
    (inv : Agree k a s t) (v : Bool) : Agree k a (s++[v]) (t++[v]) := by
  intro i
  rw [rd_snoc,rd_snoc]
  by_cases eq : i=s.length
  · subst i
    simp [remap,gap,show ¬ t.length+1<k by omega,show t.length+1≠k by omega]
  · have diff : remap k a i≠t.length := by unfold remap;split_ifs <;> omega
    rw [if_neg eq,if_neg diff]
    exact inv i
lemma run {k a : Nat} (gs : List Gate) (s t : List Bool) (gap : s.length=t.length+1) (low : a<k)
    (valid : k≤t.length) (agree : Agree k a s t) :
    Agree k a (wf gs s) (wf (gs.map (rename k a)) t) := by
  induction gs generalizing s t with
  | nil => exact agree
  | cons g gs ih =>
    have eq : gate g s=gate (rename k a g) t := by
      unfold gate rename
      congr 1
      simp only [List.map_map]
      exact List.map_congr_left (fun i _=>agree i)
    change Agree k a (wf gs (s++[gate g s])) (wf (gs.map (rename k a)) (t++[gate (rename k a g) t]))
    rw [←eq]
    exact ih _ _ (by simp [gap]) (by simp;omega) (agreeSnoc gap low valid agree _)

def fused (pre mid : List Gate) (a : Nat) := pre++mid.map (rename (Plane.Terminal.stamp pre) a)
lemma fusedLen (pre mid a) : (fused pre mid a).length=pre.length+mid.length := by simp [fused]
lemma fuseOn {pre mid : List Gate} {c a : Nat} (ha : a<Plane.Terminal.stamp pre) (z : Board)
    (off : tap (Plane.Terminal.Prep pre) c z=false) :
    Agree (Plane.Terminal.stamp pre) a
      (wf (pre++⟨.or,[c,a]⟩::mid) (List.ofFn (vec z)))
      (wf (fused pre mid a) (List.ofFn (vec z))) := by
  let w:=wf pre (List.ofFn (vec z))
  have len : w.length=Plane.Terminal.stamp pre := by simp [w,wf_len,Plane.Terminal.stamp]
  have zero : rd w c=false := off
  have eq : gate ⟨.or,[c,a]⟩ w=rd w a := by simp [gate,GateOp.eval,zero]
  change Agree _ _ (wf (pre++⟨.or,[c,a]⟩::mid) (List.ofFn (vec z))) (wf (pre++mid.map _) (List.ofFn (vec z)))
  have app (x y : List Gate) (input : List Bool) : wf (x++y) input=wf y (wf x input) := by simp [wf,List.foldl_append]
  rw [app,app]
  change Agree _ _ (wf mid (w++[gate ⟨.or,[c,a]⟩ w])) (wf (mid.map _) w)
  rw [eq]
  apply run _ _ _ (by simp) ha (by omega)
  simpa only [len] using agreeInit w a
end Plane.FanoutAlias
