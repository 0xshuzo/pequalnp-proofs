import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_48506_aux.Bank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
deriving instance DecidableEq for GateOp
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
def signal (s : List Bool) (k : Nat) := s.getD k false
def atGate (g : Gate) (s : List Bool) := g.op.eval (g.inputs.map (signal s))
def Rel (s t : List Bool) := ∀ i,signal s i=true → signal t i=true
def Mono (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
theorem snoc_signal (s : List Bool) (v : Bool) (i : Nat) :
    signal (s++[v]) i = if i=s.length then v else signal s i := by
  unfold signal
  rcases lt_trichotomy i s.length with h|h|h
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · subst i
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]

lemma wAppend (a b : List Gate) (w : List Bool) : W (a++b) w=W b (W a w) := by simp [W,List.foldl_append]
lemma wLength (a : List Gate) (w : List Bool) : (W a w).length=w.length+a.length := by
  induction a generalizing w with
  | nil => simp [W]
  | cons g a ih => change (W a (w++[atGate g w])).length=_; rw [ih]; simp; omega

def tapGate (ρ : Nat → Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩
def compareBits (dir a b : Bool) : Prop :=
  if dir then a = true → b = true else b = true → a = true
def cutOrder (dir : Bool) (K : Nat → Prop) (ρ : Nat → Nat) (s t : List Bool) :=
  ∀ i, K i → compareBits dir (signal s i) (signal t (ρ i))
def aligned (K : Nat → Prop) (ρ : Nat → Nat) (a b : Nat) :=
  ∀ i, K i → ∀ j, (ρ i = b+j ↔ i = a+j)
lemma evalMono {g : Gate} (mono : Mono g) (f h : Nat → Bool)
    (ord : ∀ i∈g.inputs, f i = true → h i = true) :
    g.op.eval (g.inputs.map f)=true → g.op.eval (g.inputs.map h)=true := by
  rcases mono.1 with eq|eq
  · simp only [eq,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
    intro all v hv
    obtain ⟨k,hk,rfl⟩ := hv
    exact ord k hk (all _ ⟨k,hk,rfl⟩)
  · simp only [eq,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨v,⟨k,hk,rfl⟩,on⟩
    exact ⟨_,⟨k,hk,rfl⟩,ord k hk on⟩

lemma tap_eval (ρ : Nat → Nat) (g : Gate) (t : List Bool) :
    atGate (tapGate ρ g) t = g.op.eval (g.inputs.map (fun i => signal t (ρ i))) := by
  simp [atGate,tapGate,List.map_map,Function.comp_def]

def retainedOrder (K : Nat → Prop) (s t : List Bool) :=
  ∀ i, K i → signal s i=true → signal t i=true

theorem retainedSnoc {K : Nat → Prop} {s t : List Bool} (hlen : s.length=t.length) (h : retainedOrder K s t)
    {a b : Bool} (ab : a=true → b=true) : retainedOrder K (s++[a]) (t++[b]) := by
  intro i hi
  rw [snoc_signal,snoc_signal,hlen]
  split
  · exact ab
  · exact h i hi

theorem retainedTape {K} (gs : List Gate) (mono : ∀ g∈gs,Mono g)
    (uses : ∀g∈gs,∀j∈g.inputs,K j) {s t : List Bool}
    (hlen : s.length=t.length) (h : retainedOrder K s t) :
    retainedOrder K (W gs s) (W gs t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    change retainedOrder K (W gs (s++[atGate g s])) (W gs (t++[atGate g t]))
    apply ih (fun q hq=>mono q (by simp [hq])) (fun q hq=>uses q (by simp [hq]))
      (by simp [hlen])
    exact retainedSnoc hlen h (evalMono (mono _ (by simp)) _ _ (fun j hj => h j (uses g (by simp) j hj)))

theorem notAgainstOrder {K} {g : Gate} (hop : g.op=.not) (use : ∀j∈g.inputs,K j)
    {s t : List Bool} (h : retainedOrder K s t) : atGate g t=true → atGate g s=true := by
  unfold atGate
  rw [hop]
  cases he : g.inputs with
  | nil => simp [GateOp.eval]
  | cons j js =>
    have step := h j (use j (by simp [he]))
    simp [GateOp.eval] at *
    cases h1 : signal s j <;> cases h2 : signal t j <;> simp_all

theorem zeroOrOneInversion {K : Nat → Prop} (pre post : List Gate) (gate : Gate)
    (before : ∀g∈pre,Mono g) (after : ∀g∈post,Mono g)
    (u : ∀g∈pre,∀j∈g.inputs,K j) (v : ∀g∈post,∀j∈g.inputs,K j)
    (ug : ∀j∈gate.inputs,K j) (ng : gate.op=.not) (a b c d : List Bool)
    (lab : a.length=b.length) (mid : b.length=c.length) (lcd : c.length=d.length)
    (ab : retainedOrder K a b) (bc : retainedOrder K b c) (cd : retainedOrder K c d) :
    let gates := pre++gate::post
    retainedOrder K (W gates a) (W gates b) ∨ retainedOrder K (W gates c) (W gates d) := by
  dsimp only
  simp only [wAppend]
  let A:=W pre a
  let B:=W pre b
  let C:=W pre c
  let D:=W pre d
  have ab' := retainedTape pre before u lab ab
  have bc' := retainedTape pre before u mid bc
  have cd' := retainedTape pre before u lcd cd
  have anti := notAgainstOrder ng ug bc'
  change atGate gate C=true → atGate gate B=true at anti
  change retainedOrder K (W post (A++[atGate gate A])) (W post (B++[atGate gate B])) ∨
    retainedOrder K (W post (C++[atGate gate C])) (W post (D++[atGate gate D]))
  by_cases q : atGate gate B=true
  · left
    apply retainedTape post after v (by simp [A,B,wLength,lab])
    exact retainedSnoc (by simp [A,B,wLength,lab]) ab' (fun _=>q)
  · right
    apply retainedTape post after v (by simp [C,D,wLength,lcd])
    exact retainedSnoc (by simp [C,D,wLength,lcd]) cd' (fun z=>(q (anti z)).elim)
end PEqualNP.Outside.L_meta_48506_aux.Bank
