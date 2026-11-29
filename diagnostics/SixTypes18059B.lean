import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18059
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 42
abbrev Flag := Fin 14
def mask (i : Flag) := 148193411399 ||| (([693637218693,214750724172,43100670213,2201724715076,429513539622,10838245382,214756769811,412337856832,154640061441,1718003696225,1387274437386,3436007392450,3436108316976,1168315262978] : List ℕ).getD i.val 0)
def pinned (i : Flag) (a : V) := (mask i).testBit a.val
def floor (i : Flag) := if i.val<4 then 58 else if i.val<9 then 53 else 49
def inc (a b : V) : Prop := a.val<21 ∧ 21≤b.val ∧ (b.val+21-a.val)%21 ∈ ([0,5,7,17,20] : List ℕ)
instance (a b : V) : Decidable (inc a b) := by unfold inc; infer_instance
def edge (i : Flag) (a b : V) : Prop := pinned i a=false ∧ pinned i b=false ∧ (inc a b ∨ inc b a)
instance (i : Flag) (a b : V) : Decidable (edge i a b) := by unfold edge; infer_instance
def plain (x : V→Bool) : Prop := ∃ a b, inc a b ∧ x a=true ∧ x b=true
def permitted (i : Flag) (x : V→Bool) : Prop := ∀ a, pinned i a=true → x a=false
def observes (i : Flag) (C : Circuit) : Prop := ∀ x, permitted i x → (C.eval (List.ofFn x)=true ↔ plain x)
def evalBoard (i : Flag) (x : V→Bool) : Prop := ∃ a b, edge i a b ∧ x a=true ∧ x b=true
theorem onSlice (i : Flag) (x : V→Bool) (ok : permitted i x) : plain x ↔ evalBoard i x := by
  have live (v : V) (h : x v=true) : pinned i v=false := by
    cases b : pinned i v with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (h.symm.trans (ok v b)))
  constructor
  · rintro ⟨a,b,inc,xa,xb⟩
    exact ⟨a,b,⟨live a xa,live b xb,Or.inl inc⟩,xa,xb⟩
  · rintro ⟨a,b,⟨_,_,h|h⟩,xa,xb⟩
    · exact ⟨a,b,h,xa,xb⟩
    · exact ⟨b,a,h,xb,xa⟩

def graph (i : Flag) : SimpleGraph V where
  Adj := edge i
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun v h => by rcases h.2.2 with h|h <;> unfold inc at h <;> omega⟩
instance (i : Flag) : DecidableRel (graph i).Adj := fun a b => inferInstanceAs (Decidable (edge i a b))
theorem graphTruth (i : Flag) (x : V→Bool) :
    NestedCover.graphFun (graph i) ∅ x=true ↔ evalBoard i x := by
  simp [NestedCover.graphFun,evalBoard,graph] <;> exact decide_eq_true_iff
def rep (i : Flag) : Flag := ((#[0,0,0,0,4,4,6,7,7,9,10,10,9,10] : Array Flag)[i.val]?).getD 0
def maps : Array (Array V) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],#[0,1,2,6,13,17,7,16,8,10,4,3,20,9,19,15,11,5,18,12,14,24,22,28,31,34,38,21,23,27,30,32,41,33,26,36,37,39,25,29,40,35],#[0,1,2,3,14,17,6,11,7,12,19,8,9,20,4,15,16,5,18,10,13,21,22,23,24,34,38,31,28,29,40,32,35,33,25,37,36,39,26,27,30,41],#[0,1,2,11,10,17,6,3,7,13,9,16,19,4,20,15,8,5,18,14,12,27,22,28,24,38,34,29,23,31,30,32,36,33,25,41,35,37,26,21,40,39],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],#[0,1,2,3,14,17,5,11,6,12,19,7,9,20,4,8,16,15,18,10,13,21,22,23,24,31,33,39,28,29,40,34,35,37,25,32,36,38,26,27,30,41],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],#[0,1,2,11,20,5,6,16,8,19,13,3,14,12,10,15,7,17,18,9,4,27,22,28,24,25,26,21,23,39,40,31,41,33,37,36,35,38,34,29,30,32],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],#[0,1,2,11,10,17,3,6,8,13,9,16,19,4,20,15,7,5,18,14,12,27,22,28,24,31,34,29,23,39,30,32,36,33,25,41,35,37,26,21,38,40],#[0,1,2,16,5,6,8,11,9,4,13,7,14,10,12,15,3,17,18,20,19,29,22,23,24,26,25,31,28,21,30,33,35,36,38,32,41,37,34,27,39,40],#[0,1,2,7,13,17,3,16,6,10,4,8,20,9,19,15,11,5,18,12,14,39,22,28,24,34,31,21,23,27,30,32,41,33,26,36,37,38,25,29,40,35]]
def perm (i : Flag) (v : V) : V := ((maps[i.val]!)[v.val]?).getD 0
def elem (i : Flag) := i.val ∈ ([0,4,6,7,9,10] : List Nat)
instance (i : Flag) : Decidable (elem i) := by unfold elem; infer_instance
set_option maxHeartbeats 3000000 in
private theorem layout0 : (∀ a b : V, edge 0 a b ↔ edge (rep 0) (perm 0 a) (perm 0 b)) ∧ (∀ a : V, pinned 0 a = pinned (rep 0) (perm 0 a)) ∧ (∀ a : V, ∃ b, perm 0 b=a) ∧ (floor 0=floor (rep 0)) ∧ elem (rep 0) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout1 : (∀ a b : V, edge 1 a b ↔ edge (rep 1) (perm 1 a) (perm 1 b)) ∧ (∀ a : V, pinned 1 a = pinned (rep 1) (perm 1 a)) ∧ (∀ a : V, ∃ b, perm 1 b=a) ∧ (floor 1=floor (rep 1)) ∧ elem (rep 1) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout2 : (∀ a b : V, edge 2 a b ↔ edge (rep 2) (perm 2 a) (perm 2 b)) ∧ (∀ a : V, pinned 2 a = pinned (rep 2) (perm 2 a)) ∧ (∀ a : V, ∃ b, perm 2 b=a) ∧ (floor 2=floor (rep 2)) ∧ elem (rep 2) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout3 : (∀ a b : V, edge 3 a b ↔ edge (rep 3) (perm 3 a) (perm 3 b)) ∧ (∀ a : V, pinned 3 a = pinned (rep 3) (perm 3 a)) ∧ (∀ a : V, ∃ b, perm 3 b=a) ∧ (floor 3=floor (rep 3)) ∧ elem (rep 3) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout4 : (∀ a b : V, edge 4 a b ↔ edge (rep 4) (perm 4 a) (perm 4 b)) ∧ (∀ a : V, pinned 4 a = pinned (rep 4) (perm 4 a)) ∧ (∀ a : V, ∃ b, perm 4 b=a) ∧ (floor 4=floor (rep 4)) ∧ elem (rep 4) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout5 : (∀ a b : V, edge 5 a b ↔ edge (rep 5) (perm 5 a) (perm 5 b)) ∧ (∀ a : V, pinned 5 a = pinned (rep 5) (perm 5 a)) ∧ (∀ a : V, ∃ b, perm 5 b=a) ∧ (floor 5=floor (rep 5)) ∧ elem (rep 5) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout6 : (∀ a b : V, edge 6 a b ↔ edge (rep 6) (perm 6 a) (perm 6 b)) ∧ (∀ a : V, pinned 6 a = pinned (rep 6) (perm 6 a)) ∧ (∀ a : V, ∃ b, perm 6 b=a) ∧ (floor 6=floor (rep 6)) ∧ elem (rep 6) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout7 : (∀ a b : V, edge 7 a b ↔ edge (rep 7) (perm 7 a) (perm 7 b)) ∧ (∀ a : V, pinned 7 a = pinned (rep 7) (perm 7 a)) ∧ (∀ a : V, ∃ b, perm 7 b=a) ∧ (floor 7=floor (rep 7)) ∧ elem (rep 7) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout8 : (∀ a b : V, edge 8 a b ↔ edge (rep 8) (perm 8 a) (perm 8 b)) ∧ (∀ a : V, pinned 8 a = pinned (rep 8) (perm 8 a)) ∧ (∀ a : V, ∃ b, perm 8 b=a) ∧ (floor 8=floor (rep 8)) ∧ elem (rep 8) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout9 : (∀ a b : V, edge 9 a b ↔ edge (rep 9) (perm 9 a) (perm 9 b)) ∧ (∀ a : V, pinned 9 a = pinned (rep 9) (perm 9 a)) ∧ (∀ a : V, ∃ b, perm 9 b=a) ∧ (floor 9=floor (rep 9)) ∧ elem (rep 9) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout10 : (∀ a b : V, edge 10 a b ↔ edge (rep 10) (perm 10 a) (perm 10 b)) ∧ (∀ a : V, pinned 10 a = pinned (rep 10) (perm 10 a)) ∧ (∀ a : V, ∃ b, perm 10 b=a) ∧ (floor 10=floor (rep 10)) ∧ elem (rep 10) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout11 : (∀ a b : V, edge 11 a b ↔ edge (rep 11) (perm 11 a) (perm 11 b)) ∧ (∀ a : V, pinned 11 a = pinned (rep 11) (perm 11 a)) ∧ (∀ a : V, ∃ b, perm 11 b=a) ∧ (floor 11=floor (rep 11)) ∧ elem (rep 11) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout12 : (∀ a b : V, edge 12 a b ↔ edge (rep 12) (perm 12 a) (perm 12 b)) ∧ (∀ a : V, pinned 12 a = pinned (rep 12) (perm 12 a)) ∧ (∀ a : V, ∃ b, perm 12 b=a) ∧ (floor 12=floor (rep 12)) ∧ elem (rep 12) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem layout13 : (∀ a b : V, edge 13 a b ↔ edge (rep 13) (perm 13 a) (perm 13 b)) ∧ (∀ a : V, pinned 13 a = pinned (rep 13) (perm 13 a)) ∧ (∀ a : V, ∃ b, perm 13 b=a) ∧ (floor 13=floor (rep 13)) ∧ elem (rep 13) := by decide +kernel
theorem layout : ∀ i : Fin 14, (∀ a b : V, edge i a b ↔ edge (rep i) (perm i a) (perm i b)) ∧ (∀ a : V, pinned i a = pinned (rep i) (perm i a)) ∧ (∀ a : V, ∃ b, perm i b=a) ∧ (floor i=floor (rep i)) ∧ elem (rep i) := by
  intro i
  fin_cases i
  · exact layout0
  · exact layout1
  · exact layout2
  · exact layout3
  · exact layout4
  · exact layout5
  · exact layout6
  · exact layout7
  · exact layout8
  · exact layout9
  · exact layout10
  · exact layout11
  · exact layout12
  · exact layout13
def name {n m} (f : Fin n → Fin m) (base i : ℕ) :=
  if hi : i<n then (f ⟨i,hi⟩).val else base+(i-n)
def renameG {n m} (f : Fin n → Fin m) (base : ℕ) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (name f base)⟩
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem len (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega
theorem old (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k<w.length) : (run gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD k false = _
    rw [ih (step w g) (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hk

theorem lookup {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m ≤ W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (z : List Bool) (i : Nat) :
    (W++z).getD (name f W.length i) false = (List.ofFn x++z).getD i false := by
  unfold name
  split
  next hi =>
    rw [List.getD_append _ _ _ _ (by have := (f ⟨i,hi⟩).isLt; omega),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD,hi] using ag ⟨i,hi⟩
  next hi =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : W.length ≤ W.length+(i-n)),
      List.getElem?_append_right (by simp;omega : (List.ofFn x).length ≤ i),List.length_ofFn,Nat.add_sub_cancel_left]

theorem sim {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (gs : List Gate) (z : List Bool) :
    ∃ endBits, run gs (List.ofFn x ++ z) = List.ofFn x ++ endBits ∧
      run (gs.map (renameG f W.length)) (W++z) = W++endBits := by
  induction gs generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons g gs ih =>
    let bit := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ z).getD i false)
    obtain ⟨t,h1,h2⟩ := ih (z++[bit])
    refine ⟨t,?_,?_⟩
    · simpa [run,step,bit,List.append_assoc] using h1
    · have hstep : step (W++z) (renameG f W.length g) = W++(z++[bit]) := by
        simp only [step,renameG,List.map_map,Function.comp_def,lookup f W hw x ag,List.append_assoc,bit]
      change run _ (step (W++z) (renameG f W.length g)) = _
      rw [hstep];exact h2

theorem copy_val {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (C : Circuit) :
    (run (C.gates.map (renameG f W.length)) W).getD (name f W.length C.output) false = circuitFun n C x := by
  obtain ⟨z,h1,h2⟩ := sim f W hw x ag C.gates []
  simp only [List.append_nil] at h1 h2
  change _ = (run C.gates (List.ofFn x)).getD C.output false
  rw [h1,h2,lookup _ _ hw x ag]


def copy (C : Circuit) (f : V→V) : Circuit := ⟨C.gates.map (renameG f 42), name f 42 C.output⟩
theorem ofFnRead {n : ℕ} (x : Fin n→Bool) (i : Fin n) : (List.ofFn x).getD i.val false=x i := by
  simp [List.getD,i.isLt]

theorem copyEval (C : Circuit) (f : V→V) (x : V→Bool) :
    (copy C f).eval (List.ofFn x) = C.eval (List.ofFn (x ∘ f)) := by
  have h := copy_val f (List.ofFn x) (by simp only [List.length_ofFn,le_refl]) (x ∘ f) (fun i => ofFnRead x (f i)) C
  change (run (C.gates.map (renameG f 42)) (List.ofFn x)).getD (name f 42 C.output) false = circuitFun 42 C (x ∘ f)
  simpa only [List.length_ofFn] using h


theorem copyMono (C : Circuit) (ok : Monotone2 C) (f : V→V) : Monotone2 (copy C f) := by
  intro g hg
  obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
  simpa [renameG] using ok g' hg'

theorem lowerVia (C : Circuit) (i : Flag) (hc : observes i C) : observes (rep i) (copy C (perm i)) := by
  intro x ok
  let y := x ∘ (perm i)
  obtain ⟨adj,pins,onto,_,_⟩ := layout i
  have oky : permitted i y := fun a h => ok _ ((pins a) ▸ h)
  have eq : evalBoard i y ↔ evalBoard (rep i) x := by
    constructor
    · rintro ⟨a,b,ab,ha,hb⟩
      exact ⟨_,_,(adj a b).mp ab,ha,hb⟩
    · rintro ⟨v,w,vw,hv,hw⟩
      obtain ⟨a,rfl⟩ := onto v
      obtain ⟨b,rfl⟩ := onto w
      exact ⟨a,b,(adj a b).mpr vw,hv,hw⟩
  rw [copyEval]
  exact (hc y oky).trans ((onSlice i y oky).trans (eq.trans (onSlice (rep i) x ok).symm))

def Posted : Prop := ∀ (x1 : Fin (14 : ℕ)) (x2 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x2 →     have x4 : ℕ := [(693637218693 : ℕ), (214750724172 : ℕ), (43100670213 : ℕ), (2201724715076 : ℕ), (429513539622 : ℕ), (10838245382 : ℕ), (214756769811 : ℕ), (412337856832 : ℕ), (154640061441 : ℕ), (1718003696225 : ℕ), (1387274437386 : ℕ), (3436007392450 : ℕ), (3436108316976 : ℕ), (1168315262978 : ℕ)].getD ↑x1 (0 : ℕ);     (∀ (x5 : Fin (42 : ℕ) → Bool), (∀ (x6 : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| x4).testBit ↑x6 = Bool.true → x5 x6 = Bool.false) → (x2.eval (List.ofFn x5) = Bool.true ↔ (fun (x7 : Fin (42 : ℕ) → Bool) => ∃ (x8 : Fin (42 : ℕ)) (x9 : Fin (42 : ℕ)), (↑x8 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x9 ∧ (↑x9 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x7 x8 = Bool.true ∧ x7 x9 = Bool.true) x5)) → (if ↑x1 < (4 : ℕ) then (58 : ℕ) else if ↑x1 < (9 : ℕ) then (53 : ℕ) else (49 : ℕ)) ≤ x2.size
theorem six_iff : Posted ↔ ∀ i : Flag, elem i → ∀ C : Circuit, Monotone2 C → observes i C → floor i ≤ C.size := by
  constructor
  · intro all i _ C mono h
    exact all i C mono h
  · intro six
    change ∀i C, Monotone2 C → observes i C → floor i≤C.size
    intro i C mono h
    have q := six (rep i) (layout i).2.2.2.2 _ (copyMono C mono (perm i)) (lowerVia C i h)
    have t := (layout i).2.2.2.1
    change floor i ≤ C.size
    simpa [t,copy,Circuit.size] using q

end PEqualNP.Outside.L_meta_18059
