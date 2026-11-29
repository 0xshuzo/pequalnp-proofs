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
  symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := ⟨fun v h => by rcases h.2.2 with h|h <;> unfold inc at h <;> omega⟩
instance (i : Flag) : DecidableRel (graph i).Adj := fun a b => inferInstanceAs (Decidable (edge i a b))
theorem graphTruth (i : Flag) (x : V→Bool) :
    NestedCover.graphFun (graph i) ∅ x=true ↔ evalBoard i x := by
  simp [NestedCover.graphFun,evalBoard,graph]
def clampX (i : Flag) (x : V→Bool) (v : V) : Bool := if pinned i v then false else x v
def remap (i : Flag) (N w : ℕ) : ℕ :=
  if h : w < 42 then if pinned i ⟨w,h⟩ then 42+N else w else w
def transGate (i : Flag) (N : ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map (remap i N)⟩
def masked (i : Flag) (C : Circuit) : Circuit := ⟨C.gates.map (transGate i C.size),remap i C.size C.output⟩
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem runlen (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega
theorem rawLookup (i : Flag) (x : V→Bool) (z : List Bool) (N w : ℕ) (hz : z.length≤N) :
    (List.ofFn x ++ z).getD (remap i N w) false = (List.ofFn (clampX i x) ++ z).getD w false := by
  unfold remap
  split
  next hw =>
    rw [List.getD_append (List.ofFn (clampX i x)) z w false (by simpa)]
    cases h : pinned i ⟨w,hw⟩ with
    | false =>
      simp only [h,Bool.false_eq_true,if_false]
      rw [List.getD_append (List.ofFn x) z w false (by simpa)]
      simp [List.getD,hw,clampX,h]
    | true =>
      simp only [h,if_true]
      rw [List.getD_eq_default _ _ (by simp; omega)]
      simp [List.getD,hw,clampX,h]
  next hw =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp;omega : (List.ofFn x).length ≤ w),
      List.getElem?_append_right (by simp;omega : (List.ofFn (clampX i x)).length ≤ w),List.length_ofFn]
theorem matchRun (i : Flag) (x : V→Bool) (N : ℕ) (gs : List Gate) (z : List Bool)
    (hz : z.length+gs.length≤N) :
    ∃ t, run gs (List.ofFn (clampX i x) ++ z) = List.ofFn (clampX i x) ++ t ∧
      run (gs.map (transGate i N)) (List.ofFn x ++ z) = List.ofFn x ++ t := by
  induction gs generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons g gs ih =>
    let bit := g.op.eval (g.inputs.map fun j => (List.ofFn (clampX i x)++z).getD j false)
    have hsize : (z++[bit]).length+gs.length≤N := by simp at hz ⊢; omega
    obtain ⟨t,h1,h2⟩ := ih (z++[bit]) hsize
    refine ⟨t,?_,?_⟩
    · simpa [run,step,bit,List.append_assoc] using h1
    · have hstep : step (List.ofFn x++z) (transGate i N g) = List.ofFn x++(z++[bit]) := by
        have hh : z.length≤N := by omega
        simp only [step,transGate,List.map_map,Function.comp_def,rawLookup i x z N _ hh,List.append_assoc,bit]
      change run _ (step _ (transGate i N g)) = _
      rw [hstep]; exact h2

theorem totalEval (i : Flag) (x : V→Bool) (C : Circuit) :
    (masked i C).eval (List.ofFn x) = C.eval (List.ofFn (clampX i x)) := by
  obtain ⟨t,h1,h2⟩ := matchRun i x C.size C.gates [] (by simp [Circuit.size])
  simp only [List.append_nil] at h1 h2
  have ht := congrArg List.length h1
  simp [runlen,Circuit.size] at ht
  change (run _ _).getD (remap i C.size C.output) false = (run _ _).getD C.output false
  rw [h1,h2,rawLookup _ _ _ _ _ (by change t.length≤C.gates.length;omega)]

theorem maskedMono (i : Flag) (C : Circuit) (h : Monotone2 C) : Monotone2 (masked i C) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  simpa [transGate] using h a ha

theorem clampPermitted (i : Flag) (x : V→Bool) : permitted i (clampX i x) :=
  fun a h => by simp [clampX,h]
theorem clampBoard (i : Flag) (x : V→Bool) : evalBoard i (clampX i x) ↔ evalBoard i x := by
  constructor <;> rintro ⟨a,b,ab,ha,hb⟩ <;> refine ⟨a,b,ab,?_,?_⟩
  all_goals first | simpa [clampX,ab.1] using ha | simpa [clampX,ab.2.1] using hb
theorem maskedCorrect (i : Flag) (C : Circuit) (h : observes i C) (x : V→Bool) :
    circuitFun 42 (masked i C) x=true ↔ evalBoard i x := by
  change (masked i C).eval _=true ↔ _
  rw [totalEval]
  exact (h _ (clampPermitted i x)).trans ((onSlice i _ (clampPermitted i x)).trans (clampBoard i x))
theorem masked_size (i : Flag) (C : Circuit) : (masked i C).size=C.size := by simp [masked,Circuit.size]
end PEqualNP.Outside.L_meta_18059
