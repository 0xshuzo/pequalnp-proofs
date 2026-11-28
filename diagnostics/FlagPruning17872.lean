import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17872.SafeBank

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_ext (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [v])
    refine ⟨v :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs (w ++ [v]) := rfl
    rw [hstep, ht]
    simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_ext gs w
  rw [ht, List.length_append, hl]

lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_ext gs w
  rw [ht, List.getD_append _ _ _ _ h]

lemma getD_wiresFrom_take (gs : List Gate) (w : List Bool) (k i : ℕ) (hk : k ≤ gs.length) :
    (wiresFrom (gs.take k) w).getD i false =
      if i < w.length + k then (wiresFrom gs w).getD i false else false := by
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left hk]
  split_ifs with hi
  · have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
    conv_rhs => rw [hsplit, wiresFrom_append]
    exact (getD_wiresFrom_lt (gs.drop k) (wiresFrom (gs.take k) w) i (by omega)).symm
  · rw [List.getD_eq_default]
    omega

lemma getD_snoc_eq (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp

end PEqualNP.Outside.L_meta_17872.SafeBank
namespace PEqualNP.Outside.L_meta_17872.wireMono

open PEqualNP.CircuitLowerBounds

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem ev_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (U V : List Bool)
    (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    g.op.eval (g.inputs.map fun i => U.getD i false) = true →
      g.op.eval (g.inputs.map fun i => V.getD i false) = true := by
  rcases hg with h1 | h1 <;> rw [h1] <;> simp only [GateOp.eval, List.all_eq_true, List.any_eq_true,
    List.mem_map, id_eq]
  · intro hu x ⟨i, hi, hx⟩
    subst hx
    exact h i (hu _ ⟨i, hi, rfl⟩)
  · rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h i hx⟩

end PEqualNP.Outside.L_meta_17872.wireMono
namespace PEqualNP.Outside.L_meta_17872.Prune
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def val (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i=>w.getD i false)
def step (w : List Bool) (g : Gate) := w++[val w g]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
def dropGate (R : List (List Bool)) (g : Gate) : Bool := match g.op with
  | .and => R.all fun w => !(val w g)
  | _ => false
def gate (R : List (List Bool)) (g : Gate) : Gate := if dropGate R g then ⟨.or,[]⟩ else g
def scan (R : List (List Bool)) : List Gate → List Gate
  | [] => []
  | g::gs => gate R g :: scan (R.map fun w=>step w g) gs

theorem shape (R : List (List Bool)) (gs : List Gate) :
    (scan R gs).length=gs.length ∧ (∀g∈gs,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2) →
       ∀g∈scan R gs,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by
  intro h
  induction gs generalizing R with
  | nil => simp [scan]
  | cons g gs ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|ht
    · unfold gate
      split
      · simp
      · exact h.2 _ (by simp)
    · apply ih _ ⟨by simpa [scan] using h.1,fun a ha=>h.2 a (by simp [ha])⟩ k ht

theorem size (R : List (List Bool)) (gs : List Gate) : (scan R gs).length=gs.length := by
  induction gs generalizing R with
  | nil => rfl
  | cons g gs ih => simp [scan,ih]

theorem zeroIf {R : List (List Bool)} {g : Gate} (h : dropGate R g=true) :
   g.op=.and ∧ ∀w∈R,val w g=false := by
  cases eq : g.op <;> simp [dropGate,eq] at h ⊢
  assumption

theorem selected (R : List (List Bool)) (gs : List Gate) (w : List Bool) (hw : w∈R) :
    run (scan R gs) w = run gs w := by
  induction gs generalizing R w with
  | nil => rfl
  | cons g gs ih =>
    have eq : step w (gate R g) = step w g := by
      cases h : dropGate R g with
      | false => simp [gate,h]
      | true =>
        have no := (zeroIf h).2 w hw
        change w++[val w (gate R g)] = w++[val w g]
        rw [no]
        simp [gate,h,val,GateOp.eval]
    change run (scan (R.map fun z=>step z g) gs) (step w (gate R g)) = _
    rw [eq]
    exact ih _ _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

def sub (u v : List Bool) := ∀i,u.getD i false=true → v.getD i false=true

theorem step_down (R) (u v : List Bool) (g : Gate) (len : u.length=v.length) (h : sub u v)
    (mono : g.op=.and ∨ g.op=.or) : sub (step u (gate R g)) (step v g) := by
  intro j hj
  rcases Nat.lt_trichotomy j u.length with lt|eq|gt
  · exact (List.getD_append _ _ _ _ (len ▸ lt)).symm.trans
      (h j ((List.getD_append _ _ _ _ lt).symm.trans hj))
  · subst j
    change (u++[_]).getD u.length false=true at hj
    change (v++[_]).getD u.length false=true
    rw [SafeBank.getD_snoc_eq] at hj
    rw [len,SafeBank.getD_snoc_eq]
    cases d : dropGate R g with
    | false =>
      rw [show gate R g=g by simp [gate,d]] at hj
      exact wireMono.ev_mono g mono u v h hj
    | true =>
      simp [gate,d,val,GateOp.eval] at hj
  · change (u++[_]).getD j false=true at hj
    rw [List.getD_eq_default _ _ (by simp;omega)] at hj
    contradiction

theorem downward (R) (gs : List Gate) (u v : List Bool) (len : u.length=v.length) (h : sub u v)
    (mono : ∀g∈gs, g.op=.and ∨ g.op=.or) : sub (run (scan R gs) u) (run gs v) := by
  induction gs generalizing R u v with
  | nil => exact h
  | cons g gs ih =>
    apply ih (R.map fun w=>step w g) (step u (gate R g)) (step v g) (by simp [step,len])
    · exact step_down R u v g len h (mono g (by simp))
    · exact fun z hz=>mono z (by simp [hz])

def separates (R : List (List Bool)) (w : List Bool) : List Gate → Prop
  | [] => True
  | g::gs => (g.op=.and → val w g=true → ∀ u∈R,val u g=false) ∧
    separates (R.map fun u=>step u g) (step w g) gs

def silent (w : List Bool) : List Gate→Prop
  | [] => True
  | g::gs => (g.op=.and → val w g=false) ∧ silent (step w g) gs

theorem clean_scan (R) (gs : List Gate) (u v : List Bool) (len : u.length=v.length) (h : sub u v)
    (mono : ∀g∈gs,g.op=.and ∨ g.op=.or) (sep : separates R v gs) : silent u (scan R gs) := by
  induction gs generalizing R u v with
  | nil => trivial
  | cons g gs ih =>
    have hg := mono g (by simp)
    constructor
    · intro use
      cases d : dropGate R g with
      | true => simp [gate,d] at use
      | false =>
        have em : gate R g=g := by simp [gate,d]
        rw [em] at use ⊢
        apply Bool.eq_false_iff.mpr
        intro on
        have act := wireMono.ev_mono g hg u v h on
        have allOff := sep.1 use act
        have bad : dropGate R g=true := by
          simp [dropGate,use,List.all_eq_true,allOff]
        exact Bool.noConfusion (d.symm.trans bad)
    · exact ih _ _ _ (by simp [step,len]) (step_down R u v g len h hg)
          (fun z hz => mono z (by simp [hz])) sep.2
end PEqualNP.Outside.L_meta_17872.Prune
