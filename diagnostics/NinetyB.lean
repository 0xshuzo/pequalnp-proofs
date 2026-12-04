import PEqualNP.Defs

namespace PEqualNP.MarkedInversionRank
open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,List.filter_cons,ih]

private def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases h : i<n
  · rw [List.getD_append _ _ _ _ (by simpa),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h] using xy ⟨i,h⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp
private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2^bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber,pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length=b.length)
    (num : driverNumber a=driverNumber b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length=ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber,sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or ∨ g.op=.not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h∈gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op=.and ∨ u.op=.or ∨ u.op=.not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a=code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq|eq|eq
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b=true → out a=true := by
        cases inp : g.inputs with
        | nil => simp [out,eq,inp,GateOp.eval]
        | cons i more =>
          simp only [out,eq,inp,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length=(code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g::gs) a) ≤ driverNumber (code (g::gs) b)
      simp only [code,eq]
      rw [←eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a=out b
      · have next : ordered (tick a g) (tick b g) := extend_order ab (by change out a=true → out b=true; rw [same]; exact id)
        simpa only [driverNumber,same,len,Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2^(code gs (tick b g)).length)
      · have zero : out b=false := by cases hb : out b <;> simp_all
        have one : out a=true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber,one,zero,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
        omega

/-- The lexicographic number of NOT-driver bits is monotone and strictly rises whenever a wire falls. -/
theorem circuit_rank {n : Nat} (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ h : (Fin n → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2^PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → ∀ w,
        (C.wires (List.ofFn x ++ [false,true])).getD w false=true →
        (C.wires (List.ofFn y ++ [false,true])).getD w false=true := by
  let raw (x : Fin n → Bool) := List.ofFn x ++ [false,true]
  let h (x : Fin n → Bool) := driverNumber (code C.gates (raw x))
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have order {x y : Fin n → Bool} (xy : x ≤ y) : ordered (raw x) (raw y) := by
    apply input_order
    intro i hi
    have v := xy i
    rw [hi] at v
    exact le_antisymm (by cases y i <;> decide) v
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  refine ⟨h,fun x y xy => driver_mono _ ops (order xy),?_,?_⟩
  · intro x
    simpa only [h,code_len,size] using driver_bound (code C.gates (raw x))
  · intro x y xy eq w
    have same : code C.gates (raw x)=code C.gates (raw y) := driver_injective (by simp [code_len]) eq
    exact (output_order ops (order xy) same).2 w

end PEqualNP.MarkedInversionRank


/-!
# Relabelling the inputs of a circuit, and fixing many inputs with two-gate savings

Helper module (proofs only, no statement may use it).

* `relabel_size`: if `h` on `n` inputs has a circuit with at most `s` gates, then for every map
  `π : Fin n → Fin m` the function `x ↦ h (x ∘ π)` on `m` inputs has one too. The input wires
  of the circuit are renamed along `π` and the gate wires are shifted by `m - n`; a wire that
  does not exist stays one that does not exist, so every wire keeps its value.
* `dep_lower_set`: a function that depends on every input of a set `T` has no circuit with
  fewer than `|T| - 1` gates (L-meta-011 for a set of inputs).
* `gate_elim_at`: the two-gate elimination `gate_elim_two` at any input position, the arity
  kept: the restriction is `x ↦ f (update x p b)`.
* `fix_many`: fixing the inputs of a list `L` one at a time, each saving two gates, then the
  inputs of `T` all matter: at least `|T| + 2 |L| - 1` gates.
-/

namespace PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The renaming of wires: input wire `w < n` goes to `π w`, gate wire `w ≥ n` to
`w - n + m`. -/
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

/-- A gate with its wires renamed. -/
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

/-- A circuit with its wires renamed. -/
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

/-- One gate evaluated on a wire list. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- The invariant: the wire lists match along the renaming. -/
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

private theorem getD_snoc_eq {α : Type} (l : List α) (v d : α) :
    (l ++ [v]).getD l.length d = v := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.sub_self]
  rfl

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)


end PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.NotFloor16568

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def embed (i : Fin 6) : Fin 8 := ⟨i.val, by omega⟩

theorem initPad (x : Fin 6 → Bool) :
    Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  by_cases hw : w < 6
  · simp only [wmap, dif_pos hw, embed]
    exact List.getD_append _ _ _ _ (by simpa using hw)
  · have he : 8 ≤ w - 6 + 8 := by omega
    simp only [wmap, dif_neg hw]
    rw [List.getD_eq_default _ _ (by simpa using he),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hw)]

theorem padCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 embed C) = PEqualNP.NotBracket.notCount C := by
  letI : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  have aux (gs : List Gate) :
      (((gs.map (relGate 6 8 embed)).filter (fun (g : Gate) => decide (g.op = GateOp.not))).length) =
      (gs.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      by_cases h : g.op = GateOp.not <;> simp [List.filter_cons, relGate, h] at ih ⊢ <;> exact ih
  exact aux C.gates

def board (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

end PEqualNP.Outside.NotFloor16568

open PEqualNP.Outside.NotFloor16568

theorem PEqualNP.Outside.NotFloor16568 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (13522676907048778511 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan computes
  let D := PEqualNP.MetaComplexity.Helpers.PermInputs.relabel 6 8 embed C
  have fD : PEqualNP.MetaComplexity.FanInTwo D := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    exact ⟨(fan u hu).1, by simpa [PEqualNP.MetaComplexity.Helpers.PermInputs.relGate] using (fan u hu).2⟩
  have sim (x : Fin 6 → Bool) :
      (D.wires (List.ofFn x ++ [false,true])).getD D.output false = C.eval (List.ofFn x) :=
    (PEqualNP.MetaComplexity.Helpers.PermInputs.rel_fold 6 8 embed C.gates _ _ (initPad x)).2.2 C.output
  obtain ⟨rank, mono, bound, stable⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D fD
  have drop (a b : Fin 6 → Bool) (ab : a ≤ b)
      (yes : C.eval (List.ofFn a) = true) (no : C.eval (List.ofFn b) = false) :
      rank a < rank b := by
    apply lt_of_le_of_ne (mono ab)
    intro eq
    have hy := stable a b ab eq D.output ((sim a).trans yes)
    exact Bool.noConfusion (no.symm.trans ((sim b).symm.trans hy))
  have e11 : C.eval (List.ofFn (board 0)) = true := (computes _).trans (by decide +kernel)
  have e27 : C.eval (List.ofFn (board 32)) = false := (computes _).trans (by decide +kernel)
  have e59 : C.eval (List.ofFn (board 40)) = true := (computes _).trans (by decide +kernel)
  have e63 : C.eval (List.ofFn (board 58)) = false := (computes _).trans (by decide +kernel)
  have ab := drop (board 0) (board 32) (by intro i; fin_cases i <;> decide) e11 e27
  have bc : rank (board 32) ≤ rank (board 40) := mono (by intro i; fin_cases i <;> decide)
  have cd := drop (board 40) (board 58) (by intro i; fin_cases i <;> decide) e59 e63
  have upper := bound (board 58)
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := padCount C
  rw [cnt] at upper
  by_contra! small
  have casesN : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesN with eq | eq <;> rw [eq] at upper <;> norm_num at upper <;> omega

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.


namespace PEqualNP.Outside.SixInput16568
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [15, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.SixInput16568

open PEqualNP.Outside.SixInput16568 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.control13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522676907048778511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨witness, fan, by decide +kernel, ?_⟩
  decide +kernel


namespace PEqualNP.Outside.Phase16568

structure GateRec where
  a : Nat
  b : Nat
  na : Bool
  nb : Bool
  deriving DecidableEq, Repr
structure Edge where
  a : Nat
  b : Nat
  neg : Bool
  owner : Nat
  deriving DecidableEq, Repr
structure Aig where
  gates : List GateRec
  negOut : Bool
  deriving DecidableEq, Repr
def flip (e : Edge) : Edge := ⟨e.b,e.a,e.neg,e.owner⟩
def vertex (i : Nat) := i-5
def links (g : Aig) : List Edge :=
  g.gates.zipIdx.flatMap (fun ⟨s,j⟩ => [⟨vertex s.a,j+1,s.na,s.a⟩,⟨vertex s.b,j+1,s.nb,s.b⟩]) ++
    [⟨g.gates.length,0,g.negOut,5+g.gates.length⟩]
def complement (v : Nat) (b : Bool) := if b then v ^^^ 0xffffffffffffffff else v
def word (g : Aig) : Nat :=
  let raw := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
  let w := g.gates.foldl (fun w s => w ++ [complement (w.getD s.a 0) s.na &&& complement (w.getD s.b 0) s.nb]) raw
  complement (w.getD (w.length-1) 0) g.negOut
def follows (f : Nat → Bool) (e : Edge) := (f e.a ^^ f e.b) = e.neg
def paid (g : Aig) (p : Finset Nat) (f : Nat → Bool) : Prop :=
  ∀ e ∈ links g, e.owner ∈ p ∨ follows f e
def walk : List Edge → Nat → Nat → Bool → Bool
  | [], here, finish, acc => decide (here = finish) && acc
  | e::es, here, finish, acc => decide (here=e.a) && walk es e.b finish (acc ^^ e.neg)
def start (l : List Edge) := (l.getD 0 ⟨0,0,false,0⟩).a
def cert (g : Aig) (l : List Edge) : Bool :=
  walk l (start l) (start l) false &&
    l.all (fun e => decide (e ∈ links g ∨ flip e ∈ links g))
def owners (l : List Edge) : Finset Nat := (l.map Edge.owner).toFinset

theorem walk_eq (f : Nat → Bool) (l : List Edge) (here finish : Nat) (acc : Bool)
    (h : walk l here finish acc = true) (ok : ∀ e∈l, follows f e) :
    (f here ^^ f finish) = !acc := by
  induction l generalizing here acc with
  | nil =>
    simp [walk] at h
    obtain ⟨he,ha⟩ := h
    subst finish
    subst acc
    cases f here <;> rfl
  | cons e es ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,ht⟩ := h
    have head := ok e (by simp)
    have tail := ih e.b (acc ^^ e.neg) ht (fun x hx => ok x (by simp [hx]))
    unfold follows at head
    cases hA : f e.a <;> cases hB : f e.b <;> cases hC : f finish <;> cases acc <;> cases hN : e.neg <;> simp_all

theorem cycle_member (g : Aig) (l : List Edge) (p : Finset Nat) (f : Nat → Bool)
    (h : cert g l = true) (hp : paid g p f) : ∃ v ∈ owners l, v ∈ p := by
  simp only [cert,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  by_contra hn
  push_neg at hn
  have good : ∀ e∈l, follows f e := by
    intro e he
    have absent := hn e.owner (by exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
    rcases h.2 e he with h1 | h2
    · exact (hp e h1).resolve_left absent
    · have h3 := (hp (flip e) h2).resolve_left absent
      simpa only [flip,follows,Bool.xor_comm] using h3
  have bad := walk_eq f l (start l) (start l) false h.1 good
  cases hx : f (start l) <;> simp_all

structure Record where
  aig : Aig
  first : List Edge
  second : List Edge
  third : List Edge

def valid (r : Record) : Bool :=
  decide (word r.aig = 13522676907048778511 ∧ r.aig.gates.length = 10) &&
  cert r.aig r.first && cert r.aig r.second && cert r.aig r.third &&
  decide (Disjoint (owners r.first) (owners r.second) ∧ Disjoint (owners r.first) (owners r.third) ∧
    Disjoint (owners r.second) (owners r.third))

theorem record_floor (r : Record) (h : valid r = true) (p : Finset Nat) (f : Nat → Bool)
    (hp : paid r.aig p f) :
    word r.aig = 13522676907048778511 ∧ r.aig.gates.length = 10 ∧ 3 ≤ p.card := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw,hg⟩,h1⟩,h2⟩,h3⟩,d12,d13,d23⟩ := h
  obtain ⟨a,ha,ap⟩ := cycle_member _ _ _ _ h1 hp
  obtain ⟨b,hb,bp⟩ := cycle_member _ _ _ _ h2 hp
  obtain ⟨c,hc,cp⟩ := cycle_member _ _ _ _ h3 hp
  have ab : a≠b := by rintro rfl; exact Finset.disjoint_left.mp d12 ha hb
  have ac : a≠c := by rintro rfl; exact Finset.disjoint_left.mp d13 ha hc
  have bc : b≠c := by rintro rfl; exact Finset.disjoint_left.mp d23 hb hc
  have sub : ({a,b,c} : Finset Nat) ⊆ p := by simpa [Finset.insert_subset_iff,ap,bp,cp]
  have size := Finset.card_le_card sub
  exact ⟨hw,hg,by simpa [ab,ac,bc] using size⟩
def r0 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,5⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,true,11⟩]⟩
def r1 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,5⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r2 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,5⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r3 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,5⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r4 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,5⟩]⟩
def r5 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,5⟩,⟨3,4,true,8⟩,⟨4,5,false,9⟩,⟨5,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r6 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r7 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,2,true,true⟩,⟨7,5,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,5⟩,⟨3,4,true,8⟩,⟨4,5,false,9⟩,⟨5,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r8 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨7,11,true,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r9 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨7,11,true,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r10 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨7,11,true,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r11 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨7,11,false,false⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,true,11⟩]⟩
def r12 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨7,11,true,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,5,false,9⟩,⟨5,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r13 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨7,11,true,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r14 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨7,11,true,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,5,false,9⟩,⟨5,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r15 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨7,11,false,false⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,true,11⟩]⟩
def r16 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,5⟩]⟩
def r17 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r18 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r19 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r20 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,5⟩]⟩
def r21 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,5,false,9⟩,⟨5,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r22 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r23 : Record := ⟨⟨[⟨3,0,false,true⟩,⟨6,5,true,true⟩,⟨7,2,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,0⟩],[⟨0,3,true,2⟩,⟨3,4,true,8⟩,⟨4,5,false,9⟩,⟨5,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r24 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,true⟩,⟨10,5,false,false⟩,⟨12,6,true,true⟩,⟨9,13,true,true⟩,⟨14,11,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨4,6,false,9⟩,⟨6,10,true,11⟩,⟨10,9,true,14⟩,⟨9,4,true,9⟩]⟩
def r25 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨10,5,false,false⟩,⟨12,6,true,true⟩,⟨9,13,true,false⟩,⟨14,11,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨0,4,true,5⟩,⟨4,6,false,9⟩,⟨6,5,false,10⟩,⟨5,7,false,10⟩,⟨7,0,false,5⟩]⟩
def r26 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨10,5,false,false⟩,⟨9,12,true,true⟩,⟨13,6,false,true⟩,⟨14,11,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨0,4,true,5⟩,⟨4,6,false,9⟩,⟨6,5,false,10⟩,⟨5,7,false,10⟩,⟨7,0,false,5⟩]⟩
def r27 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨9,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,5⟩]⟩
def r28 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨0,4,true,5⟩,⟨4,7,false,9⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r29 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r30 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨4,5,true,9⟩,⟨5,8,true,10⟩,⟨8,7,true,12⟩,⟨7,4,false,9⟩]⟩
def r31 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨11,5,false,false⟩,⟨10,13,false,true⟩,⟨14,12,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨0,4,true,5⟩,⟨4,7,false,9⟩,⟨7,6,false,11⟩,⟨6,8,false,11⟩,⟨8,0,false,5⟩]⟩
def r32 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨0,4,true,5⟩,⟨4,7,false,9⟩,⟨7,6,false,11⟩,⟨6,9,false,11⟩,⟨9,0,false,5⟩]⟩
def r33 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨8,11,false,false⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨0,4,true,5⟩,⟨4,3,false,8⟩,⟨3,7,false,8⟩,⟨7,6,false,11⟩,⟨6,9,false,11⟩,⟨9,0,false,5⟩]⟩
def r34 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,2,true,true⟩,⟨8,5,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨11,2,false,true⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,2⟩],[⟨6,7,false,11⟩,⟨7,8,true,12⟩,⟨8,10,true,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r35 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,true⟩,⟨8,10,true,false⟩,⟨12,6,true,true⟩,⟨9,13,true,true⟩,⟨14,11,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨4,6,false,9⟩,⟨6,10,true,11⟩,⟨10,9,true,14⟩,⟨9,4,true,9⟩]⟩
def r36 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨8,10,true,false⟩,⟨12,6,true,true⟩,⟨9,13,true,false⟩,⟨14,11,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨3,4,false,8⟩,⟨4,6,false,9⟩,⟨6,5,false,10⟩,⟨5,7,false,10⟩,⟨7,3,true,8⟩]⟩
def r37 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨8,10,true,false⟩,⟨9,12,true,true⟩,⟨13,6,false,true⟩,⟨14,11,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨3,4,false,8⟩,⟨4,6,false,9⟩,⟨6,5,false,10⟩,⟨5,7,false,10⟩,⟨7,3,true,8⟩]⟩
def r38 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨8,11,true,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨0,4,true,2⟩,⟨4,7,false,9⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r39 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨8,11,true,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r40 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨12,10,true,true⟩,⟨8,11,true,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨4,5,true,9⟩,⟨5,8,true,10⟩,⟨8,7,true,12⟩,⟨7,4,false,9⟩]⟩
def r41 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨8,11,false,false⟩,⟨9,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,true,11⟩]⟩
def r42 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨8,11,true,false⟩,⟨10,13,false,true⟩,⟨14,12,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨3,4,false,8⟩,⟨4,7,false,9⟩,⟨7,6,false,11⟩,⟨6,8,false,11⟩,⟨8,3,true,8⟩]⟩
def r43 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨10,12,true,true⟩,⟨8,11,true,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨3,4,false,8⟩,⟨4,7,false,9⟩,⟨7,6,false,11⟩,⟨6,9,false,11⟩,⟨9,3,true,8⟩]⟩
def r44 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨11,2,false,true⟩,⟨10,12,true,true⟩,⟨8,11,true,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨0,4,true,2⟩,⟨4,3,false,8⟩,⟨3,9,true,8⟩,⟨9,6,false,11⟩,⟨6,7,false,11⟩,⟨7,0,true,2⟩]⟩
def r45 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,true⟩,⟨10,5,false,false⟩,⟨12,6,true,true⟩,⟨9,13,true,true⟩,⟨14,11,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨4,6,false,9⟩,⟨6,10,true,11⟩,⟨10,9,true,14⟩,⟨9,4,true,9⟩]⟩
def r46 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨10,5,false,false⟩,⟨12,6,true,true⟩,⟨9,13,true,false⟩,⟨14,11,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨4,6,false,9⟩,⟨6,10,true,11⟩,⟨10,9,true,14⟩,⟨9,4,true,9⟩]⟩
def r47 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨10,5,false,false⟩,⟨9,12,true,true⟩,⟨13,6,false,true⟩,⟨14,11,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨0,4,true,2⟩,⟨4,6,false,9⟩,⟨6,5,false,10⟩,⟨5,0,false,4⟩]⟩
def r48 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨9,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,true,11⟩]⟩
def r49 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨0,4,true,2⟩,⟨4,7,false,9⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r50 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r51 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨4,5,true,9⟩,⟨5,8,true,10⟩,⟨8,7,true,12⟩,⟨7,4,false,9⟩]⟩
def r52 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨11,5,false,false⟩,⟨10,13,false,true⟩,⟨14,12,true,true⟩],false⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨0,4,true,2⟩,⟨4,7,false,9⟩,⟨7,6,false,11⟩,⟨6,0,false,4⟩]⟩
def r53 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨4,5,true,9⟩,⟨5,8,true,10⟩,⟨8,7,true,12⟩,⟨7,4,false,9⟩]⟩
def r54 : Record := ⟨⟨[⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨7,5,true,true⟩,⟨8,2,false,true⟩,⟨9,6,true,true⟩,⟨4,0,false,false⟩,⟨11,2,false,true⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,false,3⟩,⟨1,0,true,1⟩],[⟨0,2,true,0⟩,⟨2,3,true,7⟩,⟨3,0,true,5⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,2⟩]⟩
def r55 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,5⟩],[⟨0,1,true,2⟩,⟨1,3,false,6⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩]⟩
def r56 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨0,1,true,5⟩,⟨1,3,false,6⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r57 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩],[⟨0,1,true,5⟩,⟨1,3,false,6⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩]⟩
def r58 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,1,true,true⟩,⟨9,3,false,false⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨0,1,true,5⟩,⟨1,3,false,6⟩,⟨3,4,true,8⟩,⟨4,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r59 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨8,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,5⟩]⟩
def r60 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,9,true,10⟩,⟨9,8,true,13⟩,⟨8,0,false,5⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r61 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨0,5,true,1⟩,⟨5,10,true,10⟩,⟨10,0,true,15⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r62 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,0,false,true⟩,⟨6,7,false,true⟩,⟨8,3,true,false⟩,⟨9,1,false,true⟩,⟨4,0,false,false⟩,⟨8,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,0⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩],[⟨0,1,true,5⟩,⟨1,3,false,6⟩,⟨3,4,true,8⟩,⟨4,5,false,9⟩,⟨5,0,true,1⟩]⟩
def r63 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨4,0,false,false⟩,⟨6,9,false,false⟩,⟨9,5,false,false⟩,⟨6,11,true,true⟩,⟨12,8,true,true⟩,⟨13,7,true,true⟩,⟨14,10,true,true⟩],false⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,7,true,6⟩,⟨7,6,true,11⟩,⟨6,0,false,5⟩],[⟨0,4,false,4⟩,⟨4,5,false,9⟩,⟨5,10,true,10⟩,⟨10,0,false,15⟩]⟩
def r64 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,true⟩,⟨10,5,false,false⟩,⟨12,7,true,true⟩,⟨9,13,true,true⟩,⟨14,11,true,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨4,6,false,9⟩,⟨6,10,true,11⟩,⟨10,9,true,14⟩,⟨9,4,true,9⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩]⟩
def r65 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨10,5,false,false⟩,⟨12,7,true,true⟩,⟨9,13,true,false⟩,⟨14,11,true,true⟩],false⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨4,6,false,9⟩,⟨6,10,true,11⟩,⟨10,9,true,14⟩,⟨9,4,true,9⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩]⟩
def r66 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨4,0,false,false⟩,⟨9,10,false,false⟩,⟨10,5,false,false⟩,⟨9,12,true,true⟩,⟨13,7,false,true⟩,⟨14,11,true,true⟩],false⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩],[⟨0,5,false,4⟩,⟨5,6,false,10⟩,⟨6,10,true,11⟩,⟨10,0,false,15⟩]⟩
def r67 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,false⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨9,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,5⟩],[⟨0,1,true,2⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩]⟩
def r68 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r69 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩]⟩
def r70 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,false⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨4,5,true,9⟩,⟨5,8,true,10⟩,⟨8,7,true,12⟩,⟨7,4,false,9⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩]⟩
def r71 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨11,5,false,false⟩,⟨10,13,false,true⟩,⟨14,12,true,true⟩],false⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,10,true,12⟩,⟨10,0,false,15⟩]⟩
def r72 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,true⟩,⟨4,0,false,false⟩,⟨9,11,false,false⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨4,5,true,9⟩,⟨5,8,true,10⟩,⟨8,7,true,12⟩,⟨7,4,false,9⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩]⟩
def r73 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨4,0,false,false⟩,⟨6,10,false,false⟩,⟨10,5,false,false⟩,⟨12,7,true,true⟩,⟨9,13,true,false⟩,⟨14,11,true,true⟩],false⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩],[⟨0,5,false,4⟩,⟨5,6,false,10⟩,⟨6,10,true,11⟩,⟨10,0,false,15⟩]⟩
def r74 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨4,0,false,false⟩,⟨6,10,false,false⟩,⟨10,5,false,false⟩,⟨9,12,true,true⟩,⟨13,7,false,true⟩,⟨14,11,true,true⟩],false⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩],[⟨0,5,false,4⟩,⟨5,6,false,10⟩,⟨6,10,true,11⟩,⟨10,0,false,15⟩]⟩
def r75 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,true⟩,⟨4,0,false,false⟩,⟨6,11,false,false⟩,⟨11,5,false,false⟩,⟨10,13,false,true⟩,⟨14,12,true,true⟩],false⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,10,true,12⟩,⟨10,0,false,15⟩]⟩
def r76 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,true⟩,⟨4,0,false,false⟩,⟨6,11,false,false⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩],[⟨6,7,false,11⟩,⟨7,8,true,12⟩,⟨8,10,true,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r77 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨6,10,false,true⟩,⟨8,11,true,false⟩,⟨10,5,false,false⟩,⟨9,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,4,false,8⟩,⟨4,0,true,1⟩],[⟨0,5,false,4⟩,⟨5,6,true,10⟩,⟨6,7,false,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r78 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨6,10,false,true⟩,⟨8,11,true,false⟩,⟨10,5,false,false⟩,⟨12,13,true,true⟩,⟨14,9,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,4,false,8⟩,⟨4,0,true,1⟩],[⟨5,6,true,10⟩,⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,5,false,10⟩]⟩
def r79 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨6,10,false,true⟩,⟨8,11,true,false⟩,⟨12,9,true,true⟩,⟨10,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,4,false,8⟩,⟨4,0,true,1⟩],[⟨5,6,true,10⟩,⟨6,7,false,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,5,false,10⟩]⟩
def r80 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨8,10,true,true⟩,⟨11,5,true,true⟩,⟨6,10,true,true⟩,⟨12,13,true,true⟩,⟨14,9,true,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,4,false,8⟩,⟨4,0,true,1⟩],[⟨5,6,true,10⟩,⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,5,true,10⟩]⟩
def r81 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨8,10,true,true⟩,⟨11,6,false,false⟩,⟨10,5,false,false⟩,⟨9,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,4,false,8⟩,⟨4,0,true,1⟩],[⟨0,5,false,4⟩,⟨5,6,true,10⟩,⟨6,7,false,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r82 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨8,10,true,true⟩,⟨11,6,false,false⟩,⟨10,5,false,false⟩,⟨12,13,true,true⟩,⟨14,9,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,4,false,8⟩,⟨4,0,true,1⟩],[⟨5,6,true,10⟩,⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,5,false,10⟩]⟩
def r83 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨8,10,true,true⟩,⟨11,6,false,false⟩,⟨12,9,true,true⟩,⟨10,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,4,false,8⟩,⟨4,0,true,1⟩],[⟨5,6,true,10⟩,⟨6,7,false,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,5,false,10⟩]⟩
def r84 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,1,false,false⟩,⟨4,0,false,false⟩,⟨6,10,false,true⟩,⟨8,11,true,true⟩,⟨12,9,true,true⟩,⟨10,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,4,false,1⟩,⟨4,8,true,9⟩,⟨8,10,true,13⟩,⟨10,0,true,15⟩],[⟨0,3,false,3⟩,⟨3,7,true,8⟩,⟨7,6,true,11⟩,⟨6,5,true,10⟩,⟨5,0,false,4⟩]⟩
def r85 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,6,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨11,5,false,true⟩,⟨9,11,true,true⟩,⟨13,12,true,true⟩,⟨14,10,true,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,5,false,8⟩,⟨5,0,true,1⟩],[⟨6,7,false,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,true,11⟩]⟩
def r86 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,6,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨10,13,true,true⟩,⟨14,12,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,5,false,8⟩,⟨5,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,true,11⟩,⟨7,10,true,12⟩,⟨10,0,true,15⟩]⟩
def r87 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,6,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨11,5,false,false⟩,⟨12,13,true,true⟩,⟨14,10,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,5,false,8⟩,⟨5,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,9,true,12⟩,⟨9,8,true,13⟩,⟨8,6,false,11⟩]⟩
def r88 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨6,0,false,false⟩,⟨7,3,true,false⟩,⟨8,6,true,false⟩,⟨8,1,false,true⟩,⟨4,0,false,false⟩,⟨9,11,false,true⟩,⟨12,10,true,true⟩,⟨11,5,false,false⟩,⟨13,14,false,true⟩],true⟩,[⟨0,1,true,5⟩,⟨1,2,false,6⟩,⟨2,0,false,0⟩],[⟨0,3,false,3⟩,⟨3,5,false,8⟩,⟨5,0,true,1⟩],[⟨6,7,true,11⟩,⟨7,8,true,12⟩,⟨8,10,false,13⟩,⟨10,9,true,14⟩,⟨9,6,false,11⟩]⟩
def r89 : Record := ⟨⟨[⟨5,2,true,true⟩,⟨3,1,false,true⟩,⟨3,0,false,true⟩,⟨6,8,false,true⟩,⟨9,7,true,true⟩,⟨4,0,false,false⟩,⟨11,2,false,true⟩,⟨10,12,true,true⟩,⟨11,5,false,false⟩,⟨13,14,true,true⟩],true⟩,[⟨0,2,false,3⟩,⟨2,0,true,1⟩],[⟨0,6,false,4⟩,⟨6,7,false,11⟩,⟨7,0,true,2⟩],[⟨0,1,true,5⟩,⟨1,4,false,6⟩,⟨4,3,true,8⟩,⟨3,0,true,0⟩]⟩
def bank : List Record := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bank_valid : bank.all valid = true := by decide +kernel
theorem bank_floor (r : Record) (hr : r∈bank) (p : Finset Nat) (f : Nat → Bool) (h : paid r.aig p f) : word r.aig = 13522676907048778511 ∧ r.aig.gates.length = 10 ∧ 3 ≤ p.card := record_floor r (List.all_eq_true.mp bank_valid r hr) p f h
end PEqualNP.Outside.Phase16568
