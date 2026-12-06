import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_803

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev W := BitVec 8

private def oldPossible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 8 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def possible (w : List W) (z : W) : Bool :=
  oldPossible w z || w.any (fun a => z == ~~~a)

private def bit (k : Fin 8) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 8) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem oldAtom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : oldPossible ws x := by
  rcases hx with rfl | hx
  · simp [oldPossible]
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem oldPair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    oldPossible ws (x &&& y) ∧ oldPossible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [oldPossible] using oldAtom hy
  rcases hy with rfl | hy
  · simpa [oldPossible] using oldAtom (.inr hx)
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x :=
  Bool.or_eq_true_iff.mpr (.inl (oldAtom hx))

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  obtain ⟨a,b⟩ := oldPair hx hy
  exact ⟨Bool.or_eq_true_iff.mpr (.inl a), Bool.or_eq_true_iff.mpr (.inl b)⟩

private theorem inv {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws (~~~x) := by
  rcases hx with rfl | h
  · simp [possible, oldPossible]
  · apply Bool.or_eq_true_iff.mpr
    exact .inr (List.any_eq_true.mpr ⟨x, h, by simp⟩)

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨BitVec.allOnes 8, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]⟩
    · exact ⟨BitVec.allOnes 8, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, inv (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, inv (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

private def inputs : List W := [170,204,240,0]
private def start : List W := 255::inputs
private def goals : Finset W := {63,95,119,127}
private def missing (s : List W) := (goals \ s.toFinset).card

private def choices (s : List W) : List W :=
  (0 :: BitVec.allOnes 8 :: (s ++ s.map (fun a => ~~~a) ++
    s.flatMap (fun a => s.flatMap (fun b => [a &&& b, a ||| b])))).eraseDups

private lemma can_choose {s : List W} {z : W} (h : possible s z) : z ∈ choices s := by
  simp only [possible,oldPossible,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
  simp only [choices,List.mem_eraseDups,List.mem_cons,List.mem_append,List.mem_map,
    List.mem_flatMap,List.not_mem_nil,or_false]
  rcases h with (((h | h) | ⟨a,ha,h | ⟨b,hb,h | h⟩⟩) | ⟨a,ha,h⟩) <;> subst z <;> grind

private lemma missing_step (s : List W) (z : W) : missing s ≤ missing (z::s)+1 := by
  have h : goals \ s.toFinset ⊆ insert z (goals \ (z::s).toFinset) := by
    intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp ha
    by_cases hz : a=z
    · simp [hz]
    · simp_all
  exact (Finset.card_le_card h).trans (Finset.card_insert_le ..)

private def search : ℕ → List W → Bool
  | 0,s => missing s == 0
  | d+1,s => if missing s=0 then true else
    decide (missing s ≤ d+1) && (choices s).any (fun z => search d (z::s))

private inductive Path : List W → ℕ → List W → Prop
  | nil (s) : Path s 0 s
  | gate {s n t z} (hz : z ∈ choices s) (h : Path (z::s) n t) : Path s (n+1) t

private lemma search_complete {s t : List W} {d : ℕ} (path : Path s d t)
    (done_ : missing t=0) :
    missing s ≤ d ∧ ∀ cap, d ≤ cap → search cap s=true := by
  induction path with
  | nil s => exact ⟨done_.le,fun cap _ => by cases cap <;> simp [search,done_]⟩
  | @gate s n t z hz h ih =>
    obtain ⟨hm,ih⟩ := ih done_
    have bound := (missing_step s z).trans (Nat.succ_le_succ hm)
    refine ⟨bound,?_⟩
    intro cap hc
    cases cap with
    | zero => omega
    | succ k =>
      simp only [search]
      split
      · rfl
      · simp only [decide_eq_true (bound.trans hc),Bool.true_and,List.any_eq_true]
        exact ⟨z,hz,ih k (by omega)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma checked : search 6 start=false := by decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma compile (gs : List Gate) (ws pool : List W) (hg : ∀ g ∈ gs, legal g)
    (hw : ws ⊆ pool) (h0 : (0:W) ∈ pool) :
    ∃ final tables : List W, Path pool gs.length final ∧ tables ⊆ final ∧ (0:W) ∈ final ∧
      ∀ k, gs.foldl step (ws.map (bit k)) = tables.map (bit k) := by
  induction gs generalizing ws pool with
  | nil => exact ⟨pool,ws,.nil _,hw,h0,fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨z,hz,he⟩ := gate_table ws pool hw g (hg g (by simp))
    have hws : ws++[z] ⊆ z::pool := by
      intro u hu
      rcases List.mem_append.mp hu with old | new_
      · exact List.mem_cons_of_mem _ (hw old)
      · simp_all
    obtain ⟨final,tables,path,hsub,hzero,hs⟩ := ih (ws++[z]) (z::pool)
      (fun g h => hg g (List.mem_cons_of_mem _ h)) hws (List.mem_cons_of_mem _ h0)
    exact ⟨final,tables,.gate (can_choose hz) path,hsub,hzero,fun k => by
      simpa only [List.foldl_cons,he k] using hs k⟩

private def nand3 (x : Fin 4 → Bool) := !(x 0 && x 1 && x 2)
private def circuit : Circuit := ⟨[⟨.and,[0,1]⟩,⟨.and,[4,2]⟩,⟨.not,[5]⟩],6⟩
private def sample (k : Fin 8) (i : Fin 4) := bit k (inputs.getD i.val 0)
private def target : Fin 4 → W := ![63,95,119,127]

private lemma rows : ∀ k, List.ofFn (sample k) = inputs.map (bit k) := by decide +kernel
private lemma target_eval : ∀ i k, bit k (target i) = nand3 (Function.update (sample k) i true) := by decide +kernel
private lemma varying : ∀ i : Fin 4, ∃ x y : Fin 4 → Bool,
    nand3 (Function.update x i true) ≠ nand3 (Function.update y i true) := by decide +kernel

private theorem lower (D : Circuit) (hD : FanInTwo D) (hs : D.size ≤ 6) :
    ∃ i : Fin 4, (∃ x y : Fin 4 → Bool, nand3 (Function.update x i true) ≠ nand3 (Function.update y i true)) ∧
      ∀ w : ℕ, ∃ x : Fin 4 → Bool, (D.wires (List.ofFn x)).getD w false ≠ nand3 (Function.update x i true) := by
  classical
  by_contra h
  have every (i : Fin 4) : ∃ w : ℕ, ∀ x : Fin 4 → Bool,
      (D.wires (List.ofFn x)).getD w false = nand3 (Function.update x i true) := by
    by_contra! hu
    exact h ⟨i,varying i,hu⟩
  obtain ⟨final,tables,path,hsub,hzero,he⟩ := compile D.gates inputs start hD
    (fun _ hu => List.mem_cons_of_mem _ hu) (by decide)
  have all_ (i : Fin 4) : target i ∈ final := by
    obtain ⟨w,hw⟩ := every i
    have eq : tables.getD w 0 = target i := by
      apply BitVec.eq_of_getElem_eq
      intro j hj
      let k : Fin 8 := ⟨j,hj⟩
      have hit := hw (sample k)
      rw [rows] at hit
      change (D.gates.foldl step (inputs.map (bit k))).getD w false = _ at hit
      rw [he,read_bit,←target_eval i k] at hit
      exact hit
    rcases read_wire tables w with hz | hm
    · rw [eq.symm.trans hz]
      exact hzero
    · exact eq ▸ hsub hm
  have hg : goals ⊆ final.toFinset := by
    intro z hz
    have sub : ∀ t ∈ goals, ∃ i, target i=t := by decide +kernel
    obtain ⟨i,rfl⟩ := sub z hz
    exact List.mem_toFinset.mpr (all_ i)
  have complete := (search_complete path (by simp [missing,Finset.sdiff_eq_empty_iff_subset.mpr hg])).2 6 hs
  simp [checked] at complete

end PEqualNP.Outside.L_clb_803

theorem PEqualNP.Outside.L_clb_803 : (∃ (f : (Fin 4 → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C ∧ (∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x) ∧
  ∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D → D.size ≤ 2 * C.size →
    ∃ i : Fin 4, (∃ x y : Fin 4 → Bool, f (Function.update x i true) ≠ f (Function.update y i true)) ∧
      ∀ w : ℕ, ∃ x : Fin 4 → Bool, (D.wires (List.ofFn x)).getD w false ≠ f (Function.update x i true)) := by
  refine ⟨PEqualNP.Outside.L_clb_803.nand3,PEqualNP.Outside.L_clb_803.circuit,?_,?_,?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo,PEqualNP.Outside.L_clb_803.circuit]
  · decide +kernel
  · exact fun D hd hs => PEqualNP.Outside.L_clb_803.lower D hd hs
