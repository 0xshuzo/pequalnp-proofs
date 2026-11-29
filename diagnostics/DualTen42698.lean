import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_42698
open PEqualNP.CircuitLowerBounds
private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def dclip (n i : Nat) := if i < n then i else 8
private def dgate (n : Nat) (g : Gate) : Gate :=
  let l := g.inputs.map (dclip n)
  match g.op with
  | .and => ⟨.or, l⟩
  | .or => ⟨.and, l⟩
  | .not => ⟨.not, [l.headD 8]⟩
  | x => ⟨x, l⟩

private def dlist (n : Nat) : List Gate → List Gate
  | [] => []
  | g :: gs => dgate n g :: dlist (n+1) gs

private theorem dlen (n : Nat) (gs : List Gate) : (dlist n gs).length = gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [dlist,ih]

private theorem dfan (n : Nat) (gs : List Gate)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dlist n gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing n with
  | nil => simp [dlist]
  | cons g gs ih =>
    intro z hz
    obtain h | h := List.mem_cons.mp hz
    · subst z
      obtain ⟨ops,sz⟩ := fan g List.mem_cons_self
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
      rcases ops with h|h|h <;> simp_all [dgate]
    · exact ih (n+1) (fun g hg => fan g (List.mem_cons_of_mem _ hg)) _ h

private theorem dnot (n : Nat) (gs : List Gate) (hn : ∃ z ∈ gs, z.op = .not) :
    ∃ z ∈ dlist n gs, z.op = .not := by
  induction gs generalizing n with
  | nil => simp at hn
  | cons g gs ih =>
    obtain ⟨z,hz,hnot⟩ := hn
    rcases List.mem_cons.mp hz with rfl | hg
    · exact ⟨_, List.mem_cons_self, by simp [dgate,hnot]⟩
    · obtain ⟨w,hw,ha⟩ := ih (n+1) ⟨z,hg,hnot⟩
      exact ⟨w,List.mem_cons_of_mem _ hw,ha⟩

private theorem dget (w : List Bool) (h8 : w.getD 8 false = false) (hN : 8 < w.length) (i : Nat) :
    (w.map (!·)).getD (dclip w.length i) false = !(w.getD i false) := by
  unfold dclip
  split
  · rename_i hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]
  · rename_i hi
    have h : w[8] = false := by
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hN] using h8
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hN,
      List.getElem?_eq_none (Nat.le_of_not_gt hi),h]

private theorem dstep (w : List Bool) (h8 : w.getD 8 false = false) (hN : 8 < w.length)
    (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dgate w.length g).op.eval ((dgate w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
    !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  simp only at hlen
  have t8 : (w.map (!·)).getD 8 false = true := by
    simpa [dclip,hN,h8] using dget w h8 hN 8
  rcases hop with rfl | rfl | rfl
  all_goals
    match ins, hlen with
    | [], _ => simp [dgate,GateOp.eval,t8]
    | [i], _ => simp [dgate,GateOp.eval,dget w h8 hN]
    | [i,j], _ => simp [dgate,GateOp.eval,dget w h8 hN,Bool.not_and,Bool.not_or]

private theorem dfold (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (w : List Bool), w.getD 8 false = false → 8 < w.length →
      run (dlist w.length gs) (w.map (!·)) = (run gs w).map (!·) := by
  induction gs with
  | nil => intros; rfl
  | cons g gs ih =>
    intro w h8 hN
    let t := g.op.eval (g.inputs.map fun i => w.getD i false)
    have he := dstep w h8 hN g (hg g List.mem_cons_self)
    have go := ih (fun z hz => hg z (List.mem_cons_of_mem _ hz)) (w ++ [t])
        (by rw [List.getD_append _ _ _ _ hN,h8]) (by simp; omega)
    simp only [List.length_append,List.length_singleton,List.map_append,List.map_cons,List.map_nil] at go
    change run (dlist (w.length+1) gs) (w.map (!·) ++ [_]) = (run gs (w ++ [t])).map (!·)
    rw [he]; exact go

private theorem rlen (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]; simp; omega
end PEqualNP.Outside.L_meta_42698
