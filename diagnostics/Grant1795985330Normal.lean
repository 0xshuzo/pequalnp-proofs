import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_25454.Normalize
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def legal (g : Gate) : Prop := g.op ∈ ({GateOp.and,GateOp.or}:Set GateOp) ∧ g.inputs.length≤2
def clean (n : Nat) (g : Gate) : Gate :=
  if g.op=.and then
    if ∀ i∈g.inputs, i<n then g else ⟨.or,[]⟩
  else ⟨.or,g.inputs.filter (fun i => decide (i<n))⟩

theorem good (n : Nat) (g : Gate) (hg : legal g) : legal (clean n g) := by
  unfold clean
  split
  · split
    · exact hg
    · simp [legal]
  · exact ⟨by simp,(List.length_filter_le ..).trans hg.2⟩
theorem prev (n : Nat) (g : Gate) : ∀ i∈(clean n g).inputs,i<n := by
  unfold clean
  split
  · split
    · assumption
    · simp
  · simp

def val (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map (fun i => w.getD i false))
theorem agrees (w : List Bool) (g : Gate) (hg : legal g) : val w (clean w.length g)=val w g := by
  unfold clean
  by_cases ha : g.op=.and
  · rw [if_pos ha]
    split
    · rfl
    · rename_i bad
      apply Bool.eq_iff_iff.mpr
      simp only [val,ha,GateOp.eval,List.map_nil,List.any_nil,Bool.false_eq_true,false_iff,
        List.all_eq_true,List.mem_map]
      intro hh
      apply bad
      intro i hi
      by_contra! large
      have hz : w.getD i false=false := List.getD_eq_default _ _ large
      have := hh false ⟨i,hi,hz⟩
      cases this
  · rw [if_neg ha]
    have hop : g.op=.or := by
      have oh := hg.1
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at oh
      exact oh.resolve_left ha
    apply Bool.eq_iff_iff.mpr
    simp only [val,hop,GateOp.eval,List.any_eq_true,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨v,⟨i,⟨hi,_⟩,e⟩,hv⟩;exact ⟨v,⟨i,hi,e⟩,hv⟩
    · rintro ⟨v,⟨i,hi,rfl⟩,hv⟩
      refine ⟨_,⟨i,⟨hi,?_⟩,rfl⟩,hv⟩
      by_contra! large
      rw [List.getD_eq_default _ _ large] at hv
      cases hv

def norm (n : Nat) : List Gate → List Gate
  | [] => []
  | g::gs => clean n g :: norm (n+1) gs
theorem nlen (n : Nat) (gs : List Gate) : (norm n gs).length=gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [norm,ih]
theorem nlegal (n : Nat) (gs : List Gate) (h : ∀g∈gs,legal g) : ∀g∈norm n gs,legal g := by
  induction gs generalizing n with
  | nil => simp [norm]
  | cons g gs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · apply good; exact h _ (by simp)
    · exact ih (n+1) (fun a ha => h a (List.mem_cons_of_mem _ ha)) z hz
theorem nback (n : Nat) (gs : List Gate) (j : Nat) (hj : j < (norm n gs).length) :
    ∀i∈((norm n gs)[j]).inputs,i<n+j := by
  induction gs generalizing n j with
  | nil => simp [norm] at hj
  | cons g gs ih =>
    cases j with
    | zero => simpa [norm] using prev n g
    | succ j =>
      have hj' : j < (norm (n+1) gs).length := by simpa [norm] using hj
      simpa only [norm,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using ih (n+1) j hj'
def run (w : List Bool) (gs : List Gate) := gs.foldl (fun a g=>a++[val a g]) w
theorem simulate (gs : List Gate) (h : ∀g∈gs,legal g) (w : List Bool) :
    run w (norm w.length gs)=run w gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have e := agrees w g (h g (by simp))
    change run (w++[val w (clean w.length g)]) (norm (w.length+1) gs) = run (w++[val w g]) gs
    rw [e]
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using
      ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)) (w++[val w g])

def Checked {r c : Nat} (G : Fin r → Fin c → Bool) (s : Nat) :=
  ∃ C : Circuit, Monotone2 C ∧ ReadsBack (r+c) C ∧ C.size≤s ∧ Represents G C
theorem checked_iff {r c s : Nat} {G : Fin r → Fin c → Bool} : Checked G s ↔ RepSizeAtMost G s := by
  constructor
  · rintro ⟨C,hm,_,hs,hg⟩; exact ⟨C,hm,hs,hg⟩
  · rintro ⟨C,hm,hs,hg⟩
    let gs:=norm (r+c) C.gates
    refine ⟨⟨gs,C.output⟩,nlegal _ _ hm,?_,?_,?_⟩
    · intro j hj i hi
      change i ∈ (gs.getD j _).inputs at hi
      rw [List.getD_eq_getElem _ _ hj] at hi
      exact nback _ _ j hj i hi
    · simpa [Circuit.size,gs,nlen] using hs
    · intro u v
      rw [←hg u v]
      let w:=oneEach u v
      have hw : w.length=r+c := by simp [w,oneEach]
      change (run w gs).getD C.output false=(run w C.gates).getD C.output false
      rw [show gs=norm w.length C.gates from by simp [gs,hw],simulate _ hm]
end PEqualNP.Outside.L_meta_25454.Normalize
