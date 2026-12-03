import Mathlib
import PEqualNP.Defs

namespace Forest8577Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def liftGate (g : Gate) : BinaryGate :=
  ⟨fun a b => g.op.eval [a, b], g.inputs[0]?.getD 0, g.inputs[1]?.getD 0⟩

theorem lift_step (g : Gate) (h : g.inputs.length = 2) (w : List Bool) :
    (liftGate g).op (w.getD (liftGate g).left false) (w.getD (liftGate g).right false) =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rcases g with ⟨op, _ | ⟨i, _ | ⟨j, _ | ⟨k, ks⟩⟩⟩⟩ <;> first | rfl | simp at h <;> omega

theorem lift_wires (gs : List Gate) (h : ∀ g ∈ gs, g.inputs.length = 2) (w : List Bool) :
    (BinaryCircuit.mk (gs.map liftGate) 0).wires w = (Circuit.mk gs 0).wires w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (BinaryCircuit.mk (gs.map liftGate) 0).wires
      (w ++ [(liftGate g).op (w.getD (liftGate g).left false) (w.getD (liftGate g).right false)]) =
      (Circuit.mk gs 0).wires (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    rw [lift_step g (h g List.mem_cons_self)]
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) _

theorem hasBinary (n : Nat) (C : Circuit) (h : ∀ g ∈ C.gates, g.inputs.length = 2) :
    HasBinarySize n (circuitFun n C) C.size := by
  refine ⟨⟨C.gates.map liftGate, C.output⟩, ?_, ?_⟩
  · simp [BinaryCircuit.size, Circuit.size]
  · intro x
    exact congrArg (fun w : List Bool => w.getD C.output false) (lift_wires C.gates h (List.ofFn x))

end Forest8577Bridge

namespace PEqualNP.Outside.L_meta_8577_aux.Forest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def left {n : Nat} : Fin n → Fin (n+n) := Fin.castAdd n
def right {n : Nat} : Fin n → Fin (n+n) := Fin.natAdd n
lemma sides {n : Nat} (a b : Fin n) : left a ≠ right b := by
  intro eq
  have h := congrArg Fin.val eq
  change a.val=n+b.val at h
  have ha := a.isLt
  omega
lemma left_inj {n : Nat} {a b : Fin n} (h : left a=left b) : a=b :=
  Fin.ext (congrArg (fun i : Fin (n+n) => i.val) h)
lemma right_inj {n : Nat} {a b : Fin n} (h : right a=right b) : a=b := by
  have h' := congrArg Fin.val h
  change n+a.val=n+b.val at h'
  exact Fin.ext (by omega)
def graph {n : Nat} (E : Finset (Fin n × Fin n)) : SimpleGraph (Fin (n+n)) :=
  SimpleGraph.fromRel (fun x y => ∃a b,(a,b)∈E ∧ x=left a ∧ y=right b)
lemma graph_adj {n : Nat} (E : Finset (Fin n × Fin n)) (x y : Fin (n+n)) :
    (graph E).Adj x y ↔
      (∃a b,(a,b)∈E ∧ x=left a ∧ y=right b) ∨
      (∃a b,(a,b)∈E ∧ y=left a ∧ x=right b) := by
  rw [graph,SimpleGraph.fromRel_adj]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rintro rfl
    rcases h with ⟨a,b,_,hl,hr⟩|⟨a,b,_,hl,hr⟩ <;> exact sides a b (hl.symm.trans hr)
lemma graph_lr {n : Nat} (E : Finset (Fin n × Fin n)) (a b : Fin n) :
    (graph E).Adj (left a) (right b) ↔ (a,b)∈E := by
  rw [graph_adj]
  constructor
  · rintro (⟨c,d,mem,hc,hd⟩|⟨c,d,_,_,bad⟩)
    · obtain rfl := left_inj hc
      obtain rfl := right_inj hd
      exact mem
    · exact False.elim (sides a d bad)
  · intro mem
    exact Or.inl ⟨a,b,mem,rfl,rfl⟩

theorem graphFloor {n : ℕ} (E : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n))
    (matching : ∀i,(i,p i)∈E) (C : Circuit) (ao : PEqualNP.TopForm.IsAO2 (n+n) C)
    (rep : ∀ x,circuitFun (n+n) C x=decide (∃a b,(a,b)∈E ∧ x (left a)=true ∧ x (right b)=true))
    (ne : E.Nonempty) (forest : (graph E).IsAcyclic)
    (law : ∀ (n t s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsAcyclic → (∃ u v : Fin n, G.Adj u v) →
      (∃ S : Finset (Fin n), CoverPromise.IsVertexCover G S ∧ S.card=t) →
      (∀ S : Finset (Fin n), CoverPromise.IsVertexCover G S → t≤S.card) →
      HasBinarySize n (fun x=>decide (∃ u v, G.Adj u v ∧ x u=true ∧ x v=true)) s ↔
        G.edgeFinset.card + t ≤ s + 1) : E.card+n≤C.size+1 := by
  classical
  let G := graph E
  have has : ∃u v,G.Adj u v := by
    obtain ⟨⟨a,b⟩,m⟩:=ne
    exact ⟨left a,right b,(graph_lr E a b).mpr m⟩
  let L := Finset.univ.image (@left n)
  have lc : L.card=n := by
    simp [L,Finset.card_image_of_injective _ (show Function.Injective (@left n) from fun _ _ h=>left_inj h)]
  have covers : CoverPromise.IsVertexCover G L := by
    intro u v edge
    rcases (graph_adj E u v).mp edge with ⟨a,b,m,rfl,rfl⟩|⟨a,b,m,rfl,rfl⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have lower (S : Finset (Fin (n+n))) (hs : CoverPromise.IsVertexCover G S) : n≤S.card := by
    let pick : Fin n→Fin (n+n) := fun i=>if left i∈S then left i else right (p i)
    have hm (i) : pick i∈S := by
      by_cases h:left i∈S
      · simpa [pick,h] using h
      · simpa [pick,h] using (hs _ _ ((graph_lr E i (p i)).mpr (matching i))).resolve_left h
    have hi : Function.Injective pick := by
      intro i j eq
      unfold pick at eq
      split at eq <;> split at eq
      · exact left_inj eq
      · exact (sides _ _ eq).elim
      · exact (sides _ _ eq.symm).elim
      · exact p.injective (right_inj eq)
    have sub : Finset.univ.image pick⊆S := by
      intro q h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact hm i
    simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card sub
  have spec : circuitFun (n+n) C=(fun x=>decide (∃u v,G.Adj u v ∧ x u=true ∧ x v=true)) := by
    funext x
    rw [rep]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i,j,ij,il,jr⟩
      exact ⟨left i,right j,(graph_lr E i j).mpr ij,il,jr⟩
    · rintro ⟨u,v,e,hu,hv⟩
      rcases (graph_adj E u v).mp e with ⟨i,j,ij,rfl,rfl⟩|⟨i,j,ij,rfl,rfl⟩
      · exact ⟨i,j,ij,hu,hv⟩
      · exact ⟨i,j,ij,hv,hu⟩
  have cost:=Forest8577Bridge.hasBinary (n+n) C ao.2.2
  rw [spec] at cost
  have lb:=(law _ n C.size G forest has ⟨L,covers,lc⟩ lower).mp cost
  let pair : Fin n × Fin n → Sym2 (Fin (n+n)) := fun e=>s(left e.1,right e.2)
  have inj : Function.Injective pair := by
    intro a b h
    change s(left a.1,right a.2)=s(left b.1,right b.2) at h
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,_⟩
    · exact Prod.ext (left_inj h1) (right_inj h2)
    · exact (sides _ _ h1).elim
  have sub : E.image pair⊆G.edgeFinset := by
    intro q h
    obtain ⟨a,m,rfl⟩:=Finset.mem_image.mp h
    exact G.mem_edgeFinset.mpr ((graph_lr E a.1 a.2).mpr m)
  have edgeCount : E.card≤G.edgeFinset.card := by simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub
  omega
end PEqualNP.Outside.L_meta_8577_aux.Forest
