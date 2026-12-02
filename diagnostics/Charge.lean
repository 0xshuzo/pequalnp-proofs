import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.Forest
set_option maxHeartbeats 0
set_option maxRecDepth 20000
abbrev V := Bool × Fin 5
abbrev I := V ⊕ Unit
def code (o : Fin 5 → Bool) : Nat := List.sum ((List.finRange 5).map fun i => if o i then 2^i.val else 0)
def solutions : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,48,50,2,4,52,54,6,8,56,58,10,12,60,62,14,16,32,34,18,20,36,38,22,24,40,42,26,28,44,46,30,0,1,65,64,69,68,4,5,8,9,73,72,77,76,12,13,16,17,81,80,85,84,20,21,24,25,89,88,93,92,28,29,0,2,64,66,68,70,4,6,8,10,72,74,76,78,12,14,16,18,80,82,84,86,20,22,24,26,88,90,92,94,28,30,0,1,2,3,130,131,128,129,138,139,136,137,8,9,10,11,16,17,18,19,146,147,144,145,154,155,152,153,24,25,26,27,0,48,50,2,178,130,128,176,186,138,136,184,8,56,58,10,16,32,34,18,162,146,144,160,170,154,152,168,24,40,42,26,0,1,4,5,128,129,132,133,136,137,140,141,8,9,12,13,16,17,20,21,144,145,148,149,152,153,156,157,24,25,28,29,0,2,4,6,128,130,132,134,136,138,140,142,8,10,12,14,16,18,20,22,144,146,148,150,152,154,156,158,24,26,28,30,0,1,2,3,4,5,6,7,48,49,50,51,52,53,54,55,32,33,34,35,36,37,38,39,16,17,18,19,20,21,22,23,0,130,128,2,4,134,132,6,178,48,50,176,182,52,54,180,162,32,34,160,166,36,38,164,16,146,144,18,20,150,148,22,0,1,65,64,69,68,4,5,48,49,113,112,117,116,52,53,32,33,97,96,101,100,36,37,16,17,81,80,85,84,20,21,0,2,64,66,68,70,4,6,50,48,114,112,118,116,54,52,34,32,98,96,102,100,38,36,16,18,80,82,84,86,20,22,0,1,2,3,8,9,10,11,48,49,50,51,56,57,58,59,32,33,34,35,40,41,42,43,16,17,18,19,24,25,26,27,0,138,136,2,8,130,128,10,186,48,50,184,178,56,58,176,170,32,34,168,162,40,42,160,16,154,152,18,24,146,144,26,0,1,4,5,8,9,12,13,48,49,52,53,56,57,60,61,32,33,36,37,40,41,44,45,16,17,20,21,24,25,28,29,0,2,4,6,8,10,12,14,50,48,54,52,58,56,62,60,34,32,38,36,42,40,46,44,16,18,20,22,24,26,28,30,0,64,2,66,4,68,6,70,8,72,10,74,12,76,14,78,65,1,67,3,69,5,71,7,73,9,75,11,77,13,79,15,0,32,34,2,4,36,38,6,8,40,42,10,12,44,46,14,1,33,35,3,5,37,39,7,9,41,43,11,13,45,47,15,0,324,260,64,256,68,4,320,8,332,268,72,264,76,12,328,325,1,65,261,69,257,321,5,333,9,73,269,77,265,329,13,0,2,64,66,68,70,4,6,8,10,72,74,76,78,12,14,1,3,65,67,69,71,5,7,9,11,73,75,77,79,13,15,0,64,2,66,130,194,128,192,138,202,136,200,8,72,10,74,65,1,67,3,195,131,193,129,203,139,201,137,73,9,75,11,0,32,34,2,162,130,128,160,170,138,136,168,8,40,42,10,1,33,35,3,163,131,129,161,171,139,137,169,9,41,43,11,0,68,4,64,128,196,132,192,136,204,140,200,8,76,12,72,69,1,65,5,197,129,193,133,205,137,201,141,77,9,73,13,0,2,4,6,128,130,132,134,136,138,140,142,8,10,12,14,1,3,5,7,129,131,133,135,137,139,141,143,9,11,13,15,0,64,2,66,4,68,6,70,16,80,18,82,20,84,22,86,65,1,67,3,69,5,71,7,81,17,83,19,85,21,87,23,0,32,34,2,4,36,38,6,16,48,50,18,20,52,54,22,1,33,35,3,5,37,39,7,17,49,51,19,21,53,55,23,0,340,276,64,272,68,4,336,16,324,260,80,256,84,20,320,341,1,65,277,69,273,337,5,325,17,81,261,85,257,321,21,0,2,64,66,68,70,4,6,16,18,80,82,84,86,20,22,1,3,65,67,69,71,5,7,17,19,81,83,85,87,21,23,0,64,2,66,8,72,10,74,16,80,18,82,24,88,26,90,65,1,67,3,73,9,75,11,81,17,83,19,89,25,91,27,0,32,34,2,8,40,42,10,16,48,50,18,24,56,58,26,1,33,35,3,9,41,43,11,17,49,51,19,25,57,59,27,0,68,4,64,8,76,12,72,16,84,20,80,24,92,28,88,69,1,65,5,77,9,73,13,85,17,81,21,93,25,89,29,0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31]

def pick (o d : Fin 5→Bool) (i : Fin 5) (right : Bool) : Bool :=
  (solutions[32*code o+code d]!).testBit (i.val+(if right then 5 else 0))
def next (i : Fin 5) : Fin 5 := i+1
def primary (i : Fin 5) (rev : Bool) := if rev then next i else i
def beyond (i : Fin 5) (rev : Bool) := if rev then i else next i
theorem cycle : ∀ (o d : Fin 5→Bool) (i : Fin 5),
    (pick o d (primary i (o i)) false != pick o d (beyond i (o i)) true)=d i := by decide +kernel
def center (i : I) (rev : Bool) : V := match i with
  | .inl (b,v) => (b, primary v rev)
  | .inr _ => (rev,0)
def outer (i : I) (rev : Bool) : V := match i with
  | .inl (b,v) => (b, beyond v rev)
  | .inr _ => (!rev,0)
theorem cancel : ∀ a b t : Bool,((a != t) != (b != t))=(a!=b) := by decide
theorem bridge_flip : ∀ a b d : Bool, (a != (b != ((a != b) != d)))=d ∧
    ((a != ((a != b) != d)) != b)=d := by decide
theorem all_signatures (o d : I→Bool) : ∃ x y : V→Bool,
    ∀ i,(x (center i (o i)) != y (outer i (o i)))=d i := by
  let base (right : Bool) (v : V) := pick (fun i => o (.inl (v.1,i))) (fun i => d (.inl (v.1,i))) v.2 right
  let e : I := Sum.inr ()
  let flip := (base false (center e (o e)) != base true (outer e (o e))) != d e
  let lift (right : Bool) (v : V) := if v.1 then (base right v != flip) else base right v
  refine ⟨lift false,lift true,?_⟩
  intro i
  cases i with
  | inl v =>
    obtain ⟨b,i⟩ := v
    cases b <;> simp only [center,outer,lift,ite_false,ite_true,Bool.false_eq_true,cancel] <;> exact cycle _ _ i
  | inr u =>
    cases u
    change (lift false (center e (o e)) != lift true (outer e (o e)))=d e
    by_cases h : o e=true
    · have eq := (bridge_flip (base false (true,0)) (base true (false,0)) (d e)).2
      simpa only [lift,flip,h,e,center,outer,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] using eq
    · have hz : o e=false := Bool.eq_false_iff.mpr h
      simpa only [hz,e,center,outer,lift,flip,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] using
        (bridge_flip (base false (false,0)) (base true (true,0)) (d e)).1

def label : V → Fin 10 := fun v => if v.1 then ![2,1,6,9,7] v.2 else ![3,4,0,5,8] v.2
def inv : Fin 10 → V := ![(false,2),(true,1),(true,0),(false,0),(false,1),(false,3),(true,2),(true,4),(false,4),(true,3)]
theorem leftInv : ∀ v, inv (label v)=v := by decide +kernel
def ng : Fin 10 → Nat := ![48,68,138,276,521,385,770,548,104,208]
theorem legal : ∀ (i : I) (r : Bool), (ng (label (center i r))).testBit (label (outer i r)).val = true := by decide +kernel
theorem labeled (o d : I→Bool) : ∃ x y : Fin 10→Bool,
    ∀ i,(x (label (center i (o i))) != y (label (outer i (o i))))=d i := by
  obtain ⟨x,y,h⟩ := all_signatures o d
  exact ⟨x ∘ inv,y ∘ inv,fun i => by simpa [Function.comp_def,leftInv] using h i⟩
end PEqualNP.Outside.L_meta_9755.Forest
namespace PEqualNP.Outside.L_meta_9755.Forest
abbrev P := Fin 10
abbrev Arc := P × P
inductive Merges : List (Finset P) → List Arc → Prop where
  | start : Merges (List.ofFn fun p : P => ({p} : Finset P)) []
  | add {bank arcs A B a b} (prev : Merges bank arcs) (av : A∈bank) (bv : B∈bank)
      (aa : a∈A) (bb : b∈B) : Merges ((A∪B)::bank) ((a,b)::arcs)
def parity (y : P→Bool) (z : Arc) := y z.1 != y z.2
theorem transfer : ∀ a b c d : Bool,(a!=b)=(c!=d) → (a!=c)=(b!=d) := by decide
theorem recover : ∀ a b c d e f : Bool,(a!=b)=(c!=d) → (b!=d)=(e!=f) → (a!=e)=(c!=f) := by decide
theorem coherent {bank arcs} (seq : Merges bank arcs) (y z : P→Bool)
    (same : ∀ e∈arcs,parity y e=parity z e) :
    ∀ A∈bank,∀ a∈A,∀ b∈A,(y a != z a)=(y b != z b) := by
  induction seq with
  | start =>
    intro A h a ha b hb
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp h
    rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb]
  | @add bank arcs A B a b seq av bv aa bb ih =>
    have prev := ih (fun e he => same e (List.mem_cons_of_mem _ he))
    have cross : (y a != z a)=(y b != z b) := transfer _ _ _ _ (same (a,b) (List.mem_cons_self ..))
    intro C hc p hp q hq
    rcases List.mem_cons.mp hc with rfl|old
    · rcases Finset.mem_union.mp hp with pA|pB <;> rcases Finset.mem_union.mp hq with qA|qB
      · exact prev _ av _ pA _ qA
      · exact (prev _ av _ pA _ aa).trans (cross.trans (prev _ bv _ bb _ qB))
      · exact (prev _ bv _ pB _ bb).trans (cross.symm.trans (prev _ av _ aa _ qA))
      · exact prev _ bv _ pB _ qB
    · exact prev _ old _ hp _ hq

theorem atoms_price {bank arcs k} (seq : Merges bank arcs) (o : I→Bool)
    (owner : I→Fin k) (hub representative : Fin k→P) (operand : Fin k→Finset P)
    (route : ∀ i,hub (owner i)=label (center i (o i)))
    (live : ∀ i,operand (owner i)∈bank)
    (tap : ∀ i,representative (owner i)∈operand (owner i))
    (pins : ∀ i,label (outer i (o i))∈operand (owner i)) : 11 ≤ arcs.length+k := by
  classical
  choose x y outputs using labeled o
  let code (d : I→Bool) : (Fin arcs.length ⊕ Fin k) → Bool := Sum.elim
    (fun q => parity (y d) (arcs.get q)) (fun j => x d (hub j) != y d (representative j))
  have distinct : Function.Injective code := by
    intro a b eq
    funext i
    have same : ∀ e∈arcs,parity (y a) e=parity (y b) e := by
      intro e he
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp he
      have h := congrFun eq (.inl j)
      change parity (y a) (arcs.get j)=parity (y b) (arcs.get j) at h
      simpa only [hj] using h
    have kept := coherent seq (y a) (y b) same _ (live i) _ (tap i) _ (pins i)
    have h := congrFun eq (.inr (owner i))
    change (x a (hub (owner i)) != y a (representative (owner i))) =
      (x b (hub (owner i)) != y b (representative (owner i))) at h
    rw [route] at h
    exact (outputs a i).symm.trans ((recover _ _ _ _ _ _ h kept).trans (outputs b i))
  have sizes := Fintype.card_le_of_injective code distinct
  have count : (2:Nat)^11 ≤ 2^(arcs.length+k) := by simpa [I,V] using sizes
  by_contra! h
  have bound : 2^(arcs.length+k) ≤ 2^10 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end PEqualNP.Outside.L_meta_9755.Forest
