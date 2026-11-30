import PEqualNP.Defs
namespace Sharp17147
open PEqualNP.CircuitLowerBounds
abbrev Bank := Nat → Bool
def gateValue (g : Gate) (x : Bank) : Bool := g.op.eval (g.inputs.map x)

def step (n : Nat) (g : Gate) (x : Bank) : Bank :=
  fun j => if j = n then gateValue g x else x j

def execute : (n : Nat) → List Gate → Bank → Bank
  | _, [], x => x
  | n, g :: gs, x => execute (n+1) gs (step n g x)

namespace Cut
def joins (gs : List Gate) : Nat :=
  (gs.map (fun g => match g.op with | .and => 1 | _ => 0)).sum

end Cut
namespace Choices
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
def code (n : Nat) (gs : List Gate) (x : Bank) : List Bool :=
  match gs with
  | [] => []
  | g::tail =>
    let b := code (n+1) tail (step n g x)
    match g.op with
    | .and => x (g.inputs.headD 0) :: b
    | _ => b
def meet0 (x y z : Bank) := ∀ j, x j=false → y j=false → z j=false

theorem intersectAnd (ins : List Nat) (fan : ins.length≤2) (x y z : Bank)
    (same : x (ins.headD 0)=y (ins.headD 0)) (link : meet0 x y z)
    (a : GateOp.and.eval (ins.map x)=false) (b : GateOp.and.eval (ins.map y)=false) :
    GateOp.and.eval (ins.map z)=false := by
  cases ins with
  | nil => simp [GateOp.eval] at a
  | cons i rest =>
    change x i=y i at same
    cases e : x i with
    | false =>
      have fail := link i e (same.symm.trans e)
      simp [GateOp.eval,fail]
    | true =>
      have ey := same.symm.trans e
      cases rest with
      | nil => simp [GateOp.eval,e] at a
      | cons j tail =>
        have len : tail.length = 0 := by simp only [List.length_cons] at fan; omega
        have nilTail := List.length_eq_zero_iff.mp len
        subst tail
        have a' : x j=false := by simpa [GateOp.eval,e] using a
        have b' : y j=false := by simpa [GateOp.eval,ey] using b
        have fail := link j a' b'
        simp [GateOp.eval,fail]

theorem retain (gs : List Gate) (n : Nat) (x y z : Bank)
    (hm : ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (codes : code n gs x = code n gs y) (init : meet0 x y z) :
    meet0 (execute n gs x) (execute n gs y) (execute n gs z) := by
  induction gs generalizing n x y z with
  | nil => exact init
  | cons g rest ih =>
    have h := hm g List.mem_cons_self
    have next : code (n+1) rest (step n g x)=code (n+1) rest (step n g y) := by
      rcases h.1 with op | op
      · exact (List.cons.inj (by simpa only [code,op] using codes)).2
      · simpa only [code,op] using codes
    apply ih (n+1) _ _ _ (fun g hg => hm g (List.mem_cons_of_mem _ hg)) next
    intro u au bu
    by_cases eq : u=n
    · subst u
      simp only [step,if_pos rfl] at au bu ⊢
      rcases h.1 with op|op
      · have first : x (g.inputs.headD 0)=y (g.inputs.headD 0) := by
          have both := codes
          simp only [code,op,List.cons.injEq] at both
          exact both.1
        change g.op.eval (g.inputs.map z)=false
        change g.op.eval (g.inputs.map x)=false at au
        change g.op.eval (g.inputs.map y)=false at bu
        rw [op] at au bu ⊢
        exact intersectAnd _ h.2 _ _ _ first init au bu
      · have criterion (w : Bank) : gateValue g w=false ↔ ∀ i∈g.inputs,w i=false := by simp [gateValue,op,GateOp.eval]
        exact (criterion z).mpr fun i hi => init i ((criterion x).mp au i hi) ((criterion y).mp bu i hi)
    · simp only [step,if_neg eq] at au bu ⊢
      exact init u au bu

theorem length_code (n : Nat) (gs : List Gate) (x : Bank) :
    (code n gs x).length = Cut.joins gs := by
  induction gs generalizing n x with
  | nil => rfl
  | cons g rest ih =>
    cases op : g.op <;> simp [code,op,Cut.joins,ih,Nat.add_comm]
end Choices

namespace Branch
open Choices

theorem suffixCapacity {R : Type*} [DecidableEq R] (S : Finset R)
    (gs : List Gate) (n o : Nat) (x : R → Bank) (z : R → R → Bank)
    (hm : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (off : ∀ i ∈ S, execute n gs (x i) o = false)
    (on : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → execute n gs (z i j) o = true)
    (common : ∀ i ∈ S, ∀ j ∈ S, Choices.meet0 (x i) (x j) (z i j)) :
    S.card ≤ 2^(Cut.joins gs) := by
  classical
  let d := Cut.joins gs
  let book (r : ↥S) := code n gs (x r)
  have len (r : ↥S) : (book r).length = d := length_code _ _ _
  let encode (r : ↥S) (i : Fin d) := (book r)[i.val]'(by rw [len]; exact i.isLt)
  have inj : Function.Injective encode := by
    intro a b h
    apply Subtype.ext
    by_contra ne
    have eq : book a = book b := by
      apply List.ext_getElem
      · rw [len,len]
      · intro j hj _
        exact congrFun h (⟨j,by simpa only [len] using hj⟩ : Fin d)
    have v := retain gs n (x a) (x b) (z a b) hm eq
      (common a a.property b b.property) o (off a a.property) (off b b.property)
    exact Bool.noConfusion (v.symm.trans (on a a.property b b.property ne))
  have h := Fintype.card_le_of_injective encode inj
  simpa [d] using h

-- On these rows the first input suffices to certify every false output of the gate.
theorem branchMeet (n i j : Nat) (a b z : Bank) (h : meet0 a b z)
    (aa : a i = false ∨ a j = true) (bb : b i = false ∨ b j = true) :
    meet0 (step n ⟨.and,[i,j]⟩ a) (step n ⟨.and,[i,j]⟩ b) (step n ⟨.and,[i,j]⟩ z) := by
  intro w wa wb
  by_cases e : w=n
  · subst w
    have f (x : Bank) : step n ⟨.and,[i,j]⟩ x n = (x i && x j) := by
      simp [step,gateValue,GateOp.eval]
    rw [f] at wa wb ⊢
    have ai : a i=false := by rcases aa with v|v; exact v; simpa [v] using wa
    have bi : b i=false := by rcases bb with v|v; exact v; simpa [v] using wb
    simp [h i ai bi]
  · simpa [step,e] using h w (by simpa [step,e] using wa) (by simpa [step,e] using wb)

theorem firstCost {R : Type*} [DecidableEq R] (S : Finset R)
    (n o i j : Nat) (gs : List Gate) (x : R → Bank) (z : R → R → Bank)
    (hm : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (off : ∀ a ∈ S, execute n (⟨.and,[i,j]⟩::gs) (x a) o=false)
    (on : ∀ a ∈ S, ∀ b ∈ S, a≠b → execute n (⟨.and,[i,j]⟩::gs) (z a b) o=true)
    (raw : ∀ a ∈ S, ∀ b ∈ S, meet0 (x a) (x b) (z a b)) :
    (S.filter (fun a => x a i=false ∨ x a j=true)).card ≤ 2^(Cut.joins gs) := by
  classical
  set F := S.filter (fun a => x a i=false ∨ x a j=true)
  have mem (a : R) (ha:a∈F) := Finset.mem_filter.mp ha
  exact suffixCapacity F gs (n+1) o
    (fun a => step n ⟨.and,[i,j]⟩ (x a)) (fun a b => step n ⟨.and,[i,j]⟩ (z a b))
    hm (fun a ha => off a (mem a ha).1) (fun a ha b hb => on a (mem a ha).1 b (mem b hb).1)
    (fun a ha b hb => branchMeet _ _ _ _ _ _ (raw a (mem a ha).1 b (mem b hb).1) (mem a ha).2 (mem b hb).2)

end Branch
end Sharp17147


namespace Trial17147.Capacity

open Finset

-- A branch keeps precisely the rows on which its selected operand agrees with the AND.
theorem asymmetric {R : Type*} [Fintype R] [DecidableEq R] {A B : Finset R}
    (rows : Fintype.card R = 234)
    (left : (Finset.univ \ (A \ B)).card ≤ 128)
    (right : (Finset.univ \ (B \ A)).card ≤ 128) :
    106 ≤ A.card ∧ A.card ≤ 128 ∧ 106 ≤ B.card ∧ B.card ≤ 128 ∧
      106 ≤ (A \ B).card ∧ 106 ≤ (B \ A).card := by
  have q₁ := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (A \ B))
  have q₂ := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (B \ A))
  rw [Finset.card_univ, rows] at q₁ q₂
  have ab := Finset.card_le_card (Finset.sdiff_subset : A \ B ⊆ A)
  have ba := Finset.card_le_card (Finset.sdiff_subset : B \ A ⊆ B)
  have a : A ⊆ Finset.univ \ (B \ A) := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp h).2 hi⟩
  have b : B ⊆ Finset.univ \ (A \ B) := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp h).2 hi⟩
  have hc:= Finset.card_le_card a
  have hd:= Finset.card_le_card b
  omega

theorem firstAnd {R : Type*} [Fintype R] [DecidableEq R] (rows : Fintype.card R = 234)
    (admissible : Finset R → Prop) (A B : Finset R)
    (rawA : admissible A) (rawB : admissible B)
    (geometry : ∀ U V, admissible U → admissible V → 106 ≤ U.card → U.card ≤ 128 →
       106 ≤ V.card → V.card ≤ 128 → (U \ V).card < 106) :
    128 < (Finset.univ \ (A \ B)).card ∨ 128 < (Finset.univ \ (B \ A)).card := by
  by_contra! h
  obtain ⟨ha,ha',hb,hb',hab,_⟩ := asymmetric rows h.1 h.2
  exact (Nat.not_lt_of_ge hab) (geometry A B rawA rawB ha ha' hb hb')

end Trial17147.Capacity

namespace Sharp17147.Branch
open PEqualNP.CircuitLowerBounds
open Choices

theorem commStep (n i j : Nat) (x : Bank) :
    step n ⟨.and,[j,i]⟩ x = step n ⟨.and,[i,j]⟩ x := by
  funext k
  simp [step,gateValue,GateOp.eval,Bool.and_comm]

theorem largePhysical {R : Type*} [Fintype R] [DecidableEq R]
    (rows : Fintype.card R = 234) (n o i j : Nat) (gs : List Gate)
    (x : R → Bank) (z : R → R → Bank)
    (hm : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (off : ∀ a, execute n (⟨.and,[i,j]⟩::gs) (x a) o=false)
    (on : ∀ a b, a≠b → execute n (⟨.and,[i,j]⟩::gs) (z a b) o=true)
    (raw : ∀ a b, meet0 (x a) (x b) (z a b))
    (bank : Finset R → Prop)
    (hi : bank (Finset.univ.filter (fun a => x a i=true)))
    (hj : bank (Finset.univ.filter (fun a => x a j=true)))
    (geo : ∀ A B, bank A → bank B →106≤A.card → A.card≤128 →106≤B.card → B.card≤128 →
      (A \ B).card < 106) : 8≤Cut.joins gs := by
  classical
  let A := Finset.univ.filter (fun a => x a i=true)
  let B := Finset.univ.filter (fun a => x a j=true)
  have sets (u v : Nat) :
      (Finset.univ.filter (fun a => x a u=false ∨ x a v=true)) =
       Finset.univ \ ((Finset.univ.filter (fun a => x a u=true)) \ (Finset.univ.filter (fun a => x a v=true))) := by
    ext a
    cases e : x a u <;> cases f : x a v <;> simp [e,f]
  have ab := firstCost (Finset.univ : Finset R) n o i j gs x z hm (fun a _ => off a)
    (fun a _ b _ => on a b) (fun a _ b _ => raw a b)
  have ba := firstCost (Finset.univ : Finset R) n o j i gs x z hm
    (fun a _ => by simpa only [execute,commStep n i j] using off a)
    (fun a _ b _ ne => by simpa only [execute,commStep n i j] using on a b ne)
    (fun a _ b _ => raw a b)
  rw [sets] at ab ba
  change (Finset.univ \ (A \ B)).card ≤ _ at ab
  change (Finset.univ \ (B \ A)).card ≤ _ at ba
  have k := Trial17147.Capacity.firstAnd rows bank A B hi hj geo
  by_contra! h
  have pow : 2^Cut.joins gs ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Sharp17147.Branch
