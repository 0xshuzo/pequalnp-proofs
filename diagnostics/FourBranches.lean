import PEqualNP.Defs
namespace Lpcx178BranchCut
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem resolve_branch {V : Type} [DecidableEq V] {D H R : LinClause V}
    (a : V → Bool) {f : Finset V}
    (rr : R = D.erase (f, false) ∪ H.erase (f, true))
    (fr : ¬ LinClauseSat a R) :
    if Odd (f.filter (fun x => a x = true)).card
    then ¬ LinClauseSat a D else ¬ LinClauseSat a H := by
  subst R
  by_cases h : Odd (f.filter (fun x => a x = true)).card
  · rw [ite_eq_left h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat
  · rw [ite_eq_right h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat

def phase (f : Finset V) (x : V → Bool) := Odd (f.filter (fun i => x i=true)).card

def Split (F : Set (LinClause V)) (π : List (LinClause V)) (P : (V → Bool) → Prop) : Prop :=
  ∃ (pre suf : List (LinClause V)) (C D R : LinClause V) (f : Finset V),
    π=pre++R::suf ∧ IsLinDerivation F suf ∧ C∈suf ∧ D∈suf ∧
    (f,false)∈C ∧ (f,true)∈D ∧ R=C.erase (f,false) ∪ D.erase (f,true) ∧
    (∃x,P x ∧ phase f x) ∧ (∃x,P x ∧ ¬phase f x) ∧ ∀x,P x → ¬LinClauseSat x R

theorem later {F : Set (LinClause V)} {π P} (K : LinClause V) :
    Split F π P → Split F (K::π) P := by
  rintro ⟨pre,suf,C,D,R,f,rfl,rest⟩
  exact ⟨K::pre,suf,C,D,R,f,rfl,rest⟩

theorem physicalSplit {F : Set (LinClause V)} {π : List (LinClause V)}
    (d : IsLinDerivation F π) (P : (V → Bool) → Prop)
    (raw : ∀ C∈F, ∃x,P x ∧ LinClauseSat x C) :
    ∀ K∈π, (∀x,P x → ¬LinClauseSat x K) → Split F π P := by
  classical
  induction d with
  | nil => simp
  | @ax tail C before ax ih =>
    intro K mem fail
    rcases List.mem_cons.mp mem with rfl|hm
    · obtain ⟨x,hx,sat⟩ := raw _ ax
      exact False.elim (fail x hx sat)
    · exact later _ (ih K hm fail)
  | @weak tail C D before hc weaken ih =>
    intro K mem fail
    rcases List.mem_cons.mp mem with rfl|hm
    · exact later _ (ih C hc (fun x hx sat => fail x hx (weaken x sat)))
    · exact later _ (ih K hm fail)
  | @res tail C D R before hc hd rule ih =>
    intro K mem fail
    rcases List.mem_cons.mp mem with rfl|hm
    · obtain ⟨f,fc,fd,eq⟩ := rule
      by_cases pos : ∃x,P x ∧ phase f x
      · by_cases neg : ∃x,P x ∧ ¬phase f x
        · exact ⟨[],tail,C,D,_,f,rfl,before,hc,hd,fc,fd,eq,pos,neg,fail⟩
        · apply later _ (ih C hc ?_)
          intro x hx
          have ph : phase f x := by by_contra hn; exact neg ⟨x,hx,hn⟩
          simpa only [if_pos (show Odd _ from ph)] using resolve_branch x eq (fail x hx)
      · apply later _ (ih D hd ?_)
        intro x hx
        have ph : ¬phase f x := fun yes => pos ⟨x,hx,yes⟩
        simpa only [if_neg (show ¬Odd _ from ph)] using resolve_branch x eq (fail x hx)
    · exact later _ (ih K hm fail)
end Lpcx178BranchCut
namespace Lpcx178ThreeDemands
open PEqualNP.ProofComplexity
section
variable {V : Type} [DecidableEq V]
def flip (x : V→Bool) (v : V) (i : V) := if i=v then !(x i) else x i

theorem opposite {x : V→Bool} {f : Finset V} {v : V} (hv : v∈f) (b : Bool) :
    LinEqSat (flip x v) (f,b) ↔ ¬LinEqSat x (f,b) := by
  let S := (f.erase v).filter (fun i=>x i=true)
  have nv : v∉S := by simp [S]
  have h0 : f.filter (fun i=>x i=true) = (if x v then insert v S else S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S]
    · cases hx : x v <;> simp [hx,S,he]
  have h1 : f.filter (fun i=>flip x v i=true) = (if x v then S else insert v S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S,flip]
    · cases hx : x v <;> simp [hx,S,he,flip]
  unfold LinEqSat
  change (Odd (f.filter (fun i=>flip x v i=true)).card ↔ b=true) ↔
    ¬(Odd (f.filter (fun i=>x i=true)).card ↔ b=true)
  rw [h0,h1]
  cases xx : x v <;> cases b <;> simp [xx,Finset.card_insert_of_notMem nv,Nat.odd_iff] <;> omega


end
abbrev Cell := Fin 5 × Fin 4
def board (x : Cell → Bool) : Prop :=
  ∀ i j : Cell, i.2 = j.2 → x i = true → x j = true → i = j
def served (x : Cell → Bool) (p : Fin 5) := ∃ h, x (p,h) = true
def seed (r : Fin 3 → Fin 5) (k : Fin 3 → Fin 4) (v : Cell) : Bool :=
  decide (∃ n : Fin 3, v = (r n, k n))

theorem freshHoles : ∀ h : Fin 4, ∃ k : Fin 3 → Fin 4,
    Function.Injective k ∧ ∀ n, k n ≠ h := by decide +kernel

theorem seedBoard (r : Fin 3 → Fin 5) {k : Fin 3 → Fin 4} (inj : Function.Injective k) :
    board (seed r k) := by
  intro i j eq hi hj
  obtain ⟨m,ei⟩ := of_decide_eq_true hi
  obtain ⟨n,ej⟩ := of_decide_eq_true hj
  subst i
  subst j
  obtain rfl := inj eq
  rfl

theorem seedServed (r : Fin 3 → Fin 5) (k : Fin 3 → Fin 4) (n : Fin 3) :
    served (seed r k) (r n) :=
  ⟨k n,decide_eq_true ⟨n,rfl⟩⟩

theorem freshFlip (x : Cell → Bool) (i : Cell) (hx : board x)
    (clear : ∀ u : Cell, u.2 = i.2 → x u = false) : board (flip x i) := by
  intro u v eq hu hv
  by_cases ui : u = i
  · by_cases vi : v = i
    · exact ui.trans vi.symm
    · have z := clear v (eq.symm.trans (congrArg Prod.snd ui))
      simp [flip,vi,z] at hv
  · by_cases vi : v = i
    · have z := clear u (eq.trans (congrArg Prod.snd vi))
      simp [flip,ui,z] at hu
    · exact hx u v eq (by simpa [flip,ui] using hu) (by simpa [flip,vi] using hv)

theorem threeDemandFiber {f : Finset Cell} (h : f.Nonempty) (b : Bool)
    (r : Fin 3 → Fin 5) :
    ∃ x : Cell → Bool, board x ∧ (∀ n, served x (r n)) ∧ LinEqSat x (f,b) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,inj,avoid⟩ := freshHoles i.2
  let x := seed r k
  have bx : board x := seedBoard r inj
  have clear (u : Cell) (hu : u.2 = i.2) : x u = false := by
    change decide (∃ n : Fin 3, u = (r n,k n)) = false
    apply decide_eq_false
    rintro ⟨n,e⟩
    exact avoid n ((congrArg Prod.snd e).symm.trans hu)
  by_cases hit : LinEqSat x (f,b)
  · exact ⟨x,bx,seedServed r k,hit⟩
  · refine ⟨flip x i,freshFlip x i bx clear,?_,(opposite hi b).mpr hit⟩
    intro n
    have ne : (r n,k n) ≠ i := fun e => avoid n (congrArg Prod.snd e)
    refine ⟨k n,?_⟩
    have yes : x (r n,k n) = true := decide_eq_true ⟨n,rfl⟩
    simpa [flip,ne] using yes

theorem noThreeDemandFiberClause {f : Finset Cell} (h : f.Nonempty) (b : Bool)
    (r : Fin 3 → Fin 5) (K : LinClause Cell)
    (valid : ∀ x, board x → (∀ n, served x (r n)) → LinClauseSat x K) :
    ¬ (∀ x, LinEqSat x (f,b) → ¬ LinClauseSat x K) := by
  obtain ⟨x,bx,rows,hf⟩ := threeDemandFiber h b r
  exact fun bad => bad x hf (valid x bx rows)


theorem resolutionSound {x : Cell → Bool} {C D R : LinClause Cell}
    (p : IsLinResolvent C D R) (c : LinClauseSat x C) (d : LinClauseSat x D) :
    LinClauseSat x R := by
  obtain ⟨f,_,_,rfl⟩ := p
  obtain ⟨u,hu,su⟩ := c
  obtain ⟨v,hv,sv⟩ := d
  by_cases e : u = (f,false)
  · by_cases e' : v = (f,true)
    · subst u
      subst v
      have impossible : false = true := su.mp (sv.mpr rfl)
      contradiction
    · exact ⟨v,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e',hv⟩),sv⟩
  · exact ⟨u,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hu⟩),su⟩

theorem derivationSound {F : Set (LinClause Cell)} {π} {x : Cell → Bool}
    (d : IsLinDerivation F π) (init : ∀ C ∈ F, LinClauseSat x C) :
    ∀ C ∈ π, LinClauseSat x C := by
  induction d with
  | nil => simp
  | ax _ ax ih =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl|old
    · exact init _ ax
    · exact ih _ old
  | res _ hC hD step ih =>
    intro R hr
    rcases List.mem_cons.mp hr with rfl|old
    · exact resolutionSound step (ih _ hC) (ih _ hD)
    · exact ih _ old
  | weak _ hc w ih =>
    intro D hd
    rcases List.mem_cons.mp hd with rfl|old
    · exact w _ (ih _ hc)
    · exact ih _ old

def row (p : Fin 5) : Clause Cell :=
  Finset.univ.image (fun h : Fin 4 => ((p,h),true))
def coll (p q : Fin 5) (h : Fin 4) : Clause Cell :=
  {((p,h),false),((q,h),false)}
def threeAxioms (r : Fin 3 → Fin 5) : Set (LinClause Cell) :=
  {K | (∃ n, K = linOfClause (row (r n))) ∨
       ∃ p q h, p ≠ q ∧ K = linOfClause (coll p q h)}

theorem litEq {x : Cell → Bool} (v : Cell) (b : Bool) (h : x v = b) :
    LinEqSat x ({v},b) := by
  have e : ({v} : Finset Cell).filter (fun u => x u = true) = (if b then {v} else ∅) := by
    ext u
    by_cases eq : u = v
    · subst u
      cases b <;> simp [h]
    · cases b <;> simp [eq]
  unfold LinEqSat
  change (Odd (({v} : Finset Cell).filter (fun u => x u = true)).card ↔ b = true)
  rw [e]
  cases b <;> simp

theorem axiomsTrue {x : Cell → Bool} (r : Fin 3 → Fin 5) (xb : board x)
    (rows : ∀ n, served x (r n)) : ∀ A ∈ threeAxioms r, LinClauseSat x A := by
  intro A ha
  rcases ha with ⟨n,rfl⟩|⟨p,q,h,pq,rfl⟩
  · obtain ⟨h,yes⟩ := rows n
    refine ⟨_,Finset.mem_image.mpr ⟨((r n,h),true),?_,rfl⟩,litEq _ true yes⟩
    exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
  · have no : x (p,h) = false ∨ x (q,h) = false := by
      by_cases hp : x (p,h) = true
      · right
        cases hq : x (q,h) with
        | false => rfl
        | true => exact (pq (congrArg Prod.fst (xb (p,h) (q,h) rfl hp hq))).elim
      · left
        cases h : x (p,h) <;> simp_all
    rcases no with no|no
    · exact ⟨_,Finset.mem_image.mpr ⟨((p,h),false),by simp [coll],rfl⟩,litEq _ false no⟩
    · exact ⟨_,Finset.mem_image.mpr ⟨((q,h),false),by simp [coll],rfl⟩,litEq _ false no⟩

theorem physicalRowBound {f : Finset Cell} (hf : f.Nonempty) (b : Bool)
    (r : Fin 3 → Fin 5) {π} (d : IsLinDerivation (threeAxioms r) π)
    {K : LinClause Cell} (mem : K ∈ π) :
    ¬ (∀ x, LinEqSat x (f,b) → ¬ LinClauseSat x K) := by
  apply noThreeDemandFiberClause hf b r K
  intro x xb rows
  exact derivationSound d (axiomsTrue r xb rows) K mem

end Lpcx178ThreeDemands

namespace Lpcx178BranchCut
open PEqualNP.ProofComplexity Lpcx178ThreeDemands
abbrev PHPbank := linOfClause '' PHP 5 4
abbrev AllBoards (_ : Cell → Bool) : Prop := True

theorem axiomOnShore (f : Finset Cell) (hf : f.Nonempty) (b : Bool) :
    ∀ C∈PHPbank, ∃x, LinEqSat x (f,b) ∧ LinClauseSat x C := by
  rintro C ⟨A,hA,rfl⟩
  rcases hA with ⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩
  · let r : Fin 3 → Fin 5 := fun _ => p
    obtain ⟨x,xb,rows,hx⟩ := threeDemandFiber hf b r
    exact ⟨x,hx,axiomsTrue r xb rows _ (Or.inl ⟨0,rfl⟩)⟩
  · let r : Fin 3 → Fin 5 := fun _ => 0
    obtain ⟨x,xb,rows,hx⟩ := threeDemandFiber hf b r
    exact ⟨x,hx,axiomsTrue r xb rows _ (Or.inr ⟨p,q,h,ne,rfl⟩)⟩

theorem fourBranches {π : List (LinClause Cell)} (h : IsLinRefutation (PHP 5 4) π) :
    ∃ (pre suf : List (LinClause Cell)) (C D R : LinClause Cell) (f : Finset Cell),
      π=pre++R::suf ∧ C∈suf ∧ D∈suf ∧ R=C.erase (f,false) ∪ D.erase (f,true) ∧ f.Nonempty ∧
      Split PHPbank suf (fun x => LinEqSat x (f,true)) ∧
      Split PHPbank suf (fun x => LinEqSat x (f,false)) := by
  classical
  have raw : ∀C∈PHPbank, ∃x,AllBoards x ∧ LinClauseSat x C := by
    intro C hc
    obtain ⟨x,_,hx⟩ := axiomOnShore {(0,0)} (by simp) true C hc
    exact ⟨x,trivial,hx⟩
  obtain ⟨pre,suf,C,D,R,f,hπ,der,hC,hD,_,_,eq,pos,_,bad⟩ :=
    physicalSplit h.1 AllBoards raw ∅ h.2 (by simp [LinClauseSat])
  have hf : f.Nonempty := by
    by_contra! emp
    obtain ⟨x,_,yes⟩ := pos
    simpa [phase,emp] using yes
  refine ⟨pre,suf,C,D,R,f,hπ,hC,hD,eq,hf,?_,?_⟩
  · apply physicalSplit der _ (axiomOnShore f hf true) C hC
    intro x hx
    have hit : Odd (f.filter (fun v => x v=true)).card := hx.mpr rfl
    simpa only [if_pos hit] using resolve_branch x eq (bad x trivial)
  · apply physicalSplit der _ (axiomOnShore f hf false) D hD
    intro x hx
    have miss : ¬Odd (f.filter (fun v => x v=true)).card := fun z => Bool.noConfusion (hx.mp z)
    simpa only [if_neg miss] using resolve_branch x eq (bad x trivial)
end Lpcx178BranchCut
