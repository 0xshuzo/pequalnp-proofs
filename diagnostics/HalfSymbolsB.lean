import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.HalfSymbols
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Assignment (V : Type) := V → Bool
def mix (a b c : Assignment V) : Assignment V := fun i => (a i ^^ b i) ^^ c i
private def parity (s : Finset (V)) (a : Assignment V) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : V} {s : Finset (V)} (hi : i ∉ s)
    (a : Assignment V) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset (V)) (a b c : Assignment V) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment V) (q : LinEq (V)) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

abbrev Cell := Fin 5 × Fin 2
abbrev Board := Assignment Cell
def zero : Board := fun _ => false
def atCell (v : Cell) : Board := fun u => decide (u=v)
def base (h : Bool) : Board := fun u => if u.2=1 then h else false
def failsHalf (i j : Fin 5) (h : Bool) (a : Board) :=
  a (i,1)=h ∧ a (j,1)=h ∧ a (i,0)=a (j,0)
def pseudo (f : Finset Cell) : Bool := decide (∃ k : Fin 5, (k,0) ∈ f)
def sat (C : LinClause Cell) : Prop := ∃ q∈C, pseudo q.1=q.2
private theorem zero_parity (f : Finset Cell) : parity f zero=false := by simp [parity,zero]
private theorem point_parity (f : Finset Cell) (u : Cell) :
    parity f (atCell u)=decide (u∈f) := by
  classical
  by_cases m : u∈f
  · have e : f.filter (fun i => atCell u i=true)={u} := by
      ext j
      by_cases h:j=u <;> simp_all [atCell]
    simp [parity,e,m]
  · have e : f.filter (fun i => atCell u i=true)=∅ := by
      ext j
      by_cases h:j=u <;> simp_all [atCell]
    simp [parity,e,m]
private theorem inside_base (i j : Fin 5) (h : Bool) : failsHalf i j h (base h) := by
  simp [failsHalf,base]
private theorem inside_one (i j k : Fin 5) (h : Bool) (hi : i≠k) (hj : j≠k) :
    failsHalf i j h (mix (base h) (atCell (k,0)) zero) := by
  simp [failsHalf,base,mix,atCell,zero,hi,hj]
private theorem inside_two (i j : Fin 5) (h : Bool) (ne : i≠j) :
    failsHalf i j h (mix (base h) (mix (atCell (i,0)) (atCell (j,0)) zero) zero) := by
  simp [failsHalf,base,mix,atCell,zero,ne,Ne.symm ne]
private theorem forced_zero (i j : Fin 5) (h : Bool) (C : LinClause Cell)
    (spec : ∀x, ¬LinClauseSat x C ↔ failsHalf i j h x) (q : LinEq Cell) (mq : q∈C)
    (delta : Board) (hd : failsHalf i j h (mix (base h) delta zero)) :
    parity q.1 delta=false := by
  have miss (x : Board) (ok : failsHalf i j h x) : parity q.1 x ≠ q.2 := by
    intro eq
    exact (spec x).mpr ok ⟨q,mq,(eqsat_iff x q).mpr eq⟩
  have a := miss (base h) (inside_base i j h)
  have b := miss _ hd
  rw [mix_parity,zero_parity] at b
  cases sa : parity q.1 (base h) <;> cases sd : parity q.1 delta <;> cases sp : q.2 <;> simp_all
theorem sourceSatisfies (i j : Fin 5) (h : Bool) (ne : i≠j) (C : LinClause Cell)
    (spec : ∀x, ¬LinClauseSat x C ↔ failsHalf i j h x) : sat C := by
  classical
  have notinside : ¬ failsHalf i j h (atCell (i,0)) := by
    simp [failsHalf,atCell,ne,Ne.symm ne]
  have yes : LinClauseSat (atCell (i,0)) C := by
    by_contra no
    exact notinside ((spec _).mp no)
  obtain ⟨q,mq,qq⟩ := yes
  have sees : (∃k : Fin 5, (k,0)∈q.1) ↔ (i,0)∈q.1 := by
    constructor
    · rintro ⟨k,hk⟩
      by_contra hi
      by_cases one : i=k
      · exact hi (by simpa only [one] using hk)
      by_cases two : j=k
      · have eq := forced_zero i j h C spec q mq _ (inside_two i j h ne)
        rw [mix_parity,zero_parity,point_parity,point_parity] at eq
        have hj : (j,0)∈q.1 := by simpa only [two] using hk
        simp [hi,hj] at eq
      · have eq := forced_zero i j h C spec q mq _ (inside_one i j k h one two)
        simp [point_parity,hk] at eq
    · exact fun m => ⟨i,m⟩
  refine ⟨q,mq,?_⟩
  have val := (eqsat_iff _ q).mp qq
  unfold pseudo
  rw [point_parity] at val
  by_cases mem : (i,0) ∈ q.1
  · have has := sees.mpr mem
    simpa [mem,has] using val
  · have lacks : ¬ ∃ k : Fin 5, (k,0) ∈ q.1 := fun w => mem (sees.mp w)
    simpa [mem,lacks] using val
private theorem resolve_ok {A B R : LinClause Cell} (h : IsLinResolvent A B R)
    (ha : sat A) (hb : sat B) : sat R := by
  obtain ⟨f,_,_,rfl⟩ := h
  obtain ⟨a,ma,yes⟩ := ha
  obtain ⟨b,mb,other⟩ := hb
  by_cases val : pseudo f=true
  · refine ⟨a,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_,ma⟩),yes⟩
    rintro rfl
    simp [val] at yes
  · refine ⟨b,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_,mb⟩),other⟩
    rintro rfl
    exact val other
theorem physicalWeak {F : Set (LinClause Cell)} {pi : List (LinClause Cell)}
    (d : IsLinDerivation F pi) (bank : ∀C∈F, ∃i j h, i≠j ∧ ∀x, ¬LinClauseSat x C ↔ failsHalf i j h x)
    (dead : ∃C∈pi, ¬sat C) :
    ∃ A∈pi, ∃B∈pi, sat A ∧ ¬sat B ∧ (∀x, LinClauseSat x A → LinClauseSat x B) := by
  induction d with
  | nil => simp at dead
  | @ax xs A d hA ih =>
    obtain ⟨i,j,h,ne,s⟩ := bank A hA
    have a := sourceSatisfies i j h ne A s
    obtain ⟨q,m,n⟩ := dead
    rcases List.mem_cons.mp m with rfl|m
    · exact False.elim (n a)
    · obtain ⟨B,u,C,v,rest⟩ := ih ⟨q,m,n⟩
      exact ⟨B,.tail _ u,C,.tail _ v,rest⟩
  | @res xs A B R d am bm h ih =>
    by_cases old : ∃C∈xs, ¬sat C
    · obtain ⟨H,u,K,v,rest⟩ := ih old
      exact ⟨H,.tail _ u,K,.tail _ v,rest⟩
    · have ay : sat A := by by_contra n; exact old ⟨A,am,n⟩
      have byes : sat B := by by_contra n; exact old ⟨B,bm,n⟩
      obtain ⟨q,m,n⟩ := dead
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (n (resolve_ok h ay byes))
      · exact False.elim (old ⟨q,m,n⟩)
  | @weak xs A B d am ent ih =>
    by_cases old : ∃C∈xs, ¬sat C
    · obtain ⟨H,u,K,v,rest⟩ := ih old
      exact ⟨H,.tail _ u,K,.tail _ v,rest⟩
    · have ay : sat A := by by_contra n; exact old ⟨A,am,n⟩
      obtain ⟨q,m,n⟩ := dead
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨A,.tail _ am,_,.head _,ay,n,ent⟩
      · exact False.elim (old ⟨q,m,n⟩)
end PEqualNP.Outside.L_pcx_133.HalfSymbols
