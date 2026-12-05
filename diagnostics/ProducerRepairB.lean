import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.Load
variable {H : Type} [DecidableEq H]

inductive Program : List (Finset H) → Prop
  | nil : Program []
  | fresh {s : Finset H} {p} : Program p → s.card≤1 → Program (s::p)
  | merge {s a b : Finset H} {p} : Program p → a∈p → b∈p → s⊆a∪b → Program (s::p)

theorem budget {p : List (Finset H)} (ok : Program p) (D : Finset (Finset H)) (mem : ∀ s∈D, s∈p) :
    2*(D.biUnion id).card ≤ p.length+D.card := by
  classical
  induction ok generalizing D with
  | nil =>
    have eq : D=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a h => by simpa using mem a h)
    simp [eq]
  | @fresh s p old one ih =>
    by_cases hs : s∈D
    · let Q:=D.erase s
      have qr : ∀ x∈Q,x∈p := by
        intro x hx; obtain ⟨ne,hd⟩:=Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (mem x hd)).resolve_left ne
      have prev:=ih Q qr
      have eq : insert s Q=D := Finset.insert_erase hs
      have uu : D.biUnion id=s∪Q.biUnion id := by rw [←eq, Finset.biUnion_insert]; rfl
      have cap:=Finset.card_union_le s (Q.biUnion id)
      have dc : Q.card+1=D.card := Finset.card_erase_add_one hs
      rw [uu,List.length_cons];omega
    · have prior:=ih D (fun x hx => (List.mem_cons.mp (mem x hx)).resolve_left (fun eq => hs (eq ▸ hx)))
      simp only [List.length_cons];omega
  | @merge s a b p old ha hb sub ih =>
    by_cases hs : s∈D
    · let Q:=D.erase s
      let V:=insert a (insert b Q)
      have qr : ∀ x∈Q,x∈p := by
        intro x hx; obtain ⟨ne,hd⟩:=Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (mem x hd)).resolve_left ne
      have vr : ∀ x∈V,x∈p := by
        intro x hx; simp only [V,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|hq
        · exact ha
        · exact hb
        · exact qr _ hq
      have prev:=ih V vr
      have cov : D.biUnion id⊆ V.biUnion id := by
        intro h hh; obtain ⟨x,hx,hxv⟩:=Finset.mem_biUnion.mp hh
        by_cases e : x=s
        · subst x
          rcases Finset.mem_union.mp (sub hxv) with hA|hB
          · exact Finset.mem_biUnion.mpr ⟨a,by simp [V],hA⟩
          · exact Finset.mem_biUnion.mpr ⟨b,by simp [V],hB⟩
        · exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hx⟩)),hxv⟩
      have cc:=Finset.card_le_card cov
      have v1:=Finset.card_insert_le a (insert b Q)
      have v2:=Finset.card_insert_le b Q
      have dc : Q.card+1=D.card := Finset.card_erase_add_one hs
      change 2*(V.biUnion id).card ≤ p.length+(insert a (insert b Q)).card at prev
      simp only [List.length_cons];omega
    · have prior:=ih D (fun x hx => (List.mem_cons.mp (mem x hx)).resolve_left (fun eq => hs (eq ▸ hx)))
      simp only [List.length_cons];omega

theorem price {p : List (Finset H)} (ok : Program p) {s : Finset H} (inTape : s∈p) : 2*s.card ≤ p.length+1 := by
  have h:=budget ok {s} (by intro t ht; simpa only [Finset.mem_singleton.mp ht] using inTape)
  simpa using h
end PEqualNP.Outside.L_pcx_134_aux.Load
namespace PEqualNP.Outside.L_pcx_134_aux.PairData
open PEqualNP.ProofComplexity
def satB {V : Type} (a : V → Bool) (C : LinClause V) : Bool :=
  decide (∃ q ∈ C, decide (Odd (q.1.filter (fun v => a v = true)).card) = q.2)

theorem satB_iff {V : Type} (a : V → Bool) (C : LinClause V) :
    satB a C = true ↔ LinClauseSat a C := by
  unfold satB LinClauseSat LinEqSat
  simp only [decide_eq_true_eq]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rcases q with ⟨f, b⟩
  cases b <;> simp

abbrev Variable := Fin 5 × Fin 2
abbrev Assignment := Variable → Bool

structure Collision where
  left : Fin 5
  right : Fin 5
  hole : Fin 4
  ordered : left < right
  deriving DecidableEq

def otherHoles (h : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter (· != h)

def otherRank (i j p : Fin 5) : ℕ :=
  ((List.finRange 5).filter (fun q => decide (q < p) && q != i && q != j)).length

def sampleHole (i j : Fin 5) (h : Fin 4) (phase : Fin 3) (p : Fin 5) : Fin 4 :=
  if p = i ∨ p = j then h else (otherHoles h).getD ((otherRank i j p + phase.val) % 3) h

def sample (c : Collision) (phase : Fin 3) : Assignment :=
  fun v => (sampleHole c.left c.right c.hole phase v.1).val.testBit v.2.val

def allIn (h : Fin 4) : Assignment := fun v => h.val.testBit v.2.val

theorem sample_hole_facts : ∀ (i j : Fin 5) (h : Fin 4) (r : Fin 3), i < j →
    sampleHole i j h r i = h ∧ sampleHole i j h r j = h ∧
    ∀ p q : Fin 5, p < q →
      (sampleHole i j h r p = sampleHole i j h r q ↔ p = i ∧ q = j) := by
  decide +kernel

theorem bit_geometry : ∀ (i j : Fin 5) (h : Fin 4) (p : Fin 5) (b : Fin 2), i < j →
    ((∀ r : Fin 3, (sampleHole i j h r p).val.testBit b.val = h.val.testBit b.val) ↔
      p = i ∨ p = j) ∧
    ((sampleHole i j h 0 p).val.testBit b.val ^^
      ((sampleHole i j h 1 p).val.testBit b.val ^^
        (sampleHole i j h 2 p).val.testBit b.val)) = h.val.testBit b.val := by
  decide +kernel

theorem sample_bits_xor (c : Collision) (v : Variable) :
    (sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole v :=
  (bit_geometry c.left c.right c.hole v.1 v.2 c.ordered).2

def parity (f : Finset Variable) (a : Assignment) : Bool :=
  decide (Odd (f.filter (fun v => a v = true)).card)

theorem parity_insert (a : Assignment) (f : Finset Variable) (v : Variable)
    (fresh : v ∉ f) : parity (insert v f) a = (a v ^^ parity f a) := by
  cases hv : a v
  · simp [parity, Finset.filter_insert, hv]
  · simp [parity, Finset.filter_insert, hv, Finset.card_insert_of_notMem,
      (show v ∉ f.filter (fun v => a v = true) from fun hm => fresh (Finset.mem_of_mem_filter v hm)),
      Nat.odd_add_one]
    let n := (f.filter (fun v => a v = true)).card
    change decide (Even n) = !decide (Odd n)
    by_cases ho : Odd n
    · have he : ¬ Even n := fun h => (Nat.not_odd_iff_even.mpr h) ho
      simp [ho, he]
    · have he : Even n := Nat.not_odd_iff_even.mp ho
      simp [ho, he]

theorem parity_xor (f : Finset Variable) (a b : Assignment) :
    parity f (fun v => a v ^^ b v) = (parity f a ^^ parity f b) := by
  classical
  induction f using Finset.induction_on with
  | empty => simp [parity]
  | insert v f fresh ih =>
    rw [parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, ih]
    cases a v <;> cases b v <;> cases parity f a <;> cases parity f b <;> rfl

theorem allIn_follows (c : Collision) (f : Finset Variable) (b : Bool)
    (agrees : ∀ r : Fin 3, parity f (sample c r) = b) :
    parity f (allIn c.hole) = b := by
  have eq : (fun v => sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole :=
    funext (sample_bits_xor c)
  rw [← eq, parity_xor, parity_xor, agrees 0, agrees 1, agrees 2]
  cases b <;> rfl

def p : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def q : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]

theorem ordered : ∀ k : Fin 10, p k<q k := by decide +kernel
def key (k : Fin 10) (h : Fin 4) : Collision := ⟨p k,q k,h,ordered k⟩
def guard (k : Fin 10) : LinClause Variable :=
  {({(p k,0),(q k,0)},true),({(p k,1),(q k,1)},true)}
def w (k : Fin 10) (r : Fin 3) := sample (key k 0) r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem witness : ∀ c r j, satB (w c r) (guard j)=decide (j≠c) := by decide +kernel
theorem forces (c : Fin 10) (r : Fin 3) (j : Fin 10) (h : ¬LinClauseSat (w c r) (guard j)) : j=c := by
  by_contra n
  exact h (satB_iff _ _ |>.mp (by rw [witness];simp [n]))
theorem even (c : Fin 10) (f : Finset Variable) : ∃ r, parity f (w c r)=false := by
  by_contra bad
  have all (r : Fin 3) : parity f (w c r)=true := by
    cases eq : parity f (w c r) with
    | false => exact (bad ⟨r,eq⟩).elim
    | true => rfl
  have eq:=allIn_follows (key c 0) f true all
  have zz : allIn (key c 0).hole=(fun _ => false) := by
    funext v; simp [allIn,key]
  rw [zz] at eq
  simp [parity] at eq
end PEqualNP.Outside.L_pcx_134_aux.PairData
namespace PEqualNP.Outside.L_pcx_134_aux.Producer
open PEqualNP.ProofComplexity PairData Load
variable {V : Type} [DecidableEq V]
def supp (w : Fin 4 → (V → Bool)) (D : LinClause V) : Finset (Fin 4) :=
  Finset.univ.filter fun i => !satB (w i) D
theorem mem_supp {w : Fin 4 → (V → Bool)} {D : LinClause V} {i : Fin 4} :
    i∈supp w D ↔ ¬LinClauseSat (w i) D := by
  simp [supp,←satB_iff]
theorem cov_sub {w : Fin 4 → (V → Bool)} {C D : LinClause V} (h : C⊆D) : supp w D⊆supp w C := by
  intro i hi; apply mem_supp.mpr
  intro hc; obtain ⟨q,hq,hs⟩:=hc
  exact (mem_supp.mp hi) ⟨q,h hq,hs⟩
theorem resCover {w : Fin 4 → (V → Bool)} {C D R : LinClause V} (h : IsLinResolvent C D R) :
    supp w R⊆supp w C∪supp w D := by
  intro i hi
  obtain ⟨f,hC,hD,rfl⟩:=h
  have bad:=mem_supp.mp hi
  by_cases odd : Odd (f.filter (fun v=>w i v=true)).card
  · apply Finset.mem_union_left _; apply mem_supp.mpr
    rintro ⟨q,hq,hs⟩; apply bad
    refine ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_,hq⟩),hs⟩
    rintro rfl; exact Bool.noConfusion (hs.1 odd)
  · apply Finset.mem_union_right _; apply mem_supp.mpr
    rintro ⟨q,hq,hs⟩; apply bad
    refine ⟨q,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_,hq⟩),hs⟩
    rintro rfl; exact odd (hs.2 rfl)
noncomputable def paid (F : Set (LinClause V)) (w : Fin 4 → (V→Bool)) (pi : List (LinClause V)) := by
  classical exact (pi.filter (fun C=>decide (C∉F))).map (supp w)
theorem paid_mem {F : Set (LinClause V)} {w : Fin 4 → (V→Bool)} {pi : List (LinClause V)}
    {C : LinClause V} (h : C∈pi) (n : C∉F) : supp w C ∈ paid F w pi := by
  classical
  apply List.mem_map.mpr
  exact ⟨C,List.mem_filter.mpr ⟨h,by simp [n]⟩,rfl⟩

theorem admit {F : Set (LinClause V)} (w : Fin 4 → (V→Bool))
    (raw : ∀ C∈F, (supp w C).card≤1)
    (erased : ∀ C∈F, ∀ q∈C, (supp w C).Nonempty → (supp w (C.erase q)).card≤1)
    {pi : List (LinClause V)} (der : IsLinDerivation F pi) : Program (paid F w pi) := by
  classical
  induction der with
  | nil => exact Program.nil
  | ax hd ra ih => simpa [paid,List.filter_cons,ra] using ih
  | @weak pi C D _ hC hw ih =>
    by_cases d : D∈F
    · simpa [paid,List.filter_cons,d] using ih
    have sub : supp w D⊆supp w C := fun _ mem=>mem_supp.mpr (fun yes=>mem_supp.mp mem (hw _ yes))
    have goal : Program (supp w D::paid F w pi) := by
      by_cases c : C∈F
      · exact .fresh ih ((Finset.card_le_card sub).trans (raw C c))
      · exact .merge ih (paid_mem hC c) (paid_mem hC c) (by simpa using sub)
    simpa [paid,List.filter_cons,d] using goal
  | @res pi C D R _ hC hD hr ih =>
    by_cases r : R∈F
    · simpa [paid,List.filter_cons,r] using ih
    have sub := resCover (w:=w) hr
    obtain ⟨f,fc,fd,eq⟩:=hr
    have cc : supp w R⊆supp w (C.erase (f,false)) := by
      apply cov_sub; rw [eq]; exact Finset.subset_union_left
    have dd : supp w R⊆supp w (D.erase (f,true)) := by
      apply cov_sub; rw [eq]; exact Finset.subset_union_right
    have goal : Program (supp w R::paid F w pi) := by
      by_cases c : C∈F
      · by_cases cp : (supp w C).Nonempty
        · exact .fresh ih ((Finset.card_le_card cc).trans (erased C c _ fc cp))
        · have ce:=Finset.not_nonempty_iff_eq_empty.mp cp
          have subD : supp w R⊆supp w D := by simpa [ce] using sub
          by_cases d : D∈F
          · exact .fresh ih ((Finset.card_le_card subD).trans (raw D d))
          · exact .merge ih (paid_mem hD d) (paid_mem hD d) (by simpa using subD)
      · by_cases d : D∈F
        · by_cases dp : (supp w D).Nonempty
          · exact .fresh ih ((Finset.card_le_card dd).trans (erased D d _ fd dp))
          · have de:=Finset.not_nonempty_iff_eq_empty.mp dp
            exact .merge ih (paid_mem hC c) (paid_mem hC c) (by simpa [de] using sub)
        · exact .merge ih (paid_mem hC c) (paid_mem hD d) sub
    simpa [paid,List.filter_cons,r] using goal

def diag (k : Fin 10) (h : Fin 4) := sample (key k h) 0
def rawFor (j : Fin 10) (h : Fin 4) := linOfClause
  ((Finset.univ.image fun b : Fin 2=>((p j,b),!h.val.testBit b.val)) ∪
   (Finset.univ.image fun b : Fin 2=>((q j,b),!h.val.testBit b.val)))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem numeric : ∀ k j h, (supp (diag k) (rawFor j h)).card≤1 ∧
    ((rawFor j h).filter fun e=> 0<(supp (diag k) (rawFor j h)).card ∧
      1<(supp (diag k) ((rawFor j h).erase e)).card).card=0 := by decide +kernel
theorem chargeData (k j : Fin 10) (h : Fin 4) : (supp (diag k) (rawFor j h)).card≤1 ∧
  ∀ e∈rawFor j h, (supp (diag k) (rawFor j h)).Nonempty →
    (supp (diag k) ((rawFor j h).erase e)).card≤1 := by
  obtain ⟨one,no⟩:=numeric k j h
  refine ⟨one,?_⟩
  intro e he non
  by_contra hbig
  have ee:=(Finset.card_eq_zero.mp no)
  have many : 1 < (supp (diag k) ((rawFor j h).erase e)).card := by omega
  have bad : e ∈ ((rawFor j h).filter (fun v => 0 < (supp (diag k) (rawFor j h)).card ∧
      1 < (supp (diag k) ((rawFor j h).erase v)).card)) :=
    Finset.mem_filter.mpr ⟨he, Finset.card_pos.mpr non, many⟩
  rw [ee] at bad
  exact (Finset.notMem_empty e) bad
theorem fullGuard : ∀ k : Fin 10, (supp (diag k) (guard k)).card=4 := by decide +kernel
end PEqualNP.Outside.L_pcx_134_aux.Producer
namespace PEqualNP.Outside.L_pcx_134_aux.Load
variable {H : Type} [DecidableEq H]
theorem removeEmpty {p : List (Finset H)} (ok : Program p) : Program (p.filter (fun a=>a != ∅)) := by
  classical
  induction ok with
  | nil => exact .nil
  | @fresh s p prior one ih =>
    by_cases eq : s=∅
    · simpa [List.filter_cons,eq] using ih
    · simpa [List.filter_cons,eq] using Program.fresh ih one
  | @merge s a b p prior ha hb sub ih =>
    by_cases eq : s=∅
    · simpa [List.filter_cons,eq] using ih
    have h (x : Finset H) (inP : x∈p) (active : x≠∅) : x∈p.filter (fun u=>u != ∅) :=
      List.mem_filter.mpr ⟨inP,by simp [active]⟩
    have ss : Program (s::p.filter (fun u=>u != ∅)) := by
      by_cases ea : a=∅
      · have sb : s⊆b := by simpa [ea] using sub
        by_cases eb : b=∅
        · exact (eq (Finset.subset_empty.mp (eb ▸ sb))).elim
        · exact .merge ih (h _ hb eb) (h _ hb eb) (by simpa using sb)
      · by_cases eb : b=∅
        · exact .merge ih (h _ ha ea) (h _ ha ea) (by simpa [eb] using sub)
        · exact .merge ih (h _ ha ea) (h _ hb eb) sub
    simpa [List.filter_cons,eq] using ss
end PEqualNP.Outside.L_pcx_134_aux.Load
namespace PEqualNP.Outside.L_pcx_134_aux.Producer
open PEqualNP.ProofComplexity PairData Load
abbrev Formula := (fun C => linOfClause C) '' BPHP 5 2
theorem which_raw {D : LinClause Variable} (mem : D∈Formula) : ∃ k h, D=rawFor k h := by
  obtain ⟨D0,⟨i,j,b,une,rfl⟩,rfl⟩:=mem
  let h : Fin 4 := if b 1 then (if b 0 then 3 else 2) else (if b 0 then 1 else 0)
  have bits : ∀ t : Fin 2, h.val.testBit t.val=b t := by
    intro t; cases b0 : b 0 <;> cases b1 : b 1 <;> fin_cases t <;> simp [h,b0,b1] <;> decide
  have all := (by decide +kernel : ∀ i j : Fin 5, i<j → ∃ k : Fin 10,p k=i ∧ q k=j)
  rcases lt_or_gt_of_ne une with lt|gt
  · obtain ⟨k,l,r⟩:=all i j lt
    exact ⟨k,h,by simp [rawFor,l,r,bits]⟩
  · obtain ⟨k,l,r⟩:=all j i gt
    exact ⟨k,h,by simp [rawFor,l,r,bits,Finset.union_comm]⟩
theorem guard_producer (k : Fin 10) (pi : List (LinClause Variable)) (der : IsLinDerivation Formula pi)
    (ends : guard k∈pi) : 7≤((paid Formula (diag k) pi).filter (fun d=>d != ∅)).length := by
  have raw (C : LinClause Variable) (hc : C∈Formula) : (supp (diag k) C).card≤1 := by
    obtain ⟨j,h,rfl⟩:=which_raw hc
    exact (chargeData k j h).1
  have rule:=admit (F:=Formula) (diag k) raw (fun C hc => by
    obtain ⟨j,h,rfl⟩:=which_raw hc
    exact (chargeData k j h).2) der
  have full:=fullGuard k
  have ng : guard k∉Formula := by intro yes; have:=raw _ yes; omega
  have ne : supp (diag k) (guard k)≠∅ := by intro e; simp [e] at full
  have reach := paid_mem (w:=diag k) ends ng
  have inside : supp (diag k) (guard k) ∈ (paid Formula (diag k) pi).filter (fun z => z != ∅) :=
    List.mem_filter.mpr ⟨reach,by simp [ne]⟩
  have cost:=price (removeEmpty rule) inside
  omega
end PEqualNP.Outside.L_pcx_134_aux.Producer
