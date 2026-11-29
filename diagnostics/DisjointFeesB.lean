import PEqualNP.Outside.L_meta_971
namespace LocalMerge
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}

def fees (D : Dag) (R : Fin n → Bool) (P : Finset (Fin n)) : Finset Nat :=
  (merges n D (carrierT n D P)).filter fun j =>
    val D R (n+j)=false ∧ 1 < (supp n D (n+j) ∩ P).card

theorem incl (D : Dag) (R : Fin n → Bool) {P T : Finset (Fin n)} (sub : P ⊆ T) :
    fees D R P ⊆ fees D R T := by
  intro j hj
  obtain ⟨hm,hd,hc⟩ := Finset.mem_filter.mp hj
  have lift {u : Nat} (h : u∈carrierT n D P) : u∈carrierT n D T := by
    obtain ⟨i,hi⟩ := k4_mem_carrier.mp h
    exact k4_mem_carrier.mpr ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,sub (Finset.mem_inter.mp hi).2⟩⟩
  obtain ⟨r,h,a,b⟩ := Finset.mem_filter.mp hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨r,lift h,lift a,lift b⟩,hd,?_⟩
  exact lt_of_lt_of_le hc (Finset.card_le_card (fun _ ha=>Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,sub (Finset.mem_inter.mp ha).2⟩))

theorem step (R : Fin n → Bool) (hS : Strict n D) {P : Finset (Fin n)} {x : Fin n} (hx : x∉P)
    {w : ℕ} (xw : x∈supp n D w) (pw : (supp n D w ∩ P).Nonempty) (dw : val D R w=false) :
    (fees D R P).card < (fees D R (insert x P)).card := by
  classical
  let mixed (v : ℕ) := val D R v=false ∧ x∈supp n D v ∧ (supp n D v ∩ P).Nonempty
  have existsMixed : ∃v,mixed v := ⟨w,dw,xw,pw⟩
  have spec := Nat.find_spec existsMixed
  have minimal : ∀ v, v < Nat.find existsMixed → ¬mixed v := fun v hv => Nat.find_min existsMixed hv
  generalize Nat.find existsMixed = q at spec minimal
  obtain ⟨dq,qx,qp⟩ := spec
  have qbound := sem_supp_lt qx
  have qlarge : n≤q := by
    by_contra! h
    have hinput : supp n D q = {⟨q,h⟩} := supp_input D ⟨q,h⟩
    obtain ⟨p,hp⟩ := qp
    obtain ⟨pm,pp⟩ := Finset.mem_inter.mp hp
    rw [hinput,Finset.mem_singleton] at pm qx
    exact hx ((qx.trans pm.symm).symm ▸ pp)
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hS j hj
  obtain ⟨y,hy⟩ := qp
  obtain ⟨qy,yp⟩ := Finset.mem_inter.mp hy
  have lift {v : ℕ} (hv : v∈carrierT n D P) : v∈carrierT n D (insert x P) := by
    obtain ⟨a,ha⟩ := k4_mem_carrier.mp hv
    obtain ⟨am,ap⟩ := Finset.mem_inter.mp ha
    exact k4_mem_carrier.mpr ⟨a,Finset.mem_inter.mpr ⟨am,Finset.mem_insert_of_mem ap⟩⟩
  have sub : fees D R P ⊆ fees D R (insert x P) := incl D R (Finset.subset_insert _ _)
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  have consume (a b : ℕ) (ha : a<n+j) (hb : b<n+j)
      (xa : x∈supp n D a) (yb : y∈supp n D b) (da : val D R a=false) :
      a∈carrierT n D (insert x P) ∧ b∈carrierT n D (insert x P) ∧ a∉carrierT n D P := by
    exact ⟨k4_mem_carrier.mpr ⟨x,Finset.mem_inter.mpr ⟨xa,Finset.mem_insert_self _ _⟩⟩,
      k4_mem_carrier.mpr ⟨y,Finset.mem_inter.mpr ⟨yb,Finset.mem_insert_of_mem yp⟩⟩,
      fun hp => minimal a ha ⟨da,xa,k4_mem_carrier.mp hp⟩⟩
  have out : n+j ∈ carrierT n D (insert x P) := k4_mem_carrier.mpr
    ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩⟩
  have joined (aa : opA D j∈carrierT n D (insert x P)) (bb : opB D j∈carrierT n D (insert x P)) :
      opA D j∈carrierT n D P ∧ opB D j∈carrierT n D P := by
    have hk : j∈merges n D (carrierT n D (insert x P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,out,aa,bb⟩
    have large : 1 < (supp n D (n+j) ∩ insert x P).card := Finset.one_lt_card.mpr
      ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩,
       y,Finset.mem_inter.mpr ⟨qy,Finset.mem_insert_of_mem yp⟩,fun e => hx (e.symm ▸ yp)⟩
    have hn : j∈fees D R (insert x P) := Finset.mem_filter.mpr ⟨hk,dq,large⟩
    rw [←eqm] at hn
    have hold : j∈merges n D (carrierT n D P) := (Finset.mem_filter.mp hn).1
    exact (Finset.mem_filter.mp hold).2.2
  cases ht : tag D j
  · have both : val D R (opA D j)=false ∧ val D R (opB D j)=false := by
      simpa [val_gate hS R j hj,ht,gop] using dq
    rw [sem_supp_or hS hj ht,Finset.mem_union] at qx qy
    rcases qx with xa|xb <;> rcases qy with ya|yb
    · exact minimal _ al ⟨both.1,xa,y,Finset.mem_inter.mpr ⟨ya,yp⟩⟩
    · obtain ⟨a,b,na⟩ := consume _ _ al bl xa yb both.1
      exact na (joined a b).1
    · obtain ⟨b,a,nb⟩ := consume _ _ bl al xb ya both.2
      exact nb (joined a b).2
    · exact minimal _ bl ⟨both.2,xb,y,Finset.mem_inter.mpr ⟨yb,yp⟩⟩
  · rw [sem_supp_and hS hj ht,Finset.mem_inter] at qx qy
    cases da : val D R (opA D j)
    · exact minimal _ al ⟨da,qx.1,y,Finset.mem_inter.mpr ⟨qy.1,yp⟩⟩
    · have db : val D R (opB D j)=false := by simpa [val_gate hS R j hj,ht,gop,da] using dq
      exact minimal _ bl ⟨db,qx.2,y,Finset.mem_inter.mpr ⟨qy.2,yp⟩⟩

theorem support_price (R : Fin n → Bool) (hS : Strict n D) (P : Finset (Fin n)) (w : ℕ) (h : P ⊆ supp n D w) (dw : val D R w=false) :
    P.card ≤ (fees D R P).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub : P ⊆ supp n D w := fun v hv => h (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := step R hS hx (h (Finset.mem_insert_self _ _)) ⟨y,Finset.mem_inter.mpr ⟨sub hy,hy⟩⟩ dw
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty]
end LocalMerge
namespace LocalMerge
open PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {D : Dag}

theorem within {A B : Finset (Fin n)} {w : Nat} (strict : Strict n D)
    (dark : val D (sem_ind (B \ A)) w=false) (i : Fin n)
    (on : i∈supp n D w) (inB : i∈B) : i∈A := by
  by_contra no
  have lit : sem_ind (B \ A) i=true := by simp [sem_ind,inB,no]
  have yes := sem_val_of_supp strict on lit
  rw [dark] at yes
  exact Bool.noConfusion yes

theorem many (strict : Strict n D) (B T : Finset (Fin n))
    (groups : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (inside : ∀i∈groups,N i⊆B)
    (linear : ∀i∈groups,∀j∈groups,i≠j → ((N i)∩(N j)).card≤1)
    (signals : ∀i∈groups,∃ w, (N i∩T) ⊆ supp n D w ∧ val D (sem_ind (B \ N i)) w=false) :
    (∑ i∈groups, ((N i∩T).card-1)) ≤ (merges n D (carrierT n D T)).card := by
  classical
  let C (i : Fin n) := fees D (sem_ind (B \ N i)) (N i ∩ T)
  have dis : ∀ i∈groups,∀ j∈groups,i≠j → Disjoint (C i) (C j) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro a ai aj
    obtain ⟨_,_,cnt⟩ := Finset.mem_filter.mp ai
    have dark := (Finset.mem_filter.mp aj).2.1
    have subset : supp n D (n+a) ∩ (N i ∩ T) ⊆ (N i ∩ N j) := by
      intro p h
      obtain ⟨positive,rest⟩ := Finset.mem_inter.mp h
      have ni := (Finset.mem_inter.mp rest).1
      exact Finset.mem_inter.mpr ⟨ni,within strict dark p positive (inside i hi ni)⟩
    exact (Nat.not_lt_of_ge (linear i hi j hj ne)) (lt_of_lt_of_le cnt (Finset.card_le_card subset))
  have psub : ∀ i, (C i) ⊆ merges n D (carrierT n D T) := by
    intro i j hj
    obtain ⟨m,_,_⟩ := Finset.mem_filter.mp hj
    obtain ⟨r,out,a,b⟩ := Finset.mem_filter.mp m
    have lift {w : Nat} (h : w∈carrierT n D (N i ∩ T)) : w∈carrierT n D T := by
      obtain ⟨k,hk⟩ := k4_mem_carrier.mp h
      exact k4_mem_carrier.mpr ⟨k,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hk).2).2⟩⟩
    exact Finset.mem_filter.mpr ⟨r,lift out,lift a,lift b⟩
  have feeI : ∀i∈groups,(N i∩T).card-1 ≤ (C i).card := by
    intro i hi
    obtain ⟨w,hw,hd⟩ := signals i hi
    have near := support_price (sem_ind (B \ N i)) strict (N i∩T) w hw hd
    change (N i ∩ T).card-1 ≤ (fees D (sem_ind (B \ N i)) (N i∩T)).card
    omega
  have sumEq : ∀ A : Finset (Fin n), A ⊆ groups →
      (∑ i∈A,(C i).card)=(A.biUnion C).card := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih =>
      intro sub
      have here := sub (Finset.mem_insert_self _ _)
      have rest : A⊆groups := fun i hi=>sub (Finset.mem_insert_of_mem hi)
      have no : Disjoint (C x) (A.biUnion C) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        obtain ⟨j,hj,aj⟩ := Finset.mem_biUnion.mp hb
        exact Finset.disjoint_left.mp (dis x here j (rest hj) (fun e=>hx (e.symm ▸ hj))) ha aj
      rw [Finset.sum_insert hx,Finset.biUnion_insert,Finset.card_union_of_disjoint no,ih rest]
  calc
    _ ≤ ∑ i∈groups,(C i).card := Finset.sum_le_sum feeI
    _ = (groups.biUnion C).card := sumEq groups (fun _ h => h)
    _ ≤ _ := Finset.card_le_card (fun a ha => by
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
      exact psub i hi)
end LocalMerge
