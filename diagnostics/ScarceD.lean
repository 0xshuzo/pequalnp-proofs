import PEqualNP.Outside.L_meta_971
namespace PEqualNP.Outside.L_meta_9737_aux.FirstReader
open PEqualNP.Outside.L_meta_971_aux
def reads (D : Dag) (j w : Nat) : Prop := opA D j=w ∨ opB D j=w

theorem escape {n : Nat} {D : Dag} (hs : Strict n D) (x y : Fin n → Bool)
    (T : Nat → Prop) (raw : ∀ i : Fin n, ¬T i.val → x i=y i)
    (j : Nat) (same : val D x (n+j) = val D y (n+j))
    (w : Nat) (inner : n ≤ w) (bound : w<n+D.length) (diff : val D x w ≠ val D y w) :
    ∃ k < D.length, k ≠ j ∧ ∃ v, T v ∧ reads D k v := by
  classical
  by_contra none
  have agree (q : Nat) : q < n+D.length → (n ≤ q ∨ ¬T q) → val D x q = val D y q := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro lim side
      by_cases small : q<n
      · have away : ¬T q := side.resolve_left (by omega)
        simpa only [val_input D x q small,val_input D y q small] using raw ⟨q,small⟩ away
      · let k := q-n
        have qk : q=n+k := by dsimp [k]; omega
        have kl : k<D.length := by omega
        by_cases eq : k=j
        · simpa only [qk,eq] using same
        · have before := hs k kl
          have left : ¬T (opA D k) := fun bad => none ⟨k,kl,eq,_,bad,Or.inl rfl⟩
          have right : ¬T (opB D k) := fun bad => none ⟨k,kl,eq,_,bad,Or.inr rfl⟩
          have a := ih (opA D k) (by omega) (by omega) (Or.inr left)
          have b := ih (opB D k) (by omega) (by omega) (Or.inr right)
          rw [qk,val_gate hs _ k kl,val_gate hs _ k kl,a,b]
  exact diff (agree w bound (Or.inl inner))

def line (w : Nat) : Prop := 13≤w ∧ w<25
def points (i : Fin 25) : Bool := decide (i.val<13)
def added (v : Nat) (i : Fin 25) := points i || decide (i.val=v)
def touch (D : Dag) (j : Nat) : Prop := line (opA D j) ∨ line (opB D j)
theorem earlyTrue {D : Dag} (hs : Strict 25 D) (j : Nat)
    (early : ∀ k<j,¬touch D k) (small : j<D.length) :
    ∀ w<25+j,¬line w → val D points w=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw off
    by_cases inp : w<25
    · rw [val_input D points _ inp]
      have hh : w<13 := by unfold line at off; omega
      simp [points,hh]
    · let k := w-25
      have wk : w=25+k := by dsimp [k]; omega
      have kj : k<j := by omega
      have kl := kj.trans small
      have before := hs k kl
      have no := early k kj
      have a := ih (opA D k) (by omega) (by omega) (fun bad => no (Or.inl bad))
      have b := ih (opB D k) (by omega) (by omega) (fun bad => no (Or.inr bad))
      rw [wk,val_gate hs _ k kl,a,b]
      cases tag D k <;> rfl
end PEqualNP.Outside.L_meta_9737_aux.FirstReader
namespace PEqualNP.Outside.L_meta_9737_aux.FirstReader
open PEqualNP.Outside.L_meta_971_aux
def Split (D : Dag) : Prop := ∃ v : Nat, line v ∧ ∃ j < D.length, reads D j v ∧
   (tag D j = true ∨ ∃ k < D.length,k ≠ j ∧ reads D k v)

theorem earliest {D : Dag} (live : StrictLive 25 D)
    (flip : ∀ v,line v → val D points (outW 25 D) ≠ val D (added v) (outW 25 D))
    (swap : ∀ u v,line u → line v → u ≠ v → ∃ x y : Fin 25 → Bool,
      (∀ i,i.val ≠ u → i.val ≠ v → x i=y i) ∧
      (∀ i,i.val=u → x i=true) ∧ (∀ i,i.val=v → y i=true) ∧
      val D x (outW 25 D) ≠ val D y (outW 25 D)) : Split D := by
  classical
  have hs := live.1
  have pos := List.length_pos_iff.mpr live.2.2
  have inner : 25 ≤ outW 25 D := by unfold outW; omega
  have bound : outW 25 D < 25+D.length := by unfold outW; omega
  have start : ∃ k, k<D.length ∧ touch D k := by
    have use := live.2.1 13 (by omega)
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (readers D 13).card from use)
    obtain ⟨small,side⟩ := Finset.mem_filter.mp hk
    refine ⟨k,Finset.mem_range.mp small,?_⟩
    rcases side with a|b
    · exact Or.inl (a.symm ▸ (by unfold line; omega : line 13))
    · exact Or.inr (b.symm ▸ (by unfold line; omega : line 13))
  let j := Nat.find start
  obtain ⟨hj,hit⟩ := Nat.find_spec start
  change j<D.length at hj
  change touch D j at hit
  obtain ⟨ha,hb,diff⟩ := hs j hj
  have before (k : Nat) (hk : k<j) : ¬touch D k := fun hh =>
    Nat.find_min start hk ⟨hk.trans hj,hh⟩
  cases t : tag D j with
  | true =>
    rcases hit with a|b
    · exact ⟨_,a,j,hj,Or.inl rfl,Or.inl t⟩
    · exact ⟨_,b,j,hj,Or.inr rfl,Or.inl t⟩
  | false =>
    have one {v w : Nat} (hv : line v) (off : ¬line w) (hw : w<25+j)
        (read : reads D j v) (other : reads D j w) : Split D := by
      have on := earlyTrue hs j before hj w hw off
      have on' := val_mono hs points (added v) (fun i h => by simp [added,h]) w on
      have same : val D points (25+j)=val D (added v) (25+j) := by
        rw [val_gate hs _ j hj,val_gate hs _ j hj,t]
        rcases other with a|b
        · simp [a,on,on',gop]
        · simp [b,on,on',gop]
      have raw (i : Fin 25) (ne : i.val ≠ v) : points i = added v i := by simp [added,ne]
      obtain ⟨k,hk,ne,z,eq,r⟩ := escape hs points (added v) (fun i=>i=v) raw j same _ inner bound (flip v hv)
      subst z
      exact ⟨v,hv,j,hj,read,Or.inr ⟨k,hk,ne,r⟩⟩
    by_cases a : line (opA D j)
    · by_cases b : line (opB D j)
      · obtain ⟨x,y,raw,left,right,ne⟩ := swap _ _ a b diff
        have ex := (val_input D x _ a.2).trans (left ⟨_,a.2⟩ rfl)
        have ey := (val_input D y _ b.2).trans (right ⟨_,b.2⟩ rfl)
        have same : val D x (25+j)=val D y (25+j) := by
          rw [val_gate hs _ j hj,val_gate hs _ j hj,t,ex,ey]; simp [gop]
        obtain ⟨k,hk,d,z,(u|v),r⟩ := escape hs x y (fun i=>i=opA D j ∨ i=opB D j)
          (fun i h=>raw i (fun e=>h (Or.inl e)) (fun e=>h (Or.inr e))) j same _ inner bound ne
        · subst z; exact ⟨_,a,j,hj,Or.inl rfl,Or.inr ⟨k,hk,d,r⟩⟩
        · subst z; exact ⟨_,b,j,hj,Or.inr rfl,Or.inr ⟨k,hk,d,r⟩⟩
      · exact one a b hb (Or.inl rfl) (Or.inr rfl)
    · exact one (hit.resolve_left a) a ha (Or.inr rfl) (Or.inl rfl)
end PEqualNP.Outside.L_meta_9737_aux.FirstReader
