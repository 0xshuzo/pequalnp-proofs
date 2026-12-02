import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Volume
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

theorem fuelS {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) : ∀ (k : ℕ) (i : Fin C.size), (i : ℕ) < k → ∀ d e : ℕ, (i : ℕ) < d → (i : ℕ) < e → gateValFuel C U d i = gateValFuel C U e i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi d e hd he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have hs : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)), sideTrue U B F i (gateValFuel C U d) = sideTrue U B F i (gateValFuel C U e) := by
      intro B F
      unfold sideTrue
      congr 1
      apply propext
      refine or_congr_right (exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj => ?_)
      have hj' : (j : ℕ) < (i : ℕ) := hj
      rw [ih j (by omega) d e (by omega) (by omega)]
    simp only [Nat.succ_eq_add_one, gateValFuel]
    rw [hs, hs]

theorem gv {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) && sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have h : C.gateVal U i = gateValFuel C U (C.size + 1) i := fuelS C U (i + 1) i (by omega) _ _ i.isLt (by have := i.isLt; omega)
  rw [h]
  rfl


variable {n : Nat} (C : AndCountCircuit n)
def arm (U : Finset (Fin n)) (i : Fin C.size) (s : Bool) :=
  if s then sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)
  else sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)
def chooseLeft (U:Finset (Fin n)) (i:Fin C.size) := !(arm C U i true)
lemma gateOff (U : Finset (Fin n)) (i:Fin C.size) (hi:C.gateVal U i=false) :
    arm C U i (chooseLeft C U i)=false := by
  rw [gv] at hi
  unfold chooseLeft arm
  simp only [if_true]
  cases ha : sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) <;> simp [ha] at hi ⊢
  all_goals assumption
lemma chosenOff (U : Finset (Fin n)) (i:Fin C.size) (s:Bool) (h : arm C U i s=false) :
    C.gateVal U i=false := by
  rw [gv]
  cases s <;> simp [arm] at h <;> simp [h]
def idle (X:Finset (Fin n)) := Finset.univ.filter fun i:Fin C.size=>arm C X i false=arm C X i true

def valid (X:Finset (Fin n)) (c:Fin C.size→Bool) := ∀i,C.gateVal X i=false → arm C X i (c i)=false

def fill (X:Finset (Fin n)) (bits:↥(idle C X)→Bool) (i:Fin C.size) : Bool :=
  if h:i∈idle C X then bits ⟨i,h⟩ else chooseLeft C X i

theorem fillValid (X:Finset (Fin n)) (f:↥(idle C X)→Bool) : valid C X (fill C X f) := by
 intro i cold
 unfold fill
 split
 next h =>
   have eq:arm C X i false=arm C X i true:=(Finset.mem_filter.mp h).2
   have b:=gateOff C X i cold
   cases q:chooseLeft C X i <;> cases f ⟨i,h⟩ <;> simpa only [q,eq] using b
 next => exact gateOff C X i cold

theorem fillInj (X:Finset (Fin n)) : Function.Injective (fill C X) := by
 intro a b eq
 funext i
 have h:=congrFun eq i.val
 simpa only [fill,i.property,dif_pos] using h
lemma commonOff (X Y:Finset (Fin n)) (code:Fin C.size→Bool) (hX:valid C X code) (hY:valid C Y code) :
    ∀i:Fin C.size,C.gateVal X i=false → C.gateVal Y i=false → C.gateVal (X∪Y) i=false := by
  intro i
  refine wellFounded_lt.induction (C := fun j : Fin C.size => C.gateVal X j=false → C.gateVal Y j=false → C.gateVal (X∪Y) j=false) i ?_
  intro i ih
  intro hx hy
  have a := hX i hx
  have b := hY i hy
  apply chosenOff C _ _ (code i)
  have step (V:Finset (Fin n)) (F:Finset (Fin C.size)) :
      sideTrue X V F i (C.gateVal X)=false →
      sideTrue Y V F i (C.gateVal Y)=false →
      sideTrue (X∪Y) V F i (C.gateVal (X∪Y))=false := by
    intro x y
    apply Bool.eq_false_iff.mpr
    intro z
    simp only [sideTrue,decide_eq_true_eq] at z
    have absent (A : Finset (Fin n)) (h : sideTrue A V F i (C.gateVal A) = false) :
        ¬ ((∃ v ∈ V, v ∈ A) ∨ ∃ j ∈ F, j < i ∧ C.gateVal A j = true) := by
      intro yes
      exact Bool.eq_false_iff.mp h (by simpa only [sideTrue,decide_eq_true_eq] using yes)
    have badX := absent X x
    have badY := absent Y y
    rcases z with ⟨v,hv,h⟩ | ⟨j,hj,lt,h⟩
    · exact (Finset.mem_union.mp h).elim (fun h => badX (Or.inl ⟨v,hv,h⟩)) (fun h => badY (Or.inl ⟨v,hv,h⟩))
    · have offX := Bool.eq_false_iff.mpr (fun H => badX (Or.inr ⟨j,hj,lt,H⟩))
      have offY := Bool.eq_false_iff.mpr (fun H => badY (Or.inr ⟨j,hj,lt,H⟩))
      exact Bool.eq_false_iff.mp (ih j lt offX offY) h
  cases s : code i <;> simp only [arm,s,Bool.false_eq_true,if_false,if_true] at a b ⊢ <;>
    exact step _ _ a b

theorem rowDisjoint (X Y:Finset (Fin n)) (offX:C.eval X=false) (offY:C.eval Y=false)
 (xy:C.eval (X∪Y)=true) (c:Fin C.size→Bool) (vx:valid C X c) (vy:valid C Y c) : False := by
  have hi : ¬ ((∃ v ∈ C.outVars, v ∈ X) ∨ ∃ j ∈ C.outGates, C.gateVal X j = true) := by
    intro h
    exact Bool.eq_false_iff.mp offX (by simpa only [eval,decide_eq_true_eq] using h)
  have hj : ¬ ((∃ v ∈ C.outVars, v ∈ Y) ∨ ∃ j ∈ C.outGates, C.gateVal Y j = true) := by
    intro h
    exact Bool.eq_false_iff.mp offY (by simpa only [eval,decide_eq_true_eq] using h)
  simp only [eval,decide_eq_true_eq] at xy
  rcases xy with ⟨v,hv,hu⟩|⟨g,hg,fires⟩
  · exact (Finset.mem_union.mp hu).elim (fun h=>hi (Or.inl ⟨v,hv,h⟩)) (fun h=>hj (Or.inl ⟨v,hv,h⟩))
  · have a:= Bool.eq_false_iff.mpr (fun H=>hi (Or.inr ⟨g,hg,H⟩))
    have b:= Bool.eq_false_iff.mpr (fun H=>hj (Or.inr ⟨g,hg,H⟩))
    exact Bool.eq_false_iff.mp (commonOff C X Y c vx vy g a b) fires

theorem volume {ι : Type} [Fintype ι] (rows:ι → Finset (Fin n))
    (off:∀i,C.eval (rows i)=false)
    (collision:∀i j,i≠j → C.eval (rows i ∪ rows j)=true) :
    (∑ i:ι, 2^(idle C (rows i)).card) ≤ 2^C.size := by
  classical
  let pack : (Σ i:ι, ↥(idle C (rows i))→Bool) → (Fin C.size→Bool) := fun a=>fill C (rows a.1) a.2
  have inj:Function.Injective pack := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change fill C (rows i) a=fill C (rows j) b at eq
    by_cases same:i=j
    · subst j
      have ab:=fillInj C _ eq
      cases ab
      rfl
    · have vr:=fillValid C (rows j) b
      rw [←eq] at vr
      exact (rowDisjoint C _ _ (off i) (off j) (collision i j same) _ (fillValid C (rows i) a) vr).elim
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective pack inj

def fits (U : Finset (Fin n)) (J : Finset (Fin C.size)) (p : Fin C.size → Bool) : Prop :=
  ∀ j ∈ J, C.gateVal U j = false → arm C U j (p j)=false

def applyBits (U : Finset (Fin n)) (J : Finset (Fin C.size)) (p : Fin C.size → Bool)
    (bits : ↥(idle C U \ J) → Bool) (j : Fin C.size) : Bool :=
  if j∈J then p j else if h:j∈idle C U \ J then bits ⟨j,h⟩ else chooseLeft C U j

theorem applyValid (U : Finset (Fin n)) (J : Finset (Fin C.size)) (p : Fin C.size → Bool)
    (fitsU : fits C U J p) (b : ↥(idle C U \ J) → Bool) : valid C U (applyBits C U J p b) := by
  intro j hj
  by_cases inJ : j∈J
  · simpa [applyBits,inJ] using fitsU _ inJ hj
  by_cases free : j∈idle C U \ J
  · have eq:arm C U j false=arm C U j true:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp free).1).2
    have q:=gateOff C U j hj
    simp only [applyBits,if_neg inJ,dif_pos free]
    cases a:chooseLeft C U j <;> cases b ⟨j,free⟩ <;> simpa only [a,eq] using q
  · simpa [applyBits,inJ,free] using gateOff C U j hj

theorem sliceVolume {ι : Type} [Fintype ι] (rows:ι → Finset (Fin n))
    (off:∀ i,C.eval (rows i)=false)
    (apart:∀ i j,i≠j → C.eval (rows i∪rows j)=true)
    (J:Finset (Fin C.size)) (p:Fin C.size→Bool) (fit:∀ i,fits C (rows i) J p) :
    (∑ i:ι, 2^(idle C (rows i) \ J).card) ≤ 2^(C.size-J.card) := by
  classical
  let pack : (Σ i:ι, ↥(idle C (rows i) \ J) → Bool) → (↥(Jᶜ) → Bool) :=
    fun a j => applyBits C (rows a.1) J p a.2 j.val
  have inj:Function.Injective pack := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have full : applyBits C (rows i) J p a=applyBits C (rows j) J p b := by
      funext k
      by_cases h:k∈J
      · simp [applyBits,h]
      · exact congrFun eq ⟨k,by simpa using h⟩
    by_cases same:i=j
    · subst j
      have ab : a=b := by
        funext x
        have h:=congrFun full x.val
        have notmem: x.val∉J := (Finset.mem_sdiff.mp x.property).2
        simpa only [applyBits,if_neg notmem,dif_pos x.property] using h
      cases ab
      rfl
    · have vp:=applyValid C _ J p (fit j) b
      rw [←full] at vp
      exact (rowDisjoint C _ _ (off i) (off j) (apart i j same) _ (applyValid C _ J p (fit i) a) vp).elim
  simpa [Fintype.card_sigma,Finset.card_compl,-Finset.mem_sdiff] using Fintype.card_le_of_injective pack inj

end PEqualNP.Outside.L_meta_8528.Volume
