import PEqualNP.Defs
namespace PEqualNP.Outside.Dual136996
abbrev V := Fin 10
abbrev R := Fin 14
abbrev C := Fin 18
abbrev M := Fin 16
def board : C → Nat := ![100,104,135,138,149,152,165,168,263,277,280,326,330,515,529,545,578,608]
def index : V → R → Fin 5 := ![![0,1,4,4,4,4,4,4,4,4,4,4,4,4],![4,4,0,1,4,4,4,4,4,4,4,4,4,4],![4,4,4,4,0,1,4,4,4,4,4,4,4,4],![0,4,4,4,1,4,2,4,4,4,4,4,4,4],![4,4,0,4,4,4,4,1,2,4,4,4,4,4],![4,4,4,0,4,4,4,1,4,2,4,4,4,4],![4,0,4,4,4,4,4,4,1,4,2,4,4,4],![4,4,4,4,4,4,4,4,4,4,0,1,2,4],![4,4,4,4,4,4,4,4,4,0,4,1,4,2],![4,4,4,4,4,0,1,4,4,4,4,4,2,3]]
def tag (v : V) (m : M) (r : R) : Bool := m.val.testBit ((index v r).val) && decide (index v r < 4)
def present (j : C) (v : V) : Bool := (board j).testBit v.val
structure Tile where
 v : V
 m : M
 used : C → Bool
def tileHit (q : Tile) (j : C) (r : R) := q.used j && tag q.v q.m r
structure Price where
 w : C → R → ℤ
 b : V → ℤ
 d : ℤ
 total : ℤ
 need : Finset V
def rowCost (p : Price) (v : V) (m : M) (j : C) := ∑ r, if tag v m r then p.w j r else 0
def cap (p : Price) (v : V) (m : M) :=
 ∑ j : C, if present j v then 0 else max 0 (rowCost p v m j)
def Local (p : Price) : Prop := 0 < p.d ∧ (∀ v, 0 ≤ p.b v) ∧
 p.total = (∑ j, ∑ r, p.w j r) ∧
 ∀ v m, (v ∉ p.need ∨ m=15) → cap p v m + p.b v ≤ p.d
def demand (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 2
def ValidAt (p : Price) (S : Finset V) : Prop := p.need ⊆ S ∧
 19*p.d < p.total + ∑ v, p.b v * demand S v
def countTile {k} (Q : Fin k → Tile) (v : V) : ℤ := ∑ i, if (Q i).v=v then 1 else 0
theorem dualBound {k : ℕ} (Q : Fin k → Tile) (S : Finset V) (p : Price)
 (pos : ∀ i j,(Q i).used j = true → present j (Q i).v = false)
 (cover : ∀ j r, (∑ i, if tileHit (Q i) j r then (1:ℤ) else 0)=1)
 (counts : ∀ v,demand S v ≤ countTile Q v)
 (singles : ∀ i,(Q i).v ∈ S → (Q i).m=15)
 (localOk : Local p) (ok : ValidAt p S) : 20 ≤ k := by
 classical
 obtain ⟨pd,pb,pt,pl⟩ := localOk
 obtain ⟨ps,threshold⟩ := ok
 let w (i : Fin k) (j : C) (r : R) : ℤ := if tileHit (Q i) j r then p.w j r else 0
 have cell (j : C) (r : R) : ∑ i,w i j r = p.w j r := by
  calc
   _ = ∑ i : Fin k, p.w j r * (if tileHit (Q i) j r then (1:ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    cases t : tileHit (Q i) j r <;> simp [w,t]
   _ = _ := by rw [← Finset.mul_sum,cover]; simp
 have col (i : Fin k) (j : C) : (∑ r,w i j r) ≤ if present j (Q i).v then 0 else max 0 (rowCost p (Q i).v (Q i).m j) := by
  cases h : (Q i).used j with
  | false => simp [w,tileHit,h]; split <;> simp
  | true => simpa [w,tileHit,h,pos i j h,rowCost] using le_max_right (0:ℤ) (rowCost p (Q i).v (Q i).m j)
 have tile (i : Fin k) : (∑ j, ∑ r,w i j r) + p.b (Q i).v ≤ p.d := by
  have hh : (Q i).v ∉ p.need ∨ (Q i).m=15 := by
   by_cases hv : (Q i).v ∈ p.need
   · exact Or.inr (singles i (ps hv))
   · exact Or.inl hv
  exact (add_le_add_left (Finset.sum_le_sum (fun j _ => col i j)) _).trans (pl _ _ hh)
 have mass : (∑ i, ∑ j, ∑ r,w i j r) = p.total := by
  rw [pt,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ => cell j r)
 have bonus : (∑ v, p.b v * countTile Q v) = ∑ i,p.b (Q i).v := by
  simp only [countTile, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite]
 have price := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tile i)
 rw [Finset.sum_add_distrib,mass,←bonus] at price
 have bd := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => mul_le_mul_of_nonneg_left (counts v) (pb v))
 have final : (19:ℤ)*p.d < (k:ℤ)*p.d := by
  have hh := threshold.trans_le ((add_le_add_right bd p.total).trans price)
  simpa [nsmul_eq_mul] using hh
 by_contra! hk
 have hb : (k:ℤ)≤19 := by omega
 exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hb (le_of_lt pd))) final
def byColor {k : ℕ} (Q : Fin k → Tile) (v : V) : Finset (Fin k) := Finset.univ.filter (fun i => (Q i).v = v)
theorem colorCount {k : ℕ} (Q : Fin k → Tile) (v : V) : countTile Q v = (byColor Q v).card := by
  classical
  rw [byColor, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases q : (Q i).v = v <;> simp [q]
theorem tag_full (v : V) (m : M) (r : R) (h : tag v m r = true) : tag v 15 r = true := by
  have H : ∀ (v : V) (m : M) (r : R), tag v m r = true → tag v 15 r = true := by decide +kernel
  exact H _ _ _ h
theorem exclusive : ∀ (v : V) (r : R),tag v 15 r = true →
 ∃ j : C, ∀ w : V,tag w 15 r = true → present j w = false → w=v := by decide +kernel
theorem usedVertex : ∀ v : V, ∃ r : R, tag v 15 r = true := by decide +kernel
def Tiled {k : ℕ} (Q : Fin k → Tile) : Prop :=
 (∀ i j,(Q i).used j = true → present j (Q i).v = false) ∧
 (∀ j r,(∑ i, if tileHit (Q i) j r then (1:ℤ) else 0)=1)
theorem normalize {k : ℕ} (Q : Fin k → Tile) (H : Tiled Q) :
 ∃ (S : Finset V) (P : Fin k → Tile), Tiled P ∧
 (∀ v,demand S v ≤ countTile P v) ∧ (∀ i,(P i).v ∈ S → (P i).m=15) := by
 classical
 obtain ⟨pos,cover⟩ := H
 let S := Finset.univ.filter (fun v => (byColor Q v).card ≤ 1)
 let P : Fin k → Tile := fun i => { Q i with m := if (Q i).v ∈ S then 15 else (Q i).m }
 have find (v : V) (r : R) (hr : tag v 15 r = true) : ∃ i,(Q i).v=v ∧ tag v (Q i).m r=true := by
  obtain ⟨j,hj⟩ := exclusive v r hr
  have hh : ∃ i,tileHit (Q i) j r = true := by
   by_contra! h
   have hv (i : Fin k) : tileHit (Q i) j r = false := by cases h' : tileHit (Q i) j r <;> simp_all
   have := cover j r
   simp [hv] at this
  obtain ⟨i,hi⟩ := hh
  obtain ⟨hu,ht⟩ := Bool.and_eq_true_iff.mp hi
  have vv := hj (Q i).v (tag_full _ _ _ ht) (pos i j hu)
  exact ⟨i,vv,vv ▸ ht⟩
 have same (i : Fin k) (r : R) : tag (P i).v (P i).m r = tag (Q i).v (Q i).m r := by
  dsimp [P]
  split
  next hin =>
   by_cases h : tag (Q i).v 15 r = true
   · obtain ⟨j,hj,hg⟩ := find _ _ h
     have le : (byColor Q (Q i).v).card ≤ 1 := (Finset.mem_filter.mp hin).2
     have ji : j=i := Finset.card_le_one.mp le j (by simp [byColor,hj]) i (by simp [byColor])
     subst j
     simp [h,hg]
   · have h0 := Bool.eq_false_iff.mpr h
     have hh : tag (Q i).v (Q i).m r = false := Bool.eq_false_iff.mpr (fun z => h (tag_full _ _ _ z))
     rw [h0,hh]
  next => rfl
 refine ⟨S,P,⟨pos,?_⟩,?_,?_⟩
 · intro j r
   apply Eq.trans (b := ∑ i, if tileHit (Q i) j r then (1:ℤ) else 0) _ (cover j r)
   apply Finset.sum_congr rfl
   intro i hi
   simp only [tileHit, show (P i).used=(Q i).used from rfl, same]
 · intro v
   have hz : 0 < (byColor Q v).card := by
    obtain ⟨r,hr⟩ := usedVertex v
    obtain ⟨i,hi,ht⟩ := find v r hr
    exact Finset.card_pos.mpr ⟨i,by simp [byColor,hi]⟩
   rw [show countTile P v=countTile Q v from rfl, colorCount]
   by_cases h : v ∈ S
   · rw [demand,if_pos h]
     exact_mod_cast (show 1 ≤ (byColor Q v).card from hz)
   · have hn : ¬ (byColor Q v).card ≤ 1 := by simpa [S] using h
     rw [demand,if_neg h]
     exact_mod_cast (show 2 ≤ (byColor Q v).card by omega)
 · intro i hi
   exact if_pos hi
inductive Form where
 | var (v : V)
 | both (a b : Form)
 | either (a b : Form)
def Form.val : Form → (V → Bool) → Bool
 | .var v,x => x v
 | .both a b,x => a.val x && b.val x
 | .either a b,x => a.val x || b.val x
def Form.leaves : Form → ℕ
 | .var _ => 1
 | .both a b | .either a b => a.leaves+b.leaves
def edgeBoard (r : R) (v : V) := tag v 15 r
def negBoard (j : C) (v : V) := present j v
def Slice {k : ℕ} (Q : Fin k → Tile) (A : R → Bool) (B : C → Bool) : Prop :=
 (∀ i j,(Q i).used j = true → present j (Q i).v = false) ∧
 (∀ j r,(∑ i, if tileHit (Q i) j r then (1:ℤ) else 0) = if A r && B j then 1 else 0)
def combine {k l} (P : Fin k → Tile) (Q : Fin l → Tile) : Fin (k+l) → Tile := Fin.addCases P Q
theorem merge {k l} {P : Fin k → Tile} {Q : Fin l → Tile}
 {A A₁ A₂ : R → Bool} {B B₁ B₂ : C → Bool} (one : Slice P A₁ B₁) (two : Slice Q A₂ B₂)
 (cover : ∀j r,(if A₁ r && B₁ j then (1:ℤ) else 0) + (if A₂ r && B₂ j then 1 else 0) =
   if A r && B j then 1 else 0) : Slice (combine P Q) A B := by
 constructor
 · intro i
   refine Fin.addCases ?_ ?_ i
   · intro a
     simpa [combine] using one.1 a
   · intro b
     simpa [combine] using two.1 b
 · intro j r
   rw [Fin.sum_univ_add]
   simp only [combine, Fin.addCases_left, Fin.addCases_right, one.2 j r, two.2 j r]
   exact cover j r
def rowAt : V → Fin 4 → R := ![![0,1,0,0],![2,3,0,0],![4,5,0,0],![0,4,6,0],![2,7,8,0],![3,7,9,0],![1,8,10,0],![10,11,12,0],![9,11,13,0],![5,6,12,13]]
theorem reverse : ∀ v r, edgeBoard r v = true →
 ∃ u : Fin 4,index v r = Fin.castSucc u ∧ rowAt v u=r := by decide +kernel
def code (b : Fin 4 → Bool) : M := Fin.ofNat 16
 ((b 0).toNat + 2*(b 1).toNat + 4*(b 2).toNat + 8*(b 3).toNat)
theorem bitCode (b : Fin 4 → Bool) (i : Fin 4) : (code b).val.testBit i.val = b i := by
 fin_cases i <;> cases a : b 0 <;> cases c : b 1 <;> cases d : b 2 <;> cases e : b 3 <;> simp [code,a,c,d,e] <;> decide +kernel
theorem maskFor (v : V) (A : R → Bool) (h : ∀r,A r=true → edgeBoard r v=true) :
 ∃ m : M,∀r,tag v m r=A r := by
 refine ⟨code (fun i => A (rowAt v i)),?_⟩
 intro r
 by_cases hr : edgeBoard r v=true
 · obtain ⟨u,hu,rr⟩ := reverse v r hr
   have lt : (index v r).val < 4 := by rw [hu]; exact u.isLt
   simp only [tag,show decide (index v r < 4)=true from decide_eq_true (by exact lt),Bool.and_true]
   simpa [hu,rr] using bitCode (fun i => A (rowAt v i)) u
 · have zero : ∀ m : M, tag v m r=false := by
    intro m; apply Bool.eq_false_iff.mpr; exact fun t => hr (tag_full _ _ _ t)
   rw [zero]; symm; exact Bool.eq_false_iff.mpr (fun z => hr (h r z))
theorem build (f : Form) (A : R → Bool) (B : C → Bool)
 (yes : ∀ r,A r=true → f.val (edgeBoard r)=true)
 (no : ∀ j,B j=true → f.val (negBoard j)=false) :
 ∃ Q : Fin f.leaves → Tile,Slice Q A B := by
 induction f generalizing A B with
 | var v =>
   obtain ⟨m,hm⟩ := maskFor v A yes
   refine ⟨fun _ => ⟨v,m,B⟩,fun _ j hj => no j hj,?_⟩
   intro j r
   change (∑ _ : Fin 1, if B j && tag v m r then (1:ℤ) else 0) = _
   simp [hm,Bool.and_comm]
 | both a b ih jh =>
   obtain ⟨P,hP⟩ := ih A (fun j => B j && !(a.val (negBoard j)))
     (fun r hr => (Bool.and_eq_true_iff.mp (yes r hr)).1)
     (fun j hj => by simpa using (Bool.and_eq_true_iff.mp hj).2)
   obtain ⟨Q,hQ⟩ := jh A (fun j => B j && a.val (negBoard j))
     (fun r hr => (Bool.and_eq_true_iff.mp (yes r hr)).2)
     (fun j hj => by obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp hj; simpa [Form.val,ha] using no j hb)
   refine ⟨combine P Q,merge hP hQ ?_⟩
   intro j r
   cases A r <;> cases B j <;> cases a.val (negBoard j) <;> decide
 | either a b ih jh =>
   obtain ⟨P,hP⟩ := ih (fun r => A r && a.val (edgeBoard r)) B
      (fun r hr => (Bool.and_eq_true_iff.mp hr).2)
      (fun j hj => (Bool.or_eq_false_iff.mp (no j hj)).1)
   obtain ⟨Q,hQ⟩ := jh (fun r => A r && !(a.val (edgeBoard r))) B
      (fun r hr => by
       obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hr
       have hh : a.val (edgeBoard r)=false := by simpa using hb
       simpa [Form.val,hh] using yes r ha)
      (fun j hj => (Bool.or_eq_false_iff.mp (no j hj)).2)
   refine ⟨combine P Q,merge hP hQ ?_⟩
   intro j r
   cases A r <;> cases B j <;> cases a.val (edgeBoard r) <;> decide

def graph (x : V → Bool) : Bool := (x 0 && x 3) || (x 0 && x 6) || (x 1 && x 4) || (x 1 && x 5) || (x 2 && x 3) || (x 2 && x 9) || (x 3 && x 9) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 8) || (x 6 && x 7) || (x 7 && x 8) || (x 7 && x 9) || (x 8 && x 9)
theorem extremal : (∀r,graph (edgeBoard r)=true) ∧ (∀j,graph (negBoard j)=false) := by decide +kernel
theorem formulaFloor (pool : ∀ S : Finset V, ∃ p : Price, Local p ∧ ValidAt p S)
 (f : Form) (h : f.val = graph) : 20 ≤ f.leaves := by
 obtain ⟨Q,hQ⟩ := build f (fun _ => true) (fun _ => true)
   (fun r _ => by rw [h];exact extremal.1 r) (fun j _ => by rw [h];exact extremal.2 j)
 have tq : Tiled Q := ⟨hQ.1,fun j r => by simpa using hQ.2 j r⟩
 obtain ⟨S,P,hP,counts,singles⟩ := normalize Q tq
 obtain ⟨p,hp,valid⟩ := pool S
 exact dualBound P S p hP.1 hP.2 counts singles hp valid
end PEqualNP.Outside.Dual136996
