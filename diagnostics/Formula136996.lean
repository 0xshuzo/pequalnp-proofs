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
theorem tag_full (v : V) (m : M) (r : R) (h : tag v m r = true) : tag v 15 r = true := by
  have H : ∀ (v : V) (m : M) (r : R), tag v m r = true → tag v 15 r = true := by decide +kernel
  exact H _ _ _ h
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
 fin_cases i <;> cases a : b 0 <;> cases c : b 1 <;> cases d : b 2 <;> cases e : b 3 <;> simp [code,a,c,d,e]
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
end PEqualNP.Outside.Dual136996
