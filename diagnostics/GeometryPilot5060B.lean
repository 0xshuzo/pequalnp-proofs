import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_5060.Geometry
open PEqualNP.AndCount
abbrev V := Fin 42
def rel (a b : V) := a.val < 21 ∧ 21 ≤ b.val ∧
  (b.val+21-a.val)%21 ∈ ([0,5,7,17,20] : List Nat)
def G := SimpleGraph.fromRel rel
instance graphDec : DecidableRel G.Adj := by
  intro u v
  change Decidable (u ≠ v ∧ (rel u v ∨ rel v u))
  unfold rel
  infer_instance
def neighbors : Array Nat := #[2474238803968,550433193984,1100866387968,2201732775936,5421137920,10842275840,21684551680,43369103360,86738206720,173476413440,346952826880,693905653760,1387811307520,2775622615040,1153200816128,2306401632256,214758850560,429517701120,859035402240,1718070804480,3436141608960,81939,163878,327756,655512,1311024,524897,1049794,2437,4874,9748,19496,38992,77984,155968,311936,623872,1247744,398337,796674,1593348,1089545]
def nbr (v : V) := neighbors[v.val]?.getD 0
theorem edge_bits : ∀ i j : V, (nbr i).testBit j.val = true ↔ G.Adj i j := by decide +kernel
def row (m : Nat) : Finset V := Finset.univ.filter fun v => m.testBit v.val
theorem row_mem (m : Nat) (v : V) : v∈row m ↔ m.testBit v.val=true := by simp [row]
lemma low {m i : Nat} (bound : m < 2^42) (hi : 42 ≤ i) : m.testBit i=false := by
  have eq := congrArg (fun x : Nat => x.testBit i) (Nat.mod_eq_of_lt bound)
  simpa only [Nat.testBit_mod_two_pow,decide_eq_false (Nat.not_lt.mpr hi),Bool.false_and] using eq.symm
theorem row_inj {a b : Nat} (ha : a<2^42) (hb : b<2^42) (same : row a=row b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<42
  · let v : V := ⟨i,h⟩
    apply Bool.eq_iff_iff.mpr
    change a.testBit v.val=true ↔ b.testBit v.val=true
    rw [←row_mem,←row_mem,same]
  · rw [low ha (by omega : 42 ≤ i),low hb (by omega : 42 ≤ i)]
theorem meet_iff (m : Nat) (bound : m < 2^42) (v : V) :
    m &&& nbr v ≠ 0 ↔ ∃ w∈row m, G.Adj v w := by
  constructor
  · intro nonzero
    by_contra! none
    apply nonzero
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i<42
    · let w : V := ⟨i,h⟩
      have off : m.testBit w.val=false ∨ (nbr v).testBit w.val=false := by
        cases a : m.testBit w.val with
        | false => exact Or.inl rfl
        | true =>
          right
          cases b : (nbr v).testBit w.val with
          | false => rfl
          | true => exact (none w ((row_mem _ _).mpr a) ((edge_bits v w).mp b)).elim
      change (m &&& nbr v).testBit w.val=Nat.testBit 0 w.val
      rcases off with a|b
      · simp [Nat.testBit_and,a]
      · simp [Nat.testBit_and,b]
    · simp [Nat.testBit_and,low bound (by omega : 42 ≤ i)]
  · rintro ⟨w,wm,adj⟩ eq
    have same := congrArg (fun x : Nat => x.testBit w.val) eq
    simp [Nat.testBit_and,(row_mem _ _).mp wm,(edge_bits v w).mpr adj] at same

def check (x : Nat) := decide (x<2^42) && decide ((row x).card=10) &&
  (List.range 42).all (fun i => x.testBit i == decide (x &&& (neighbors[i]?.getD 0)=0))
theorem check_ok (x : Nat) (ok : check x=true) :
    x<2^42 ∧ (row x).card=10 ∧ ∀ v, v∈row x ↔ ¬∃ w∈row x,G.Adj v w := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro v
  have bit := ok.2 v.val (List.mem_range.mpr v.isLt)
  rw [row_mem,←meet_iff x ok.1.1]
  by_cases z : x &&& nbr v=0
  · have z' : x &&& (neighbors[v.val]?.getD 0)=0 := z
    have yes : x.testBit v.val=true := by simpa [z'] using bit
    simp [z,yes]
  · have z' : x &&& (neighbors[v.val]?.getD 0)≠0 := z
    have no : x.testBit v.val=false := by simpa [z'] using bit
    simp [z,no]

def accepted (U : Finset V) := ∃ a∈U,∃ b∈U,G.Adj a b
lemma max_reject (U : Finset V) (closed : ∀ v, v∈U ↔ ¬∃ w∈U,G.Adj v w) : ¬accepted U := by
  rintro ⟨a,ha,b,hb,e⟩
  exact ((closed a).mp ha) ⟨b,hb,e⟩
lemma max_union (U W : Finset V) (closedU : ∀ v, v∈U ↔ ¬∃ w∈U,G.Adj v w)
    (closedW : ∀ v, v∈W ↔ ¬∃ w∈W,G.Adj v w) (distinct : U≠W) : accepted (U∪W) := by
  classical
  by_contra bad
  apply distinct
  ext v
  constructor
  · intro hv
    apply (closedW v).mpr
    rintro ⟨w,hw,e⟩
    exact bad ⟨v,Finset.mem_union_left _ hv,w,Finset.mem_union_right _ hw,e⟩
  · intro hv
    apply (closedU v).mpr
    rintro ⟨w,hw,e⟩
    exact bad ⟨v,Finset.mem_union_right _ hv,w,Finset.mem_union_left _ hw,e⟩
def test (get : Nat → Nat) (i : Nat) := check (get i) && decide (i=0 ∨ get (i-1)<get i)
theorem family {k : Nat} (get : Nat → Nat) (all : ∀ i<k,test get i=true)
    (C : AndCountCircuit 42) (comp : C.Computes G) :
    ∃ F : Finset (Finset V), k ≤ F.card ∧
      (∀ U∈F, U.card=10 ∧ C.eval U=false) ∧ ∀ U∈F,∀ W∈F,U≠W → C.eval (U∪W)=true := by
  classical
  let f (i : Fin k) := row (get i.val)
  have data (i : Fin k) := check_ok _ (Bool.and_eq_true_iff.mp (all i.val i.isLt)).1
  have step (i : Nat) (hi : i+1<k) : get i<get (i+1) := by
    have h := (Bool.and_eq_true_iff.mp (all _ hi)).2
    simpa [test] using of_decide_eq_true h
  have less {i j : Nat} (ij : i<j) (jk : j<k) : get i<get j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i=j
      · subst i; exact step j jk
      · exact lt_trans (ih (by omega) (by omega)) (step j jk)
  have inj : Function.Injective f := by
    intro i j eq
    have h := row_inj (data i).1 (data j).1 eq
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with a|b
    · exact (ne_of_lt (less a j.isLt)) h
    · exact (ne_of_lt (less b i.isLt)) h.symm
  let F := Finset.univ.image f
  refine ⟨F,?_,?_,?_⟩
  · simp [F,Finset.card_image_of_injective _ inj]
  · intro U u
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
    refine ⟨(data i).2.1,?_⟩
    cases z : C.eval (f i) with
    | false => rfl
    | true => exact (max_reject _ (data i).2.2 ((comp _).mp z)).elim
  · intro U u W w ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp w
    exact (comp _).mpr (max_union _ _ (data i).2.2 (data j).2.2 ne)
def scan (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (lo+n) && scan f lo n

abbrev ValidOn (f : Nat → Bool) (lo hi : Nat) : Prop := ∀ i : Nat, lo ≤ i → i < hi → f i = true

theorem scanned (f : Nat → Bool) (lo n : Nat) (h : scan f lo n=true) : ValidOn f lo (lo+n) := by
  induction n with
  | zero => intro i a b; omega
  | succ n ih =>
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp h
    intro i lower upper
    by_cases e : i=lo+n
    · exact e ▸ last
    · exact ih rest i lower (by omega)

theorem combine {f : Nat → Bool} {a b c : Nat} (u : ValidOn f a b) (v : ValidOn f b c) :
    ValidOn f a c := fun i hi hj => if h : i<b then u i hi h else v i (by omega) hj

def b0 : Array Nat := #[56639040,60866048,65027584,106970248,113278080,115358848,119585796,121732096,127974400,130055168,149437184,157563648,165690112,174602760,182991360,186694148,195082752,207894792,211990784,213940496,224672000,226556160,228636928,230717696,239171592,243464192,245544960,253802500,255948800,260110336,262191104,284702208]
def b1 : Array Nat := #[298874368,300955136,315127296,317208064,320910912,325072448,329299456,331380224,333460992,343159816,347255808,349205520,355775488,359937024,363901952,365982720,371373064,373388296,379761664,390165504,409743880,415789584,421835296,423981568,427880992,429961760,443036168,449344000,453112320,457273856,461435392,472297480]
def blocks : Array (Array Nat) := #[b0,b1]
def get (i : Nat) := (blocks[i/32]?.getD #[])[i%32]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chk0 : ValidOn (test get) 0 32 := scanned _ 0 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chk32 : ValidOn (test get) 32 64 := scanned _ 32 32 (by decide +kernel)
theorem catalog : ValidOn (test get) 0 64 := (combine chk0 chk32)
theorem geometry (C : AndCountCircuit 42) (comp : C.Computes G) : ∃ F : Finset (Finset V), 64 ≤ F.card ∧ (∀ U∈F, U.card=10 ∧ C.eval U=false) ∧ ∀ U∈F,∀ W∈F,U≠W → C.eval (U∪W)=true := family (k := 64) get (fun i h => catalog i (Nat.zero_le _) h) C comp
end PEqualNP.Outside.L_meta_5060.Geometry
