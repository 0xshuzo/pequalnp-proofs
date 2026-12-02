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

def checkOther (x : Nat) := decide (x<2^42) && decide ((row x).card≠10) &&
  (List.range 42).all (fun i => x.testBit i == decide (x &&& (neighbors[i]?.getD 0)=0))
theorem checkOther_ok (x : Nat) (ok : checkOther x=true) :
    x<2^42 ∧ (row x).card≠10 ∧ ∀ v, v∈row x ↔ ¬∃ w∈row x,G.Adj v w := by
  simp only [checkOther,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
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
def entry (accept : Nat → Bool) (get : Nat → Nat) (i : Nat) :=
  accept (get i) && decide (i=0 ∨ get (i-1)<get i)
theorem region {k : Nat} (get : Nat → Nat) (accept : Nat → Bool) (S : Nat → Prop)
    (compute : ∀ x, accept x=true → x<2^42 ∧ S (row x).card ∧
        ∀ v, v∈row x ↔ ¬∃ w∈row x,G.Adj v w)
    (all : ∀ i<k,entry accept get i=true) :
    ∃ F : Finset (Finset V), F.card=k ∧ ∀ U∈F, S U.card ∧
      ∀ v, v∈U ↔ ¬∃ w∈U,G.Adj v w := by
  classical
  let f (i : Fin k) := row (get i.val)
  have data (i : Fin k) := compute _ (Bool.and_eq_true_iff.mp (all i.val i.isLt)).1
  have step (i : Nat) (hi : i+1<k) : get i<get (i+1) := by
    have h := (Bool.and_eq_true_iff.mp (all _ hi)).2
    simpa [entry] using of_decide_eq_true h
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
  refine ⟨F,?_,?_⟩
  · simp [F,Finset.card_image_of_injective _ inj]
  · intro U u
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
    exact (data i).2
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


namespace Ten
def b0 : Array Nat := #[56639040,60866048,65027584,106970248,113278080,115358848,119585796,121732096,127974400,130055168,149437184,157563648,165690112,174602760,182991360,186694148,195082752,207894792,211990784,213940496,224672000,226556160,228636928,230717696,239171592,243464192,245544960,253802500,255948800,260110336,262191104,284702208]
def b1 : Array Nat := #[298874368,300955136,315127296,317208064,320910912,325072448,329299456,331380224,333460992,343159816,347255808,349205520,355775488,359937024,363901952,365982720,371373064,373388296,379761664,390165504,409743880,415789584,421835296,423981568,427880992,429961760,443036168,449344000,453112320,457273856,461435392,472297480]
def blocks : Array (Array Nat) := #[b0,b1]
def get (i : Nat) := (blocks[i/32]?.getD #[])[i%32]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r0 : ValidOn (entry check get) 0 64 := scanned _ 0 64 (by decide +kernel)
theorem catalog : ValidOn (entry check get) 0 64 := r0
end Ten

namespace Other
def b0 : Array Nat := #[2097151,4112364,6127577,8142792,10158003,12238752,14188433,16269184,18218855,20234084,22380353,24395584,26279715,28360480,30441217,32521984,34340559,36355788,38371017,40386248,42663555,44744320,46694017,48774784,50462279,52477508,54623809,58785283,62946817,68681118,70696332,72711576]
def blocks : Array (Array Nat) := #[b0]
def get (i : Nat) := (blocks[i/32]?.getD #[])[i%32]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r0 : ValidOn (entry checkOther get) 0 32 := scanned _ 0 32 (by decide +kernel)
theorem catalog : ValidOn (entry checkOther get) 0 32 := r0
end Other

theorem allFamilies : ∃ A S : Finset (Finset V), A.card=96 ∧ S.card=64 ∧ S⊆A ∧
    (∀ U∈S,U.card=10) ∧ (∀ U∈A,∀ v,v∈U ↔ ¬∃ w∈U,G.Adj v w) := by
  classical
  obtain ⟨S,sc,sp⟩ := region (k := 64) Ten.get check (fun c => c=10) check_ok
    (fun i h => Ten.catalog i (Nat.zero_le _) h)
  obtain ⟨T,tc,tp⟩ := region (k := 32) Other.get checkOther (fun c => c≠10) checkOther_ok
    (fun i h => Other.catalog i (Nat.zero_le _) h)
  have dis : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro U us ut
    exact (tp U ut).1 (sp U us).1
  refine ⟨S∪T,S,?_,sc,Finset.subset_union_left,fun U h => (sp U h).1,?_⟩
  · rw [Finset.card_union_of_disjoint dis,sc,tc]
  · intro U h
    exact (Finset.mem_union.mp h).elim (fun hs => (sp U hs).2) (fun ht => (tp U ht).2)
end PEqualNP.Outside.L_meta_5060.Geometry

namespace PEqualNP.Outside.L_meta_5060.Pressure

/-- All members of A use at least one codeword. Each high-cost member of S
uses at least k extra codewords. -/
theorem surcharge {α : Type*} [DecidableEq α] (A S : Finset α) (hS : S ⊆ A)
    (cost : α → Nat) (low : α → Prop) [DecidablePred low] (k cap : Nat)
    (baseline : ∀ a ∈ A, 1 ≤ cost a)
    (heavy : ∀ a ∈ S, ¬ low a → 1 + k ≤ cost a)
    (packed : (∑ a ∈ A, cost a) ≤ cap) :
    A.card + k * (S.card - (S.filter low).card) ≤ cap := by
  classical
  let L := S.filter low
  let H := S \ L
  have ls : L ⊆ S := Finset.filter_subset _ _
  have ha : H ⊆ A := fun _ h => hS (Finset.mem_sdiff.mp h).1
  have count : H.card = S.card - L.card := Finset.card_sdiff_of_subset ls
  have hd : Disjoint H (A \ H) := Finset.disjoint_sdiff
  have hu : H ∪ (A \ H) = A := Finset.union_sdiff_of_subset ha
  have part : H.card + (A \ H).card = A.card := by
    rw [← Finset.card_union_of_disjoint hd, hu]
  have first : H.card * (1+k) ≤ ∑ a ∈ H, cost a := by
    calc
      _ = ∑ _a ∈ H, (1+k) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ah
        obtain ⟨as,al⟩ := Finset.mem_sdiff.mp ah
        exact heavy a as (fun h => al (Finset.mem_filter.mpr ⟨as,h⟩))
  have rest : (A \ H).card ≤ ∑ a ∈ A \ H, cost a := by
    calc
      _ = ∑ _a ∈ A \ H, (1 : Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a ah => baseline a (Finset.mem_sdiff.mp ah).1
  have bills := Nat.add_le_add first rest
  rw [← Finset.sum_union hd, hu] at bills
  have bounds := bills.trans packed
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm H.card k] at bounds
  change A.card + k * (S.card - L.card) ≤ cap
  rw [← count, ← part]
  omega

/-- With 19 gates, every rejected maximal row costs at least one of the
524288 possible choices. Here S is the subset of ten-vertex rows. -/
theorem tenRowBounds (a s l4 l5 l6 l7 : Nat)
    (allRows : 25237 ≤ a) (ten : 16800 ≤ s)
    (b4 : a + 31 * (s - l4) ≤ 524288)
    (b5 : a + 63 * (s - l5) ≤ 524288)
    (b6 : a + 127 * (s - l6) ≤ 524288)
    (b7 : a + 255 * (s - l7) ≤ 524288) :
    702 ≤ l4 ∧ 8879 ≤ l5 ∧ 12871 ≤ l6 ∧ 14843 ≤ l7 := by
  omega

end PEqualNP.Outside.L_meta_5060.Pressure

namespace PEqualNP.Outside.L_meta_5060.Geometry
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
noncomputable def idle (C : AndCountCircuit 42) (U : Finset V) : Nat :=
  {i : Fin C.size |
    sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)=
    sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)}.ncard
set_option maxHeartbeats 4000000 in
theorem pressure_all (C : AndCountCircuit 42) (comp : C.Computes G) (size : C.size=19) :
  ∃ S : Finset (Finset V), S.card=64 ∧
  (∀ U∈S,U.card=10 ∧ C.eval U=false) ∧ (∀ U∈S,∀ W∈S,U≠W → C.eval (U∪W)=true) ∧
  ∀ t : Nat, 96+(2^(t+1)-1)*(S.card-(S.filter (fun U => idle C U ≤ t)).card) ≤ 524288 := by
  have sideEq {n k} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k) (v : Fin k → Bool) :
      sideTrue U B F i v = decide ((∃ u ∈ B, u ∈ U) ∨ ∃ j ∈ F, j < i ∧ v j = true) := rfl

  have outEq {n} (C : AndCountCircuit n) (U : Finset (Fin n)) :
      C.eval U = decide ((∃ u ∈ C.outVars, u ∈ U) ∨ ∃ j ∈ C.outGates, C.gateVal U j = true) := rfl

  have fuelEq {n} (C : AndCountCircuit n) (U : Finset (Fin n)) (a : Nat) (i : Fin C.size) :
      C.gateValFuel U (a+1) i =
        (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U a) &&
         sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U a)) := rfl

  let wing {n} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) (b : Bool) :=
    sideTrue U (if b then C.rightVars i else C.leftVars i)
      (if b then C.rightGates i else C.leftGates i) i (C.gateVal U)

  have stable {n} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
      (a b : Nat) (ha : i.val < a) (hb : i.val < b) :
      C.gateValFuel U a i = C.gateValFuel U b i := by
    induction a generalizing i b with
    | zero => omega
    | succ a ih =>
      cases b with
      | zero => omega
      | succ b =>
        have eq (B : Finset (Fin n)) (F : Finset (Fin C.size)) :
            sideTrue U B F i (C.gateValFuel U a) = sideTrue U B F i (C.gateValFuel U b) := by
          rw [sideEq,sideEq]
          congr 1
          apply propext
          constructor <;> rintro (raw | ⟨j,hj,lt,val⟩)
          · exact Or.inl raw
          · have h := ih j b (by change j.val < i.val at lt; omega) (by change j.val < i.val at lt; omega)
            exact Or.inr ⟨j,hj,lt,h ▸ val⟩
          · exact Or.inl raw
          · have h := ih j b (by change j.val < i.val at lt; omega) (by change j.val < i.val at lt; omega)
            exact Or.inr ⟨j,hj,lt,h.symm ▸ val⟩
        rw [fuelEq,fuelEq,eq,eq]

  have value {n} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
      C.gateVal U i = (wing C U i false && wing C U i true) :=
    stable C U i C.size (C.size+1) i.isLt (by omega)

  have unionChoice {n} (C : AndCountCircuit n) (U V : Finset (Fin n)) (q : Fin C.size → Bool)
      (goodU : ∀ i, wing C U i (q i) = C.gateVal U i)
      (goodV : ∀ i, wing C V i (q i) = C.gateVal V i) :
      C.eval (U ∪ V) = true → C.eval U = true ∨ C.eval V = true := by
    have gates (d : Nat) : ∀ i : Fin C.size, C.gateValFuel (U ∪ V) d i = true →
        C.gateVal U i = true ∨ C.gateVal V i = true := by
      induction d with
      | zero => intro i h; cases h
      | succ d ih =>
        intro i h
        have both := Bool.and_eq_true_iff.mp h
        have pick : sideTrue (U ∪ V) (if q i then C.rightVars i else C.leftVars i)
            (if q i then C.rightGates i else C.leftGates i) i (C.gateValFuel (U ∪ V) d) = true := by
          cases q i
          · exact both.1
          · exact both.2
        rw [← goodU i, ← goodV i]
        simp only [wing,sideEq,decide_eq_true_eq] at pick ⊢
        rcases pick with ⟨v,hv,hmem⟩ | ⟨j,hj,hlt,on⟩
        · rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl (Or.inl ⟨v,hv,h⟩)
          · exact Or.inr (Or.inl ⟨v,hv,h⟩)
        · rcases ih j on with h | h
          · exact Or.inl (Or.inr ⟨j,hj,hlt,h⟩)
          · exact Or.inr (Or.inr ⟨j,hj,hlt,h⟩)
    simp only [outEq,decide_eq_true_eq]
    rintro (⟨v,hv,vhit⟩|⟨i,hi,hit⟩)
    · rcases Finset.mem_union.mp vhit with h | h
      · exact Or.inl (Or.inl ⟨v,hv,h⟩)
      · exact Or.inr (Or.inl ⟨v,hv,h⟩)
    · rcases gates C.size i hit with h | h
      · exact Or.inl (Or.inr ⟨i,hi,h⟩)
      · exact Or.inr (Or.inr ⟨i,hi,h⟩)

  let free {n} (C : AndCountCircuit n) (U : Finset (Fin n)) : Finset (Fin C.size) :=
    Finset.univ.filter fun i => wing C U i false = wing C U i true

  let encode {n} (C : AndCountCircuit n) (U : Finset (Fin n)) (s : Finset (Fin C.size)) :
      Fin C.size → Bool := fun i => if i ∈ free C U then decide (i ∈ s) else wing C U i false

  have good {n} (C : AndCountCircuit n) (U : Finset (Fin n)) (s : Finset (Fin C.size))
      (i : Fin C.size) : wing C U i (encode C U s i) = C.gateVal U i := by
    rw [value]
    simp only [encode,free,Finset.mem_filter,Finset.mem_univ,true_and]
    cases h : wing C U i false <;> cases h' : wing C U i true <;> by_cases hs : i ∈ s <;> simp [h,h',hs]

  have packing {n} (C : AndCountCircuit n) (F : Finset (Finset (Fin n)))
      (neg : ∀ U ∈ F, C.eval U = false)
      (pos : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → C.eval (U ∪ V) = true) :
      (∑ U ∈ F, 2 ^ (free C U).card) ≤ 2 ^ C.size := by
    classical
    let cubes := fun U => (free C U).powerset.image (encode C U)
    have card (U : Finset (Fin n)) : (cubes U).card = 2^(free C U).card := by
      unfold cubes
      rw [Finset.card_image_iff.mpr ?_, Finset.card_powerset]
      intro s hs t ht eq
      have ssub := Finset.mem_powerset.mp hs
      have tsub := Finset.mem_powerset.mp ht
      ext i
      by_cases hi : i ∈ free C U
      · have he := congrFun eq i
        simpa only [encode,ite_eq_left hi,decide_eq_decide] using he
      · exact iff_of_false (fun h => hi (ssub h)) (fun h => hi (tsub h))
    have dis : (F : Set (Finset (Fin n))).PairwiseDisjoint cubes := by
      intro U hu V hv ne
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hq
      obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hq'
      have both := unionChoice C U V q (hs ▸ good C U s) (ht ▸ good C V t) (pos U hu V hv ne)
      simp only [neg U hu,neg V hv, Bool.false_eq_true,or_self] at both
    calc
      _ = ∑ U ∈ F, (cubes U).card := by simp_rw [card]
      _ = (F.biUnion cubes).card := (Finset.card_biUnion dis).symm
      _ ≤ Fintype.card (Fin C.size → Bool) := Finset.card_le_univ _
      _ = _ := by simp


  classical
  obtain ⟨A,S,ac,sc,sub,shape,closed⟩ := allFamilies
  have neg (U : Finset V) (hu : U∈A) : C.eval U=false := by
    cases e : C.eval U with
    | false => rfl
    | true => exact (max_reject _ (closed U hu) ((comp U).mp e)).elim
  have pos (U : Finset V) (hu : U∈A) (W : Finset V) (hw : W∈A) (ne : U≠W) :
      C.eval (U∪W)=true := (comp _).mpr (max_union U W (closed U hu) (closed W hw) ne)
  have cap := packing C A neg pos
  rw [size] at cap
  have idleEq (U : Finset V) : idle C U=(free C U).card := by
    have eq : {i : Fin C.size | wing C U i false = wing C U i true} = (free C U : Set (Fin C.size)) := by
      ext i
      simp only [free,Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    change {i : Fin C.size | wing C U i false = wing C U i true}.ncard = _
    rw [eq,Set.ncard_coe_finset]
  refine ⟨S,sc,fun U h => ⟨shape U h,neg U (sub h)⟩,fun U h W hw => pos U (sub h) W (sub hw),?_⟩
  intro t
  have h := PEqualNP.Outside.L_meta_5060.Pressure.surcharge A S sub
    (fun U => 2^(free C U).card) (fun U => idle C U ≤ t) (2^(t+1)-1) 524288
    (fun _ _ => Nat.one_le_pow _ _ (by decide)) (by
      intro U _ high
      have gt : t+1 ≤ (free C U).card := by rw [idleEq] at high; omega
      have q := Nat.pow_le_pow_right (by decide : 0<2) gt
      omega) cap
  simpa only [ac] using h
end PEqualNP.Outside.L_meta_5060.Geometry
