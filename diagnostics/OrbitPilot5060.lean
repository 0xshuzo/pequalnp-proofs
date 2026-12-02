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
abbrev J := Fin 21
def rot (s : J) (v : V) : V := Fin.ofNat 42
  (if v.val<21 then (v.val+s.val)%21 else 21+(v.val-21+s.val)%21)
theorem rot_inv : ∀ (s : J) (v : V), rot (-s) (rot s v)=v ∧ rot s (rot (-s) v)=v := by decide +kernel
def moving (s : J) : V ≃ V :=
  ⟨rot s,rot (-s),fun v => (rot_inv s v).1,fun v => (rot_inv s v).2⟩
theorem adj_rot : ∀ (s : J) (v w : V), G.Adj (rot s v) (rot s w) ↔ G.Adj v w := by decide +kernel
def at21 (v : V) : J := Fin.ofNat 21 v.val
theorem coord : ∀ (s : J) (v : V), (rot (-s) v).val =
    if v.val < 21 then (at21 v-s).val else 21+(at21 v-s).val := by decide +kernel
theorem on_shore : ∀ v : V, (at21 v).val = if v.val < 21 then v.val else v.val-21 := by decide +kernel
def roll (m : Nat) (s : J) := ((2^21*m+m) >>> (21-s.val)) % 2^21
theorem rollBit (m : Nat) (hm : m < 2^21) (s p : J) :
    (roll m s).testBit p.val = m.testBit (p-s).val := by
  have eq : ∀ p s : J, (p-s).val = if 21-s.val+p.val < 21 then 21-s.val+p.val else 21-s.val+p.val-21 := by decide
  simp only [roll,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add m hm,
    show decide (p.val<21)=true from decide_eq_true p.isLt,Bool.true_and]
  rw [eq]; split <;> rfl
def push (m : Nat) (s : J) := 2^21*roll (m >>> 21) s + roll (m % 2^21) s
lemma roll_low (m : Nat) (s : J) : roll m s < 2^21 := Nat.mod_lt _ (by decide)
lemma push_low (m : Nat) (s : J) : push m s < 2^42 := by
  have a := roll_low (m % 2^21) s
  have b := roll_low (m >>> 21) s
  unfold push
  omega
theorem push_test (m : Nat) (hm : m < 2^42) (s : J) (v : V) :
    (push m s).testBit v.val=m.testBit (rot (-s) v).val := by
  have a : m % 2^21 < 2^21 := Nat.mod_lt _ (by decide)
  have b : m >>> 21 < 2^21 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [push,Nat.testBit_two_pow_mul_add _ (roll_low _ _),coord]
  by_cases side : v.val < 21
  · have loc : (at21 v).val=v.val := by rw [on_shore,if_pos side]
    rw [if_pos side,if_pos side,←loc,rollBit _ a,Nat.testBit_mod_two_pow]
    simp [(at21 v-s).isLt]
  · have loc : (at21 v).val=v.val-21 := by rw [on_shore,if_neg side]
    rw [if_neg side,if_neg side,←loc,rollBit _ b,Nat.testBit_shiftRight]
theorem row_push (m : Nat) (hm : m < 2^42) (s : J) :
    row (push m s) = (row m).image (moving s) := by
  ext v
  rw [row_mem,push_test m hm]
  constructor
  · intro flag
    exact Finset.mem_image.mpr ⟨rot (-s) v,(row_mem ..).mpr flag,(rot_inv s v).2⟩
  · rintro found
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp found
    change m.testBit (rot (-s) (rot s w)).val=true
    rw [(rot_inv s w).1]
    exact (row_mem ..).mp hw

theorem push_closed (m : Nat) (hm : m < 2^42) (s : J)
    (closed : ∀ v, v∈row m ↔ ¬∃ w∈row m,G.Adj v w) (v : V) :
    v∈row (push m s) ↔ ¬∃ w∈row (push m s),G.Adj v w := by
  have mem (z : V) : z∈row (push m s) ↔ rot (-s) z ∈ row m := by rw [row_mem,push_test m hm,row_mem]
  rw [mem,closed,not_congr]
  constructor
  · rintro ⟨w,hw,e⟩
    refine ⟨rot s w,(mem _).mpr (by rwa [(rot_inv s w).1]),?_⟩
    simpa only [(rot_inv s v).2] using (adj_rot s _ _).mpr e
  · rintro ⟨w,hw,e⟩
    exact ⟨rot (-s) w,(mem _).mp hw,(adj_rot (-s) _ _).mpr e⟩

theorem orbitRegion {k : Nat} (get : Nat → Nat) (S : Nat → Prop)
    (data : ∀ i : Fin k, get i.val<2^42 ∧ S (row (get i.val)).card ∧
        ∀ v, v∈row (get i.val) ↔ ¬∃ w∈row (get i.val),G.Adj v w)
    (step : ∀ i, i+1<k → get i<get (i+1)) :
    ∃ F : Finset (Finset V), F.card=k ∧ ∀ U∈F, S U.card ∧
      ∀ v, v∈U ↔ ¬∃ w∈U,G.Adj v w := by
  classical
  let f (i : Fin k) := row (get i.val)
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
def seedPart0 : Array Nat := #[56639040,60866048,65027584,106970248,115358848]
def seedBlocks : Array (Array Nat) := #[seedPart0]
def seed (i : Nat) := (seedBlocks[i/32]?.getD #[])[i%32]?.getD 0
def codePart0 : Array Nat := #[0,32,64,96,1,128,33,65,97,2,129,34,66,98,3,130,35,67,99,4,131,36,68,100,5,132,37,69,101,6,133,38]
def codePart1 : Array Nat := #[70,102,7,134,39,71,103,8,135,40]
def codeBlocks : Array (Array Nat) := #[codePart0,codePart1]
def code (i : Nat) := (codeBlocks[i/32]?.getD #[])[i%32]?.getD 0
def angle (i : Nat) : J := Fin.ofNat 21 (code i%32)
def get (i : Nat) := push (seed (code i/32)) (angle i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seedOKBlock0 : ValidOn (fun i => check (seed i)) 0 5 := scanned _ 0 5 (by decide +kernel)
theorem seedOK : ValidOn (fun i => check (seed i)) 0 5 := seedOKBlock0
def good (i : Nat) := decide (code i/32 < 5) && decide (i=0 ∨ get (i-1)<get i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem orderOKBlock0 : ValidOn (good) 0 42 := scanned _ 0 42 (by decide +kernel)
theorem orderOK : ValidOn (good) 0 42 := orderOKBlock0

theorem region : ∃ F : Finset (Finset V), F.card=42 ∧ ∀ U∈F, (fun c : Nat => c=10) U.card ∧
      ∀ v,v∈U ↔ ¬∃ w∈U,G.Adj v w := by
  apply orbitRegion get (fun c => c=10)
  · intro i
    have order := orderOK i.val (Nat.zero_le _) i.isLt
    have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp order).1
    have seedData := check_ok _ (seedOK _ (Nat.zero_le _) valid)
    refine ⟨push_low _ _,?_,push_closed _ seedData.1 _ seedData.2.2⟩
    change (fun c : Nat => c=10) (row (push _ _)).card
    rw [row_push _ seedData.1,Finset.card_image_of_injective _ (moving _).injective]
    exact seedData.2.1
  · intro i hi
    have next := orderOK (i+1) (Nat.zero_le _) hi
    have comp := of_decide_eq_true (Bool.and_eq_true_iff.mp next).2
    simpa using comp
end Ten

namespace Other
def seedPart0 : Array Nat := #[2097151,4112364,8142792,12238752]
def seedBlocks : Array (Array Nat) := #[seedPart0]
def seed (i : Nat) := (seedBlocks[i/32]?.getD #[])[i%32]?.getD 0
def codePart0 : Array Nat := #[0,32,33,64,34,96,65,35,97,66,36,98,67,37,99,68,38,100,69,39,101]
def codeBlocks : Array (Array Nat) := #[codePart0]
def code (i : Nat) := (codeBlocks[i/32]?.getD #[])[i%32]?.getD 0
def angle (i : Nat) : J := Fin.ofNat 21 (code i%32)
def get (i : Nat) := push (seed (code i/32)) (angle i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seedOKBlock0 : ValidOn (fun i => checkOther (seed i)) 0 4 := scanned _ 0 4 (by decide +kernel)
theorem seedOK : ValidOn (fun i => checkOther (seed i)) 0 4 := seedOKBlock0
def good (i : Nat) := decide (code i/32 < 4) && decide (i=0 ∨ get (i-1)<get i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem orderOKBlock0 : ValidOn (good) 0 21 := scanned _ 0 21 (by decide +kernel)
theorem orderOK : ValidOn (good) 0 21 := orderOKBlock0

theorem region : ∃ F : Finset (Finset V), F.card=21 ∧ ∀ U∈F, (fun c : Nat => c≠10) U.card ∧
      ∀ v,v∈U ↔ ¬∃ w∈U,G.Adj v w := by
  apply orbitRegion get (fun c => c≠10)
  · intro i
    have order := orderOK i.val (Nat.zero_le _) i.isLt
    have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp order).1
    have seedData := checkOther_ok _ (seedOK _ (Nat.zero_le _) valid)
    refine ⟨push_low _ _,?_,push_closed _ seedData.1 _ seedData.2.2⟩
    change (fun c : Nat => c≠10) (row (push _ _)).card
    rw [row_push _ seedData.1,Finset.card_image_of_injective _ (moving _).injective]
    exact seedData.2.1
  · intro i hi
    have next := orderOK (i+1) (Nat.zero_le _) hi
    have comp := of_decide_eq_true (Bool.and_eq_true_iff.mp next).2
    simpa using comp
end Other
theorem allFamilies : ∃ A S : Finset (Finset V), A.card=63 ∧ S.card=42 ∧ S⊆A ∧ (∀ U∈S,U.card=10) ∧ (∀ U∈A,∀ v,v∈U ↔ ¬∃ w∈U,G.Adj v w) := by
  classical
  obtain ⟨S,sc,sp⟩ := Ten.region
  obtain ⟨T,tc,tp⟩ := Other.region
  have dis : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro U us ut
    exact (tp U ut).1 (sp U us).1
  refine ⟨S∪T,S,?_,sc,Finset.subset_union_left,fun U h => (sp U h).1,?_⟩
  · rw [Finset.card_union_of_disjoint dis,sc,tc]
  · intro U h
    exact (Finset.mem_union.mp h).elim (fun hs => (sp U hs).2) (fun ht => (tp U ht).2)
end PEqualNP.Outside.L_meta_5060.Geometry
