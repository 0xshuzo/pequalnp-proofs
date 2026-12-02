import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.FormulaPrice
inductive Tree (α : Type)
  | leaf (a : α)
  | both (a b : Tree α)
  | either (a b : Tree α)
def Tree.value {α} : Tree α → (α→Bool) → Bool
  | .leaf i,x=>x i
  | .both a b,x=>a.value x && b.value x
  | .either a b,x=>a.value x || b.value x
def Tree.leaves {α} : Tree α→ℕ
  | .leaf _=>1
  | .both a b | .either a b=>a.leaves+b.leaves

namespace Linear
def score {p n : ℕ} (w : Fin p→Fin n→ℤ) (R : Finset (Fin p)) (C : Finset (Fin n)) :=
  ∑ b∈C,∑ a∈R,w a b
def ceiling {p n : ℕ} (w : Fin p→Fin n→ℤ) (R : Finset (Fin p)) (C : Finset (Fin n)) :=
  ∑ b∈C,max 0 (∑ a∈R,w a b)
theorem dominated {p n : ℕ} (w : Fin p→Fin n→ℤ) (R : Finset (Fin p)) (C T : Finset (Fin n)) (sub : C⊆T) :
    score w R C≤ceiling w R T := by
  apply le_trans (Finset.sum_le_sum (s:=C) (fun b _=>le_max_right 0 (∑ a∈R,w a b)))
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun b _ _=>le_max_left _ _)
theorem linearTree {p n : ℕ} {α : Type} (w : Fin p→Fin n→ℤ) (K : ℤ) (P : Fin p→α→Bool) (N : Fin n→α→Bool)
    (raw : ∀ i R C,(∀ a∈R,P a i=true) → (∀ b∈C,N b i=false) → score w R C≤K)
    (F : Tree α) (R : Finset (Fin p)) (C : Finset (Fin n))
    (yes : ∀ a∈R,F.value (P a)=true) (no : ∀ b∈C,F.value (N b)=false) :
    score w R C≤K*(F.leaves:ℤ) := by
  classical
  induction F generalizing R C with
  | leaf i => simpa [Tree.leaves] using raw i R C yes no
  | either u v ih jh =>
    let A:=R.filter (fun a=>u.value (P a)=true)
    let B:=R\A
    have d : Disjoint A B := Finset.disjoint_sdiff
    have all : A∪B=R := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have h1:=ih A C (fun a ha=>(Finset.mem_filter.mp ha).2) (fun b hb=>(Bool.or_eq_false_iff.mp (no b hb)).1)
    have h2:=jh B C (fun a ha=>by
      have hb:=Finset.mem_sdiff.mp ha
      have l:=Bool.or_eq_true_iff.mp (yes a hb.1)
      exact l.resolve_left (fun q=>hb.2 (Finset.mem_filter.mpr ⟨hb.1,q⟩)))
      (fun b hb=>(Bool.or_eq_false_iff.mp (no b hb)).2)
    rw [←all]
    simpa only [score,Finset.sum_union d,Finset.sum_add_distrib,Tree.leaves,Nat.cast_add,mul_add] using add_le_add h1 h2
  | both u v ih jh =>
    let A:=C.filter (fun b=>u.value (N b)=false)
    let B:=C\A
    have d : Disjoint A B := Finset.disjoint_sdiff
    have all : A∪B=C := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have h1:=ih R A (fun a ha=>(Bool.and_eq_true_iff.mp (yes a ha)).1) (fun b hb=>(Finset.mem_filter.mp hb).2)
    have h2:=jh R B (fun a ha=>(Bool.and_eq_true_iff.mp (yes a ha)).2) (fun b hb=>by
      obtain ⟨inC,notA⟩:=Finset.mem_sdiff.mp hb
      have left : u.value (N b)=true := by
        cases e:u.value (N b) with
        | true =>rfl
        | false=>exact False.elim (notA (Finset.mem_filter.mpr ⟨inC,e⟩))
      have nx:=no b inC
      simpa only [Tree.value,left,Bool.true_and] using nx)
    rw [←all]
    simpa only [score,Finset.sum_union d,Tree.leaves,Nat.cast_add,mul_add] using add_le_add h1 h2

theorem fromCert {p n : ℕ} {α : Type} (w : Fin p→Fin n→ℤ) (K : ℤ) (P : Fin p→α→Bool) (N : Fin n→α→Bool)
    (cert : ∀ i, ∀ R∈(Finset.univ.filter (fun a=>P a i=true)).powerset,
       ceiling w R (Finset.univ.filter (fun b=>N b i=false))≤K)
    (F : Tree α) (yes : ∀ a,F.value (P a)=true) (no : ∀ b,F.value (N b)=false) :
    score w Finset.univ Finset.univ ≤ K*(F.leaves:ℤ) := by
  refine linearTree w K P N ?_ F Finset.univ Finset.univ (fun a _=>yes a) (fun b _=>no b)
  intro i R C rp cn
  exact le_trans (dominated w R C _ (fun b hb=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,cn b hb⟩))
    (cert i R (Finset.mem_powerset.mpr (fun a ha=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,rp a ha⟩)))
end Linear
abbrev Pin := Fin 10
def graph (x : Pin→Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) ||
  (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) ||
  (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
def inputBit (s : ℕ) (i : Pin) := s.testBit i.val
def addNot (r : Pin) (x : Pin→Bool) : Option Pin→Bool
  | none => !(x r)
  | some i => x i
namespace At0
def pos : Fin 22→ℕ := ![6, 12, 24, 66, 132, 160, 264, 288, 320, 528, 576, 640, 7, 13, 17, 33, 67, 133, 265, 321, 577, 641]
def neg : Fin 19→ℕ := ![50, 104, 116, 138, 200, 208, 276, 402, 548, 554, 770, 772, 69, 139, 201, 387, 523, 771, 773]
def wt : Fin 22→Fin 19→ℤ := ![![24999, 0, 25000, 0, -25001, -1, -1, 24999, 0, 0, -1, 25000, -1, 0, -1, 0, -1, 0, 0], ![-1, 0, 50000, -1, 25000, -25000, -1, -25001, 24999, 25000, 0, 0, 0, 0, 24999, -25000, 24999, 0, 24999], ![-1, -1, 50000, 0, 25000, 24999, 0, 25000, -25000, 50000, -1, -1, -1, 0, 24999, -25000, 0, -1, -25001], ![24999, 0, 49999, 0, 25000, 0, 0, 25000, 0, 24999, -1, -25001, -1, 0, 0, 24999, 0, -1, -25000], ![-25000, -1, 50000, 0, 25000, 24999, 0, 24999, 0, -25001, -1, 24999, 0, 0, 24999, 0, -25000, 0, 25000], ![24999, 0, 49999, 0, 24999, 0, -1, 49999, 0, 25000, -1, -25000, 0, 0, 25000, -1, -1, 0, -50000], ![0, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![24999, 0, 50000, 0, -25000, 0, 0, 50000, 0, 25000, 0, 24999, -1, 0, -50000, 0, -1, -1, 24999], ![-25000, -1, 50000, -1, 24999, -1, 24999, 0, -1, -25001, 0, 25000, 0, 0, -1, 24999, 0, -1, 0], ![-1, 0, 50000, 0, -25001, 0, 24999, 25000, 24999, 50000, 0, 0, -1, -1, -50000, -1, 0, 0, 25000], ![-1, -1, 49999, -1, 25000, 0, -25000, -25001, -1, 25000, -1, 25000, 0, -1, 0, -1, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0], ![0, -1, -25001, -1, 0, 0, 0, 0, -1, 0, 0, 0, 50000, -1, -25000, 24999, 24999, 0, 24999], ![0, -1, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0], ![-1, 0, 50000, 0, 0, 0, -1, 49999, 0, -50001, -1, -1, 0, 0, 49999, 24999, 0, 0, 25000], ![0, 0, 49999, 0, 0, -1, 0, -50000, 0, 50000, -1, 0, 0, 0, 49999, 0, 0, -1, 49999], ![-1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 24999, 0, 0, 0, -1], ![0, 0, -1, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, -1, -1, 0], ![-1, 0, -50000, -1, -1, 0, -1, 24999, 0, 24999, -1, 0, 0, -1, 49999, 49999, 25000, 0, 25000], ![0, 0, 0, 0, 0, -1, -1, -1, 0, -1, -1, 0, 0, -1, 25000, 0, -25001, 0, 24999], ![-1, 0, 0, -1, -1, -1, -1, 0, -1, -1, 0, -1, 0, -1, 24999, -25000, 24999, -1, 24999], ![0, -1, -50000, 0, 0, 0, -1, 24999, 0, 24999, 0, -1, -1, 0, 49999, 24999, 24999, 0, 49999]]
def P (a : Fin 22) := addNot 0 (inputBit (pos a))
def N (b : Fin 19) := addNot 0 (inputBit (neg b))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite : ∀ i : Option Pin, ∀ R∈(Finset.univ.filter (fun a=>P a i=true)).powerset,
    Linear.ceiling wt R (Finset.univ.filter (fun b=>N b i=false))≤100000 := by decide +kernel
set_option maxHeartbeats 0 in
theorem total : Linear.score wt Finset.univ Finset.univ=1899826 := by decide +kernel
theorem tests : (∀ a,graph (inputBit (pos a))=true) ∧ (∀ b,graph (inputBit (neg b))=false) := by decide +kernel
theorem rawNot (F : Tree (Option Pin)) (spec : ∀ x,F.value (addNot 0 x)=graph x) : 19≤F.leaves := by
  have h:=Linear.fromCert wt 100000 P N finite F (fun a=>(spec _).trans (tests.1 a)) (fun b=>(spec _).trans (tests.2 b))
  rw [total] at h
  omega
end At0
namespace At2
def pos : Fin 20→ℕ := ![17, 24, 33, 66, 160, 264, 288, 320, 528, 576, 640, 6, 12, 21, 37, 132, 292, 324, 532, 580]
def neg : Fin 16→ℕ := ![50, 104, 112, 139, 201, 208, 387, 402, 523, 554, 771, 69, 116, 276, 548, 773]
def wt : Fin 20→Fin 16→ℤ := ![![0, -1, 34577, -1, 26723, 219, 6837, 49999, 0, -34797, 14518, 6565, 0, -1, -1, 8383], ![21024, 3112, 7049, 19185, 27701, 1718, -5330, 29334, -1, 50000, -20640, -6566, 39541, 1332, -13283, -30907], ![0, 219, 29546, 658, 21653, -220, 0, -29547, 4402, 50000, 18693, 3050, 0, 0, 0, 7801], ![0, 0, 0, 41458, 50000, 50000, 6224, 22298, 2951, 27067, 0, 0, 0, 0, 0, -50000], ![14122, 10801, 3112, 18437, 29623, 1939, 0, 49999, 0, 27240, -24128, -3051, 44723, -12029, 0, -32758], ![0, 0, -5717, 37888, 26013, -167, 2291, 46846, 4402, 31695, 23588, 52, -39542, -1333, -5760, 27273], ![5540, 0, 9546, -17908, -19233, -1721, 0, 38860, -1452, 25224, 9935, -3051, 4646, 1107, 9756, 4501], ![-1, 0, 5716, -19982, 29623, 1886, 8173, 23170, -2952, -8411, 0, -53, 0, 0, -3997, 10458], ![5963, -3113, 4814, -19186, -14420, 529, -754, 25939, -1, 36717, 13440, -6566, 11088, 7665, -1, 7319], ![0, 3112, 3112, -21478, 27701, 529, -6225, -3642, -1, 31343, -1, -1, 0, -1, 0, 6224], ![-1, 0, -3113, 40662, 26947, 0, 6978, 25410, 13495, 27240, 31227, 0, -44724, -7441, -1, 28036], ![33814, 0, 0, 658, -50000, 0, 2291, 22856, 13495, 14403, 11601, 0, 0, 0, 0, 100000], ![-19693, 11020, 0, -659, 49999, -220, -2292, -49658, 13056, 26581, -4282, 7845, 39541, 1332, 20374, 30906], ![-1, 0, -29547, 309, -310, 0, -1, 0, 0, -15204, -1, 21768, 44749, 0, 0, 15203], ![-1, -220, -1, 0, -1, 219, 0, -20454, 0, 219, 0, 23284, 0, -1, 20234, 20453], ![-14123, -10802, 0, 219, 50000, 439, 2291, 47050, -13496, -27241, -7100, 3050, 44723, 19468, 0, 32757], ![-5541, 0, -3830, -879, -10391, -220, 0, 11139, -2952, 1324, -4502, -20235, 34674, 10920, 18656, 28036], ![0, 0, 0, -1, 0, -1, -1949, 1948, 0, -24882, 0, 23284, 39541, 18656, -14660, 39541], ![-5964, -1, -1703, -1, -13283, -530, -754, 2820, 0, 13282, -7320, -15204, 30717, 18656, 13282, 23276], ![-1, 0, 0, -1, 0, 0, 0, -25119, 0, -1, 0, 21768, 43775, -18657, 18656, 43775]]
def P (a : Fin 20) := addNot 2 (inputBit (pos a))
def N (b : Fin 16) := addNot 2 (inputBit (neg b))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite : ∀ i : Option Pin, ∀ R∈(Finset.univ.filter (fun a=>P a i=true)).powerset,
    Linear.ceiling wt R (Finset.univ.filter (fun b=>N b i=false))≤103035 := by decide +kernel
set_option maxHeartbeats 0 in
theorem total : Linear.score wt Finset.univ Finset.univ=1892344 := by decide +kernel
theorem tests : (∀ a,graph (inputBit (pos a))=true) ∧ (∀ b,graph (inputBit (neg b))=false) := by decide +kernel
theorem rawNot (F : Tree (Option Pin)) (spec : ∀ x,F.value (addNot 2 x)=graph x) : 19≤F.leaves := by
  have h:=Linear.fromCert wt 103035 P N finite F (fun a=>(spec _).trans (tests.1 a)) (fun b=>(spec _).trans (tests.2 b))
  rw [total] at h
  omega
end At2
namespace At3
def pos : Fin 19→ℕ := ![6, 17, 33, 66, 132, 160, 288, 320, 528, 576, 640, 12, 24, 41, 74, 168, 264, 584, 648]
def neg : Fin 17→ℕ := ![50, 69, 116, 193, 208, 276, 387, 402, 546, 548, 771, 773, 104, 139, 201, 523, 554]
def wt : Fin 19→Fin 17→ℤ := ![![0, 2500, 4500, 0, 0, 47500, 0, 40249, 26499, 0, 4500, 45499, -9751, 0, -44750, 5749, 23000], ![1250, 30749, 1249, 0, 48749, 0, 15250, 48749, 0, 0, 0, 26999, -5001, 10250, 16750, 0, -46250], ![-2501, 0, 1250, 0, 0, 0, 0, -9000, 1250, 8999, 0, 8999, 0, 0, 0, 8999, 10250], ![8999, -2501, 4500, 0, 9999, 0, 0, 8999, 0, 0, 2999, -12000, 999, 0, 8999, 0, 0], ![-1, 0, 50000, 0, 9999, 29500, 0, 45250, -26500, 0, 0, 20499, -8750, 0, 44749, -5750, -29501], ![0, 0, 50000, 0, 20500, -29501, 1250, 48749, 11749, 0, 0, -20500, 8750, 0, 0, 0, 0], ![9000, 0, 49999, 0, -20501, 29499, 1249, 48750, 20499, 0, 0, 20499, 0, 0, -29501, -20501, 20499], ![-9000, 0, 49999, 0, 20500, 26500, 0, 23499, -20500, 0, 4500, 45499, 0, -20500, 29500, -9001, -20500], ![0, -16500, 50000, 0, 0, 26499, -10251, 23499, 0, 11500, 7999, 34250, -4001, -10250, -29501, 0, 46249], ![0, 16499, 50000, -1, 0, -26501, 0, -23500, 20499, 0, 4500, 45499, 3999, 0, 0, 0, 0], ![0, 0, -20500, -1, 0, 0, 10250, 20499, 14749, 0, 0, 20499, 0, 10249, 0, 5750, -1], ![0, 14249, 49999, 0, -10000, 0, 0, -59751, 0, 11500, -4501, 24249, 19250, 0, 44749, 5749, 29500], ![-1, -14250, 49999, 0, 9999, 0, -5001, 40000, 0, -11501, -8000, -37001, 9000, 10249, 29500, 2499, 46249], ![2500, 0, -1251, 0, 0, 0, -1251, -39751, -1251, -9000, 0, 11500, 43500, 0, 29500, 41000, 46249], ![0, 2500, -4501, 0, -10000, 0, 0, 14499, 0, 0, -4501, -33500, 9750, 44000, 80249, 9000, 14499], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 29500, -29500, 29500], ![0, 0, -50000, 0, 0, 0, 5000, 45499, 0, 0, 12499, 37000, 0, 20499, 29500, 29499, 20500], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -29501, 29500, 9000, 20499], ![0, 0, -29501, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29500, 29500, 29499, 29500]]
def P (a : Fin 19) := addNot 3 (inputBit (pos a))
def N (b : Fin 17) := addNot 3 (inputBit (neg b))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite : ∀ i : Option Pin, ∀ R∈(Finset.univ.filter (fun a=>P a i=true)).powerset,
    Linear.ceiling wt R (Finset.univ.filter (fun b=>N b i=false))≤103746 := by decide +kernel
set_option maxHeartbeats 0 in
theorem total : Linear.score wt Finset.univ Finset.univ=1893901 := by decide +kernel
theorem tests : (∀ a,graph (inputBit (pos a))=true) ∧ (∀ b,graph (inputBit (neg b))=false) := by decide +kernel
theorem rawNot (F : Tree (Option Pin)) (spec : ∀ x,F.value (addNot 3 x)=graph x) : 19≤F.leaves := by
  have h:=Linear.fromCert wt 103746 P N finite F (fun a=>(spec _).trans (tests.1 a)) (fun b=>(spec _).trans (tests.2 b))
  rw [total] at h
  omega
end At3
end PEqualNP.Outside.L_meta_9755.FormulaPrice
