import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_7870.ColdIncrement
abbrev Pin := Fin 27
abbrev Flag := Fin 52
def positive : Array Nat := #[67117057, 67125250, 67141636, 67174408, 67239952, 67371040, 67633216, 68157568, 69206272, 71303680, 75498496, 83888128, 100667392, 67117058, 67125252, 67141640, 67174416, 67239968, 67371072, 67633280, 68157696, 69206528, 71304192, 75499520, 83890176, 100663297, 67117064, 67125264, 67141664, 67174464, 67240064, 67371264, 67633664, 68158464, 69208064, 71307264, 75497473, 83886082, 100663300, 67117568, 67126272, 67143680, 67178496, 67239937, 67371010, 67633156, 68157448, 69206032, 71303200, 75497536, 83886208, 100663552]
def negative : Array Nat := #[109183498, 84165129, 68256259, 73924619, 84157460, 101221394, 69403654, 80740374, 101206056, 68233252, 71698444, 94371884, 68202576, 69357640, 76288024, 121634904, 69288097, 71598225, 85458993, 109060272, 71467330, 76087586, 103809122, 83911008, 75825796, 85066308, 73408708, 100713152, 84542728, 103023752, 79708552, 67216768, 101976592, 71837968, 92308240, 67324672, 69743648, 76567072, 117507616, 67540480, 72370241, 86017089, 100805696, 67963905, 77631618, 104925314, 67401856, 68818946, 88146181, 75641092, 67686657, 70520837]
def compat : Array Nat := #[42082304, 17063936, 34127872, 1155072, 2310144, 4620288, 9240576, 18481152, 36962304, 6823936, 13647872, 27295744, 54591488, 523, 1046, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357, 0]
def on (a : Array Nat) (k : Flag) (i : Pin) : Prop := a[k.val]!.testBit i.val=true
instance (a : Array Nat) (k : Flag) (i : Pin) : Decidable (on a k i) := by unfold on; infer_instance
def rel (i j : Pin) : Prop := compat[i.val]!.testBit j.val=true
instance (i j : Pin) : Decidable (rel i j) := by unfold rel; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem table : ∀ i j : Pin, rel i j ↔ ∀ m : Flag, ¬(on negative m i ∧ on negative m j) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem common : ∀ a b : Pin, a ≠ b → ((Finset.univ : Finset Pin).filter fun c => rel a c ∧ rel b c).card ≤ 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem degree : ∀ a b : Pin, rel a b →
  ((Finset.univ : Finset Flag).filter fun e => on positive e a).card ≤ 4 ∧
  ((Finset.univ : Finset Flag).filter fun e => on positive e b).card ≤ 4 := by decide +kernel

theorem increment (F : Finset Flag) (A B : Finset Pin)
    (fresh : ∀ e∈F, ∃ a∈A, ∃ b∈B, on positive e a ∧ on positive e b)
    (cold : ∀ m : Flag, ∀ a∈A, ∀ b∈B, ¬(on negative m a ∧ on negative m b)) : F.card ≤ 4 := by
  classical
  by_cases empty : F = ∅
  · simp [empty]
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨a,ha,b,hb,_,_⟩ := fresh e he
  have complete : ∀ i∈A, ∀ j∈B, rel i j := fun i hi j hj => (table i j).mpr (fun m => cold m i hi j hj)
  obtain ⟨da,db⟩ := degree a b (complete a ha b hb)
  by_cases alt : ∃ c∈A, c ≠ a
  · obtain ⟨c,hc,ca⟩ := alt
    have allB : B ⊆ (Finset.univ.filter fun k : Pin => rel c k ∧ rel a k) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,complete c hc k hk,complete a ha k hk⟩
    have capB : B.card ≤ 1 := (Finset.card_le_card allB).trans (common c a ca)
    apply le_trans (Finset.card_le_card (t := (Finset.univ : Finset Flag).filter (fun k => on positive k b)) ?_) db
    intro j hj
    obtain ⟨i,hi,k,hk,_,v⟩ := fresh j hj
    have eq : k = b := (Finset.card_le_one.mp capB) _ hk _ hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ v⟩
  · apply le_trans (Finset.card_le_card (t := (Finset.univ : Finset Flag).filter (fun k => on positive k a)) ?_) da
    intro j hj
    obtain ⟨i,hi,k,hk,v,_⟩ := fresh j hj
    have eq : i = a := by by_contra h; exact alt ⟨i,hi,h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ v⟩
end PEqualNP.Outside.L_meta_7870.ColdIncrement
