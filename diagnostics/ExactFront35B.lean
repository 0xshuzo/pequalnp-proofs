import PEqualNP.Outside.L_meta_9825
namespace PEqualNP.Outside.L_meta_9822.FirstDeck
open PEqualNP.Outside.L_meta_9825.Engine
set_option maxRecDepth 16000
def goal : Sig := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0ffffffffffffffffffffffffffffffffffffffffffffffffffffeaeaffffc0c0fffffffffffffffffffffffffffafff0ffffffffffffffffffffffffffeaffc0fffffffffffefcfcfffffffffffaf0f0ffeeeeeeffeeccccffeaeaeaffeac0c0
def raw (i : Nat) := inputs.getD i zero
def withGate (d a b : Nat) := bin d (raw a) (raw b) :: inputs
theorem gp : proper goal := proper_of _ (by decide +kernel)
theorem dp : proper (graphGoal 767) := proper_of _ (by decide +kernel)
def chart0 := ([128, 97, 98, 131, 84, 133, 150, 151] : List Nat).map swapRows ++ fixRows 1 0
def chart3 := ([16, 82, 131, 100] : List Nat).map swapRows ++ fixRows 8 0


theorem liveSlice {u : Bool} {roots other : List Sig} {T G : Sig} (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) {k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ roots) (subS : singles ⊆ S) : L + singles.card ≤ k := by
  classical
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def firstW (d a b : Nat) := bin d (raw a) (raw b)
def pairW (v d a b : Nat) := [raw v,firstW d a b]
def test (v d a b : Nat) (ms : List Move) (p n : Row) :=
  checkLift ms goal (withGate d a b) (varsX 767) (graphGoal 767) [(raw v,p,n)] &&
  (pairW v d a b).all (fun w => movedWord ms w == zero || movedWord ms w == one) &&
  ((pairW v d a b).toFinset.card == 2)

theorem up {v d a b : Nat} (ms : List Move) (p n : Row) (check : test v d a b ms p n = true)
    {k S} (run : Live true goal k S) (sub : ∀ w ∈ S, w ∈ withGate d a b)
    (fresh : firstW d a b ∈ S) : 16 ≤ k := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨cl,constant⟩,sz⟩ := check
  simp only [checkLift,Bool.and_eq_true] at cl
  obtain ⟨eq,cover⟩ := map_correct (u:=true) cl.1.1
  have rwit : raw v ∈ S := by
    obtain ⟨i,j,unequal,one⟩ := essential_ok cl.1.2 (raw v) (by simp)
    exact raw_required run _ _ sub i j unequal one
  have included : (pairW v d a b).toFinset ⊆ S := by
    intro w hw
    simp only [pairW,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact rwit
    · exact fresh
  have hc (w : Sig) (hw : w ∈ (pairW v d a b).toFinset) :
      Constant (observe (rename (movedRow ms) w)) := by
    have fee := List.all_eq_true.mp constant w (List.mem_toFinset.mp hw)
    simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at fee
    rcases fee with e | e
    · rw [e]
      exact ⟨false,funext bit_zero⟩
    · rw [e]
      exact ⟨true,funext bit_one⟩
  have lb := liveSlice dp (movedRow ms) eq cover _ hc 14 h767_14 run sub included
  omega
theorem endpoint0_1_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 1) (fresh : firstW 0 0 1 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_1_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 1) (fresh : firstW 2 0 1 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 18 19 (by decide +kernel) run sub fresh
theorem endpoint0_2_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 2) (fresh : firstW 0 0 2 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_2_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 2) (fresh : firstW 2 0 2 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 20 21 (by decide +kernel) run sub fresh
theorem endpoint0_3_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 3) (fresh : firstW 0 0 3 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_3_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 3) (fresh : firstW 2 0 3 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 40 41 (by decide +kernel) run sub fresh
theorem endpoint0_3_3 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 3 0 3) (fresh : firstW 3 0 3 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 257 265 (by decide +kernel) run sub fresh
theorem endpoint0_4_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 4) (fresh : firstW 0 0 4 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 32 33 (by decide +kernel) run sub fresh
theorem endpoint0_4_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 4) (fresh : firstW 2 0 4 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_5_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 5) (fresh : firstW 0 0 5 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_5_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 5) (fresh : firstW 2 0 5 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 32 33 (by decide +kernel) run sub fresh
theorem endpoint0_6_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 6) (fresh : firstW 0 0 6 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_6_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 6) (fresh : firstW 2 0 6 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 80 81 (by decide +kernel) run sub fresh
theorem endpoint0_7_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 7) (fresh : firstW 0 0 7 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_7_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 7) (fresh : firstW 2 0 7 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 144 145 (by decide +kernel) run sub fresh
theorem endpoint0_8_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 8) (fresh : firstW 0 0 8 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_8_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 8) (fresh : firstW 2 0 8 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 272 273 (by decide +kernel) run sub fresh
theorem endpoint0_9_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 0 9) (fresh : firstW 0 0 9 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 16 17 (by decide +kernel) run sub fresh
theorem endpoint0_9_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 0 9) (fresh : firstW 2 0 9 ∈ S) : 16 ≤ k :=
  up (v:=0) chart0 544 545 (by decide +kernel) run sub fresh
theorem endpoint1_3_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 1 3) (fresh : firstW 0 1 3 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint1_3_3 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 3 1 3) (fresh : firstW 3 1 3 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 18 26 (by decide +kernel) run sub fresh
theorem endpoint2_3_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 2 3) (fresh : firstW 0 2 3 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint2_3_3 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 3 2 3) (fresh : firstW 3 2 3 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 20 28 (by decide +kernel) run sub fresh
theorem endpoint3_4_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 3 4) (fresh : firstW 0 3 4 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 256 264 (by decide +kernel) run sub fresh
theorem endpoint3_4_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 3 4) (fresh : firstW 2 3 4 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint3_5_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 3 5) (fresh : firstW 0 3 5 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint3_5_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 3 5) (fresh : firstW 2 3 5 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 48 56 (by decide +kernel) run sub fresh
theorem endpoint3_6_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 3 6) (fresh : firstW 0 3 6 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint3_6_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 3 6) (fresh : firstW 2 3 6 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 80 88 (by decide +kernel) run sub fresh
theorem endpoint3_7_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 3 7) (fresh : firstW 0 3 7 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint3_7_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 3 7) (fresh : firstW 2 3 7 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 144 152 (by decide +kernel) run sub fresh
theorem endpoint3_8_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 3 8) (fresh : firstW 0 3 8 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint3_8_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 3 8) (fresh : firstW 2 3 8 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 256 264 (by decide +kernel) run sub fresh
theorem endpoint3_9_0 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 0 3 9) (fresh : firstW 0 3 9 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 16 24 (by decide +kernel) run sub fresh
theorem endpoint3_9_2 {k S} (run : Live true goal k S)
    (sub : ∀ w ∈ S, w ∈ withGate 2 3 9) (fresh : firstW 2 3 9 ∈ S) : 16 ≤ k :=
  up (v:=3) chart3 768 776 (by decide +kernel) run sub fresh
end PEqualNP.Outside.L_meta_9822.FirstDeck
