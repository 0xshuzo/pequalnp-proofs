import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_25847_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-25847. Original Bellman lower bound over ternary states.
-- Three digits per query denote free, false, or true.
def clauses : List (List ℕ) := [[0, 2, 4], [0, 6, 8], [0, 10, 12], [2, 6, 10], [2, 8, 12], [4, 6, 12], [4, 8, 10]]
def packed : Nat := 0x10410410410410410410420420c10410420c10c40410410410410410410410810830410410830431010410410410410410410420420c10410420c10c40410410410410410410410810830410410830431010420410810420410810420410810420410810420420c10830420c10830410810c40420c10c40441410410410410410410410420420c10410420c10c40420c10830420c10830410810c40420c10c40441410c40431010c40431010420441410c40441411c80410410410410410410410810830410410830431010410410420820410410410820810410410420820410420820c30c10410810c30840410420c40c41410410410410410410410410410420820820820820410810410810c10410410410410810c10410c11010830820830840410410410410420c40c30c40c50410410410410420820810c20c40c30c30840c41410830410420c40820810410c30c30840410440c50431020820c41420820c11040c50c41440c51c72810410410410410410410420420c10410420c10c40410420820c30c10410810c30840410420c40c41410410c30c41040410430441021410410c41c41480410410410410420820810c20c40c30c30840c41410420810c30440810c20430810c30440810c40450420c30841021420c40810c21050c41c40c71452810410410410410c30c30440c41c41041021441480420c20c40c41c30840810c40c71021421051452810c40c41441480c41440451452841481452882920410410410410410410410810830410410830431010410410410410410410410410420820820820820410410410410420820810c20c40c30c30840c41410410410420820410410410820810410410420820410810410810c10410410410410810c10410c11010830410420c40820810410c30c30840410440c50410420820c30c10410810c30840410420c40c41410830820830840410410410410420c40c30c40c50431020820c41420820c11040c50c41440c51c72810420410810420410810420410810420410810420410810410810c10410410410410810c10410c11010420810c30440810c20430810c30440810c40450410810410810c10410410410410810c10410c11010420410420430410410410410420430410430440410810410810c10410410410410810c10410c11010420810c30440810c20430810c30440810c40450410810410810c10410410410410810c10410c11010420c11040450c11030440c11040450c11070480420c10830420c10830410810c40420c10c40441410830820830840410410410410420c40c30c40c50420c30841021420c40810c21050c41c40c71452810830410420c40820810410c30c30840410440c50410810410810c10410410410410810c10410c11010c40410421050c30c10411041040c70410451080420c20c40c41c30840810c40c71021421051452810c40c30c40c70410410410410421051041051080441440c51452840c50c11051081452851082884810410410410410410410420420c10410420c10c40410410410410420820810c20c40c30c30840c41410410410410410c30c30440c41c41041021441480410420820c30c10410810c30840410420c40c41410420810c30440810c20430810c30440810c40450420c20c40c41c30840810c40c71021421051452810410c30c41040410430441021410410c41c41480420c30841021420c40810c21050c41c40c71452810c40c41441480c41440451452841481452882920420c10830420c10830410810c40420c10c40441410830410420c40820810410c30c30840410440c50420c20c40c41c30840810c40c71021421051452810830820830840410410410410420c40c30c40c50410810410810c10410410410410810c10410c11010c40c30c40c70410410410410421051041051080420c30841021420c40810c21050c41c40c71452810c40410421050c30c10411041040c70410451080441440c51452840c50c11051081452851082884810c40431010c40431010420441410c40441411c80431020820c41420820c11040c50c41440c51c72810c40c41441480c41440451452841481452882920431020820c41420820c11040c50c41440c51c72810420c11040450c11030440c11040450c11070480441440c51452840c50c11051081452851082884810c40c41441480c41440451452841481452882920441440c51452840c50c11051081452851082884811c81c72882921c72870482884882922884924a4
def cost (s : Nat) := (packed >>> (6*s)) % 64
def digit (s k : Nat) := s / 3^k % 3
def child (s k : Nat) (d : Nat) := s + d*3^k
def valid (s : Nat) (k : Fin 7) :=
  digit s k.val = 0 → child s k.val 2 < 2187 ∧
  cost s ≤ cost (child s k.val 1) + cost (child s k.val 2)
instance (s k) : Decidable (valid s k) := by unfold valid;infer_instance
def qvar (k j : Nat) := (clauses.getD k []).getD j 0 / 2
def canEnd (s : Nat) (k : Fin 7) :=
  cost s ≤ 1 ∨ digit s (qvar k.val 0) = 0 ∨ digit s (qvar k.val 0) ≠ digit s (qvar k.val 1) ∨
    digit s (qvar k.val 0) ≠ digit s (qvar k.val 2)
instance (s k) : Decidable (canEnd s k) := by unfold canEnd;infer_instance
def check (j : Nat) := ∀ z : Fin 27, ∀ k : Fin 7, valid (27*j+z.val) k ∧ canEnd (27*j+z.val) k
instance (j) : Decidable (check j) := by unfold check;infer_instance
theorem start : cost 0 = 36 := by decide +kernel
theorem test0 : check 0 := by decide +kernel
theorem test1 : check 1 := by decide +kernel
theorem test2 : check 2 := by decide +kernel
theorem test3 : check 3 := by decide +kernel
theorem test4 : check 4 := by decide +kernel
theorem test5 : check 5 := by decide +kernel
theorem test6 : check 6 := by decide +kernel
theorem test7 : check 7 := by decide +kernel
theorem test8 : check 8 := by decide +kernel
theorem test9 : check 9 := by decide +kernel
theorem test10 : check 10 := by decide +kernel
theorem test11 : check 11 := by decide +kernel
theorem test12 : check 12 := by decide +kernel
theorem test13 : check 13 := by decide +kernel
theorem test14 : check 14 := by decide +kernel
theorem test15 : check 15 := by decide +kernel
theorem test16 : check 16 := by decide +kernel
theorem test17 : check 17 := by decide +kernel
theorem test18 : check 18 := by decide +kernel
theorem test19 : check 19 := by decide +kernel
theorem test20 : check 20 := by decide +kernel
theorem test21 : check 21 := by decide +kernel
theorem test22 : check 22 := by decide +kernel
theorem test23 : check 23 := by decide +kernel
theorem test24 : check 24 := by decide +kernel
theorem test25 : check 25 := by decide +kernel
theorem test26 : check 26 := by decide +kernel
theorem test27 : check 27 := by decide +kernel
theorem test28 : check 28 := by decide +kernel
theorem test29 : check 29 := by decide +kernel
theorem test30 : check 30 := by decide +kernel
theorem test31 : check 31 := by decide +kernel
theorem test32 : check 32 := by decide +kernel
theorem test33 : check 33 := by decide +kernel
theorem test34 : check 34 := by decide +kernel
theorem test35 : check 35 := by decide +kernel
theorem test36 : check 36 := by decide +kernel
theorem test37 : check 37 := by decide +kernel
theorem test38 : check 38 := by decide +kernel
theorem test39 : check 39 := by decide +kernel
theorem test40 : check 40 := by decide +kernel
theorem test41 : check 41 := by decide +kernel
theorem test42 : check 42 := by decide +kernel
theorem test43 : check 43 := by decide +kernel
theorem test44 : check 44 := by decide +kernel
theorem test45 : check 45 := by decide +kernel
theorem test46 : check 46 := by decide +kernel
theorem test47 : check 47 := by decide +kernel
theorem test48 : check 48 := by decide +kernel
theorem test49 : check 49 := by decide +kernel
theorem test50 : check 50 := by decide +kernel
theorem test51 : check 51 := by decide +kernel
theorem test52 : check 52 := by decide +kernel
theorem test53 : check 53 := by decide +kernel
theorem test54 : check 54 := by decide +kernel
theorem test55 : check 55 := by decide +kernel
theorem test56 : check 56 := by decide +kernel
theorem test57 : check 57 := by decide +kernel
theorem test58 : check 58 := by decide +kernel
theorem test59 : check 59 := by decide +kernel
theorem test60 : check 60 := by decide +kernel
theorem test61 : check 61 := by decide +kernel
theorem test62 : check 62 := by decide +kernel
theorem test63 : check 63 := by decide +kernel
theorem test64 : check 64 := by decide +kernel
theorem test65 : check 65 := by decide +kernel
theorem test66 : check 66 := by decide +kernel
theorem test67 : check 67 := by decide +kernel
theorem test68 : check 68 := by decide +kernel
theorem test69 : check 69 := by decide +kernel
theorem test70 : check 70 := by decide +kernel
theorem test71 : check 71 := by decide +kernel
theorem test72 : check 72 := by decide +kernel
theorem test73 : check 73 := by decide +kernel
theorem test74 : check 74 := by decide +kernel
theorem test75 : check 75 := by decide +kernel
theorem test76 : check 76 := by decide +kernel
theorem test77 : check 77 := by decide +kernel
theorem test78 : check 78 := by decide +kernel
theorem test79 : check 79 := by decide +kernel
theorem test80 : check 80 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem alltest (j : Nat) (h : j < 81) : check j := by
  interval_cases j
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18
  · exact test19
  · exact test20
  · exact test21
  · exact test22
  · exact test23
  · exact test24
  · exact test25
  · exact test26
  · exact test27
  · exact test28
  · exact test29
  · exact test30
  · exact test31
  · exact test32
  · exact test33
  · exact test34
  · exact test35
  · exact test36
  · exact test37
  · exact test38
  · exact test39
  · exact test40
  · exact test41
  · exact test42
  · exact test43
  · exact test44
  · exact test45
  · exact test46
  · exact test47
  · exact test48
  · exact test49
  · exact test50
  · exact test51
  · exact test52
  · exact test53
  · exact test54
  · exact test55
  · exact test56
  · exact test57
  · exact test58
  · exact test59
  · exact test60
  · exact test61
  · exact test62
  · exact test63
  · exact test64
  · exact test65
  · exact test66
  · exact test67
  · exact test68
  · exact test69
  · exact test70
  · exact test71
  · exact test72
  · exact test73
  · exact test74
  · exact test75
  · exact test76
  · exact test77
  · exact test78
  · exact test79
  · exact test80
open Relation
def node (T : List (List Nat)) (i : Nat) := T.getD i []
def field (T : List (List Nat)) (i k : Nat) := (node T i).getD k 0
def edge (T : List (List Nat)) (i j : Nat) :=
  i < T.length ∧ (node T i).length = 3 ∧ (j = field T i 1 ∨ j = field T i 2)
abbrev path (T : List (List Nat)) := ReflTransGen (edge T)
noncomputable def leaves (T : List (List Nat)) (i : Nat) : Finset Nat := by
  classical
  exact (Finset.range T.length).filter (fun z => (node T z).length = 2 ∧ path T i z)
variable {T : List (List Nat)}
def form (T : List (List Nat)) :=
  ∀ i < T.length, (node T i).length = 2 ∨
   (node T i).length = 3 ∧ i < field T i 1 ∧ field T i 1 < field T i 2 ∧ field T i 2 < T.length
def uniq (T : List (List Nat)) := ∀ i j z, edge T i z → edge T j z → i = j
theorem larger (h : form T) {i j} (e : edge T i j) : i < j := by
  obtain ⟨a,b,c⟩ := e; rcases h i a with p|⟨_,q,r,_⟩ <;> omega
theorem higher (h : form T) {i j} (p : path T i j) : i ≤ j := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (larger h e).le
theorem separate (h : form T) (u : uniq T) {i x y z} (ex : edge T i x) (ey : edge T i y)
    (p : path T x z) (q : path T y z) : x = y := by
  induction p with
  | refl =>
    cases q with
    | refl => rfl
    | tail t e =>
      have := u _ _ _ e ex
      have := higher h t
      have := larger h ey
      omega
  | @tail w z t e ih =>
    cases q with
    | refl =>
      have := u _ _ _ e ey
      have := higher h t
      have := larger h ex
      omega
    | tail s d =>
      have eq := u _ _ _ d e
      exact ih (eq ▸ s)
theorem combined (h : form T) (u : uniq T) {i x y} (ex : edge T i x) (ey : edge T i y) (d : x ≠ y) :
    (leaves T x).card + (leaves T y).card ≤ (leaves T i).card := by
  classical
  have inc {j} (e : edge T i j) : leaves T j ⊆ leaves T i := by
    intro z hz
    simp only [leaves,Finset.mem_filter] at hz ⊢
    exact ⟨hz.1,hz.2.1,.head e hz.2.2⟩
  have dis : Disjoint (leaves T x) (leaves T y) := by
    apply Finset.disjoint_left.mpr
    intro z a b
    simp only [leaves,Finset.mem_filter] at a b
    exact d (separate h u ex ey a.2.2 b.2.2)
  rw [←Finset.card_union_of_disjoint dis]
  exact Finset.card_le_card (Finset.union_subset (inc ex) (inc ey))
abbrev Assign := Nat → Bool
def nx (T : List (List Nat)) (A : Assign) (i : Nat) :=
  if A (field T i 0) then field T i 2 else field T i 1
def reaches (T : List (List Nat)) (A : Assign) (i : Nat) :=
  ∀ R : Nat → Prop, R 0 → (∀ j, R j → (node T j).length = 3 → R (nx T A j)) → R i
def subfit (ok : Nat → Assign → Prop) (s t k : Nat) (b : Bool) :=
  ∀ A, ok t A → ok s A ∧ A k = b
theorem lower (ok : Nat → Assign → Prop) (W : Nat → Nat) (N : Nat)
    (h : form T) (u : uniq T)
    (root : 0 < T.length) (sn : 0 < N)
    (step : ∀ s < N, ∀ k l r,
      (∀ t < N, subfit ok s t k false → W t ≤ l) →
      (∀ t < N, subfit ok s t k true → W t ≤ r) → W s ≤ l+r)
    (stop : ∀ i < T.length, (node T i).length = 2 → ∀ s < N,
      (∀ A, ok s A → reaches T A i) → W s ≤ 1) :
    W 0 ≤ ((Finset.range T.length).filter (fun i => (node T i).length = 2)).card := by
  classical
  have aux : ∀ n i, T.length - i = n → i < T.length → ∀ s < N,
      (∀ A, ok s A → reaches T A i) → W s ≤ (leaves T i).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi ip s hs hr
      rcases h i ip with t|⟨b,a,d,e⟩
      · apply (stop _ ip t s hs hr).trans
        apply Finset.card_pos.mpr
        exact ⟨i,by simp [leaves,ip,t,show path T i i from .refl]⟩
      have ex : edge T i (field T i 1) := ⟨ip,b,.inl rfl⟩
      have ey : edge T i (field T i 2) := ⟨ip,b,.inr rfl⟩
      refine le_trans (step s hs (field T i 0) _ _ ?_ ?_) (combined h u ex ey d.ne)
      · intro t ht sub
        apply ih (T.length - field T i 1) (by omega) _ rfl (by omega) t ht
        intro A hA R a0 go
        obtain ⟨g,j⟩ := sub A hA
        simpa [nx,j] using go _ (hr A g R a0 go) b
      · intro t ht sub
        apply ih (T.length - field T i 2) (by omega) _ rfl e t ht
        intro A hA R a0 go
        obtain ⟨g,j⟩ := sub A hA
        simpa [nx,j] using go _ (hr A g R a0 go) b
  apply (aux _ 0 rfl root 0 sn (fun _ _ _ r _ => r)).trans
  apply Finset.card_le_card
  intro x hx; simp only [leaves,Finset.mem_filter] at hx ⊢
  exact ⟨hx.1,hx.2.1⟩
set_option maxHeartbeats 2000000 in
theorem update (s k j d : Nat) (k7 : k < 7) (j7 : j < 7) (d3 : d < 3) (e : digit s k = 0) :
    digit (child s k d) j = if k = j then d else digit s j := by
  unfold digit child at *
  interval_cases k <;> interval_cases j <;> norm_num at * <;> omega
theorem tested (s k) (hs : s < 2187) : valid s k ∧ canEnd s k := by
  have q := alltest (s/27) (by omega) ⟨s%27,by omega⟩ k
  simpa only [show 27*(s/27)+s%27 = s by omega] using q
def fit (s : Nat) (A : Assign) :=
  (∀ k, 7 ≤ k → A k = false) ∧ ∀ k < 7, digit s k ≠ 0 → A k = decide (digit s k = 2)
def rep (s : Nat) (b : Bool) (k : Nat) :=
  if 7 ≤ k then false else if digit s k = 0 then b else decide (digit s k = 2)
theorem rf (s b) : fit s (rep s b) := by
  exact ⟨fun k h => by simp [rep,h],fun k h d => by simp [rep,d,show ¬ 7 ≤ k by omega]⟩
theorem step (s : Nat) (hs : s < 2187) (k l r : Nat)
    (lf : ∀ t < 2187, subfit fit s t k false → cost t ≤ l)
    (rt : ∀ t < 2187, subfit fit s t k true → cost t ≤ r) : cost s ≤ l+r := by
  by_cases kk : k < 7
  swap
  · have := lf s hs (fun _ a => ⟨a,a.1 _ (by omega)⟩);omega
  by_cases e : digit s k = 0
  swap
  · cases j : decide (digit s k = 2)
    · have := lf s hs (fun _ a => ⟨a,(a.2 _ kk e).trans j⟩);omega
    · have := rt s hs (fun _ a => ⟨a,(a.2 _ kk e).trans j⟩);omega
  obtain ⟨lt,sum⟩ := (tested s ⟨k,kk⟩ hs).1 e
  change child s k 2 < 2187 at lt
  have h1 : child s k 1 < 2187 := by unfold child at *;omega
  have sub (d : Nat) (hd : d < 3) (dd : d ≠ 0) :
      subfit fit s (child s k d) k (decide (d=2)) := by
    intro A a
    have val : digit (child s k d) k = d := by simp [update s k k d kk kk hd e]
    refine ⟨⟨a.1,?_⟩,by simpa [val] using a.2 k kk (by rwa [val])⟩
    intro j hj v
    have kd : k ≠ j := by rintro rfl;exact v e
    have w : digit (child s k d) j = digit s j := by rw [update _ _ _ _ kk hj hd e,if_neg kd]
    simpa [w] using a.2 j hj (by rwa [w])
  exact sum.trans (Nat.add_le_add (lf _ h1 (sub 1 (by decide) (by decide))) (rt _ lt (sub 2 (by decide) (by decide))))
theorem shape : ∀ (c : Fin 7) (p : Fin 3),
    (clauses.getD c.val []).length = 3 ∧ qvar c.val p.val < 7 ∧
    (clauses.getD c.val []).getD p.val 0 % 2 = 0 := by decide +kernel
theorem digitFixed (s k) (hk : k < 7) (b : Bool)
    (hp : ∀ d, rep s d k = b) : digit s k = if b then 2 else 1 := by
  have a := hp true
  have z := hp false
  have sm : digit s k < 3 := by unfold digit;omega
  rcases (show digit s k = 0 ∨ digit s k = 1 ∨ digit s k = 2 by omega) with d|d|d <;>
    cases b <;> simp [rep,show ¬7 ≤ k by omega,d] at a z ⊢
end PEqualNP.Outside.L_lib_25847_aux
open PEqualNP.Outside.L_lib_25847_aux
theorem PEqualNP.Outside.L_lib_25847 : ∀ (Cl : List (List ℕ)) (T : List (List ℕ)),
  Cl = [[0, 2, 4], [0, 6, 8], [0, 10, 12], [2, 6, 10], [2, 8, 12], [4, 6, 12], [4, 8, 10]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  let leafs : ℕ := ((Finset.range T.length).filter (fun i => (T.getD i []).length = 2)).card
  let nx : (ℕ → Bool) → ℕ → ℕ := fun A i =>
    if A ((T.getD i []).getD 0 0) then (T.getD i []).getD 2 0 else (T.getD i []).getD 1 0
  let tree : Prop :=
    0 < T.length ∧
    (∀ i : ℕ, i < T.length → ((T.getD i []).length = 2 ∨ ((T.getD i []).length = 3 ∧ i < (T.getD i []).getD 1 0 ∧
       (T.getD i []).getD 1 0 < (T.getD i []).getD 2 0 ∧ (T.getD i []).getD 2 0 < T.length))) ∧
    (∀ i j : ℕ, i < j → j < T.length → (T.getD i []).length = 3 → (T.getD j []).length = 3 →
       ((T.getD i []).getD 1 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 1 0 ≠ (T.getD j []).getD 2 0 ∧
        (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 2 0))
  let finds : Prop :=
    ∀ (A : ℕ → Bool) (i : ℕ), i < T.length → (T.getD i []).length = 2 →
      (∀ R : ℕ → Prop, R 0 → (∀ j : ℕ, R j → (T.getD j []).length = 3 → R (nx A j)) → R i) →
      ((T.getD i []).getD 0 0 < Cl.length ∧
       ∀ p : ℕ, p < (Cl.getD ((T.getD i []).getD 0 0) []).length →
         (A ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 / 2) != ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 % 2 == 1)) =
           ((T.getD i []).getD 1 0 == 1))
  tree → finds → 36 ≤ leafs := by
  intro Cl T e nae bad minl img onto sq fold leafs nxt tree finds ht hf
  change Cl = clauses at e
  have f : form T := ht.2.1
  have u : uniq T := by
    intro i j z a b
    have lt {i j} (a : edge T i z) (b : edge T j z) (c : i < j) : False := by
      have t := ht.2.2 _ _ c b.1 a.2.1 b.2.1
      have q := a.2.2
      have w := b.2.2
      unfold field node at q w
      omega
    rcases lt_trichotomy i j with t|t|t
    · exact (lt a b t).elim
    · exact t
    · exact (lt b a t).elim
  rw [←start]
  apply lower fit cost 2187 f u ht.1 (by decide) step
  intro i hi leaf s hs hr
  let j := field T i 0
  let y := field T i 1 == 1
  have H (b : Bool) := hf (rep s b) i hi leaf (hr _ (rf _ _))
  have jl : j < 7 := by
    have a := (H false).1
    rw [e] at a
    exact a
  have eq (p : Fin 3) : digit s (qvar j p.val) = if y then 2 else 1 := by
    obtain ⟨a,b,c⟩ := shape ⟨j,jl⟩ p
    apply digitFixed _ _ b
    intro d
    have t := (H d).2
    rw [e] at t
    have g := t p.val (lt_of_lt_of_eq p.isLt a.symm)
    change (rep s d (qvar j p.val) != ((clauses.getD j []).getD p.val 0 % 2 == 1)) = y at g
    rw [c] at g
    simpa using g
  have w := (tested s ⟨j,jl⟩ hs).2
  change cost s ≤ 1 ∨ digit s (qvar j 0) = 0 ∨ digit s (qvar j 0) ≠ digit s (qvar j 1) ∨
    digit s (qvar j 0) ≠ digit s (qvar j 2) at w
  have a := eq 0
  have b := eq 1
  have c := eq 2
  change digit s (qvar j 0) = _ at a
  change digit s (qvar j 1) = _ at b
  change digit s (qvar j 2) = _ at c
  rw [a,b,c] at w
  split at w <;> omega
