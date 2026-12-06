import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29430

abbrev Rows := ℕ → List ℕ

def Apart (m : Rows) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 10 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def initial (g : Rows) (v : ℕ) :=
  if (g v).length < 3 then
    (List.range 21).filter fun w => w != v && !(g v).contains w
  else g v

theorem pick {g m : Rows} {v : ℕ}
    (h : (∀ w ∈ g v, w ∈ m v) ∧ (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧
      3 ≤ (m v).toFinset.card) : ∃ w ∈ m v, w ∈ initial g v := by
  unfold initial
  split
  next hl =>
    have hex : ∃ w ∈ m v, w ∉ g v := by
      by_contra! hh
      have sub : (m v).toFinset ⊆ (g v).toFinset :=
        fun x hx => List.mem_toFinset.mpr (hh x (List.mem_toFinset.mp hx))
      have := Finset.card_le_card sub
      have := (g v).toFinset_card_le
      have := h.2.2
      omega
    obtain ⟨w, hw, hn⟩ := hex
    exact ⟨w, hw, by simp [(h.2.1 w hw).1, (h.2.1 w hw).2, hn]⟩
  next hl =>
    cases he : g v with
    | nil => simp [he] at hl
    | cons w l => exact ⟨w, h.1 w (by simp [he]), by simp⟩

theorem partition {m : Rows} {s : ℕ} (hd : s.testBit 4 ≠ s.testBit 10)
    (hs : ∀ v, v < 21 → ∃ w ∈ m v, w < 21 ∧ s.testBit w = s.testBit v) : Apart m := by
  classical
  let step (v : Fin 21) : Fin 21 := ⟨(hs v v.isLt).choose, (hs v v.isLt).choose_spec.2.1⟩
  let walk (a : Fin 21) (i : ℕ) : Fin 21 := Nat.rec a (fun _ v => step v) i
  have col (a : Fin 21) (i : ℕ) : s.testBit (walk a i).val = s.testBit a.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact ((hs _ (walk a i).isLt).choose_spec.2.2).trans ih
  refine ⟨fun i => (walk 4 i).val, fun i => (walk 10 i).val, rfl, rfl,
    fun i => ⟨(hs _ (walk 4 i).isLt).choose_spec.1, (hs _ (walk 10 i).isLt).choose_spec.1⟩, ?_⟩
  intro i j he
  exact hd ((col 4 i).symm.trans ((congrArg s.testBit he).trans (col 10 j)))

def bits (k : ℕ) := (List.range 21).filter k.testBit

def valid (g d : Rows) (s v k : ℕ) :=
  (s.testBit 4 != s.testBit 10) && (List.range 21).all fun i =>
    (g i).any (fun w => s.testBit w == s.testBit i) ||
    (d i).all (fun w => s.testBit w == s.testBit i || (i == v && k.testBit w))

theorem restrictRow {g m d : Rows} {s v k : ℕ} {f : ℕ → ℕ}
    (hg : ∀ i, i < 21 → ∀ w ∈ g i, w ∈ m i)
    (hm : ∀ i, i < 21 → ∀ w ∈ m i, w < 21)
    (hf : ∀ i, i < 21 → f i ∈ m i ∧ f i ∈ d i)
    (hn : ¬ Apart m) (h : valid g d s v k = true) : v < 21 ∧ f v ∈ bits k := by
  simp only [valid, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  by_contra hno
  apply hn
  apply partition h.1
  intro i hi
  rcases h.2 i hi with ⟨w, hw, he⟩ | hD
  · exact ⟨w, hg i hi w hw, hm i hi w (hg i hi w hw), he⟩
  · obtain ⟨hm', hd'⟩ := hf i hi
    rcases hD _ hd' with he | ⟨rfl, hk⟩
    · exact ⟨f i, hm', hm i hi _ hm', he⟩
    · exact (hno ⟨hi, by simp [bits, hm i hi _ hm', hk]⟩).elim

def verify (g : Rows) : List (ℕ × ℕ × ℕ) → Rows → Bool
  | [], _ => false
  | (s,v,k) :: rest, d => valid g d s v k &&
      (v == 21 || verify g rest (fun i => if i = v then bits k else d i))

theorem sound {g m : Rows} {f : ℕ → ℕ}
    (hg : ∀ i, i < 21 → ∀ w ∈ g i, w ∈ m i)
    (hm : ∀ i, i < 21 → ∀ w ∈ m i, w < 21)
    (cert : List (ℕ × ℕ × ℕ)) (d : Rows)
    (hf : ∀ i, i < 21 → f i ∈ m i ∧ f i ∈ d i)
    (hc : verify g cert d = true) : Apart m := by
  by_contra hn
  induction cert generalizing d with
  | nil => simp [verify] at hc
  | cons e rest ih =>
    obtain ⟨s, v, k⟩ := e
    simp only [verify, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨hv, hk⟩ := restrictRow hg hm hf hn hc.1
    rcases hc.2 with he | hr
    · omega
    · apply ih _ _ hr
      intro i hi
      refine ⟨(hf i hi).1, ?_⟩
      split
      next he => exact he ▸ hk
      next => exact (hf i hi).2

def certificate : List (ℕ × ℕ × ℕ) := [
  (297653,17,297605),(559829,18,559637),(559957,7,559189),(899733,4,1197322),
  (1685845,8,409770),(1686101,20,410666),(821461,5,559253),(113237,6,411050),
  (494261,3,297653),(494269,14,494257),(2048506,15,2048482),(518845,1,494269),
  (2081274,2,2048498),(522943,10,522940),(2089470,12,2089464),(1231509,4,1290),
  (180308,6,263594),(704852,8,262314),(1086165,18,33301),(1086293,7,32853),
  (1228884,20,263210),(1348309,5,32917),(37557,17,33413),(234165,3,33461),
  (234173,14,230065),(258749,1,230077),(262256,6,1418),(786800,8,138),
  (1310832,20,1034),(2095614,0,2089470),(48,5,32901),(35733,4,1034),
  (260799,10,260796),(262192,18,33285),(1647066,15,1638850),(524496,7,32773),
  (1901392,9,194734),(522942,0,516286),(131096,4,1026),(297141,17,32901),
  (297525,17,32773),(262832,9,194574),(493749,3,32949),(493757,14,229553),
  (494133,3,32821),(494141,14,229425),(518333,1,229565),(518717,1,229437),
  (522431,10,260284),(522815,10,260156),(559317,18,32773),(656080,9,63502),
  (1573328,8,10),(631130,2,590162),(647518,12,647512),(653662,0,122910),
  (663898,15,524610),(467641,0,49158),(471737,12,573760),(467640,9,55302),
  (653663,10,129052),(1220954,2,338),(461501,14,196657),(475832,9,38918),
  (475833,0,32774),(479929,12,557376),(486077,1,196669),(562001,7,32769),
  (719199,10,63516),(1122650,15,322),(987833,12,33088),(1610705,18,32769),
  (1872849,5,32897),(1872881,17,32769),(2069489,3,32817),(2069497,2,336),
  (527188,9,36866),(504506,2,16),(264885,17,1),(365234,1,131085),
  (381618,14,131073),(299700,9,2),(271030,21,0)]

end PEqualNP.Outside.L_lib_29430

open PEqualNP.Outside.L_lib_29430 in
theorem PEqualNP.Outside.L_lib_29430 : (let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [6, 18], [19, 20], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7], [7, 8, 20], [7, 8]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  let g : Rows := fun i => N.getD i []
  let m : Rows := fun i => M.getD i []
  have ex (i : Fin 21) : ∃ w ∈ m i, w ∈ initial g i := pick (h i i.isLt)
  let f (i : ℕ) := if hi : i < 21 then (ex ⟨i, hi⟩).choose else 0
  apply sound (f := f) (g := g) (m := m) (fun i hi => (h i hi).1)
    (fun i hi w hw => ((h i hi).2.1 w hw).1) certificate (initial g)
  · intro i hi
    simpa only [f, dite_eq_left hi] using (ex ⟨i, hi⟩).choose_spec
  · decide +kernel
