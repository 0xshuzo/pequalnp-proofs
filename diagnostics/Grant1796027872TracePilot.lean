import PEqualNP.Defs
namespace Research10009.Scatter
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
abbrev V := Fin 31
abbrev T := Fin 19
abbrev H := Fin 24
def line : V → Nat := ![184551458,369102916,738205832,1476411664,805339681,1610679362,1073875077,266507,533014,1066028,2132056,4264112,8528224,17056448,34112896,68225792,136451584,272903168,545806336,1091612672,35741697,71483394,142966788,285933576,571867152,1143734304,139984961,279969922,559939844,1119879688,92275729]
def old : T → Nat := ![809517128,1829405248,16818375,125109256,1080048066,310527750,271745281,940644373,178274452,27535880,134857226,34408529,1074792080,1078857732,1417748480,604304688,34213928,482347040,1628438945]
def pt : H → V := ![0,1,1,1,3,5,5,7,8,10,10,10,12,17,17,19,20,22,23,24,26,27,27,29]
def ln : H → V := ![23,13,14,20,20,2,18,26,20,13,15,24,8,1,14,29,30,1,6,2,22,10,18,3]
def unit : H → Nat := ![1,2,2,2,8,32,32,128,256,1024,1024,1024,4096,131072,131072,524288,1048576,4194304,8388608,16777216,67108864,134217728,134217728,536870912]
def menus : H → List Nat := ![[1, 589824, 16777216, 268500992, 268566528],[2, 192, 16896, 16777408],[2, 384, 32896, 557056, 33555712],[2, 8193, 81920, 2105344, 33570816],[8, 16384, 81920, 2105344, 33554432, 35717120],[32, 8, 201326592, 536871040, 603987968],[32, 528384, 8390656, 536870912, 536891392],[128, 65, 1048576, 1048577, 4194368, 134217728],[256, 1, 24576, 2097153, 2105344, 33570816],[1024, 640, 16896, 278528, 17039360],[1024, 768, 1049088, 67109120, 68222976],[1024, 1048592, 33685504, 34865152, 537133072],[4096, 20, 8194, 8208, 524288, 524292],[131072, 4100, 33558528, 67108928, 268435456, 301989892],[131072, 33024, 524288, 557056, 33555712, 34078720],[524288, 520, 33554432, 33554440, 1073742336, 1077936128],[1048576, 1, 17, 1040, 16777217, 83887104],[4194304, 4100, 4160, 100663296, 268435520, 335544320],[8388608, 132, 2048, 131076, 1073741824],[16777216, 8200, 8320, 67108872, 536871040, 738197504],[67108864, 294912, 327680, 8454144, 134250496, 142606336],[134217728, 2048, 2064, 32776, 32832, 2097168],[134217728, 540672, 8390656, 8404992, 536877056, 537395200],[536870912, 16656, 268451840, 402653200, 1073742080, 1207959552]]
def survives (P : Nat) : Bool := (List.finRange 24).all fun h => (menus h).any fun m => (m &&& P)==m
def exceptional : List Nat := [524741666, 529206331, 594318735, 616160088, 647618432, 718855617, 731405358, 738997151, 743973599, 790773418, 797465651, 901274771, 1018312330, 1194117088, 1218592741, 1333922999, 1519052272, 1548928318, 1600924706, 1619745991, 1645057483, 1698542690, 1712951234, 1737065939, 1795497323, 1817781451, 1817953347, 1891182294, 1924761026, 1964707658, 1979915463, 2047460818, 2082633624, 2083341682, 2114016598, 2119767111]
theorem rawData : (∀ h : H,(line (ln h)).testBit (pt h).val=false) ∧
    (∀ h : H,unit h<2^31 ∧ unit h∈menus h) ∧
    (∀ (h : H) (q : V),(unit h).testBit q.val = decide (q=pt h)) ∧
    (∀ (h : H) (t : T), (old t &&& line (ln h))<2^31 ∧
      ((old t).testBit (pt h).val=true → (old t &&& line (ln h))∈menus h)) := by decide +kernel
theorem pack {m P : Nat} (small : m<2^31) (h : ∀ q : V,m.testBit q.val=true → P.testBit q.val=true) : m &&& P=m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases low : i<31
  · cases e : m.testBit i with
    | false => simp
    | true => simpa using h ⟨i,low⟩ e
  · have high : m.testBit i=false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [high]
theorem required (P : Nat) (rs cs : T → Finset V)
    (legal : ∀ t i, i∈rs t → ∀ j,j∈cs t → (line j).testBit i.val=false)
    (full : ∀ (i j : V), (line j).testBit i.val=false → ∃ t,i∈rs t ∧ j∈cs t)
    (fixed : ∀ t (i : V),P.testBit i.val=false → (i∈rs t ↔ (old t).testBit i.val=true)) : survives P=true := by
  apply List.all_eq_true.mpr
  intro h _
  apply List.any_eq_true.mpr
  by_cases moved : P.testBit (pt h).val=true
  · refine ⟨unit h,(rawData.2.1 h).2,beq_iff_eq.mpr (pack (rawData.2.1 h).1 ?_)⟩
    intro q hq
    rw [rawData.2.2.1 h q] at hq
    have eq : q=pt h := of_decide_eq_true hq
    simpa only [eq] using moved
  · have off : P.testBit (pt h).val=false := by simpa using moved
    obtain ⟨t,hr,hc⟩ := full _ _ (rawData.1 h)
    obtain ⟨sm,mem⟩ := rawData.2.2.2 h t
    refine ⟨_,mem ((fixed t _ off).1 hr),beq_iff_eq.mpr (pack sm ?_)⟩
    intro q hq
    rw [Nat.testBit_and,Bool.and_eq_true] at hq
    by_contra no
    have oq : P.testBit q.val=false := by simpa using no
    have bad := legal t q ((fixed t q oq).2 hq.1) _ hc
    rw [hq.2] at bad
    contradiction
def triple (a b c : V) := line a ||| line b ||| line c
def passes (a b c : V) := if a<b ∧ b<c then !survives (triple a b c) || exceptional.contains (triple a b c) else true
abbrev Step := T × V × V
def ok (P : Nat) (hs : List Step) (t : T) (i j : V) :=
  ((P ||| old t).testBit i.val && (((old t &&& line j) &&& P)==(old t &&& line j))) &&
  hs.all (fun z => decide (z.1 ≠ t) || (!((line j).testBit z.2.1.val) && !((line z.2.2).testBit i.val)))
def checked (P : Nat) (hs : List Step) : List Step → V → V → Bool
  | [],x,y => !((line y).testBit x.val) && (List.finRange 19).all (fun t => !(ok P hs t x y))
  | a::rest,x,y => (!((line a.2.2).testBit a.2.1.val) &&
      (List.finRange 19).all (fun t => !(ok P hs t a.2.1 a.2.2) || decide (t=a.1))) &&
      checked P (a::hs) rest x y
structure Agreement (P : Nat) where
  rs : T → Finset V
  cs : T → Finset V
  legal : ∀ t i, i∈rs t → ∀ j,j∈cs t → (line j).testBit i.val=false
  full : ∀ (i j : V), (line j).testBit i.val=false → ∃ t,i∈rs t ∧ j∈cs t
  fixed : ∀ t (i : V),P.testBit i.val=false → (i∈rs t ↔ (old t).testBit i.val=true)
theorem small : ∀ (t : T) (j : V),(old t &&& line j)<2^31 := by decide +kernel
abbrev asserts {P : Nat} (b : Agreement P) (s : Step) := s.2.1∈b.rs s.1 ∧ s.2.2∈b.cs s.1
theorem gateOK {P : Nat} (b : Agreement P) {hs : List Step} (hist : ∀ s∈hs,asserts b s)
    {t : T} {i j : V} (ri : i∈b.rs t) (cj : j∈b.cs t) : ok P hs t i j=true := by
  unfold ok
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · rw [Nat.testBit_or,Bool.or_eq_true]
      cases h : P.testBit i.val with
      | true => exact Or.inl rfl
      | false => exact Or.inr ((b.fixed t i h).1 ri)
    · apply beq_iff_eq.mpr
      apply pack (small t j)
      intro q h
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      by_contra ne
      have no : P.testBit q.val=false := by simpa using ne
      have bad := b.legal t q ((b.fixed t q no).2 h.1) j cj
      rw [h.2] at bad
      contradiction
  · apply List.all_eq_true.mpr
    intro s mem
    by_cases eq : s.1=t
    · obtain ⟨a,c⟩ := hist s mem
      rw [eq] at a c
      simp [eq,b.legal t _ a j cj,b.legal t i ri _ c]
    · simp [eq]
theorem sound {P : Nat} (b : Agreement P) (xs : List Step) (x y : V) (hs : List Step)
    (hist : ∀ s∈hs,asserts b s) (pass : checked P hs xs x y=true) : False := by
  induction xs generalizing hs with
  | nil =>
    obtain ⟨z,none⟩ := Bool.and_eq_true_iff.mp pass
    have neg : (line y).testBit x.val=false := by simpa using z
    obtain ⟨t,hr,hc⟩ := b.full x y neg
    have hno := List.all_eq_true.mp none t (List.mem_finRange t)
    have yes := gateOK b hist hr hc
    simp [yes] at hno
  | cons s xs ih =>
    obtain ⟨pair,rest⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨z,unique⟩ := Bool.and_eq_true_iff.mp pair
    have neg : (line s.2.2).testBit s.2.1.val=false := by simpa using z
    obtain ⟨t,hr,hc⟩ := b.full _ _ neg
    have most := List.all_eq_true.mp unique t (List.mem_finRange t)
    have yes := gateOK b hist hr hc
    have eq : t=s.1 := by simpa [yes] using most
    apply ih (s::hs) _ rest
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact ⟨eq ▸ hr,eq ▸ hc⟩
    · exact hist e h
def history0 : List Step := [(6,0,11),(12,7,12),(2,7,25),(3,5,18)]
theorem verify0 : checked 524741666 [] history0 20 4=true := by decide +kernel
theorem reject0 (b : Agreement 524741666) : False := sound b history0 20 4 [] (by simp) verify0
end Research10009.Scatter
