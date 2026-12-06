import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_139315__k13

def wt (g : Nat) := (List.range 15).countP g.testBit
def edge (i j : Nat) := j * (j - 1) / 2 + i
def triangles := (List.range 6).flatMap (fun k =>
  (List.range k).flatMap (fun j => (List.range j).map (fun i =>
    (1 <<< edge i j) ||| (1 <<< edge i k) ||| (1 <<< edge j k))))
def tri (g : Nat) := triangles.any (fun t => g &&& t == t)
def sl (r g : Nat) := decide (r < wt g) || (decide (wt g = r) && tri g)
def obs (m g : Nat) := (sl 5 g, sl 6 g, m &&& g)
theorem splitWt (g : Nat) : wt g = (List.range 13).countP g.testBit +
    (if g.testBit 13 then 1 else 0) + (if g.testBit 14 then 1 else 0) := by
  unfold wt
  rw [List.range_succ (n := 14), List.range_succ (n := 13)]
  simp only [List.countP_append, List.countP_singleton]

theorem monotoneTri {a b : Nat} (sub : ∀ i, a.testBit i = true → b.testBit i = true)
    (ha : tri a = true) : tri b = true := by
  obtain ⟨t, ht, hit⟩ := List.any_eq_true.mp ha
  refine List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr ?_⟩
  have eq : a &&& t = t := beq_iff_eq.mp hit
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x : Nat => x.testBit i) eq
  simp only [Nat.testBit_and] at hi ⊢
  cases h : t.testBit i <;> simp [h] at hi ⊢
  exact sub i hi

theorem separate (a b : Nat) (ha : a < 32768)
    (a₀ : 5 ≤ wt a) (a₁ : wt a ≤ 6) (b₀ : 5 ≤ wt b) (b₁ : wt b ≤ 6)
    (ta : tri a = true) (tb : tri b = false) (eq : obs 8191 a = obs 8191 b) : False := by
  have s₀ := congrArg Prod.fst eq
  have s₁ := congrArg (fun x : Bool × Bool × Nat => x.2.1) eq
  change sl 5 a = sl 5 b at s₀
  change sl 6 a = sl 6 b at s₁
  have wa : wt a = 5 := by
    by_contra h
    have h' : wt a = 6 := by omega
    simp [sl, h', ta, tb, Nat.not_lt.mpr b₁] at s₁
  have wb : wt b = 6 := by
    by_contra h
    have h' : wt b = 5 := by omega
    simp [sl, wa, h', ta, tb] at s₀
  have maskEq := congrArg (fun x : Bool × Bool × Nat => x.2.2) eq
  change 8191 &&& a = 8191 &&& b at maskEq
  have low (i : Nat) (hi : i < 13) : a.testBit i = b.testBit i := by
    have bit : Nat.testBit 8191 i = true :=
      (Nat.testBit_two_pow_sub_one 13 i).trans (decide_eq_true hi)
    simpa only [Nat.testBit_and, bit, Bool.true_and] using
      congrArg (fun x : Nat => x.testBit i) maskEq
  have cw := List.countP_congr (l := List.range 13) (p := a.testBit) (q := b.testBit)
    (fun i hi => by rw [low i (List.mem_range.mp hi)])
  rw [splitWt, cw] at wa
  rw [splitWt] at wb
  have sub (i : Nat) (hi : a.testBit i = true) : b.testBit i = true := by
    by_cases small : i < 13
    · rwa [← low i small]
    by_cases big : 15 ≤ i
    · have z := Nat.testBit_lt_two_pow (x := a) (i := i)
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) big))
      simp [hi] at z
    have h : i = 13 ∨ i = 14 := by omega
    rcases h with rfl | rfl <;>
      cases h₀ : a.testBit 13 <;> cases h₁ : a.testBit 14 <;>
      cases h₂ : b.testBit 13 <;> cases h₃ : b.testBit 14 <;>
      simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [monotoneTri sub ta] at tb
  contradiction

def block : Nat → Nat
  | 0 => 0x1bc02f00d981d202da04d40b681390366078406f008f03f006d00b6812701bc025c0b6812b01bc026c06f009d04e6092c06f00ea03f007280fc01c903f0075006f00f403f007440b6814b036606580b6814e03f007900fc01e201bc031c0d981a501bc032c06f00cd02da058c06f00d301bc035406f00d9
  | 1 => 0x1bc07300b6807c01bc074806f01d4036602e80b6806b036602d80b6806e01bc00f80d9816302da06940fc013c03f004e806f001f01bc01b806f007601bc01e806f007c02da07300d9812b0366049c0fc016a01bc013c0b681e1036604e406f0057036604d406f005b01bc017406f00ae01bc02d806f00ba
  | 2 => 0x3660e440b6834c03f00f8006f02ca01bc0b300d983a201bc0b4806f02d402da0d9006f02d802da0da00d983b005cc0c980b680cd01bc053806f015601bc05680fc007a03f001e40d980d301bc063806f019603f002f006f019c03f002e40b6805d0366026c0d9809702da013c0fc00d901bc071806f01ca
  | 3 => 0x9cc03d022f004f09cc03a8236806708bc015c236806b08bc016c22f005d03f009e00fc02b802da09340fc02e803f00bc00b6826903660ac40b6826c03f00ce00fc035801bc09380fc037001bc096806f025c03660cc80fc039803f00ea006f029601bc0a6806f029c02da0cb00fc03c803f00f400b68349
  | 4 => 0x93c0a5822f025a08bc0970236826c099c0538267018e08e6054c22f014e08bc055822f015a093c067023981720a9a063423680cd08e6038c23680e508da03a423980f1093c007c22f003e08da00f4239803b08e600dc236802f08bc007c22f006e08bc01d822f007a08bc01f027300c708da01d42368079
  | 5 => 0x95a30342598c23095a30942568c29096630c444f001f08da30342398c2308da30942368c2908e630c442f001f08e6310c2368c4508da31242398c5111cc031c43680750aaa35042398c6110bc013c2368c610b16360442f005710da01ac42f005b10bc01742a6824d099c093826b029608da093422f024e
  | 6 => 0xb165608836806b20bc016c82f005d189c0938627014e1a1c0638687014e183c00f8633007618cc01b8639007618d801b860f001f0e16302c3458c0b0ca6304c3168c0d0c66308c3168c250c5a30a43198c3110da09b02c58c0b0a9a30342968c0d0a66308c2968c250a5a30a42998c3110e605c84a6818d
  | 7 => 0xb16502c4a6980d0a66504c28f140e0a3c505828f141a123c60702999432099c50382599413093c503824f1416093c506844f181c096650c8239941308bc503822f141608bc506842f181c08e650c8239944310da611427314c211cc6310239945208bc511822f144a10bc6130239946208bc514842f1854
  | 8 => 0x8da91a02c5a588584cc098707140e1a1c5038647140e189c50386331446183c503860f1416183c5068c34806b30b4016c707180e1a1c6038647180e189c60386331846183c603860f181628e201d460f181c28b80174385940b0d16502c32994130c66504c30f140e0c3c505830f141a143c60703199432
  | 9 => 0xa5a903428f240e123ca05828f241a0a3c9070296a42c099c9038256a40d093c903844f2816093c906824f241c095a90b0236a40d08bc903842f281608bc906822f241c08da90b027c24c811f0a340236a44910e6a144236a44c21f0c38022f244a08bc9130839b06210bca14842f285420dac19022f2458
  | 10 => 0x3870c0e0707240e1a1c9038647240e189c9038636244c183c9038c34b061183c906860f241c3066c0c870b28161a2ca05864b281618aca058639285228e2c18460f2816183ca06860f281c285ac0b0385a40b0d16902c529a8130c5a903430f240e143ca05830f241a0c3c9070316a42c0b16902c2a6a40d
  | 11 => 0x11ad22184674886119d2228467488c229b4430239c44308db1114236c44908e71144236c44c08bd111822f444a08bd1130239c46208bd114822f445408db119022f445808db11a0239c470387090e0e1c28382c1a9034a86a40d291a9034a26a40d285a9034a2e244c30b4a148a16a4293066a0c4a16a42c
  | 12 => 0x198d22186534886192d22186474886191d2228647488c2a1b44303a2c4450d8d111856348860cc7110c329c4431517220c32ac4510ca71144329c4520bb111604ec48980acb11142aac4450a9b11142a6c449131722242a6c44c23b14460273444609ad11182674446099d1128267444c231744284734886
  | 13 => 0x48c7110d229c4435117220d22ac45148a71145229c45238b11160e4c48982c8b1114aa2c44529991130c65488a28cb1114a2ac445289b1114a26c44931172224a26c44c3a31446072344461a991130663444632934424633444618ad11186274446189d1128627444c3217442874348861b152228ac4d109
  | 14 => 0x1a22c445588d111964348864c87110d2a2c445498d11194634886
  | _ => 0

def packed (a b c : Nat) : Nat :=

  let i := c * (c-1) * (c-2) / 6 + b * (b-1) / 2 + a
  (block (i / 32) >>> (30 * (i % 32))) % (1 <<< 30)

def valid (i j k : Nat) :=
  let a := packed i j k % 32768
  let b := packed i j k / 32768
  decide (a < 32768 ∧ b < 32768 ∧ wt a = 5 ∧ wt b = 6 ∧
    tri a = true ∧ tri b = false ∧ a ^^^ b = 2^i ||| 2^j ||| 2^k)

theorem certificate : ∀ i j k : Fin 15, i < j → j < k → valid i j k = true := by
  decide +kernel

theorem missing (m : Nat) (h : wt m < 13) :
    ∃ i j k : Fin 15, i < j ∧ j < k ∧ m.testBit i = false ∧
      m.testBit j = false ∧ m.testBit k = false := by
  let xs := (List.range 15).filter (fun a => !m.testBit a)
  have sum := List.length_eq_countP_add_countP m.testBit (l := List.range 15)
  have len : 3 ≤ xs.length := by
    change (List.range 15).countP m.testBit < 13 at h
    simp only [List.length_range] at sum
    have eq : xs.length = (List.range 15).countP (fun a => ¬m.testBit a) := by
      simp [xs, List.countP_eq_length_filter]
    omega
  have sorted : xs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have mem (i : Nat) (hi : i ∈ xs) : i < 15 ∧ m.testBit i = false := by
    simpa [xs] using hi
  match xs with
  | i :: j :: k :: tail =>
    obtain ⟨hi,bi⟩ := mem i (by simp)
    obtain ⟨hj,bj⟩ := mem j (by simp)
    obtain ⟨hk,bk⟩ := mem k (by simp)
    exact ⟨⟨i,hi⟩, ⟨j,hj⟩, ⟨k,hk⟩, (List.pairwise_cons.mp sorted).1 j (by simp),
      (List.pairwise_cons.mp sorted.tail).1 k (by simp), bi, bj, bk⟩
  | [] | [_] | [_,_] => simp at len

theorem lowerBound (m : Nat) (d : Bool × Bool × Nat → Bool)
    (hd : ∀ g < 32768, 5 ≤ wt g → wt g ≤ 6 → d (obs m g) = tri g) :
    13 ≤ wt m := by
  by_contra! h
  obtain ⟨i,j,k,hij,hjk,mi,mj,mk⟩ := missing m h
  let a := packed i j k % 32768
  let b := packed i j k / 32768
  have facts : a < 32768 ∧ b < 32768 ∧ wt a = 5 ∧ wt b = 6 ∧
      tri a = true ∧ tri b = false ∧ a ^^^ b = 2^(i:Nat) ||| 2^(j:Nat) ||| 2^(k:Nat) :=
    of_decide_eq_true (certificate i j k hij hjk)
  obtain ⟨ha,hb,wa,wb,ta,tb,diff⟩ := facts
  have eq : m &&& a = m &&& b := by
    apply Nat.eq_of_testBit_eq
    intro n
    have dn := congrArg (fun x : Nat => x.testBit n) diff
    simp only [Nat.testBit_and]
    by_cases hi : (i:Nat) = n
    · simp [←hi, mi]
    by_cases hj : (j:Nat) = n
    · simp [←hj, mj]
    by_cases hk : (k:Nat) = n
    · simp [←hk, mk]
    simp [Nat.testBit_xor, hi, hj, hk] at dn
    grind
  have da := hd a ha (by omega) (by omega)
  have db := hd b hb (by omega) (by omega)
  have same : obs m a = obs m b := by simp [obs, sl, wa, wb, ta, tb, eq]
  rw [same, db, tb, ta] at da
  contradiction

end PEqualNP.Outside.V_meta_139315__k13

open PEqualNP.Outside.V_meta_139315__k13

theorem PEqualNP.Outside.V_meta_139315__k13 : (
  let graphs : List Nat := List.range 32768;
  let bits : List Nat := List.range 15;
  let weight : Nat → Nat := fun g => bits.countP g.testBit;
  let edge : Nat → Nat → Nat := fun i j => j * (j - 1) / 2 + i;
  let triangles : List Nat :=
    (List.range 6).flatMap (fun k =>
      (List.range k).flatMap (fun j =>
        (List.range j).map (fun i =>
          (1 <<< edge i j) ||| (1 <<< edge i k) ||| (1 <<< edge j k))));
  let triangle : Nat → Bool := fun g => triangles.any (fun t => g &&& t == t);
  let slice : Nat → Nat → Bool := fun r g =>
    decide (r < weight g) || (decide (weight g = r) && triangle g);
  let observation : Nat → Nat → Bool × Bool × Nat := fun mask g =>
    (slice 5 g, slice 6 g, mask &&& g);
  let correct : Nat → (Bool × Bool × Nat → Bool) → Prop := fun mask decode =>
    ∀ g ∈ graphs, 5 ≤ weight g → weight g ≤ 6 →
      decode (observation mask g) = triangle g;
  (∀ mask ∈ graphs, ∀ decode : Bool × Bool × Nat → Bool,
    correct mask decode → 13 ≤ weight mask) ∧
  (∃ mask ∈ graphs, weight mask = 13 ∧ ∃ decode : Bool × Bool × Nat → Bool, correct mask decode)
  ) := by
  change (∀ m ∈ List.range 32768, ∀ d : Bool × Bool × Nat → Bool,
    (∀ g ∈ List.range 32768, 5 ≤ wt g → wt g ≤ 6 → d (obs m g) = tri g) → 13 ≤ wt m) ∧
    (∃ m ∈ List.range 32768, wt m = 13 ∧ ∃ d : Bool × Bool × Nat → Bool,
    ∀ g ∈ List.range 32768, 5 ≤ wt g → wt g ≤ 6 → d (obs m g) = tri g)
  constructor
  · intro m hm d hd
    exact lowerBound m d (fun g hg => hd g (List.mem_range.mpr hg))
  · classical
    let accepts (x : Bool × Bool × Nat) := ∃ a < 32768, 5 ≤ wt a ∧ wt a ≤ 6 ∧
      tri a = true ∧ obs 8191 a = x
    refine ⟨8191, List.mem_range.mpr (by decide), by decide, fun x => decide (accepts x), ?_⟩
    intro g hg hlo hhi
    cases t : tri g with
    | true => exact decide_eq_true ⟨g, List.mem_range.mp hg, hlo, hhi, t, rfl⟩
    | false =>
      apply decide_eq_false
      rintro ⟨a,ha,a₀,a₁,ta,e⟩
      exact separate a g ha a₀ a₁ hlo hhi ta t e
