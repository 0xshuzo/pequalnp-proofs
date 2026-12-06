import PEqualNP.Defs
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_26131

abbrev Form := List (List ℕ)

def base : Form :=
  [[0,6,8],[0,10,12],[2,6,10],[2,8,12],[4,6,12],[4,8,10],
   [1,3,5,15,17],[0,2,4,18,20],[6,14,18],[6,16,20],[7,14,20],[7,16,18]]

def val (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)

def good (F : Form) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < (F.getD c []).length ∧ ∃ q, q < (F.getD c []).length ∧
    val A ((F.getD c []).getD p 0) ≠ val A ((F.getD c []).getD q 0)

def used (F : Form) (Y : Finset ℕ) :=
  Y.biUnion fun c => (Finset.range (F.getD c []).length).image fun p => (F.getD c []).getD p 0 / 2

def zero (F : Form) : Prop :=
  ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧
    (¬ ∃ A, ∀ c ∈ X, good F A c) ∧ ∀ Y ⊆ X, Y.card ≤ (used F Y).card

def merge (u v s : ℕ) (F : Form) : Form :=
  F.map fun C => C.map fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l

def game : ℕ → Form → Prop :=
  Nat.rec (motive := fun _ => Form → Prop) zero
    fun _ ih F => zero F ∨ ∃ u v, u ≠ v ∧ ih (merge u v 0 F) ∧ ih (merge u v 1 F)

theorem allFin {n : ℕ} {P : ℕ → Prop} :
    (∀ i, i < n → P i) ↔ ∀ i : Fin n, P i := ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem exFin {n : ℕ} {P : ℕ → Prop} :
    (∃ i, i < n ∧ P i) ↔ ∃ i : Fin n, P i :=
  ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

def full : ℕ := 2^1024 - 1
def column (i : ℕ) := full / (2^(2^i) + 1) * 2^(2^i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem columns : ∀ i : Fin 11, ∀ a : Fin 1024, (column i).testBit a = a.val.testBit i := by
  have h : (List.range 11).all (fun i => (List.range 1024).all
    (fun a => (column i).testBit a == a.testBit i)) = true := by decide +kernel
  intro i a
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i
    (List.mem_range.mpr i.isLt)) a (List.mem_range.mpr a.isLt))

def privateRows : List ℕ :=
  [0x5402000040020000402a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x2022a000000000000000054404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4000032002004004c0000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000044c00000000322000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x100010007000000e000800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x10000000000e081070000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x800000008000808080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1010100010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x100010001000000010000000000000000000000000000000000000000000000010001000100000001000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000008000000080008000800000000000000000000000000000000000000000000000000000000000000000,
   0x100000000008000000080008000800000000000000080000000800080008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000800080008000000000000000000000000000000000,
   2^271 + 2^527 + 2^783 + 2^824 + 2^856 + 2^872 + 2^888,
   0x1000000000000000000000000000000010000000000800000008000800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000]

def priv (c : ℕ) := privateRows.getD c 0

theorem bounded (c p : ℕ) (hc : c < base.length) (hp : p < (base.getD c []).length) :
    (base.getD c []).getD p 0 / 2 < 11 := by
  have h : ∀ c : Fin base.length, ∀ p : Fin (base.getD c []).length,
      (base.getD c []).getD p 0 / 2 < 11 := by decide +kernel
  exact h ⟨c,hc⟩ ⟨p,hp⟩

def rowGood (a c : ℕ) :=
  let C := base.getD c []
  C.any (fun l => val a.testBit l != val a.testBit (C.getD 0 0))

theorem rowGood_iff {a c : ℕ} : rowGood a c = true ↔ good base a.testBit c := by
  let C := base.getD c []
  change C.any _ = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,hl,hd⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hl
    have hi0 : 0 < C.length := by omega
    refine ⟨i,hi,0,hi0,?_⟩
    change val a.testBit (C.getD i 0) ≠ _
    rw [List.getD_eq_getElem C 0 hi, he]
    exact bne_iff_ne.mp hd
  · rintro ⟨p,hp,q,hq,hne⟩
    change p < C.length at hp
    change q < C.length at hq
    have mem (i : ℕ) (hi : i < C.length) : C.getD i 0 ∈ C := by
      rw [List.getD_eq_getElem C 0 hi]; exact List.getElem_mem ..
    by_cases h : val a.testBit (C.getD p 0) = val a.testBit (C.getD 0 0)
    · exact ⟨_,mem q hq,bne_iff_ne.mpr (fun hq' => hne (h.trans hq'.symm))⟩
    · exact ⟨_,mem p hp,bne_iff_ne.mpr h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem privateTable : ∀ c : Fin 12, ∀ a : Fin 1024, (priv c).testBit a = true →
    ∀ d : Fin 12, d.val ≠ c.val → rowGood a d = true := by
  have h : (List.range 12).all (fun c => (List.range 1024).all (fun a =>
    !(priv c).testBit a || (List.range 12).all (fun d => d == c || rowGood a d))) = true := by
    decide +kernel
  intro c a ha d hd
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_range.mpr c.isLt))
    a (List.mem_range.mpr a.isLt)
  simp only [ha,Bool.not_true,Bool.false_or] at h1
  simpa [hd] using List.all_eq_true.mp h1 d (List.mem_range.mpr d.isLt)

theorem privBounds : ∀ c : Fin 12, priv c ≠ 0 ∧ priv c < 2^1024 := by decide +kernel

theorem bit_index {m a w : ℕ} (hm : m < 2^w) (ha : m.testBit a = true) : a < w := by
  by_contra! hh
  have ht := Nat.testBit_eq_false_of_lt (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hh))
  rw [ha] at ht; contradiction

theorem private_row {c a d : ℕ} (hc : c < 12) (ha : (priv c).testBit a = true)
    (hd : d < 12) (hne : d ≠ c) : good base a.testBit d := by
  have hb := bit_index (privBounds ⟨c,hc⟩).2 ha
  exact rowGood_iff.mp (privateTable ⟨c,hc⟩ ⟨a,hb⟩ ha ⟨d,hd⟩ hne)

def pack (A : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => (pack (fun j => A (j+1)) k) * 2 + (A 0).toNat

theorem pack_spec (A : ℕ → Bool) (k : ℕ) :
    pack A k < 2^k ∧ ∀ i < k, (pack A k).testBit i = A i := by
  induction k generalizing A with
  | zero => simp [pack]
  | succ k ih =>
    obtain ⟨hb,hi⟩ := ih (fun j => A (j+1))
    constructor
    · rw [pack, pow_succ]; cases h : A 0 <;> simp [Bool.toNat] <;> omega
    · intro i h
      cases i with
      | zero => rw [pack]; cases hh : A 0 <;> simp [Bool.toNat, Nat.testBit_zero, Nat.add_mod]
      | succ i =>
        rw [pack, Nat.testBit_succ]
        have ht : (A 0).toNat < 2 := by cases A 0 <;> decide
        rw [show (pack (fun j => A (j+1)) k * 2 + (A 0).toNat) / 2 =
          pack (fun j => A (j+1)) k by omega]
        exact hi i (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cover : ∀ a : Fin 2048, ∃ c : Fin 12, rowGood a c = false := by
  have h : (List.range 2048).all (fun a => (List.range 12).any (fun c => !rowGood a c)) =
      true := by decide +kernel
  intro a
  obtain ⟨c,hc,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr a.isLt))
  exact ⟨⟨c,List.mem_range.mp hc⟩,by simpa using he⟩

theorem base_bad : ¬ ∃ A, ∀ c, c < base.length → good base A c := by
  rintro ⟨A,hA⟩
  obtain ⟨hb,hi⟩ := pack_spec A 11
  obtain ⟨c,hc⟩ := cover ⟨pack A 11,hb⟩
  obtain ⟨p,hp,q,hq,hd⟩ := hA c c.isLt
  have ev (j : ℕ) (hj : j < (base.getD c []).length) :
      val (pack A 11).testBit ((base.getD c []).getD j 0) =
        val A ((base.getD c []).getD j 0) := by
    unfold val
    rw [hi _ (bounded c j c.isLt hj)]
  have hg := rowGood_iff.mpr (show good base (pack A 11).testBit c from
    ⟨p,hp,q,hq,fun he => hd ((ev p hp).symm.trans (he.trans (ev q hq)))⟩)
  rw [hc] at hg; contradiction

def img (g : ℕ → ℕ) (f : ℕ → Bool) (l : ℕ) :=
  2 * g (l/2) + ((l%2 == 1) != f (l/2)).toNat

def rewire (g : ℕ → ℕ) (f : ℕ → Bool) : Form := base.map (List.map (img g f))

theorem img_div (g f l) : img g f l / 2 = g (l/2) := by
  unfold img
  have h : ∀ b : Bool, b.toNat < 2 := by decide
  have := h ((l%2 == 1) != f (l/2))
  omega

theorem val_img (g f A a l) (h : A (g (l/2)) = (a.testBit (l/2) != f (l/2))) :
    val A (img g f l) = val (Nat.testBit a) l := by
  unfold val
  rw [img_div,h]
  unfold img
  cases a.testBit (l/2) <;> cases l%2 == 1 <;> cases f (l/2) <;> simp [Bool.toNat, Nat.add_mod]

theorem rew_clause (g f c) : (rewire g f).getD c [] = (base.getD c []).map (img g f) :=
  List.getD_map base [] (List.map (img g f))

theorem rew_lit (g f c p) (hp : p < (base.getD c []).length) :
    ((rewire g f).getD c []).getD p 0 = img g f ((base.getD c []).getD p 0) := by
  rw [rew_clause, List.getD_eq_getElem _ 0 (by simpa using hp), List.getElem_map,
    List.getD_eq_getElem _ 0 hp]

theorem good_rewire {g f a A c} (hc : c < 12) (h : good base (Nat.testBit a) c)
    (ha : ∀ i < 11, A (g i) = (a.testBit i != f i)) : good (rewire g f) A c := by
  obtain ⟨p,hp,q,hq,hd⟩ := h
  have len : ((rewire g f).getD c []).length = (base.getD c []).length := by
    rw [rew_clause,List.length_map]
  refine ⟨p,len.symm ▸ hp,q,len.symm ▸ hq,?_⟩
  rw [rew_lit _ _ _ _ hp, rew_lit _ _ _ _ hq, val_img _ _ _ a _ (ha _ (bounded c p hc hp)),
    val_img _ _ _ a _ (ha _ (bounded c q hc hq))]
  exact hd

def redirect (u v x : ℕ) := if x = v then u else x
def changeFlip (g : ℕ → ℕ) (f : ℕ → Bool) (v : ℕ) (s : Bool) (i : ℕ) :=
  f i != (decide (g i = v) && s)

theorem merged (u v : ℕ) (s : Bool) (g f) :
    merge u v s.toNat (rewire g f) =
      rewire (redirect u v ∘ g) (changeFlip g f v s) := by
  have h (l : ℕ) :
      (if img g f l / 2 = v then 2*u + (img g f l % 2 + s.toNat) % 2 else img g f l) =
        img (redirect u v ∘ g) (changeFlip g f v s) l := by
    rw [img_div]
    by_cases hv : g (l/2) = v
    · simp only [hv, ite_true]
      unfold img changeFlip
      simp only [Function.comp_apply, redirect, hv, ite_true, decide_true, Bool.true_and]
      cases l%2 == 1 <;> cases f (l/2) <;> cases s <;> simp [Bool.toNat, Nat.add_mod]
    · simp [hv, img, changeFlip, redirect]
  simp only [merge, rewire, List.map_map, Function.comp_def]
  congr 1
  funext C
  simp only [Function.comp_def, h]

structure Node where
  rep : ℕ → ℕ
  pool : ℕ
  rank : ℕ
  signs : ℕ

def secondSigns : List ℕ :=
  [13537187161558238,13537187161879917,13537187162430387,14065987593158592,
   14065987593158592,14065987593158592,14348014490213944,13537187161190728,
   13537187161505992,13537187161414656,13537187161185040,14912068284310008,
   13537187161476112,13537187161407936,13537187163029441,13537187161375392,
   13537187161351200,16040175871991288,13537187161185728,13537187162743746,
   13537187162226180,13537189606457344,13537189872795648,13537190405472256,
   14065983534661632,14101717677244864,14665767142300672,15793866072621056,
   13537190938148864,13537190671810560,13537190139133952,14065983534661632,
   14347529109897664,14911578574953472,16039677505273856,31798359205347328,
   13854808582651904,13889924235264000,13960155540488192,13537191219167232,
   13537672540717504,13537676869245952,13537685526511616,13774683551825920,
   13765885594435584,14030386845712384,13995271193100288,13925039887876096,
   13537191219167232,13783483973370304,13783488301898752,13783496959164416,
   9034070449192960,4530468957454336,13783995055603712]

def pairId (i j : ℕ) := j*(j-1)/2+i
def root : Node := ⟨id,full,11,13783960696240000⟩
def side (i j : ℕ) (b : Bool) :=
  let dif := column i ^^^ column j
  if b then dif else full ^^^ dif
def child (t : Node) (i j : ℕ) (b : Bool) : Node :=
  ⟨redirect (t.rep i) (t.rep j) ∘ t.rep, t.pool &&& side i j b,
   t.rank-1,secondSigns.getD (pairId i j) 0⟩

def RankOK (t : Node) := ((Finset.range 11).image t.rep).card ≤ t.rank

theorem child_rank {t i j} (b : Bool) (hr : RankOK t) (hi : i < 11) (hj : j < 11)
    (hne : t.rep i ≠ t.rep j) : RankOK (child t i j b) := by
  let V := (Finset.range 11).image t.rep
  have hjv : t.rep j ∈ V := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have sub : (Finset.range 11).image (child t i j b).rep ⊆ V.erase (t.rep j) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    change redirect (t.rep i) (t.rep j) (t.rep k) ∈ _
    by_cases he : t.rep k = t.rep j
    · simp only [redirect,he,ite_true]
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)⟩
    · simp only [redirect,he,ite_false]
      exact Finset.mem_erase.mpr ⟨he,Finset.mem_image_of_mem _ hk⟩
  have hh := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hjv] at hh
  exact hh.trans (Nat.sub_le_sub_right hr 1)

theorem pass_side {a i j : ℕ} (ha : a < 1024) (hi : i < 11) (hj : j < 11) (b : Bool) :
    (side i j b).testBit a = true → (a.testBit i != a.testBit j) = b := by
  have ci := columns ⟨i,hi⟩ ⟨a,ha⟩
  have cj := columns ⟨j,hj⟩ ⟨a,ha⟩
  change (column i).testBit a = a.testBit i at ci
  change (column j).testBit a = a.testBit j at cj
  cases b <;> simp [side,full,Nat.testBit_xor,ci,cj,ha]

def Fits (t : Node) (g : ℕ → ℕ) (f : ℕ → Bool) : Prop :=
  ∀ a, a < 1024 → t.pool.testBit a = true →
    ∃ A : ℕ → Bool, ∀ i < 11, A (g (t.rep i)) = (a.testBit i != f i)

abbrev Block := Finset ℕ × Finset ℕ

def blocks : List Block :=
  [(Finset.range 12, Finset.range 11),
   (Finset.range 6, Finset.range 7), ({8,9,10,11}, {3,7,8,9,10}),
   ({0,1,2,3,4,5,7,8,10}, {0,1,2,3,4,5,6,7,9,10}),
   ({0,1,2,3,4,5,6,9,10}, {0,1,2,3,4,5,6,7,8,10}),
   ({0,1,2,3,4,5,6,8,11}, {0,1,2,3,4,5,6,7,8,9}),
   ({0,1,2,3,4,5,7,9,11}, {0,1,2,3,4,5,6,8,9,10}),
   ({1,2,4,6,7,8,9,10,11}, {0,1,2,3,5,6,7,8,9,10}),
   ({0,3,4,6,7,8,9,10,11}, {0,1,2,3,4,6,7,8,9,10}),
   ({0,2,5,6,7,8,9,10,11}, {0,1,2,3,4,5,7,8,9,10})]

theorem block_spec (B : Block) (hB : B ∈ blocks) :
    ∀ c ∈ B.1, c < 12 ∧ ∀ p : Fin (base.getD c []).length,
      (base.getD c []).getD p 0 / 2 ∈ B.2 := by
  have h : blocks.all (fun B => decide (∀ c ∈ B.1, c < 12 ∧
    ∀ p : Fin (base.getD c []).length, (base.getD c []).getD p 0 / 2 ∈ B.2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h B hB)

def forced (t : Node) (C : Finset ℕ) := C.filter fun c => priv c &&& t.pool ≠ 0

def defeat (t : Node) := blocks.any fun B => decide ((B.2.image t.rep).card < (forced t B.1).card)

theorem no_zero {t g f} (ht : defeat t = true) (hf : Fits t g f) :
    ¬ zero (rewire (g ∘ t.rep) f) := by
  rintro ⟨X,hX,hbad,hcard⟩
  obtain ⟨B,hB,hlt⟩ := List.any_eq_true.mp ht
  have hl := of_decide_eq_true hlt
  let Y := forced t B.1
  have hsub : Y ⊆ X := by
    intro c hy
    obtain ⟨hc,hn⟩ := Finset.mem_filter.mp hy
    have hc12 := (block_spec B hB c hc).1
    obtain ⟨a,ha⟩ := Nat.exists_testBit_of_ne_zero hn
    rw [Nat.testBit_land, Bool.and_eq_true] at ha
    have hal := bit_index (privBounds ⟨c,hc12⟩).2 ha.1
    obtain ⟨A,hA⟩ := hf a hal ha.2
    by_contra hh
    apply hbad
    refine ⟨A,fun d hd => ?_⟩
    have hd12 : d < 12 := by simpa [rewire,base] using Finset.mem_range.mp (hX hd)
    exact good_rewire hd12 (private_row hc12 ha.1 hd12 (fun he => hh (he ▸ hd))) hA
  have hu : used (rewire (g ∘ t.rep) f) Y ⊆ (B.2.image t.rep).image g := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hp' := Finset.mem_range.mp hp
    rw [rew_clause, List.length_map] at hp'
    rw [rew_lit _ _ _ _ hp',img_div]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      ((block_spec B hB c (Finset.mem_filter.mp hc).1).2 ⟨p,hp'⟩))
  exact (Nat.not_lt_of_ge ((hcard Y hsub).trans ((Finset.card_le_card hu).trans
    Finset.card_image_le))) hl

def fastDefeat (t : Node) :=
  decide (t.rank < privateRows.countP (fun m => decide (m &&& t.pool ≠ 0))) || defeat t

theorem fast_sound {t} (hr : RankOK t) (h : fastDefeat t = true) : defeat t = true := by
  rcases Bool.or_eq_true_iff.mp h with he | he
  · have hc : (forced t (Finset.range 12)).card =
        privateRows.countP (fun m => decide (m &&& t.pool ≠ 0)) := by
      have hl : privateRows = (List.range 12).map priv := by decide +kernel
      have hs : Finset.range 12 = (List.range 12).toFinset := by decide +kernel
      rw [hl,List.countP_map,forced,hs,List.Nodup.card_eq_countP List.nodup_range]
      rfl
    apply List.any_eq_true.mpr
    refine ⟨(Finset.range 12,Finset.range 11),List.mem_cons_self,?_⟩
    apply decide_eq_true
    exact hr.trans_lt (hc ▸ of_decide_eq_true he)
  · exact he

def valid : ℕ → Node → Bool
  | 0,t => fastDefeat t
  | k+1,t => valid k t && (List.range 11).all fun j => (List.range j).all fun i =>
      t.rep i == t.rep j || valid k (child t i j (t.signs.testBit (pairId i j)))

theorem valid_zero {k t} (h : valid k t = true) : fastDefeat t = true := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Bool.and_eq_true_iff.mp h).1

theorem valid_pair {k t i j} (h : valid (k+1) t = true) (hj : j < 11)
    (hij : i < j) (hne : t.rep i ≠ t.rep j) : ∃ b, valid k (child t i j b) = true := by
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j (List.mem_range.mpr hj)
  have b := List.all_eq_true.mp a i (List.mem_range.mpr hij)
  exact ⟨_,by simpa only [beq_eq_false_iff_ne.mpr hne,Bool.false_or] using b⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem strategy : valid 2 root = true := by decide +kernel

theorem parities : ∀ x y d e b : Bool, (x != y) = b →
    ((x != d) != (y != e)) = ((b != d) != e) := by decide

theorem transport : ∀ u v x d s : Bool, (u != v) = s → v = (x != d) →
    u = (x != (d != s)) := by decide

theorem respond {t g f} (hf : Fits t g f) {i j u v : ℕ} (hi : i < 11) (hj : j < 11)
    (huv : u ≠ v) (pairing : (g (t.rep i) = u ∧ g (t.rep j) = v) ∨
      (g (t.rep i) = v ∧ g (t.rep j) = u)) (b : Bool) :
    ∃ (s : Bool) (g' : ℕ → ℕ) (f' : ℕ → Bool), Fits (child t i j b) g' f' ∧
      merge u v s.toNat (rewire (g ∘ t.rep) f) = rewire (g' ∘ (child t i j b).rep) f' := by
  let s := (b != f i) != f j
  let g' := redirect u v ∘ g
  let f' := changeFlip (g ∘ t.rep) f v s
  have same : redirect u v (g (t.rep i)) = redirect u v (g (t.rep j)) := by
    rcases pairing with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [h,h',redirect,huv]
  have label : g' ∘ (child t i j b).rep = redirect u v ∘ (g ∘ t.rep) := by
    funext k
    change redirect u v (g (redirect (t.rep i) (t.rep j) (t.rep k))) = _
    by_cases h : t.rep k = t.rep j
    · simpa [redirect, h,Function.comp_apply] using same
    · simp [redirect,h,Function.comp_apply]
  refine ⟨s,g',f',?_,?_⟩
  · intro a ha hr
    change (t.pool &&& side i j b).testBit a = true at hr
    rw [Nat.testBit_land,Bool.and_eq_true] at hr
    obtain ⟨hr',he⟩ := hr
    obtain ⟨A,hA⟩ := hf a ha hr'
    have hh := parities _ _ (f i) (f j) b (pass_side ha hi hj b he)
    have hp : (A u != A v) = s := by
      have aux : (A (g (t.rep i)) != A (g (t.rep j))) = s := by
        rw [hA i hi,hA j hj]; exact hh
      rcases pairing with ⟨ei,ej⟩ | ⟨ei,ej⟩
      · rwa [ei,ej] at aux
      · rw [ei,ej] at aux
        have comm : ∀ x y : Bool, (x != y) = (y != x) := by decide
        exact (comm _ _).trans aux
    refine ⟨A,fun k hk => ?_⟩
    change A ((g' ∘ (child t i j b).rep) k) = _
    rw [label]
    have hold := hA k hk
    by_cases e : g (t.rep k) = v
    · rw [e] at hold
      simpa [Function.comp_apply,redirect,e,f',changeFlip] using transport _ _ _ _ _ hp hold
    · simpa [Function.comp_apply,redirect,e,f',changeFlip] using hold
  · rw [label]; exact merged u v s (g ∘ t.rep) f

theorem skip {t g f u v} (hf : Fits t g f)
    (hn : ¬ ((∃ i < 11, g (t.rep i) = u) ∧ ∃ j < 11, g (t.rep j) = v)) :
    Fits t (redirect u v ∘ g) f := by
  intro a ha hr
  obtain ⟨A,hA⟩ := hf a ha hr
  by_cases hu : ∃ i < 11, g (t.rep i) = u
  · refine ⟨A,fun i hi => ?_⟩
    have hv : g (t.rep i) ≠ v := fun h => hn ⟨hu,i,hi,h⟩
    simpa [redirect,hv] using hA i hi
  · refine ⟨fun x => if x = u then A v else A x,fun i hi => ?_⟩
    have eu : g (t.rep i) ≠ u := fun h => hu ⟨i,hi,h⟩
    by_cases ev : g (t.rep i) = v <;> simpa [redirect,eu,ev] using hA i hi

theorem obstruct {k t g f} (h : valid k t = true) (hr : RankOK t) (hf : Fits t g f) :
    ¬ game k (rewire (g ∘ t.rep) f) := by
  induction k generalizing t g f with
  | zero => exact no_zero (fast_sound hr h) hf
  | succ k ih =>
    rintro (hz | ⟨u,v,huv,h0,h1⟩)
    · exact no_zero (fast_sound hr (valid_zero h)) hf hz
    · by_cases hp : (∃ i < 11, g (t.rep i) = u) ∧ ∃ j < 11, g (t.rep j) = v
      · obtain ⟨⟨i,hi,ei⟩,j,hj,ej⟩ := hp
        have ord : ∃ x y : ℕ, y < 11 ∧ x < y ∧
            ((g (t.rep x) = u ∧ g (t.rep y) = v) ∨ (g (t.rep x) = v ∧ g (t.rep y) = u)) := by
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact ⟨i,j,hj,hij,Or.inl ⟨ei,ej⟩⟩
          · exact False.elim (huv (ei.symm.trans ej))
          · exact ⟨j,i,hi,hji,Or.inr ⟨ej,ei⟩⟩
        obtain ⟨x,y,hy,hxy,es⟩ := ord
        have ed : t.rep x ≠ t.rep y := by
          intro he
          rcases es with ⟨ex,ey⟩ | ⟨ex,ey⟩ <;> rw [he,ey] at ex <;> exact huv (by first | exact ex | exact ex.symm)
        obtain ⟨b,hb⟩ := valid_pair h hy hxy ed
        obtain ⟨s,g',f',hs,he⟩ := respond hf (hxy.trans hy) hy huv es b
        have nh := ih hb (child_rank b hr (hxy.trans hy) hy ed) hs
        rw [← he] at nh
        cases s
        · exact nh h0
        · exact nh h1
      · have hs := skip hf hp
        have nh := ih (Bool.and_eq_true_iff.mp h).1 hr hs
        have he := merged u v false (g ∘ t.rep) f
        have ef : changeFlip (g ∘ t.rep) f v false = f := by funext i; simp [changeFlip]
        rw [ef] at he
        exact nh (he ▸ h0)

theorem hard : ¬ game 2 base := by
  have hf : Fits root id (fun _ => false) := by
    intro a _ _; exact ⟨a.testBit, fun _ _ => by simp [root]⟩
  have he : img (id ∘ root.rep) (fun _ => false) = id := by
    funext l
    by_cases h : l % 2 = 1 <;> simp [img,root,h,Bool.toNat] <;> omega
  have hr : RankOK root := by simp [RankOK,root]
  have hh := obstruct strategy hr hf
  rw [rewire,he] at hh
  simpa using hh

end PEqualNP.Outside.L_lib_26131

open PEqualNP.Outside.L_lib_26131

theorem PEqualNP.Outside.L_lib_26131 : (∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let z0 : List (List ℕ) → Prop := fun F =>
    ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
      ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
  let mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
    F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
  let gt : ℕ → List (List ℕ) → Prop := fun T =>
    Nat.rec (motive := fun _ => List (List ℕ) → Prop) (fun F => z0 F)
      (fun _ ih F => z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ ih (mg u v 0 F) ∧ ih (mg u v 1 F)) T
  n ≤ 12 ∧
  (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ gt 2 Cl) := by
  refine ⟨base,11,by decide,?_,?_,base_bad,?_,rfl,hard⟩
  · simp only [allFin]
    decide +kernel
  · simp only [allFin,exFin]
    decide +kernel
  · intro c hc
    obtain ⟨a,ha⟩ := Nat.exists_testBit_of_ne_zero (privBounds ⟨c,hc⟩).1
    exact ⟨a.testBit,fun d hd hne => private_row hc ha hd hne⟩
