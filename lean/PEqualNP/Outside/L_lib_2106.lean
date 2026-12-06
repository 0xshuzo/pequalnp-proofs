import PEqualNP.Defs
import Mathlib.Data.Finset.Interval

namespace PEqualNP.Outside.L_lib_2106

open Finset

abbrev Word (n : Nat) := Finset (Fin n)

private noncomputable def rows {n} (P : Word n → Prop) : Finset (Word n) := by
  classical exact univ.filter P

@[simp] private theorem mem_rows {n} {P : Word n → Prop} {x} :
    x ∈ rows P ↔ P x := by classical simp [rows]

private theorem total {n} : (univ : Finset (Word n)).card = 2^n := by
  simp [Word]

private theorem splitCount {n} (s : Word n) (P : Word n → Prop)
    (h : ∀ x, P x ↔ P (x \ s)) :
    (rows P).card = (rows (fun x => P x ∧ Disjoint x s)).card * 2^s.card := by
  classical
  rw [← card_powerset, ← card_product]
  apply card_nbij' (fun x => (x \ s, x ∩ s)) (fun p => p.1 ∪ p.2)
  · intro x hx
    simp only [SetLike.mem_coe, mem_product, mem_rows, mem_powerset] at *
    exact ⟨⟨(h x).mp hx, disjoint_sdiff_self_left⟩, inter_subset_right⟩
  · rintro ⟨x,t⟩ ht
    simp only [SetLike.mem_coe, mem_product, mem_rows, mem_powerset] at *
    apply (h _).mpr
    have he : (x ∪ t) \ s = x := by
      ext a; simp only [mem_sdiff, mem_union]; grind [Finset.disjoint_left]
    simpa [he] using ht.1.1
  · intro x _
    ext a; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨x,t⟩ ht
    simp only [SetLike.mem_coe, mem_product, mem_rows, mem_powerset] at ht
    apply Prod.ext <;> ext a <;> simp only [mem_sdiff, mem_union, mem_inter] <;>
      grind [Finset.disjoint_left]

private theorem hitCount {n} (s : Word n) :
    (rows (fun x => s ⊆ x)).card = 2^(n-s.card) := by
  have he : rows (fun x => s ⊆ x) = Icc s univ := by ext; simp
  rw [he, card_Icc_finset (subset_univ _)]; simp

private def block {n b : Nat} (hn : b*2^b+3 ≤ n) (t : Fin (2^b)) : Word n :=
  univ.map ⟨fun a : Fin b => ⟨b*t.val+a.val, by
    have h := Nat.mul_le_mul_left b t.isLt
    rw [Nat.mul_succ] at h; omega⟩,
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private theorem coord {n b} {hn : b*2^b+3 ≤ n} {t : Fin (2^b)} {a : Fin n}
    (h : a ∈ block hn t) : b*t.val ≤ a.val ∧ a.val < b*(t.val+1) := by
  obtain ⟨u, _, hu⟩ := mem_map.mp h
  subst a
  change b*t.val ≤ b*t.val+u.val ∧ b*t.val+u.val < b*(t.val+1)
  rw [Nat.mul_add]; omega

private theorem uniqueBlock {n b} {hn : b*2^b+3 ≤ n} {t u : Fin (2^b)} {a : Fin n}
    (ht : a ∈ block hn t) (hu : a ∈ block hn u) : t = u := by
  have ht' := coord ht
  have hu' := coord hu
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_left b (show t.val+1 ≤ u.val from h); omega
  · have := Nat.mul_le_mul_left b (show u.val+1 ≤ t.val from h); omega

private def hit {n b} (hn : b*2^b+3 ≤ n) (l : Nat) (x : Word n) : Prop :=
  ∃ t : Fin (2^b), t.val < l ∧ block hn t ⊆ x

private theorem blockCard {n b} (hn : b*2^b+3 ≤ n) (t : Fin (2^b)) :
    (block hn t).card = b := by simp [block]

private theorem step {n b} (hn : b*2^b+3 ≤ n) (l : Nat) (hl : l < 2^b) :
    let a := (rows (hit hn l)).card
    let c := (rows (hit hn (l+1))).card
    a ≤ c ∧ (c-a)*2^b = 2^n-a := by
  classical
  let t : Fin (2^b) := ⟨l,hl⟩
  let s := block hn t
  let P := fun x => ¬hit hn l x
  have inv (x : Word n) : P x ↔ P (x \ s) := by
    apply not_congr
    constructor
    · rintro ⟨u,hu,hux⟩
      refine ⟨u,hu,fun a ha => mem_sdiff.mpr ⟨hux ha,fun hh => ?_⟩⟩
      have he : u = t := uniqueBlock ha hh
      subst u; exact (Nat.lt_irrefl l hu)
    · rintro ⟨u,hu,hux⟩; exact ⟨u,hu,hux.trans sdiff_subset⟩
  have sub : rows (hit hn l) ⊆ rows (hit hn (l+1)) := by
    intro x hx; obtain ⟨u,hu,hux⟩ := mem_rows.mp hx
    exact mem_rows.mpr ⟨u,by omega,hux⟩
  refine ⟨card_le_card sub, ?_⟩
  have he : rows (hit hn (l+1)) \ rows (hit hn l) = rows (fun x => P x ∧ s ⊆ x) := by
    ext x; simp only [mem_sdiff, mem_rows]
    constructor
    · rintro ⟨⟨u,hu,hs⟩,hnx⟩
      have hul : ¬u.val < l := fun hh => hnx ⟨u,hh,hs⟩
      have hut : u = t := Fin.ext (by change u.val = l; omega)
      exact ⟨hnx,by simpa only [s, ← hut] using hs⟩
    · rintro ⟨hx,hs⟩; exact ⟨⟨t,Nat.lt_succ_self _,hs⟩,hx⟩
  have hb : (rows (fun x => P x ∧ s ⊆ x)).card =
      (rows (fun x => P x ∧ Disjoint x s)).card := by
    apply card_nbij' (fun x => x \ s) (fun x => x ∪ s)
    · intro x hx
      exact mem_rows.mpr ⟨(inv x).mp (mem_rows.mp hx).1,disjoint_sdiff_self_left⟩
    · intro x hx
      obtain ⟨hp,hd⟩ := mem_rows.mp hx
      apply mem_rows.mpr
      refine ⟨(inv _).mpr ?_,subset_union_right⟩
      simpa [union_sdiff_distrib, sdiff_eq_self_of_disjoint hd] using hp
    · intro x hx; exact sdiff_union_of_subset (mem_rows.mp hx).2
    · intro x hx
      simp [sdiff_eq_self_of_disjoint (mem_rows.mp hx).2]
  have hc : rows P = univ \ rows (hit hn l) := by ext; simp [P]
  have hsplit := splitCount s P inv
  rw [hc,card_sdiff_of_subset (subset_univ _),total,show s.card = b from blockCard hn t] at hsplit
  rw [← card_sdiff_of_subset sub, he,hb,← hsplit]

private theorem bracket (f : Nat → Nat) (d a m : Nat) (h0 : f 0 = 0)
    (hs : ∀ k < d, f (k+1) ≤ f k + a) (hm : m ≤ f d) :
    ∃ i ≤ d, ∃ j ≤ d, f i ≤ m ∧ m ≤ f j ∧ f j ≤ f i + a := by
  induction d with
  | zero => exact ⟨0,by omega,0,by omega,by omega,hm,by omega⟩
  | succ d ih =>
    by_cases h : m ≤ f d
    · obtain ⟨i,hi,j,hj,hh⟩ := ih (fun k hk => hs k (by omega)) h
      exact ⟨i,by omega,j,by omega,hh⟩
    · exact ⟨d,by omega,d+1,by omega,by omega,hm,hs d (by omega)⟩

private theorem rounded {n b} (hn : b*2^b+3 ≤ n) (m : Nat) (hm : m ≤ 2^n) :
    ∃ l : Nat, ∃ c : Bool,
      let P := fun x => (hit hn l x ↔ c = true)
      m ≤ (rows P).card ∧ (rows P).card ≤ m + 2^(n-b) := by
  classical
  let f := fun k => (rows (hit hn k)).card
  let D := 2^b
  let N := 2^n
  have hD : 0 < D := pow_pos (by decide) _
  have hb : b ≤ n := by have := Nat.mul_le_mul_left b (show 1 ≤ 2^b from hD); omega
  have hN : 2^(n-b)*D = N := by dsimp [N,D]; rw [← pow_add, Nat.sub_add_cancel hb]
  have h0 : f 0 = 0 := by
    have he : rows (hit hn 0) = ∅ := by ext; simp [hit]
    simp [f,he]
  have hstep (k) (hk : k < D) : f k ≤ f (k+1) ∧ (f (k+1)-f k)*D = N-f k := step hn k hk
  have hbound (k) : f k ≤ N := (card_le_card (subset_univ _)).trans_eq total
  have hs (k) (hk : k < D) : f (k+1) ≤ f k + 2^(n-b) := by
    have hh := (hstep k hk).2
    have hle : (f (k+1)-f k)*D ≤ 2^(n-b)*D := by omega
    have := Nat.le_of_mul_le_mul_right hle hD; omega
  have hhalf : N ≤ 2*f D := by
    by_contra! h
    have mono (k) (hk : k ≤ D) : f k ≤ f D := by
      apply card_le_card
      intro x hx
      obtain ⟨u,hu,hux⟩ := mem_rows.mp hx
      exact mem_rows.mpr ⟨u,by omega,hux⟩
    have grow (k) (hk : k ≤ D) : k*N ≤ 2*(f k * D) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < D := by omega
        have hprev := ih hk'.le
        have hmk := mono k hk'.le
        obtain ⟨h1,h2⟩ := hstep k hk'
        rw [Nat.sub_mul] at h2
        have := Nat.mul_le_mul_right D h1
        rw [Nat.succ_mul]; omega
    have hh := grow D le_rfl
    rw [Nat.mul_comm D N, ← Nat.mul_assoc] at hh
    exact h.not_ge (Nat.le_of_mul_le_mul_right hh hD)
  by_cases h : m ≤ f D
  · obtain ⟨i,_,j,_,h1,h2,h3⟩ := bracket f D _ m h0 hs h
    refine ⟨j,true,?_⟩
    simpa [f] using And.intro h2 (show f j ≤ m + 2^(n-b) by omega)
  · obtain ⟨i,_,j,_,h1,h2,h3⟩ := bracket f D _ (N-m) h0 hs (by omega)
    have he : rows (fun x => hit hn i x ↔ false = true) = univ \ rows (hit hn i) := by ext; simp
    refine ⟨i,false,?_⟩
    dsimp only
    rw [he,card_sdiff_of_subset (subset_univ _),total]
    change m ≤ N-f i ∧ N-f i ≤ m + _
    change m ≤ N at hm
    omega

private theorem spare {n b} (hn : b*2^b+3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ ∀ t, k ∉ block hn t := by
  let a : Fin n := ⟨b*2^b,by omega⟩
  let d : Fin n := ⟨b*2^b+1,by omega⟩
  let e : Fin n := ⟨b*2^b+2,by omega⟩
  have ad : a ≠ d := by simp [a,d,Fin.ext_iff]
  have ae : a ≠ e := by simp [a,e,Fin.ext_iff]
  have de : d ≠ e := by simp [d,e,Fin.ext_iff]
  have aux (k : Fin n) (h : b*2^b ≤ k.val) (t) : k ∉ block hn t := by
    intro ht
    have hh := (coord ht).2
    have := Nat.mul_le_mul_left b (show t.val+1 ≤ 2^b from t.isLt); omega
  have choice : ∃ k ∈ ({a,d,e} : Word n), k ≠ i ∧ k ≠ j := by
    by_cases h : a ≠ i ∧ a ≠ j
    · exact ⟨a,by simp,h⟩
    by_cases h' : d ≠ i ∧ d ≠ j
    · exact ⟨d,by simp,h'⟩
    exact ⟨e,by simp,by grind⟩
  obtain ⟨k,hk,hki,hkj⟩ := choice
  refine ⟨k,hki,hkj,aux k ?_⟩
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> simp [a,d,e]

private theorem hitErase {n b} {hn : b*2^b+3 ≤ n} {k : Fin n}
    (hk : ∀ t, k ∉ block hn t) (l) (x : Word n) :
    hit hn l x ↔ hit hn l (x \ {k}) := by
  constructor
  · rintro ⟨u,hu,hs⟩
    refine ⟨u,hu,fun a ha => mem_sdiff.mpr ⟨hs ha,?_⟩⟩
    simp only [mem_singleton]; rintro rfl; exact hk u ha
  · rintro ⟨u,hu,hs⟩; exact ⟨u,hu,hs.trans sdiff_subset⟩

private theorem stock {n} (P : Word n → Prop) (k : Fin n)
    (h : ∀ x, P x ↔ P (x \ {k})) :
    2*(rows (fun x => P x ∧ x.card % 2 = 0)).card ≤ (rows P).card := by
  classical
  rw [splitCount {k} P h,card_singleton,pow_one,Nat.mul_comm 2]
  apply Nat.mul_le_mul_right
  apply card_le_card_of_injOn (fun x => x \ {k})
  · intro x hx
    exact mem_rows.mpr ⟨(h x).mp (mem_rows.mp hx).1,disjoint_sdiff_self_left⟩
  · intro x hx y hy he
    change x \ {k} = y \ {k} at he
    have hx' := (mem_rows.mp hx).2
    have hy' := (mem_rows.mp hy).2
    have hc := congrArg Finset.card he
    rw [sdiff_singleton_eq_erase,sdiff_singleton_eq_erase] at hc
    by_cases h1 : k ∈ x <;> by_cases h2 : k ∈ y
    · simpa [sdiff_singleton_eq_erase,insert_erase h1,insert_erase h2] using congrArg (insert k) he
    · rw [card_erase_add_one h1 |>.symm] at hx'
      rw [erase_eq_of_notMem h2] at hc; omega
    · rw [card_erase_add_one h2 |>.symm] at hy'
      rw [erase_eq_of_notMem h1] at hc; omega
    · simpa [sdiff_singleton_eq_erase,erase_eq_of_notMem h1,erase_eq_of_notMem h2] using he

private def core {n} (s : Word n) (P : Word n → Prop) (x : Word n) :=
  ∀ y, y \ s = x \ s → P y

private theorem coreCount {n} (P : Word n → Prop) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    let A := rows (fun x => P x ∧ x.card % 2 = 0)
    (rows (core {i,j,k} P)).card ≤ 8*(rows (fun x => i ∉ x ∧ j ∉ x ∧
      x ∈ A ∧ insert i (insert j x) ∈ A)).card := by
  classical
  let s : Word n := {i,j,k}
  have hs : s.card = 3 := by simp [s,hij,hki.symm,hkj.symm]
  have inv (x) : core s P x ↔ core s P (x \ s) := by simp [core]
  dsimp only
  rw [splitCount s _ inv,hs,show (2:Nat)^3=8 by decide,Nat.mul_comm 8]
  apply Nat.mul_le_mul_right
  let fixup (x : Word n) := if x.card % 2 = 0 then x else insert k x
  have spec (x : Word n) (hd : Disjoint x s) :
      (fixup x).card % 2 = 0 ∧ i ∉ fixup x ∧ j ∉ fixup x ∧ fixup x \ s = x := by
    have hi : i ∉ x := fun hh => disjoint_left.mp hd hh (by simp [s])
    have hj : j ∉ x := fun hh => disjoint_left.mp hd hh (by simp [s])
    have hk : k ∉ x := fun hh => disjoint_left.mp hd hh (by simp [s])
    by_cases hp : x.card % 2 = 0
    · simp [fixup,hp,hi,hj,sdiff_eq_self_of_disjoint hd]
    · have he : insert k x \ s = x := by
        ext a; simp only [mem_sdiff,mem_insert,s,mem_singleton]; grind
      simp [fixup,hp,hi,hj,hki.symm,hkj.symm,he,card_insert_of_notMem hk]; omega
  apply card_le_card_of_injOn fixup
  · intro x hx
    obtain ⟨hc,hd⟩ := mem_rows.mp hx
    obtain ⟨hp,hi,hj,he⟩ := spec x hd
    apply mem_rows.mpr
    refine ⟨hi,hj,mem_rows.mpr ⟨hc _ (by rw [he,sdiff_eq_self_of_disjoint hd]),hp⟩,
      mem_rows.mpr ⟨hc _ ?_,?_⟩⟩
    · rw [sdiff_eq_self_of_disjoint hd]
      apply Eq.trans _ he
      ext a; simp only [mem_sdiff,mem_insert,s,mem_singleton]; tauto
    · rw [card_insert_of_notMem (by simpa [hij] using hi),card_insert_of_notMem hj]; omega
  · intro x hx y hy he
    have h1 := (spec x (mem_rows.mp hx).2).2.2.2
    have h2 := (spec y (mem_rows.mp hy).2).2.2.2
    rw [he,h2] at h1; exact h1.symm

private theorem robust {n b} (hn : b*2^b+3 ≤ n) (l) (c : Bool) (i j k : Fin n)
    (hk : ∀ t, k ∉ block hn t) :
    let P := fun x => hit hn l x ↔ c = true
    (rows P).card ≤ (rows (core {i,j,k} P)).card + 4*2^(n-b) := by
  classical
  let s : Word n := {i,j,k}
  let pair : Word n := {i,j}
  let idx (a : Fin n) : Fin (2^b) :=
    if h : ∃ t, a ∈ block hn t then h.choose else ⟨0,by positivity⟩
  have idx_eq {a t} (h : a ∈ block hn t) : idx a = t := by
    have hex : ∃ u, a ∈ block hn u := ⟨t,h⟩
    simpa [idx,hex] using uniqueBlock hex.choose_spec h
  let bad (t : Fin (2^b)) := rows (fun x => block hn t \ pair ⊆ x)
  let P := fun x => hit hn l x ↔ c = true
  have sub : rows P ⊆ rows (core s P) ∪ (bad (idx i) ∪ bad (idx j)) := by
    intro x hx
    by_cases hbad : x ∈ bad (idx i) ∪ bad (idx j)
    · exact mem_union_right _ hbad
    refine mem_union_left _ (mem_rows.mpr (fun y he => ?_))
    have eqHit : hit hn l y ↔ hit hn l x := by
      have transfer (v w : Word n) (hv : v \ s = x \ s) (hw : w \ s = x \ s)
          (hh : hit hn l v) : hit hn l w := by
        obtain ⟨t,ht,hv'⟩ := hh
        have extMem {z : Fin n} (hz : z ∈ block hn t) (ho : z ∉ pair) :
            z ∈ x ∧ z ∈ w := by
          have hz' : z ∉ s := by
            simp only [s,mem_insert,mem_singleton]
            simp only [pair,mem_insert,mem_singleton] at ho
            grind
          have hm : z ∈ v \ s := mem_sdiff.mpr ⟨hv' hz,hz'⟩
          rw [hv] at hm
          exact ⟨(mem_sdiff.mp hm).1,(mem_sdiff.mp (hw ▸ hm : z ∈ w \ s)).1⟩
        have hbad' : x ∈ bad t := mem_rows.mpr (fun z hz =>
          (extMem (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2).1)
        refine ⟨t,ht,fun z hz => ?_⟩
        by_cases ho : z ∈ pair
        · simp only [pair,mem_insert,mem_singleton] at ho
          rcases ho with rfl | rfl
          · exact (hbad (mem_union_left _ (idx_eq hz ▸ hbad'))).elim
          · exact (hbad (mem_union_right _ (idx_eq hz ▸ hbad'))).elim
        · exact (extMem hz ho).2
      exact ⟨transfer y x he rfl, transfer x y rfl he⟩
    exact eqHit.trans (mem_rows.mp hx)
  have bound (t : Fin (2^b)) (m : Nat) (h : b ≤ (block hn t \ pair).card + m) :
      (bad t).card ≤ 2^m * 2^(n-b) := by
    rw [show (bad t).card = 2^(n-(block hn t \ pair).card) from hitCount _,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hbase (t : Fin (2^b)) := card_sdiff_add_card_inter (block hn t) pair
  have hcount : (bad (idx i) ∪ bad (idx j)).card ≤ 4*2^(n-b) := by
    by_cases he : idx i = idx j
    · rw [he,union_idempotent]
      apply bound _ 2
      have hh := hbase (idx j)
      rw [blockCard] at hh
      have hle := card_le_card (inter_subset_right (s₁ := block hn (idx j)) (s₂ := pair))
      have hp : pair.card ≤ 2 := (card_insert_le _ _).trans (by simp)
      omega
    · have one (a d : Fin n) (had : idx a ≠ idx d) (hp : pair = {a,d}) :
          (bad (idx a)).card ≤ 2*2^(n-b) := by
        apply bound _ 1
        have hh := hbase (idx a)
        rw [blockCard] at hh
        have hsub : block hn (idx a) ∩ pair ⊆ {a} := by
          intro z hz
          obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
          rw [hp,mem_insert,mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · simp
          · exact (had (idx_eq hz1).symm).elim
        have := card_le_card hsub
        simp only [card_singleton] at this; omega
      have h1 := one i j he rfl
      have h2 := one j i (Ne.symm he) (by ext; simp [pair,or_comm])
      exact (card_union_le _ _).trans (by omega)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  exact hh.trans (Nat.add_le_add_left hcount _)

end PEqualNP.Outside.L_lib_2106

open PEqualNP.Outside.L_lib_2106

theorem PEqualNP.Outside.L_lib_2106 : (∀ n b : Nat, 0 < b → b*2^b+3 ≤ n →
  let W := Finset (Fin n)
  let q := 2^(n-3)
  ∀ r : Nat, r ≤ q →
    ∃ A : Finset W, (∀ x ∈ A, x.card % 2 = 0) ∧
      2^b * A.card ≤ 2^b * (4*r) + 20*q ∧
      ∀ i j : Fin n, i < j →
        r ≤ (Finset.univ.filter (fun x : W => i ∉ x ∧ j ∉ x ∧
          x ∈ A ∧ insert i (insert j x) ∈ A)).card) := by
  classical
  intro n b _ hn
  dsimp only
  intro r hr
  let D := 2^b
  let U := 2^(n-b)
  let q := 2^(n-3)
  have hD : 0 < D := pow_pos (by decide) _
  have hb : b ≤ n := by have := Nat.mul_le_mul_left b (show 1 ≤ 2^b from hD); omega
  have hq : 8*q = 2^n := by
    change 2^3 * 2^(n-3) = _
    rw [← pow_add,show 3+(n-3)=n by omega]
  have hu : D*U = 8*q := by
    dsimp only [D,U]; rw [hq,← pow_add,show b+(n-b)=n by omega]
  change r ≤ q at hr
  have choice : ∃ P : Word n → Prop, (rows P).card ≤ 8*r + 5*U ∧
      (∀ k, (∀ t, k ∉ block hn t) → ∀ x, P x ↔ P (x \ {k})) ∧
      ∀ i j k, (∀ t, k ∉ block hn t) → 8*r ≤ (rows (core {i,j,k} P)).card := by
    by_cases h : 8*r+4*U ≤ 2^n
    · obtain ⟨l,c,hl,hh⟩ := rounded hn _ h
      refine ⟨fun x => hit hn l x ↔ c = true,by dsimp only [U] at *; omega,?_,?_⟩
      · intro k hk x; exact iff_congr (hitErase hk l x) Iff.rfl
      · intro i j k hk
        have he := robust hn l c i j k hk
        dsimp only at he hl
        dsimp only [U] at hl; omega
    · have hall : rows (fun _ : Word n => True) = Finset.univ := by ext; simp
      have hc (s : Word n) : rows (core s (fun _ => True)) = Finset.univ := by ext; simp [core]
      exact ⟨fun _ => True,by rw [hall,total]; omega,fun _ _ _ => Iff.rfl,
        fun i j k _ => by rw [hc,total]; omega⟩
  obtain ⟨P,hc,hinv,hcore⟩ := choice
  let A := rows (fun x => P x ∧ x.card % 2 = 0)
  refine ⟨A,fun x hx => (mem_rows.mp hx).2,?_,?_⟩
  · let z : Fin n := ⟨0,by omega⟩
    obtain ⟨k,_,_,hk⟩ := spare hn z z
    have hs : 2*A.card ≤ (rows P).card := stock P k (hinv k hk)
    have he := Nat.mul_le_mul_left D (hs.trans hc)
    change D*A.card ≤ D*(4*r)+20*q
    nlinarith only [he,hu]
  · intro i j hij
    obtain ⟨k,hki,hkj,hk⟩ := spare hn i j
    have he := (hcore i j k hk).trans (coreCount P hij.ne hki hkj)
    have hh := Nat.le_of_mul_le_mul_left he (by decide)
    convert hh using 2
    ext x; simp [A]
