import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3304_aux

private abbrev P (a b : ℕ) := Fin (a*b+1)
private abbrev X (a b : ℕ) := P a b → Fin a
private abbrev Y (a b : ℕ) := P a b → Fin b
private abbrev Big (a b : ℕ) := {s : Finset (P a b) // s.card = a+1}
private abbrev C (a : ℕ) := Nat.choose (a+1) 2
private abbrev N (a b : ℕ) := Nat.choose (a*b+1) (a+1)
private abbrev Pairs {I : Type} [DecidableEq I] (s : Finset I) := (↑(s.powersetCard 2) : Type)

private def mono {I J : Type} (f : I → J) (s : Finset I) :=
  ∀ u ∈ s, ∀ v ∈ s, f u = f v

private def valid {a b : ℕ} (x : X a b) (y : Y a b) (p : P a b × P a b) :=
  p.1 ≠ p.2 ∧ x p.1 = x p.2 ∧ y p.1 = y p.2

private def Works {a b : ℕ} (D : Set (Y a b)) (h k : ℕ) :=
  ∃ (ask : D → Fin h) (reply : Fin h → X a b → Fin k) (out : D → Fin k → P a b × P a b),
    ∀ x y, valid x y.val (out y (reply (ask y) x))

private def block {a b : ℕ} (y : Y a b) (i : Fin b) : Finset (P a b) :=
  Finset.univ.filter fun u => y u = i

private theorem mem_block {a b : ℕ} (y : Y a b) (i : Fin b) (p : P a b) :
    p ∈ block y i ↔ y p = i := by simp [block]

private def balanced {a b : ℕ} (y : Y a b) := ∀ i, a ≤ (block y i).card

private def keys {a b : ℕ} (D : Set (Y a b)) : Set (Big a b) :=
  {s | ∃ y : D, ∃ i, s.val = block y.val i}

private def large {a b : ℕ} (D : Set (Y a b)) : Set (Set (P a b)) :=
  {s | s.ncard = a+1 ∧ ∃ y ∈ D, ∃ i : Fin b, s = {u | y u = i}}

private theorem block_sum {a b : ℕ} (y : Y a b) :
    (∑ i : Fin b, (block y i).card) = a*b+1 := by
  unfold block
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem unique_big {a b : ℕ} (y : Y a b) (hy : balanced y) {i : Fin b}
    (hi : (block y i).card = a+1) (j : Fin b) (hj : j ≠ i) :
    (block y j).card ≤ a := by
  classical
  let c (l : Fin b) := (block y l).card - a
  have hc (l : Fin b) : (block y l).card = a+c l := by
    have hl := hy l
    dsimp [c]
    omega
  have hs := block_sum y
  simp only [hc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id] at hs
  have htot : (∑ l, c l) = 1 := by rw [Nat.mul_comm b a] at hs; omega
  have hci : c i = 1 := by simp [c,hi]
  have hjc : c j ≤ ∑ l ∈ (Finset.univ : Finset (Fin b)).erase i, c l :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  have he := Finset.sum_erase_add Finset.univ c (Finset.mem_univ i)
  rw [hci,htot] at he
  rw [hc j]
  omega

private theorem big_block {a b : ℕ} (y : Y a b) : ∃ i, a+1 ≤ (block y i).card := by
  classical
  by_contra! h
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin b))) => Nat.le_of_lt_succ (h i))
  simp [block_sum y,Nat.mul_comm] at hs

private theorem exact_big {a b : ℕ} (y : Y a b) (hy : balanced y) :
    ∃ i, (block y i).card = a+1 := by
  classical
  obtain ⟨i,hi⟩ := big_block y
  refine ⟨i,le_antisymm ?_ hi⟩
  have hsum := Finset.sum_erase_add Finset.univ (fun j => (block y j).card) (Finset.mem_univ i)
  rw [block_sum y] at hsum
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b)).erase i)
    (fun j _ => hy j)
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hle
  have hb : 0 < b := Nat.zero_lt_of_lt i.isLt
  have he : (b-1)*a+a = a*b := by
    have h : b-1+1 = b := by omega
    calc
      _ = (b-1+1)*a := by ring
      _ = _ := by rw [h,Nat.mul_comm]
  omega

private theorem key_card {a b : ℕ} (D : Set (Y a b)) [Fintype ↥(keys D)] :
    Fintype.card ↥(keys D) = (large D).ncard := by
  classical
  letI : Fintype ↥(large D) := Fintype.ofFinite _
  let Φ (s : ↥(keys D)) : ↥(large D) := ⟨s.val.val,by
    obtain ⟨y,i,hy⟩ := s.property
    refine ⟨by simp [s.val.2],y.val,y.property,i,?_⟩
    rw [hy]
    ext p
    exact mem_block y.val i p⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro s t hst
      apply Subtype.ext
      apply Subtype.ext
      exact Finset.coe_injective (congrArg (fun z : ↥(large D) => z.val) hst)
    · intro t
      obtain ⟨ht,y,hy,i,hi⟩ := t.property
      have he : (↑(block y i) : Set (P a b)) = t.val := by
        rw [hi]
        ext p
        exact mem_block y i p
      have hc : (block y i).card = a+1 := by
        simpa only [← Set.ncard_coe_finset,he] using ht
      exact ⟨⟨⟨block y i,hc⟩,⟨y,hy⟩,i,rfl⟩,Subtype.ext he⟩
  rw [Fintype.card_congr (Equiv.ofBijective Φ hΦ),Set.fintypeCard_eq_ncard]

private theorem big_equiv (a b : ℕ) : Nonempty (Big a b ≃ Fin (N a b)) := by
  let U := (Finset.univ : Finset (P a b)).powersetCard (a+1)
  let e : Big a b ≃ (↑U : Type) :=
    { toFun := fun s => ⟨s.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,s.2⟩⟩
      invFun := fun s => ⟨s.val,(Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.trans (U.equivFinOfCardEq (by simp [U,N]))⟩

private theorem canon {a b : ℕ} (hb : 0 < b) (s : Big a b) :
    ∃ y : Y a b, balanced y ∧ ∃ i, s.val = block y i := by
  classical
  let Z := (⟨0,hb⟩ : Fin b)
  let R := s.valᶜ
  have hab : a*b = (b-1)*a+a := by
    calc
      _ = (b-1+1)*a := by rw [show b-1+1=b by omega,Nat.mul_comm]
      _ = _ := by ring
  let f : (↑R : Type) ≃ Fin (b-1) × Fin a := Fintype.equivOfCardEq (by
    simp only [R,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_prod,s.2]
    omega)
  let shift (i : Fin (b-1)) : Fin b := ⟨i.val+1,by have := i.isLt; omega⟩
  let y (u : P a b) : Fin b :=
    if hu : u ∈ s.val then Z else shift (f ⟨u,Finset.mem_compl.mpr hu⟩).1
  have hz : s.val = block y Z := by
    ext u
    rw [mem_block]
    by_cases hu : u ∈ s.val
    · simp [y,hu]
    · simp only [hu,y,dite_eq_right, false_iff]
      intro he
      have hv := congrArg Fin.val he
      change _ + 1 = 0 at hv
      omega
  refine ⟨y,?_,Z,hz⟩
  intro i
  by_cases hi : i = Z
  · rw [hi,← hz,s.2]
    omega
  have hi0 : 0 < i.val := by
    by_contra! h
    exact hi (Fin.ext (by change i.val = 0; omega))
  let j : Fin (b-1) := ⟨i.val-1,by have := i.isLt; omega⟩
  have hshift : shift j = i := Fin.ext (by change i.val-1+1=i.val; omega)
  let g (c : Fin a) := f.symm (j,c)
  have hg (c : Fin a) : (g c).val ∈ block y i := by
    have hn := Finset.mem_compl.mp (g c).property
    rw [mem_block]
    rw [show y (g c).val = shift (f (g c)).1 from dite_eq_right hn]
    change shift (f (f.symm (j,c))).1 = i
    rw [f.apply_symm_apply]
    exact hshift
  have hg_inj : Function.Injective (fun c : Fin a => (⟨(g c).val,hg c⟩ : ↥(block y i))) := by
    intro c d he
    have huv : g c = g d := Subtype.ext (congrArg (fun p : ↥(block y i) => p.val) he)
    exact congrArg Prod.snd (f.symm.injective huv)
  simpa using Fintype.card_le_of_injective _ hg_inj

private theorem arbitrary_big {a b : ℕ} (y : Y a b) :
    ∃ s : Big a b, mono y s.val := by
  obtain ⟨i,hi⟩ := big_block y
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hi
  exact ⟨⟨s,hc⟩,fun u hu v hv => ((mem_block y i u).mp (hs hu)).trans ((mem_block y i v).mp (hs hv)).symm⟩

private theorem n_pos {a b : ℕ} (hb : 0 < b) : 0 < N a b := by
  apply Nat.choose_pos
  have he := Nat.mul_le_mul_left a (show 1 ≤ b from hb)
  simp only [Nat.mul_one] at he
  omega

private noncomputable def ends {I : Type} [DecidableEq I] (s : Finset I) (h : s.card = 2) : I × I :=
  let ex := Finset.card_eq_two.mp h
  ⟨Classical.choose ex,Classical.choose (Classical.choose_spec ex)⟩

private theorem ends_spec {I : Type} [DecidableEq I] (s : Finset I) (h : s.card = 2) :
    (ends s h).1 ≠ (ends s h).2 ∧ s = {(ends s h).1,(ends s h).2} :=
  Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp h))

private noncomputable def pair {I : Type} [DecidableEq I] {s : Finset I} (p : Pairs s) : I × I :=
  ends p.val (Finset.mem_powersetCard.mp p.property).2

private theorem pair_spec {I : Type} [DecidableEq I] {s : Finset I} (p : Pairs s) :
    (pair p).1 ≠ (pair p).2 ∧ p.val = {(pair p).1,(pair p).2} ∧
    (pair p).1 ∈ s ∧ (pair p).2 ∈ s := by
  have he : (pair p).1 ≠ (pair p).2 ∧ p.val = {(pair p).1,(pair p).2} :=
    ends_spec p.val (Finset.mem_powersetCard.mp p.property).2
  have hs := (Finset.mem_powersetCard.mp p.property).1
  exact ⟨he.1,he.2,hs (by rw [he.2]; simp),hs (by rw [he.2]; simp)⟩

private theorem pair_card {I : Type} [DecidableEq I] (s : Finset I) :
    Fintype.card (Pairs s) = Nat.choose s.card 2 := by
  rw [Fintype.card_coe,Finset.card_powersetCard]

private theorem pair_mono {I J : Type} [DecidableEq I] {s : Finset I} (p : Pairs s)
    (x : I → J) :
    mono x p.val ↔ x (pair p).1 = x (pair p).2 := by
  rw [(pair_spec p).2.1]
  constructor
  · intro h
    exact h _ (by simp) _ (by simp)
  · intro h u hu v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | rfl | exact h | exact h.symm

private theorem pair_exists {I : Type} [DecidableEq I] {a : ℕ} (f : I → Fin a)
    (s : Finset I) (hs : a < s.card) : ∃ p : Pairs s, mono f p.val := by
  classical
  by_contra! h
  have hf : Function.Injective (fun u : (↑s : Type) => f u.val) := by
    intro u v he
    by_contra hne
    have huv : u.val ≠ v.val := fun hv => hne (Subtype.ext hv)
    let p : Pairs s := ⟨{u.val,v.val}, Finset.mem_powersetCard.mpr ⟨by
      intro j hj
      rcases Finset.mem_insert.mp hj with e | e
      · exact e.symm ▸ u.property
      · exact (Finset.mem_singleton.mp e).symm ▸ v.property,
      Finset.card_eq_two.mpr ⟨u.val,v.val,huv,rfl⟩⟩⟩
    apply h p
    intro i hi j hj
    change i ∈ ({u.val,v.val} : Finset I) at hi
    change j ∈ ({u.val,v.val} : Finset I) at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | exact he | exact he.symm
  exact (not_le_of_gt hs) (by simpa using Fintype.card_le_of_injective _ hf)

private def isolated {a b : ℕ} {s : Finset (P a b)} (y : Y a b) (p : Pairs s) (x : X a b) :=
  ∀ u v, u ≠ v → y u = y v → x u = x v → ({u,v} : Finset (P a b)) = p.val

private theorem isolate {a b : ℕ} (ha : 2 ≤ a) (y : Y a b) (hy : balanced y)
    {i : Fin b} (hi : (block y i).card = a+1) (p : Pairs (block y i)) :
    ∃ x, isolated y p x := by
  classical
  let e := pair p
  have he₁ : y e.1 = i := (mem_block _ _ _).mp (pair_spec p).2.2.1
  have he₂ : y e.2 = i := (mem_block _ _ _).mp (pair_spec p).2.2.2
  have hne : e.1 ≠ e.2 := (pair_spec p).1
  let S (j : Fin b) := (block y j).erase e.2
  have hS (j : Fin b) : (S j).card ≤ a := by
    by_cases hj : j = i
    · subst j
      simp [S,Finset.card_erase_of_mem ((mem_block _ _ _).mpr he₂),hi]
    · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (unique_big y hy hi j hj)
  let merge (u : P a b) := if u = e.2 then e.1 else u
  have hl (u : P a b) : merge u ∈ S (y u) := by
    by_cases hu : u = e.2
    · simp [merge,hu,S,hne,mem_block,he₁,he₂]
    · simp [merge,hu,S,mem_block]
  let sub (j : Fin b) (u : (↑(S j) : Type)) : Fin a :=
    Fin.castLE (hS j) ((S j).equivFin u)
  have hinj (j : Fin b) : Function.Injective (sub j) := by
    intro u v huv
    exact (S j).equivFin.injective (Fin.ext (congrArg (fun n : Fin a => n.val) huv))
  let color (j : Fin b) (u : P a b) : Fin a :=
    if hu : u ∈ S j then sub j ⟨u,hu⟩ else ⟨0,by omega⟩
  let x (u : P a b) := color (y u) (merge u)
  refine ⟨x,?_⟩
  intro u v huv hyuv hx
  have hlv : merge v ∈ S (y u) := hyuv.symm ▸ hl v
  change color (y u) (merge u) = color (y v) (merge v) at hx
  rw [← hyuv] at hx
  simp only [color,dite_eq_left (hl u),dite_eq_left hlv] at hx
  have hm : merge u = merge v := congrArg (fun u : (↑(S (y u)) : Type) => u.val) (hinj (y u) hx)
  have hp : p.val = {e.1,e.2} := (pair_spec p).2.1
  by_cases hu : u = e.2 <;> by_cases hv : v = e.2
  · exact (huv (hu.trans hv.symm)).elim
  · have he : v = e.1 := by simpa [merge,hu,hv] using hm.symm
    rw [hu,he,hp,Finset.pair_comm]
  · have he : u = e.1 := by simpa [merge,hu,hv] using hm
    rw [hv,he,hp]
  · exact (huv (by simpa [merge,hu,hv] using hm)).elim

private theorem separate {a b : ℕ} (ha : 2 ≤ a) (y : Y a b) {s : Finset (P a b)}
    (p : Pairs s) (x : X a b) (hx : isolated y p x) (u v : P a b)
    (huv : u ≠ v) (hp : ({u,v} : Finset (P a b)) ≠ p.val) :
    ∃ w, isolated y p w ∧ w u ≠ w v := by
  by_cases he : y u = y v
  · exact ⟨x,hx,fun heq => hp (hx u v huv he heq)⟩
  have ho : ∃ c : Fin a, c ≠ x v := by
    let c₀ : Fin a := ⟨0,by omega⟩
    let c₁ : Fin a := ⟨1,by omega⟩
    by_cases hv : c₀ = x v
    · exact ⟨c₁,fun hh => (by decide : (1 : ℕ) ≠ 0)
        (congrArg Fin.val (hh.trans hv.symm))⟩
    · exact ⟨c₀,hv⟩
  obtain ⟨c,hc⟩ := ho
  let τ := Equiv.swap (x u) c
  let w (i : P a b) : Fin a := if y i = y u then τ (x i) else x i
  refine ⟨w,?_,?_⟩
  · intro j l hjl hyl heq
    apply hx j l hjl hyl
    by_cases hj : y j = y u
    · apply τ.injective
      simpa [w,hj,hyl.symm.trans hj] using heq
    · have hl : y l ≠ y u := fun h => hj (hyl.trans h)
      simpa [w,hj,hl] using heq
  · simpa [w,τ,Ne.symm he] using hc

private theorem mono_pair {I J : Type} [DecidableEq I] (f : I → J) (u v : I) :
    mono f {u,v} ↔ f u = f v := by
  constructor
  · intro h
    exact h _ (by simp) _ (by simp)
  · intro h p hp q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | rfl | exact h | exact h.symm

private def bucket {a b k : ℕ} {s : Finset (P a b)} (out : Fin k → P a b × P a b)
    (p : Pairs s) : Finset (Fin k) :=
  Finset.univ.filter (fun l => {(out l).1,(out l).2} = p.val)

private theorem mem_bucket {a b k : ℕ} {s : Finset (P a b)} (out : Fin k → P a b × P a b)
    (p : Pairs s) (l : Fin k) : l ∈ bucket out p ↔ {(out l).1,(out l).2} = p.val := by simp [bucket]

private theorem first_reply {a b k : ℕ} (ha : 2 ≤ a) (y : Y a b) (hy : balanced y)
    {i : Fin b} (hi : (block y i).card = a+1)
    (f : X a b → Fin k) (out : Fin k → P a b × P a b)
    (hf : ∀ x, valid x y (out (f x))) (t : Pairs (block y i)) :
    1 ≤ (bucket out t).card := by
  obtain ⟨x,hx⟩ := isolate ha y hy hi t
  have hw := hf x
  exact Finset.card_pos.mpr ⟨f x,(mem_bucket _ _ _).mpr (hx _ _ hw.1 hw.2.2 hw.2.1)⟩

private theorem second_reply {a b k : ℕ} (ha : 2 ≤ a) (y z : Y a b) (hy : balanced y)
    {i : Fin b} (hi : (block y i).card = a+1)
    (f : X a b → Fin k) (out out' : Fin k → P a b × P a b)
    (hf : ∀ x, valid x y (out (f x))) (hf' : ∀ x, valid x z (out' (f x)))
    (t : Pairs (block y i)) (ht : ¬ mono z t.val) :
    2 ≤ (bucket out t).card := by
  by_contra! hb
  obtain ⟨x,hx⟩ := isolate ha y hy hi t
  let l := f x
  have hx' := hf x
  have hl : l ∈ bucket out t := (mem_bucket _ _ _).mpr (hx _ _ hx'.1 hx'.2.2 hx'.2.1)
  have hv := hf' x
  let e := out' l
  have he : ({e.1,e.2} : Finset (P a b)) ≠ t.val := by
    intro h
    apply ht
    rw [← h]
    exact (mono_pair z _ _).mpr hv.2.2
  obtain ⟨w,hw,hsep⟩ := separate ha y t x hx e.1 e.2 hv.1 he
  have hp := hf w
  have hwl : f w ∈ bucket out t := (mem_bucket _ _ _).mpr (hw _ _ hp.1 hp.2.2 hp.2.1)
  have hsingle : f w = l := Finset.card_le_one.mp (by omega : (bucket out t).card ≤ 1) _ hwl _ hl
  have hw' := (hf' w).2.1
  rw [hsingle] at hw'
  exact hsep hw'

private theorem reply_total {a b k : ℕ} {s : Finset (P a b)}
    (out : Fin k → P a b × P a b) (T : Finset (Pairs s))
    (h₁ : ∀ t : Pairs s, 1 ≤ (bucket out t).card)
    (h₂ : ∀ t ∈ T, 2 ≤ (bucket out t).card) :
    Fintype.card (Pairs s) + T.card ≤ k := by
  classical
  have hd : ((Finset.univ : Finset (Pairs s)) : Set (Pairs s)).PairwiseDisjoint (bucket out) := by
    intro t _ u _ htu
    apply Finset.disjoint_left.mpr
    intro l hlt hlu
    exact htu (Subtype.ext (((mem_bucket _ _ _).mp hlt).symm.trans ((mem_bucket _ _ _).mp hlu)))
  have hT : (Finset.univ.filter (fun p => p ∈ T)) = T := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    _ = ∑ t : Pairs s, ((1:ℕ) + if t ∈ T then 1 else 0) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
        Finset.sum_boole,Nat.cast_id,hT]
    _ ≤ ∑ t : Pairs s, (bucket out t).card := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      by_cases ht : t ∈ T
      · simpa [ht] using h₂ t ht
      · simpa [ht] using h₁ t
    _ = _ := (Finset.card_biUnion hd).symm
    _ ≤ k := by simpa using Finset.card_le_univ ((Finset.univ : Finset (Pairs s)).biUnion (bucket out))

private noncomputable def split_pairs {a b : ℕ} (z : Y a b) (s : Finset (P a b)) :
    Finset (Pairs s) := by
  classical
  exact Finset.univ.filter (fun p => ¬ mono z p.val)

private theorem split_mem {a b : ℕ} (z : Y a b) (s : Finset (P a b)) (p : Pairs s) :
    p ∈ split_pairs z s ↔ ¬ mono z p.val := by
  simp [split_pairs]

private theorem split_count {a b : ℕ} (z : Y a b) (s : Finset (P a b))
    (hs : s.card = a+1) (h : ¬ mono z s) :
    a ≤ (split_pairs z s).card := by
  classical
  change ¬ (∀ u ∈ s, ∀ v ∈ s, z u = z v) at h
  push_neg at h
  obtain ⟨u,hu,v,hv,huv⟩ := h
  let U := s.filter (fun p => z p = z u)
  let V := s \ U
  have hc : V.card+U.card = a+1 := by simpa [V,hs] using Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ s)
  have hUp : 0 < U.card := Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  have hVp : 0 < V.card := Finset.card_pos.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,
    fun hh => huv (Finset.mem_filter.mp hh).2.symm⟩⟩
  have helement (p : (↑U : Type) × (↑V : Type)) :
      p.1.val ≠ p.2.val ∧ z p.1.val ≠ z p.2.val := by
    have hm := Finset.mem_sdiff.mp p.2.property
    refine ⟨fun he => hm.2 (he ▸ p.1.property),fun he => hm.2
      (Finset.mem_filter.mpr ⟨hm.1,he.symm.trans (Finset.mem_filter.mp p.1.property).2⟩)⟩
  let f (p : (↑U : Type) × (↑V : Type)) : ↥(split_pairs z s) :=
    ⟨⟨{p.1.val,p.2.val},Finset.mem_powersetCard.mpr ⟨by
      intro w hw
      rcases Finset.mem_insert.mp hw with e | e
      · exact e.symm ▸ (Finset.mem_filter.mp p.1.property).1
      · exact (Finset.mem_singleton.mp e).symm ▸ (Finset.mem_sdiff.mp p.2.property).1,
      Finset.card_eq_two.mpr ⟨_,_,(helement p).1,rfl⟩⟩⟩,
      (split_mem _ _ _).mpr (fun hh => (helement p).2 ((mono_pair z _ _).mp hh))⟩
  have hf : Function.Injective f := by
    intro p q he
    have hpq : ({p.1.val,p.2.val} : Finset (P a b)) = {q.1.val,q.2.val} :=
      congrArg (fun w : ↥(split_pairs z s) => w.val.val) he
    have hlo : p.1.val = q.1.val := by
      have hm : p.1.val ∈ ({q.1.val,q.2.val} : Finset (P a b)) := by rw [← hpq]; simp
      rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm :
        p.1.val = q.1.val ∨ p.1.val = q.2.val) with h | h
      · exact h
      · exact ((Finset.mem_sdiff.mp q.2.property).2 (h ▸ p.1.property)).elim
    have hhi : p.2.val = q.2.val := by
      have hm : p.2.val ∈ ({q.1.val,q.2.val} : Finset (P a b)) := by rw [← hpq]; simp
      rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm :
        p.2.val = q.1.val ∨ p.2.val = q.2.val) with h | h
      · exact ((Finset.mem_sdiff.mp p.2.property).2 (h.symm ▸ q.1.property)).elim
      · exact h
    exact Prod.ext (Subtype.ext hlo) (Subtype.ext hhi)
  have hbound : U.card * V.card ≤ (split_pairs z s).card := by
    simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hu' : U.card = (U.card-1)+1 := by omega
  have hv' : V.card = (V.card-1)+1 := by omega
  have he : a ≤ U.card*V.card := by
    calc
      a = (U.card-1)+(V.card-1)+1 := by omega
      _ ≤ ((U.card-1)+1)*((V.card-1)+1) := by nlinarith [Nat.zero_le ((U.card-1)*(V.card-1))]
      _ = U.card*V.card := by rw [← hu',← hv']
  exact he.trans hbound

private theorem common_question {a b k : ℕ} (ha : 2 ≤ a) (y z : Y a b)
    (hy : balanced y) (hz : balanced z) (i j : Fin b)
    (hi : (block y i).card = a+1) (hj : (block z j).card = a+1)
    (f : X a b → Fin k) (out out' : Fin k → P a b × P a b)
    (hf : ∀ x, valid x y (out (f x))) (hf' : ∀ x, valid x z (out' (f x)))
    (hk : k < C a+a) : block y i = block z j := by
  by_contra he
  have hmono : ¬ mono z (block y i) := by
    intro h
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (block y i).card by omega)
    have hsub : block y i ⊆ block z (z u) := fun p hp => (mem_block z _ _).mpr (h p hp u hu)
    have hle := Finset.card_le_card hsub
    have hlabel : z u = j := by
      by_contra hn
      have hl := unique_big z hz hj (z u) hn
      omega
    rw [hlabel] at hsub
    exact he (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hc := split_count z (block y i) hi hmono
  have ht := reply_total out (split_pairs z (block y i)) (first_reply ha y hy hi f out hf)
    (fun p hp => second_reply ha y z hy hi f out out' hf hf' p ((split_mem _ _ _).mp hp))
  rw [pair_card,hi] at ht
  exact (not_le_of_gt hk) (Nat.add_le_add_left hc _ |>.trans ht)


private noncomputable def fil {A : Type} (S : Finset A) (p : A → Prop) :=
  @Finset.filter _ p (fun _ => Classical.propDecidable _) S

private theorem mf {A : Type} {S : Finset A} {p : A → Prop} {x : A} :
    x ∈ fil S p ↔ x ∈ S ∧ p x :=
  @Finset.mem_filter _ p (fun _ => Classical.propDecidable _) S x

private noncomputable def fib {A B : Type} [Fintype A] (f : A → B) (i : B) := fil Finset.univ (fun x => f x = i)

private theorem mfib {A B : Type} [Fintype A] {f : A → B} {x : A} {i : B} :
    x ∈ fib f i ↔ f x = i := by simp only [fib,mf,Finset.mem_univ,true_and]

private theorem fiber_card {A B : Type} [Fintype A] (f : A → B) (i : B) :
    Fintype.card (↥(fib f i)) = ({x | f x = i} : Set A).ncard := by
  rw [Fintype.card_coe,← Set.ncard_coe_finset]
  congr 1
  ext x
  exact mfib

private def rain {P I J : Type} (f : P → I) (y : P → J) :=
  ∀ u v, f u = f v → y u = y v → u = v

private def Mates {P I : Type} [Fintype I] (f g : P → I) :=
  { T : Finset P | T.card = Fintype.card I ∧ Set.InjOn f (T : Set P) ∧ Set.InjOn g (T : Set P) }

private theorem mate_fiber {P I : Type} [Fintype I] (f g : P → I) (T : Finset P)
    (h : T ∈ Mates f g) (i : I) : ∃! x : P, x ∈ T ∧ f x = i := by
  classical
  let F (x : ↥T) := f x.val
  have hi : Function.Injective F := fun a b he => Subtype.ext (h.2.1 a.property b.property he)
  have hs : Function.Surjective F := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (show Fintype.card (↥T) = Fintype.card I by rw [Fintype.card_coe]; exact h.1))).mp hi
  obtain ⟨x,hx⟩ := hs i
  exact ⟨x.val,⟨x.property,hx⟩,fun y hy => h.2.1 hy.1 x.property (hy.2.trans hx.symm)⟩

private theorem regular_factor {P I : Type} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
    (f g : P → I) (b : Nat) (S : Finset P)
    (hf : ∀ i, (fil S (fun x => f x = i)).card = b)
    (hg : ∀ i, (fil S (fun x => g x = i)).card = b) :
    ∃ c : ↥S → Fin b, rain (fun x => f x.val) c ∧ rain (fun x => g x.val) c := by
  classical
  induction b generalizing S with
  | zero =>
    have none (x : ↥S) : False := by
      have hs : x.val ∈ fil S (fun y => f y = f x.val) := mf.mpr ⟨x.property,rfl⟩
      exact Finset.notMem_empty _ ((Finset.card_eq_zero.mp (hf (f x.val))) ▸ hs)
    exact ⟨fun x => (none x).elim,fun x _ _ _ => (none x).elim,fun x _ _ _ => (none x).elim⟩
  | succ b ih =>
    let T (i : I) := (fil S (fun x => f x = i)).image g
    have hH (D : Finset I) : D.card ≤ (D.biUnion T).card := by
      let V := D.biUnion T
      let F := fil S (fun x => f x ∈ D)
      let G := fil S (fun x => g x ∈ V)
      have hsub : F ⊆ G := by
        intro x hx
        have hh := mf.mp hx
        exact mf.mpr ⟨hh.1,Finset.mem_biUnion.mpr ⟨_,hh.2,Finset.mem_image.mpr
          ⟨x,mf.mpr ⟨hh.1,rfl⟩,rfl⟩⟩⟩
      have sumFib (X : P → I) (A : Finset I)
          (h : ∀ i, (fil S (fun x => X x = i)).card = b+1) :
          (fil S (fun x => X x ∈ A)).card = A.card*(b+1) := by
        have hC : fil S (fun x => X x ∈ A) = S.filter (fun x => X x ∈ A) :=
          Finset.filter_congr_decidable _ _ _
        rw [hC,← Finset.sum_card_fiberwise_eq_card_filter S A X]
        calc
          _ = ∑ i ∈ A, (b+1) := Finset.sum_congr rfl fun i _ => by
            rw [← h i]
            exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _).symm
          _ = _ := by simp
      have hh := Finset.card_le_card hsub
      change (fil S (fun x => f x ∈ D)).card ≤ (fil S (fun x => g x ∈ V)).card at hh
      rw [sumFib f D hf,sumFib g V hg] at hh
      exact Nat.le_of_mul_le_mul_right hh (by omega)
    obtain ⟨ϕ,hϕ,hh⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hH
    have hsur : Function.Surjective ϕ := Finite.surjective_of_injective hϕ
    have pick (i : I) : ∃ x ∈ S, f x = i ∧ g x = ϕ i := by
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hh i)
      exact ⟨x,(mf.mp hx).1,(mf.mp hx).2,he⟩
    choose j hj hfj hgj using pick
    let M := Finset.univ.image j
    have hsub : M ⊆ S := fun _ hx => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hj i
    have matchF (i : I) : fil M (fun x => f x = i) = {j i} := by
      ext x
      constructor
      · intro hx
        obtain ⟨j',_,rfl⟩ := Finset.mem_image.mp (mf.mp hx).1
        exact Finset.mem_singleton.mpr (congrArg j ((hfj j').symm.trans (mf.mp hx).2))
      · intro hx
        obtain rfl := Finset.mem_singleton.mp hx
        exact mf.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hfj i⟩
    have matchG (i : I) : (fil M (fun x => g x = i)).card = 1 := by
      obtain ⟨a,rfl⟩ := hsur i
      have he : fil M (fun x => g x = ϕ a) = {j a} := by
        ext x
        constructor
        · intro hx
          obtain ⟨j',_,rfl⟩ := Finset.mem_image.mp (mf.mp hx).1
          exact Finset.mem_singleton.mpr (congrArg j (hϕ ((hgj j').symm.trans (mf.mp hx).2)))
        · intro hx
          obtain rfl := Finset.mem_singleton.mp hx
          exact mf.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,hgj a⟩
      simp [he]
    let R := S \ M
    have left (p : P → I) (h1 : ∀ i, (fil S (fun x => p x = i)).card = b+1)
        (h2 : ∀ i, (fil M (fun x => p x = i)).card = 1) (i : I) :
        (fil R (fun x => p x = i)).card = b := by
      have he : fil R (fun x => p x = i) = fil S (fun x => p x = i) \ fil M (fun x => p x = i) := by
        ext x
        simp only [R,mf,Finset.mem_sdiff]
        tauto
      have hh : fil M (fun x => p x = i) ⊆ fil S (fun x => p x = i) :=
        fun x hx => mf.mpr ⟨hsub (mf.mp hx).1,(mf.mp hx).2⟩
      rw [he,Finset.card_sdiff_of_subset hh,h1,h2]
      omega
    obtain ⟨c,hrf,hrg⟩ := ih R (left f hf (fun i => by rw [matchF]; simp)) (left g hg matchG)
    let color (x : ↥S) : Fin (b+1) :=
      if hx : x.val ∈ M then Fin.last b else (c ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,hx⟩⟩).castSucc
    refine ⟨color,?_ ,?_⟩
    · intro u v huv he
      by_cases hu : u.val ∈ M <;> by_cases hv : v.val ∈ M
      · have h1 : u.val ∈ fil M (fun x => f x = f u.val) := mf.mpr ⟨hu,rfl⟩
        have h2 : v.val ∈ fil M (fun x => f x = f u.val) := mf.mpr ⟨hv,huv.symm⟩
        rw [matchF] at h1 h2
        exact Subtype.ext ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
      · exfalso
        have h := congrArg Fin.val he
        simp [color,hu,hv] at h
        omega
      · exfalso
        have h := congrArg Fin.val he
        simp [color,hu,hv] at h
        omega
      · apply Subtype.ext
        have eq := hrf ⟨u.val,Finset.mem_sdiff.mpr ⟨u.property,hu⟩⟩
          ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,hv⟩⟩ huv (Fin.castSucc_injective _ (by simpa [color,hu,hv] using he))
        exact congrArg (fun x : ↥R => x.val) eq
    · intro u v huv he
      by_cases hu : u.val ∈ M <;> by_cases hv : v.val ∈ M
      · have h1 : u.val ∈ fil M (fun x => g x = g u.val) := mf.mpr ⟨hu,rfl⟩
        have h2 : v.val ∈ fil M (fun x => g x = g u.val) := mf.mpr ⟨hv,huv.symm⟩
        exact Subtype.ext (Finset.card_le_one.mp (matchG (g u.val)).le _ h1 _ h2)
      · exfalso
        have h := congrArg Fin.val he
        simp [color,hu,hv] at h
        omega
      · exfalso
        have h := congrArg Fin.val he
        simp [color,hu,hv] at h
        omega
      · apply Subtype.ext
        have eq := hrg ⟨u.val,Finset.mem_sdiff.mpr ⟨u.property,hu⟩⟩
          ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,hv⟩⟩ huv (Fin.castSucc_injective _ (by simpa [color,hu,hv] using he))
        exact congrArg (fun x : ↥R => x.val) eq

private theorem color_around {P I : Type} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
    (f g : P → I) (b : Nat) (hb : 0 < b) (α β : I)
    (hf : ∀ i, (fib f i).card = if i = α then 1 else b)
    (hg : ∀ i, (fib g i).card = if i = β then 1 else b)
    (T : Finset P) (hT : T ∈ Mates f g) :
    ∃ c : P → Fin b, rain f c ∧ rain g c ∧ ∀ x, c x = ⟨0,hb⟩ ↔ x ∈ T := by
  classical
  let I0 := {i : I // i ≠ α}
  let I1 := {i : I // i ≠ β}
  let R := Finset.univ \ T
  have hN (x : ↥R) : f x.val ≠ α ∧ g x.val ≠ β := by
    have h (p q : P → I) (i : I) (hs : (fib p i).card = 1) (ht : T ∈ Mates p q) :
        p x.val ≠ i := by
      intro he
      obtain ⟨u,hu,_⟩ := mate_fiber p q T ht i
      have eq : x.val = u := Finset.card_le_one.mp hs.le _ (mfib.mpr he) _ (mfib.mpr hu.2)
      exact (Finset.mem_sdiff.mp x.property).2 (eq ▸ hu.1)
    exact ⟨h f g α (by simp [hf]) hT,h g f β (by simp [hg]) ⟨hT.1,hT.2.2,hT.2.1⟩⟩
  let toL (x : ↥R) : I0 := ⟨f x.val,(hN x).1⟩
  let eq : I0 ≃ I1 := Equiv.subtypeEquiv (Equiv.swap α β) (fun i => by
    constructor
    · intro h he
      apply h
      apply (Equiv.swap α β).injective
      simpa using he
    · intro h he
      apply h
      simp [he])
  let toR (x : ↥R) : I0 := eq.symm ⟨g x.val,(hN x).2⟩
  have counts (p q : P → I) (i : I) (hc : (fib p i).card = b) (ht : T ∈ Mates p q) :
      (fil R (fun x => p x = i)).card = b-1 := by
    have hsub : fil T (fun x => p x = i) ⊆ fib p i := fun _ hx => mfib.mpr (mf.mp hx).2
    have he : fil R (fun x => p x = i) = fib p i \ fil T (fun x => p x = i) := by
      ext x
      simp only [R,mf,mfib,Finset.mem_sdiff,Finset.mem_univ,true_and]
      tauto
    obtain ⟨x,hx,hU⟩ := mate_fiber p q T ht i
    have he' : fil T (fun y => p y = i) = {x} := by
      ext y
      simp only [mf,Finset.mem_singleton]
      exact ⟨hU y,fun h => h.symm ▸ hx⟩
    rw [he,Finset.card_sdiff_of_subset hsub,he',hc,Finset.card_singleton]
  have convert (p : P → I) (i : I) (P' : ↥R → Prop) (hp : ∀ x : ↥R, P' x ↔ p x.val = i) :
      (fil Finset.univ P').card = (fil R (fun x => p x = i)).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x h
      exact mf.mpr ⟨x.property,(hp x).mp (mf.mp h).2⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x,(mf.mp hx).1⟩,mf.mpr ⟨Finset.mem_univ _,(hp _).mpr (mf.mp hx).2⟩,rfl⟩
  have hCL (i : I0) : (fil Finset.univ (fun x => toL x = i)).card = b-1 := by
    rw [convert f i.val _ (fun x => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)]
    exact counts f g i.val (by rw [hf,ite_eq_right i.property]) hT
  have hCR (i : I0) : (fil Finset.univ (fun x => toR x = i)).card = b-1 := by
    rw [convert g (eq i).val _ (fun x => by
      change eq.symm ⟨g x.val,(hN x).2⟩ = i ↔ _
      rw [Equiv.symm_apply_eq]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)]
    exact counts g f (eq i).val (by rw [hg,ite_eq_right (eq i).property]) ⟨hT.1,hT.2.2,hT.2.1⟩
  obtain ⟨c,hcL,hcR⟩ := regular_factor toL toR (b-1) Finset.univ
    (fun i => hCL i) (fun i => hCR i)
  let f' (x : P) : Fin b :=
    if h : x ∈ T then ⟨0,hb⟩ else
      (c ⟨⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩,Finset.mem_univ _⟩).succ.cast (by omega)
  have hf' (x : P) : f' x = ⟨0,hb⟩ ↔ x ∈ T := by
    by_cases h : x ∈ T
    · simp [f',h]
    · simp [f',h,Fin.ext_iff]
  refine ⟨f',?_ ,?_,hf'⟩
  · intro x y heq h
    by_cases h1 : x ∈ T
    · exact hT.2.1 h1 ((hf' y).mp (h.symm.trans ((hf' x).mpr h1))) heq
    · have h2 : y ∉ T := fun h2 => h1 ((hf' x).mp (h.trans ((hf' y).mpr h2)))
      let x' : ↥R := ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h1⟩⟩
      let y' : ↥R := ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h2⟩⟩
      have hh := hcL ⟨x',Finset.mem_univ _⟩ ⟨y',Finset.mem_univ _⟩ (Subtype.ext heq)
        (by
          apply Fin.ext
          have hz := congrArg Fin.val h
          simp [f',h1,h2] at hz
          simpa [x',y'] using hz)
      exact congrArg (fun x : ↥(Finset.univ : Finset (↥R)) => x.val.val) hh
  · intro x y heq h
    by_cases h1 : x ∈ T
    · exact hT.2.2 h1 ((hf' y).mp (h.symm.trans ((hf' x).mpr h1))) heq
    · have h2 : y ∉ T := fun h2 => h1 ((hf' x).mp (h.trans ((hf' y).mpr h2)))
      let x' : ↥R := ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h1⟩⟩
      let y' : ↥R := ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h2⟩⟩
      have hcolor : toR x' = toR y' := congrArg eq.symm (Subtype.ext heq)
      have hh := hcR ⟨x',Finset.mem_univ _⟩ ⟨y',Finset.mem_univ _⟩ hcolor
        (by
          apply Fin.ext
          have hz := congrArg Fin.val h
          simp [f',h1,h2] at hz
          simpa [x',y'] using hz)
      exact congrArg (fun x : ↥(Finset.univ : Finset (↥R)) => x.val.val) hh

private theorem has_mate {P I : Type} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
    (f g : P → I) (b : Nat) (hb : 0 < b) (α β : I)
    (hf : ∀ i, (fib f i).card = if i = α then 1 else b)
    (hg : ∀ i, (fib g i).card = if i = β then 1 else b) :
    ∃ T, T ∈ Mates f g := by
  classical
  let T (i : I) := (fib f i).image g
  have hHall (S : Finset I) : S.card ≤ (S.biUnion T).card := by
    let U := S.biUnion T
    let A := fil Finset.univ (fun x => f x ∈ S)
    let B := fil Finset.univ (fun x => g x ∈ U)
    have hsub : A ⊆ B := fun x hx => mf.mpr ⟨Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨_,(mf.mp hx).2,Finset.mem_image.mpr ⟨x,mfib.mpr rfl,rfl⟩⟩⟩
    have hfib (p : P → I) (S : Finset I) :
        (fil Finset.univ (fun x => p x ∈ S)).card = ∑ i ∈ S, (fib p i).card := by
      have he : fil Finset.univ (fun x => p x ∈ S) = Finset.univ.filter (fun x => p x ∈ S) :=
        Finset.filter_congr_decidable _ _ _
      rw [he,← Finset.sum_card_fiberwise_eq_card_filter Finset.univ S p]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _).symm
    have hlow (i : I) : b ≤ (fib f i).card + if i = α then b-1 else 0 := by
      rw [hf]
      by_cases hi : i = α <;> simp [hi] <;> omega
    have hhi (i : I) : (fib g i).card ≤ b := by rw [hg]; split <;> omega
    have hA : S.card*b ≤ A.card+(b-1) := by
      have he := Finset.sum_le_sum (s := S) (fun i _ => hlow i)
      simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_ite_eq'] at he
      change S.card*b ≤ (∑ i ∈ S, (fib f i).card) + (if α ∈ S then b-1 else 0) at he
      rw [← hfib] at he
      exact he.trans (Nat.add_le_add_left (by split <;> omega) _)
    have hB : B.card ≤ U.card*b := by
      change (fil Finset.univ (fun x => g x ∈ U)).card ≤ U.card*b
      rw [hfib]
      simpa using Finset.sum_le_sum (s := U) (fun i _ => hhi i)
    by_contra! h
    have hh : (U.card+1)*b ≤ S.card*b := Nat.mul_le_mul_right b h
    have hAB := Finset.card_le_card hsub
    rw [Nat.add_mul,Nat.one_mul] at hh
    change U.card < S.card at h
    omega
  obtain ⟨j,hj,hj'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hHall
  have ex (i : I) : ∃ x : P, f x = i ∧ g x = j i := by
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hj' i)
    exact ⟨x,mfib.mp hx,he⟩
  choose p hp hg' using ex
  have inj : Function.Injective p := fun i j h => (hp i).symm.trans ((congrArg f h).trans (hp j))
  refine ⟨Finset.univ.image p, ?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
  · intro x hx y hy he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
    rw [hp,hp] at he
    rw [he]
  · intro x hx y hy he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
    rw [hg',hg'] at he
    exact congrArg p (hj he)

private theorem mates_bound {P : Type} [Fintype P] [DecidableEq P] (a b : Nat)
    (f g : P → Fin (a+1))
    (hf : ∀ i, (fib f i).card = if i = Fin.last a then 1 else b) :
    (Mates f g).ncard ≤ b^a := by
  classical
  let Family := {T : Finset P // T ∈ Mates f g}
  let chooseF (T : Family) (i : Fin (a+1)) : ↥(fib f i) :=
    ⟨Classical.choose (mate_fiber f g T.val T.property i),
      mfib.mpr (Classical.choose_spec (mate_fiber f g T.val T.property i)).1.2⟩
  let code (T : Family) (i : Fin a) : Fin b :=
    Fintype.equivOfCardEq (show Fintype.card (↥(fib f i.castSucc)) = Fintype.card (Fin b) by
      rw [Fintype.card_coe,Fintype.card_fin,hf,ite_eq_right (Fin.castSucc_ne_last i)])
      (chooseF T i.castSucc)
  have memF (T : Family) (i : Fin (a+1)) : (chooseF T i).val ∈ T.val :=
    (Classical.choose_spec (mate_fiber f g T.val T.property i)).1.1
  have inj : Function.Injective code := by
    intro T U he
    have heq (i : Fin (a+1)) : chooseF T i = chooseF U i := by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · apply Subtype.ext
        have h : (fib f (Fin.last a)).card ≤ 1 := by simp [hf]
        exact Finset.card_le_one.mp h _ (chooseF T _).property _ (chooseF U _).property
      · exact (Fintype.equivOfCardEq _).injective (congrFun he i)
    apply Subtype.ext
    ext x
    constructor <;> intro h
    · have hx := T.property.2.1 h (memF T (f x)) (mfib.mp (chooseF T _).property).symm
      rw [hx,heq]
      exact memF U _
    · have hx := U.property.2.1 h (memF U (f x)) (mfib.mp (chooseF U _).property).symm
      rw [hx,← heq]
      exact memF T _
  have h := Fintype.card_le_of_injective code inj
  simpa only [Family,Set.fintypeCard_eq_ncard,Fintype.card_fun,Fintype.card_fin] using h

private theorem color_fibers {P : Type} [Fintype P] [DecidableEq P] {a b : Nat} (hb : 0 < b)
    (f : P → Fin (a+1))
    (hf : ∀ i, (fib f i).card = if i = Fin.last a then 1 else b)
    (y : P → Fin b) (hy : rain f y) :
    ∃ z : Fin b, (∀ j, (fib y j).card = if j = z then a+1 else a) := by
  classical
  obtain ⟨p₀,hp₀⟩ := Finset.card_eq_one.mp (by simp [hf] : (fib f (Fin.last a)).card = 1)
  let z := y p₀
  have row (i : Fin a) (j : Fin b) : ∃! x : P, f x = i.castSucc ∧ y x = j := by
    let W := ↥(fib f i.castSucc)
    let Y (x : W) := y x.val
    have hY : Function.Injective Y := fun p q h => Subtype.ext (hy _ _
      ((mfib.mp p.property).trans (mfib.mp q.property).symm) h)
    have he : Fintype.card W = Fintype.card (Fin b) := by
      rw [Fintype.card_coe,Fintype.card_fin,hf,ite_eq_right (Fin.castSucc_ne_last i)]
    obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq he)).mp hY j
    exact ⟨x.val,⟨mfib.mp x.property,hx⟩,fun t ht => hy t x.val
      (ht.1.trans (mfib.mp x.property).symm) (ht.2.trans hx.symm)⟩
  refine ⟨z,fun j => ?_⟩
  let F := fib y j
  let A : Finset (Fin (a+1)) := if j = z then Finset.univ else Finset.univ.erase (Fin.last a)
  have himage : F.image f = A := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have he : Fin.last a ∈ F.image f ↔ j = z := by
        constructor
        · intro h
          obtain ⟨x,hx,hf'⟩ := Finset.mem_image.mp h
          have h' : x = p₀ := Finset.mem_singleton.mp (hp₀ ▸ mfib.mpr hf')
          exact (mfib.mp hx).symm.trans (congrArg y h')
        · intro h
          exact Finset.mem_image.mpr ⟨p₀,mfib.mpr h.symm,mfib.mp
            (hp₀.symm ▸ Finset.mem_singleton.mpr rfl)⟩
      by_cases h : j = z <;> simp [A,h,he]
    · obtain ⟨x,hx,_⟩ := row i j
      have h : i.castSucc ∈ F.image f := Finset.mem_image.mpr ⟨x,mfib.mpr hx.2,hx.1⟩
      by_cases h' : j = z <;> simp [A,h,h',Fin.castSucc_ne_last]
  have hI : Set.InjOn f (F : Set P) := fun _ hx _ hy' he =>
    hy _ _ he ((mfib.mp hx).trans (mfib.mp hy').symm)
  change F.card = _
  rw [← Finset.card_image_of_injOn hI,himage]
  by_cases h : j = z
  · simp [A,h]
  · simp [A,h,Finset.card_erase_of_mem]

private abbrev Pair (P : Type) [LT P] := {e : P × P // e.1 < e.2}

private def orient {P : Type} [LinearOrder P] (x y : P) (h : x ≠ y) : Pair P :=
  ⟨(min x y,max x y),by
    rcases lt_or_gt_of_ne h with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    · rwa [min_eq_right h.le,max_eq_left h.le]⟩

private theorem orient_eq {P : Type} [LinearOrder P] {u v x y : P}
    (h : u < v) (hxy : x ≠ y) (he : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    orient x y hxy = ⟨(u,v),h⟩ := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    apply Subtype.ext <;> simp [orient,min_eq_left h.le,max_eq_right h.le,min_eq_right h.le,max_eq_left h.le]

private theorem orient_both {P : Type} [LinearOrder P] {x y : P} (h : x ≠ y)
    (T : Finset P) (hx : (orient x y h).val.1 ∈ T) (hy : (orient x y h).val.2 ∈ T) :
    x ∈ T ∧ y ∈ T := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨by simpa [orient,min_eq_left h.le] using hx,by simpa [orient,max_eq_right h.le] using hy⟩
  · exact ⟨by simpa [orient,max_eq_left h.le] using hy,by simpa [orient,min_eq_right h.le] using hx⟩

private theorem orient_sound {P : Type} [LinearOrder P] {x y : P} (h : x ≠ y)
    {I : Type} (z : P → I) (hz : z x = z y) :
    z (orient x y h).val.1 = z (orient x y h).val.2 := by
  rcases lt_or_gt_of_ne h with h|h
  · simpa [orient,min_eq_left h.le,max_eq_right h.le] using hz
  · simpa [orient,min_eq_right h.le,max_eq_left h.le] using hz.symm

private noncomputable def pairs {P : Type} [Fintype P] [LinearOrder P] (T : Finset P) :=
  fil Finset.univ (fun e : Pair P => e.val.1 ∈ T ∧ e.val.2 ∈ T)

private theorem pairs_card {P : Type} [Fintype P] [LinearOrder P] (T : Finset P) :
    (pairs T).card = T.card.choose 2 := by
  classical
  let J := ↥T
  let Q := {p : J × J // p.1 < p.2}
  let f (e : Q) : ↥(pairs T) :=
    ⟨⟨(e.val.1.val,e.val.2.val),e.property⟩,
      mf.mpr ⟨Finset.mem_univ _,e.val.1.property,e.val.2.property⟩⟩
  have hj : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · exact congrArg (fun p : ↥(pairs T) => p.val.val.1) he
      · exact congrArg (fun p : ↥(pairs T) => p.val.val.2) he
    · intro e
      have h := (mf.mp e.property).2
      exact ⟨⟨(⟨e.val.val.1,h.1⟩,⟨e.val.val.2,h.2⟩),e.val.property⟩,rfl⟩
  have he : Fintype.card Q = T.card.choose 2 := by
    rw [Fintype.card_subtype]
    simpa [J] using (Fintype.card_product_filter_lt (α := J))
  rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective f hj),he]

private theorem collision_pair {P : Type} [Fintype P] [LinearOrder P] (a : Nat)
    (x : P → Fin a) (T : Finset P) (hT : T.card = a+1) :
    ∃ e ∈ pairs T, x e.val.1 = x e.val.2 := by
  classical
  have h : ¬ Function.Injective (fun i : ↥T => x i.val) := by
    intro hi
    have hh := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe,Fintype.card_fin,hT] at hh
    omega
  unfold Function.Injective at h
  push Not at h
  obtain ⟨u,v,huv,hne⟩ := h
  have hne' : u.val ≠ v.val := fun he => hne (Subtype.ext he)
  rcases lt_or_gt_of_ne hne' with h|h
  · exact ⟨⟨(u.val,v.val),h⟩,mf.mpr ⟨Finset.mem_univ _,u.property,v.property⟩,huv⟩
  · exact ⟨⟨(v.val,u.val),h⟩,mf.mpr ⟨Finset.mem_univ _,v.property,u.property⟩,huv.symm⟩

private theorem question_count (a b : Nat)
    (ha : 2 ≤ a) (hb : 0 < b) (f g : Fin (a*b+1) → Fin (a+1))
    (hf : ∀ i, (fib f i).card = if i = Fin.last a then 1 else b)
    (hg : ∀ i, (fib g i).card = if i = Fin.last a then 1 else b)
    (h s : Nat) (hs : 2*s < a) :
    let P := Fin (a*b+1)
    let X := P → Fin a
    let D := {y : P → Fin b // rain f y ∧ rain g y}
    let C := Nat.choose (a+1) 2
    (∃ (ask : D → Fin h) (reply : Fin h → X → Fin (C+s))
      (out : D → Fin (C+s) → P × P), ∀ (x : X) (y : D),
      let e := out y (reply (ask y) x)
      e.1 ≠ e.2 ∧ x e.1 = x e.2 ∧ y.val e.1 = y.val e.2) ↔
      (Mates f g).ncard ≤ h := by
  classical
  intro P X D C
  let Family := {T : Finset P // T ∈ Mates f g}
  have hFam : Fintype.card Family = (Mates f g).ncard := Set.fintypeCard_eq_ncard _
  have cardX : ∀ T : Family, T.val.card = a+1 := fun T => T.property.1.trans (Fintype.card_fin _)
  constructor
  · rintro ⟨ask,reply,out,valid⟩
    let y (T : Family) : D := ⟨Classical.choose (color_around f g b hb (Fin.last a) (Fin.last a) hf hg T.val T.property),
      (Classical.choose_spec (color_around f g b hb (Fin.last a) (Fin.last a) hf hg T.val T.property)).1,
      (Classical.choose_spec (color_around f g b hb (Fin.last a) (Fin.last a) hf hg T.val T.property)).2.1⟩
    have hy (T : Family) (x : P) : (y T).val x = ⟨0,hb⟩ ↔ x ∈ T.val :=
      (Classical.choose_spec (color_around f g b hb (Fin.last a) (Fin.last a) hf hg T.val T.property)).2.2 x
    have same (T : Family) (j : Fin b) : block (a:=a) (y T).val j = fib (y T).val j := by
      ext x
      exact (mem_block _ _ _).trans mfib.symm
    have bal (T : Family) : balanced (a:=a) (y T).val := by
      have ⟨c,hc⟩ := color_fibers hb f hf (y T).val (y T).property.1
      intro j
      rw [same,hc]
      split <;> omega
    have H (T : Family) : block (a:=a) (y T).val ⟨0,hb⟩=T.val := by
      ext x
      exact (mem_block _ _ _).trans (hy T x)
    have ask_inj : Function.Injective (fun T : Family => ask (y T)) := by
      intro T U he
      have hT : (block (a:=a) (y T).val ⟨0,hb⟩).card=a+1 := by rw [H,cardX]
      have hU : (block (a:=a) (y U).val ⟨0,hb⟩).card=a+1 := by rw [H,cardX]
      apply Subtype.ext
      rw [← H T,← H U]
      refine common_question (a:=a) ha (y T).val (y U).val (bal T) (bal U) ⟨0,hb⟩ ⟨0,hb⟩
        hT hU (reply (ask (y T))) (out (y T)) (out (y U)) ?_ ?_ (by
          change (a+1).choose 2+s < (a+1).choose 2+a
          omega)
      · exact fun x => valid x (y T)
      · intro x
        change ask (y T)=ask (y U) at he
        rw [he]
        exact valid x (y U)
    rw [← hFam,← Fintype.card_fin h]
    exact Fintype.card_le_of_injective _ ask_inj
  · intro hh
    let emb : Family ↪ Fin h := (Fintype.equivFin Family).toEmbedding.trans
      ⟨Fin.castLE (hFam.trans_le hh),(Fin.strictMono_castLE _).injective⟩
    let E (T : Family) := ↥(pairs T.val)
    have ecard (T : Family) : Fintype.card (E T) = C := by
      rw [Fintype.card_coe,pairs_card,cardX]
    let idx (T : Family) : E T ↪ Fin (C+s) :=
      (Fintype.equivOfCardEq (show Fintype.card (E T) = Fintype.card (Fin C) by rw [ecard,Fintype.card_fin])).toEmbedding.trans
        ⟨Fin.castLE (Nat.le_add_right _ _),(Fin.strictMono_castLE _).injective⟩
    have pick (y : D) : ∃ T : Family, ∀ u∈T.val, ∀ v∈T.val, y.val u = y.val v := by
      obtain ⟨z,hz⟩ := color_fibers hb f hf y.val y.property.1
      refine ⟨⟨fib y.val z,?_⟩,fun u hu v hv => (mfib.mp hu).trans (mfib.mp hv).symm⟩
      exact ⟨by rw [hz,ite_eq_left rfl,Fintype.card_fin],
        fun u hu v hv he => y.property.1 _ _ he ((mfib.mp hu).trans (mfib.mp hv).symm),
        fun u hu v hv he => y.property.2 _ _ he ((mfib.mp hu).trans (mfib.mp hv).symm)⟩
    let ask (y : D) := emb (Classical.choose (pick y))
    let R (T : Family) (x : X) := idx T ⟨Classical.choose (collision_pair a x T.val (cardX T)),
      (Classical.choose_spec (collision_pair a x T.val (cardX T))).1⟩
    have hC : 0 < C+s := by
      change 0 < (a+1).choose 2+s
      exact Nat.lt_of_lt_of_le (Nat.choose_pos (by omega)) (Nat.le_add_right _ _)
    let reply : Fin h → X → Fin (C+s) := Function.extend emb R (fun _ _ => ⟨0,hC⟩)
    let output (y : D) : Fin (C+s) → P × P :=
      Function.extend (idx (Classical.choose (pick y))) (fun e => e.val.val)
        (fun _ => let z := Classical.choose (mate_fiber f g _ (Classical.choose (pick y)).property (Fin.last a)); (z,z))
    refine ⟨ask,reply,output,fun x y => ?_⟩
    let T := Classical.choose (pick y)
    have he : reply (ask y) x = R T x := congrFun (emb.injective.extend_apply _ _ T) x
    have hval := Classical.choose_spec (collision_pair a x T.val (cardX T))
    let e : E T := ⟨Classical.choose (collision_pair a x T.val (cardX T)),hval.1⟩
    have hout : output y (idx T e) = e.val.val := (idx T).injective.extend_apply _ _ _
    change let i := output y (reply (ask y) x)
      i.1 ≠ i.2 ∧ x i.1 = x i.2 ∧ y.val i.1 = y.val i.2
    rw [he,show R T x = idx T e from rfl,hout]
    exact ⟨ne_of_lt e.val.property,hval.2,
      Classical.choose_spec (pick y) _ (mf.mp e.property).2.1 _ (mf.mp e.property).2.2⟩

open Finset

private abbrev Grid (a b : ℕ) := Option (Fin a × Fin b)

private noncomputable def gridEquiv (a b : ℕ) : Fin (a*b+1) ≃ Grid a b :=
  Fintype.equivOfCardEq (by simp)

private def left {a b : ℕ} : Grid a b → Fin (a+1)
  | none => Fin.last a
  | some (i,_) => i.castSucc

private def zeroSlot {b : ℕ} (hb : 0<b) : Fin b := ⟨0,hb⟩

private def right {a b : ℕ} (hb : 0<b) : Grid a b → Fin (a+1)
  | none => 0
  | some (i,j) => if j=zeroSlot hb then i.succ else i.castSucc

private theorem left_last {a b : ℕ} (x : Grid a b) : left x=Fin.last a ↔ x=none := by
  cases x with
  | none => simp [left]
  | some x => simp [left,Fin.castSucc_ne_last]

private theorem left_row {a b : ℕ} (x : Grid a b) (i : Fin a) :
    left x=i.castSucc ↔ ∃ j, x=some (i,j) := by
  cases x with
  | none => simp [left,Ne.symm (Fin.castSucc_ne_last i)]
  | some x =>
    obtain ⟨j,k⟩ := x
    simp only [left,Fin.castSucc_inj,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun h => ⟨k,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩

private theorem card_fib_image {A B : Type} [Fintype A] [DecidableEq A]
    (f : A → B) (i : B) (S : Finset A) (he : ∀ x, x∈S ↔ f x=i) :
    (fib f i).card=S.card := by
  congr 1
  ext x
  exact mfib.trans (he x).symm

private theorem left_layout (a b : ℕ) (i : Fin (a+1)) :
    (fib (@left a b) i).card = if i=Fin.last a then 1 else b := by
  classical
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [if_pos rfl,card_fib_image _ _ {none} (fun x => by simp [left_last])]
    simp
  · rw [if_neg (Fin.castSucc_ne_last j)]
    let f : Fin b ↪ Grid a b := ⟨fun t => some (j,t),fun u v h => congrArg Prod.snd (Option.some.inj h)⟩
    have h (x : Grid a b) : x∈univ.map f ↔ left x=j.castSucc := by
      rw [left_row,mem_map]
      constructor
      · rintro ⟨t,_,ht⟩
        exact ⟨t,ht.symm⟩
      · rintro ⟨t,h⟩
        exact ⟨t,mem_univ _,h.symm⟩
    rw [card_fib_image _ _ (univ.map f) h,card_map,card_univ,Fintype.card_fin]

private theorem right_fib {a b : ℕ} (hb : 0<b) (i : Fin (a+1)) :
    (fib (@right a b hb) i).card = if i=Fin.last a then 1 else b := by
  classical
  let prev (i : Fin (a+1)) : Grid a b := if hi : i.val=0 then none else
    some (⟨i.val-1,by have := i.isLt; omega⟩,zeroSlot hb)
  have hit (i : Fin (a+1)) : right hb (prev i)=i := by
    dsimp only [prev]
    by_cases hi : i.val=0
    · rw [dif_pos hi]
      exact Fin.ext hi.symm
    · rw [dif_neg hi]
      simp only [right,if_pos rfl]
      apply Fin.ext
      simp
      omega
  have char (x : Grid a b) (i : Fin (a+1)) : right hb x=i ↔
      x=prev i ∨ ∃ j : Fin a, ∃ t : Fin b, x=some (j,t) ∧ j.castSucc=i ∧ t≠zeroSlot hb := by
    constructor
    · cases x with
      | none =>
        intro HH
        have hi : i.val=0 := (congrArg (fun z : Fin (a+1) => z.val) HH).symm
        exact Or.inl (by simp only [prev,dif_pos hi])
      | some x =>
        obtain ⟨j,t⟩ := x
        intro H
        by_cases h : t=zeroSlot hb
        · subst t
          have j' : j.succ=i := by simpa [right] using H
          refine Or.inl (?_ : some (j,zeroSlot hb)=prev i)
          rw [← j']
          simp [prev,Fin.val_succ]
        · exact Or.inr ⟨j,t,rfl,by simpa [right,h] using H,h⟩
    · rintro (rfl|⟨j,t,rfl,hi,hn⟩)
      · exact hit i
      · simpa [right,hn] using hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h : ∀ x, x∈({prev (Fin.last a)} : Finset (Grid a b)) ↔ right hb x=Fin.last a := by
      intro x
      simp [char,Fin.castSucc_ne_last]
    rw [card_fib_image _ _ _ h,card_singleton,if_pos rfl]
  · let f : Fin b ↪ Grid a b := ⟨fun t => some (j,t),fun u v h => congrArg Prod.snd (Option.some.inj h)⟩
    let S := (univ.erase (zeroSlot hb)).map f
    have bad : prev j.castSucc∉S := by
      intro H
      obtain ⟨t,ht,he⟩ := mem_map.mp H
      change some (j,t)=prev j.castSucc at he
      by_cases hz : j.val=0
      · simp only [prev,Fin.val_castSucc,dif_pos hz] at he
        cases he
      · have hE : t=zeroSlot hb := by
          have hh := Option.some.inj (show some (j,t)=some (⟨j.val-1,by have := j.isLt; omega⟩,zeroSlot hb) from
            by simpa only [prev,Fin.val_castSucc,dif_neg hz] using he)
          exact congrArg Prod.snd hh
        exact (mem_erase.mp ht).1 hE
    have H (x : Grid a b) : x∈insert (prev j.castSucc) S ↔ right hb x=j.castSucc := by
      rw [char,mem_insert]
      apply or_congr Iff.rfl
      simp only [S,mem_map,mem_erase,mem_univ,and_true,f,Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨j,t,rfl,rfl,ht⟩
      · rintro ⟨i,t,rfl,hi,ht⟩
        have e : i=j := Fin.castSucc_injective _ hi
        subst i
        exact ⟨t,ht,rfl⟩
    rw [card_fib_image _ _ _ H,card_insert_of_notMem bad,if_neg (Fin.castSucc_ne_last j)]
    simp [S,card_map,card_erase_of_mem (mem_univ _)]
    omega

private noncomputable def picked {a b : ℕ} (s : Fin a → Fin b) : Finset (Grid a b) :=
  insert none (univ.image (fun i => some (i,s i)))

private theorem picked_iff {a b : ℕ} (s : Fin a → Fin b) (i : Fin a) (j : Fin b) :
    some (i,j)∈picked s ↔ j=s i := by
  simp [picked,eq_comm]

private theorem pick_last {a b : ℕ} (s : Fin a → Fin b) : (none : Grid a b)∈picked s :=
  mem_insert_self _ _

private theorem pick_card {a b : ℕ} (s : Fin a → Fin b) : (picked s).card=a+1 := by
  classical
  unfold picked
  rw [card_insert_of_notMem (by simp),card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst (Option.some.inj h)

private theorem pick_left {a b : ℕ} (s : Fin a → Fin b) :
    Set.InjOn (@left a b) (picked s : Set (Grid a b)) := by
  intro x hx y hy he
  cases x with
  | none => exact ((left_last y).mp he.symm).symm
  | some x =>
    obtain ⟨i,j⟩ := x
    obtain ⟨k,hk⟩ := (left_row y i).mp he.symm
    subst y
    have a := (picked_iff s i j).mp hx
    have b := (picked_iff s i k).mp hy
    rw [a,b]

private theorem identical_count (a b : ℕ) :
    (Mates (@left a b) (@left a b)).ncard=b^a := by
  classical
  let Family := {T : Finset (Grid a b) // T ∈ Mates (@left a b) (@left a b)}
  let f (s : Fin a → Fin b) : Family := ⟨picked s,by exact ⟨by rw [pick_card,Fintype.card_fin],pick_left s,pick_left s⟩⟩
  have hf : Function.Injective f := by
    intro s t he
    funext i
    have e : picked s=picked t := congrArg Subtype.val he
    exact (picked_iff t i (s i)).mp (e ▸ (picked_iff s i (s i)).mpr rfl)
  have H : b^a≤(Mates (@left a b) (@left a b)).ncard := by
    simpa only [Family,Set.fintypeCard_eq_ncard,Fintype.card_fun,Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  exact le_antisymm (mates_bound a b _ _ (left_layout a b)) H

private theorem unique_selection {a b : ℕ} (hb : 0<b) {T : Finset (Grid a b)}
    (hT : T ∈ Mates (@left a b) (right hb)) :
    T=picked (fun _ : Fin a => zeroSlot hb) := by
  classical
  obtain ⟨z,⟨hz,he⟩,_⟩ := mate_fiber _ _ T hT (Fin.last a)
  obtain rfl := (left_last z).mp he
  have force (i : Fin a) : (some (i,zeroSlot hb) : Grid a b)∈T := by
    let property := fun k : ℕ => ∀ hk : k<a, (some ((⟨k,hk⟩ : Fin a),zeroSlot hb) : Grid a b)∈T
    have aux (k : ℕ) : property k := by
      refine Nat.strong_induction_on k ?_
      intro k ih hk
      let i : Fin a := ⟨k,hk⟩
      obtain ⟨x,⟨hx,he⟩,_⟩ := mate_fiber _ _ T hT i.castSucc
      obtain ⟨j,rfl⟩ := (left_row x i).mp he
      have hj : j=zeroSlot hb := by
        by_contra H
        have hj : right hb (some (i,j))=i.castSucc := if_neg H
        by_cases k0 : k=0
        · have heq : right hb (none : Grid a b)=i.castSucc := Fin.ext k0.symm
          have bad := hT.2.2 hx hz (hj.trans heq.symm)
          cases bad
        · let t : Fin a := ⟨k-1,by omega⟩
          have hm := ih t.val (by dsimp [t]; omega) t.isLt
          have heq : right hb (some (t,zeroSlot hb))=i.castSucc := by
            simp only [right,if_pos rfl]
            exact Fin.ext (by dsimp [t,i]; omega)
          have e := Option.some.inj (hT.2.2 hx hm (hj.trans heq.symm))
          have hh := congrArg (fun z : Fin a×Fin b => z.1.val) e
          change k=k-1 at hh
          omega
      exact hj ▸ hx
    exact aux i.val i.isLt
  have hSub : picked (fun _ : Fin a => zeroSlot hb) ⊆ T := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hz
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact force i
  exact (eq_of_subset_of_card_le hSub (by rw [pick_card,hT.1,Fintype.card_fin])).symm

private theorem chain_count (a b : ℕ) (hb : 0<b) :
    (Mates (@left a b) (right hb)).ncard=1 := by
  classical
  let W := Mates (@left a b) (right hb)
  obtain ⟨t,ht⟩ := has_mate (@left a b) (right hb) b hb (Fin.last a) (Fin.last a)
    (left_layout a b) (right_fib hb)
  have he : W = {t} := by
    ext T
    exact ⟨fun h => (unique_selection hb h).trans (unique_selection hb ht).symm,fun h => h.symm ▸ ht⟩
  change W.ncard=1
  rw [he,Set.ncard_singleton]

private theorem fib_pull {A B I : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → I) (i : I) :
    (fib (f ∘ e) i).card = (fib f i).card := by
  let E : ↥(fib (f ∘ e) i) ≃ ↥(fib f i) :=
    ⟨fun x => ⟨e x.val,by
        have h : (f ∘ e) x.val=i := mfib.mp x.property
        exact mfib.mpr h⟩,
      fun x => ⟨e.symm x.val,by
        have h : f x.val=i := mfib.mp x.property
        exact mfib.mpr (by simpa using h)⟩,
      fun x => Subtype.ext (e.symm_apply_apply _),fun x => Subtype.ext (e.apply_symm_apply _)⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr E

private theorem mates_pull {A B I : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype I]
    (e : A ≃ B) (f g : B → I) :
    (Mates (f ∘ e) (g ∘ e)).ncard=(Mates f g).ncard := by
  have into (e : A ≃ B) {f g : B → I} {T : Finset A}
      (h : T ∈ Mates (f ∘ e) (g ∘ e)) : T.map e.toEmbedding ∈ Mates f g := by
    refine ⟨by rw [card_map]; exact h.1,?_ ,?_⟩
    · intro a ha b hb hE
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact congrArg e (h.2.1 hx hy hE)
    · intro a ha b hb hE
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact congrArg e (h.2.2 hx hy hE)
  have back (T : Finset B) (h : T ∈ Mates f g) : T.map e.symm.toEmbedding ∈ Mates (f ∘ e) (g ∘ e) := by
    refine ⟨by rw [card_map]; exact h.1,?_ ,?_⟩
    · intro a ha b hb hE
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact congrArg e.symm (h.2.1 hx hy (by simpa using hE))
    · intro a ha b hb hE
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact congrArg e.symm (h.2.2 hx hy (by simpa using hE))
  let F : ↥(Mates (f ∘ e) (g ∘ e)) ≃ ↥(Mates f g) :=
    ⟨fun T => ⟨T.val.map e.toEmbedding,into e T.property⟩,
      fun T => ⟨T.val.map e.symm.toEmbedding,back T.val T.property⟩,
      fun t => Subtype.ext (by
        change (t.val.map e.toEmbedding).map e.symm.toEmbedding=t.val
        ext x
        simp [mem_map]),
      fun t => Subtype.ext (by
        change (t.val.map e.symm.toEmbedding).map e.toEmbedding=t.val
        ext x
        simp [mem_map])⟩
  exact Nat.card_congr F

end PEqualNP.Outside.L_lib_3304_aux

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_3304 :
    ∀ (a b : ℕ), 2 ≤ a → 0 < b →
  let P := Fin (a*b+1)
  let I := Fin (a+1)
  let Y := P → Fin b
  let X := P → Fin a
  let layout := fun f : P → I =>
    ∀ i : I, ({v : P | f v = i} : Set P).ncard = if i.val = a then 1 else b
  let mates := fun (f g : P → I) => {T : Finset P | T.card = a+1 ∧
    Set.InjOn f (T : Set P) ∧ Set.InjOn g (T : Set P)}
  let rain := fun (f : P → I) (y : Y) => ∀ u v, f u = f v → y u = y v → u = v
  (∀ f g, layout f → layout g →
    let D := {y : Y | rain f y ∧ rain g y}
    let C := Nat.choose (a+1) 2
    1 ≤ (mates f g).ncard ∧ (mates f g).ncard ≤ b^a ∧
    ∀ h s : ℕ, 2*s < a →
      ((∃ (ask : D → Fin h) (reply : Fin h → X → Fin (C+s))
          (out : D → Fin (C+s) → P × P), ∀ (x : X) (y : D),
          let e := out y (reply (ask y) x)
          e.1 ≠ e.2 ∧ x e.1 = x e.2 ∧ y.val e.1 = y.val e.2) ↔
        (mates f g).ncard ≤ h)) ∧
    (∃ f g, layout f ∧ layout g ∧ (mates f g).ncard = 1) ∧
    (∃ f g, layout f ∧ layout g ∧ (mates f g).ncard = b^a) := by
  intro a b ha hb P I Y X layout mates rain
  classical
  have same (f g : P → I) : mates f g = L_lib_3304_aux.Mates f g := by
    ext T
    change (T.card=a+1 ∧ Set.InjOn f ↑T ∧ Set.InjOn g ↑T) ↔
      (T.card=Fintype.card (Fin (a+1)) ∧ Set.InjOn f ↑T ∧ Set.InjOn g ↑T)
    rw [Fintype.card_fin]
  have layouts (f : P → I) : layout f ↔ ∀ i, (L_lib_3304_aux.fib f i).card = if i=Fin.last a then 1 else b := by
    unfold layout
    refine forall_congr' fun i => ?_
    have h := L_lib_3304_aux.fiber_card f i
    rw [Fintype.card_coe] at h
    rw [← h]
    have h' : i.val=a ↔ i=Fin.last a :=
      ⟨fun h => Fin.ext (show i.val=(Fin.last a).val from h),fun h => congrArg (fun j : I => j.val) h⟩
    by_cases H : i=Fin.last a
    · rw [if_pos H,if_pos (h'.mpr H)]
    · rw [if_neg H,if_neg (fun h => H (h'.mp h))]
  constructor
  · intro f g hf hg D C
    have hF := (layouts f).mp hf
    have hG := (layouts g).mp hg
    obtain ⟨T,hT⟩ := L_lib_3304_aux.has_mate f g b hb (Fin.last a) (Fin.last a) hF hG
    have hpos : 1≤(L_lib_3304_aux.Mates f g).ncard :=
      Nat.succ_le_of_lt (Set.ncard_pos (s:=L_lib_3304_aux.Mates f g).mpr ⟨T,hT⟩)
    refine ⟨by simpa only [same] using hpos,by rw [same]; exact L_lib_3304_aux.mates_bound a b f g hF,?_⟩
    intro h s hs
    rw [same]
    exact L_lib_3304_aux.question_count a b ha hb f g hF hG h s hs
  · let e := L_lib_3304_aux.gridEquiv a b
    let f : P → I := L_lib_3304_aux.left ∘ e
    let g : P → I := L_lib_3304_aux.right hb ∘ e
    have ff : layout f := (layouts f).mpr (fun i => (L_lib_3304_aux.fib_pull e _ i).trans (L_lib_3304_aux.left_layout a b i))
    have gg : layout g := (layouts g).mpr (fun i => (L_lib_3304_aux.fib_pull e _ i).trans (L_lib_3304_aux.right_fib hb i))
    exact ⟨⟨f,g,ff,gg,(congrArg Set.ncard (same f g)).trans
      ((L_lib_3304_aux.mates_pull e _ _).trans (L_lib_3304_aux.chain_count a b hb))⟩,
      ⟨f,f,ff,ff,(congrArg Set.ncard (same f f)).trans
      ((L_lib_3304_aux.mates_pull e _ _).trans (L_lib_3304_aux.identical_count a b))⟩⟩
