import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2874
noncomputable section
open scoped Classical

abbrev Input (n : Nat) := Finset (Fin n)

def answer {n m} (probes : Fin m → Input n) (X : Input n) (h : Fin m) : Bool :=
  decide (Odd (X ∩ probes h).card)

def traceOK {n m k} (probes : Fin m → Input n) (X : Input n)
    (ask : List Bool → Fin m) (tr : Fin k → Bool) :=
  ∀ j : Fin k, tr j = answer probes X (ask ((List.ofFn tr).take j.val))

def good {n m} (probes : Fin m → Input n) (X : Input n) (k : Nat)
    (ask : List Bool → Fin m) (say : List Bool → Bool) :=
  ∃ tr : Fin k → Bool, traceOK probes X ask tr ∧ say (List.ofFn tr) = decide (Odd X.card)

def Wins {n m} (probes : Fin m → Input n) (D : Input n → Prop) (k a b : Nat) :=
  ∃ s : Nat, 0 < s ∧
    ∃ (ask : Fin s → List Bool → Fin m) (say : Fin s → List Bool → Bool),
    ∀ X, D X → a*s ≤ b*((Finset.univ : Finset (Fin s)).filter
        (fun seed => good probes X k (ask seed) (say seed))).card

def reply (step : List Bool → Bool) (i : Nat) : Bool :=
  step (List.ofFn fun j : Fin i => reply step j.val)
termination_by i
decreasing_by exact j.isLt

theorem take_history {k : Nat} (tr : Fin k → Bool) (i : Fin k) :
    (List.ofFn tr).take i.val = List.ofFn (fun j : Fin i.val => tr ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left i.isLt.le]
  · intro j hj h2
    simp

def transcript {n m} (probes : Fin m → Input n) (X : Input n)
    (ask : List Bool → Fin m) (k : Nat) (j : Fin k) : Bool :=
  reply (fun l => answer probes X (ask l)) j.val

theorem trace_ok {n m} (probes : Fin m → Input n) (X : Input n)
    (ask : List Bool → Fin m) (k : Nat) : traceOK probes X ask (transcript probes X ask k) := by
  intro j
  rw [take_history]
  change reply _ j.val = _
  rw [reply]
  rfl

theorem trace_unique {n m k} {probes : Fin m → Input n} {X : Input n}
    {ask : List Bool → Fin m} {tr : Fin k → Bool} (h : traceOK probes X ask tr) :
    tr = transcript probes X ask k := by
  suffices all : ∀ (i : Nat) (hi : i < k),
      tr ⟨i,hi⟩ = transcript probes X ask k ⟨i,hi⟩ by
    exact funext fun j => all j.val j.isLt
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    let j : Fin k := ⟨i,hi⟩
    change tr j = transcript probes X ask k j
    calc
      tr j = answer probes X (ask ((List.ofFn tr).take j.val)) := h j
      _ = answer probes X (ask ((List.ofFn (transcript probes X ask k)).take j.val)) := by
        apply congrArg (fun l => answer probes X (ask l))
        rw [take_history, take_history]
        apply congrArg List.ofFn
        funext q
        exact ih q.val q.isLt _
      _ = _ := (trace_ok probes X ask k j).symm

theorem good_iff {n m k} (P : Fin m → Input n) (X : Input n)
    (A : List Bool → Fin m) (S : List Bool → Bool) :
    good P X k A S ↔ S (List.ofFn (transcript P X A k)) = decide (Odd X.card) :=
  ⟨fun ⟨tr,h,e⟩ => (trace_unique h) ▸ e,
   fun e => ⟨_,trace_ok P X A k,e⟩⟩

theorem straight {n m k} (P : Fin m → Input n) (X : Input n)
    (A : Nat → Fin m) : traceOK P X (fun l => A l.length) (fun i : Fin k => answer P X (A i.val)) := by
  intro j
  simp [List.length_take, Nat.min_eq_left j.isLt.le]

theorem zero_trace {n m} (P : Fin m → Input n) (A : List Bool → Fin m) (k : Nat) :
    traceOK P ∅ A (fun _ : Fin k => false) := by
  intro j
  simp [answer]

end
end PEqualNP.Outside.L_lib_2874

namespace PEqualNP.Outside.L_lib_2874
open scoped Classical

noncomputable def caught {r m k : Nat} (hit : Fin m → Fin r → Prop) (asks : Fin k → Fin m) :
    Finset (Fin r) := Finset.univ.biUnion (fun t => Finset.univ.filter (hit (asks t)))

theorem caught_mem {r m k : Nat} (hit : Fin m → Fin r → Prop) (asks : Fin k → Fin m) (j : Fin r) :
    j ∈ caught hit asks ↔ ∃ t : Fin k, hit (asks t) j := by simp [caught]

theorem mass_bound {r m k B : Nat} (hit : Fin m → Fin r → Prop)
    (light : ∀ h, B*(Finset.univ.filter (hit h)).card ≤ r) (asks : Fin k → Fin m) :
    B*(caught hit asks).card ≤ k*r := by
  calc
    B*(caught hit asks).card ≤ B*∑ t : Fin k, (Finset.univ.filter (hit (asks t))).card :=
      Nat.mul_le_mul_left _ (Finset.card_biUnion_le)
    _ = ∑ t : Fin k, B*(Finset.univ.filter (hit (asks t))).card := Finset.mul_sum ..
    _ ≤ ∑ _ : Fin k, r := Finset.sum_le_sum fun t _ => light (asks t)
    _ = _ := by simp

theorem missed {r m k B : Nat} (hr : 0 < r) (hk : k < B) (hit : Fin m → Fin r → Prop)
    (light : ∀ h, B*(Finset.univ.filter (hit h)).card ≤ r) (asks : Fin k → Fin m) :
    ∃ j : Fin r, ∀ t, ¬ hit (asks t) j := by
  by_contra! h
  have full : caught hit asks = Finset.univ := by
    apply Finset.eq_univ_of_forall
    exact fun j => (caught_mem hit asks j).mpr (h j)
  have bound := mass_bound hit light asks
  rw [full, Finset.card_univ, Fintype.card_fin] at bound
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hk hr)) bound

theorem filter_count {τ : Type*} [Fintype τ] (P : τ → Prop) :
    (Finset.univ.filter P).card = ∑ t : τ, if P t then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem double_count {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) :
    (∑ x : α, (Finset.univ.filter (R x)).card) =
    ∑ y : β, (Finset.univ.filter fun x => R x y).card := by
  calc
    _ = ∑ x : α, ∑ y : β, if R x y then 1 else 0 :=
      Finset.sum_congr rfl (fun x _ => filter_count (R x))
    _ = ∑ y : β, ∑ x : α, if R x y then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun y _ => (filter_count (fun x => R x y)).symm)

end PEqualNP.Outside.L_lib_2874

namespace PEqualNP.Outside.L_lib_2874
open scoped symmDiff
theorem xor_parity {n : Nat} (X Y : Finset (Fin n)) :
    Odd (X ∆ Y).card ↔ (Odd X.card ↔ ¬ Odd Y.card) := by
  have disj : Disjoint (X \ Y) (Y \ X) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at h2
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disj]
  simp only [Nat.odd_iff]
  omega

theorem xor_inter {n : Nat} (X Y Q : Finset (Fin n)) :
    (X ∆ Y) ∩ Q = (X ∩ Q) ∆ (Y ∩ Q) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

theorem xor_cancel {n : Nat} (X Y : Finset (Fin n)) : (X ∆ Y) ∆ Y = X := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

end PEqualNP.Outside.L_lib_2874

namespace PEqualNP.Outside.L_lib_2874
noncomputable section
open scoped Classical

theorem partition_count {n m B} (P : Fin m → Input n) (parts : Fin B → Fin m)
    (cover : ∀ x : Fin n, ∃! j : Fin B, x ∈ P (parts j)) (X : Input n) :
    X.card = ∑ j, (X ∩ P (parts j)).card := by
  let f := fun x : Fin n => (cover x).choose
  have fibre (j : Fin B) : X.filter (fun x => f x = j) = X ∩ P (parts j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨hx,(cover x).choose_spec.1⟩
    · rintro ⟨hx,hh⟩
      exact ⟨hx,((cover x).choose_spec.2 j hh).symm⟩
  calc
    X.card = ∑ j : Fin B, (X.filter fun x => f x = j).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp_rw [fibre]

theorem partition_parity {n m B} (P : Fin m → Input n) (parts : Fin B → Fin m)
    (cover : ∀ x : Fin n, ∃! j : Fin B, x ∈ P (parts j)) (X : Input n) :
    Odd X.card ↔ Odd ((Finset.univ : Finset (Fin B)).filter
      (fun j => Odd (X ∩ P (parts j)).card)).card := by
  rw [partition_count P parts cover X, Finset.odd_sum_iff_odd_card_odd]

theorem some_hit {n m B} (P : Fin m → Input n) (parts : Fin B → Fin m)
    (cover : ∀ x : Fin n, ∃! j : Fin B, x ∈ P (parts j)) (X : Input n) (hx : Odd X.card) :
    ∃ j, answer P X (parts j) = true := by
  by_contra! h
  have hem : (Finset.univ.filter (fun j : Fin B => Odd (X ∩ P (parts j)).card)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have ht : answer P X (parts j) = true := decide_eq_true (Finset.mem_filter.mp hj).2
    simp [h j] at ht
  have := (partition_parity P parts cover X).mp hx
  simpa [hem] using this

def safeIndex {B} (b : Fin B) (i : Nat) : Fin B := if h : i < B then ⟨i,h⟩ else b

theorem read_ofFn {k : Nat} (f : Fin k → Bool) (j : Fin k) :
    (List.ofFn f).getD j.val false = f j := by
  simp [List.getD_eq_getElem?_getD, j.isLt]

theorem perfect {n m B} (pos : 0 < B) (P : Fin m → Input n) (parts : Fin B → Fin m)
    (cover : ∀ x : Fin n, ∃! j : Fin B, x ∈ P (parts j)) :
    Wins P (fun _ => True) B 1 1 := by
  let z : Fin B := ⟨0,pos⟩
  let A : Nat → Fin m := fun i => parts (safeIndex z i)
  let say : List Bool → Bool := fun l => decide (Odd ((Finset.univ : Finset (Fin B)).filter
    (fun j => l.getD j.val false = true)).card)
  refine ⟨1, by decide, fun _ l => A l.length, fun _ => say, ?_⟩
  intro X _
  have hgood : good P X B (fun l => A l.length) say := by
    let t := fun j : Fin B => answer P X (A j.val)
    refine ⟨t, straight P X A, ?_⟩
    dsimp only [say]
    simp only [read_ofFn]
    have same (j : Fin B) : (t j = true) ↔ Odd (X ∩ P (parts j)).card := by
      simp [t, A, safeIndex, j.isLt, answer]
    simp_rw [same]
    exact decide_eq_decide.mpr (partition_parity P parts cover X).symm
  have all : (Finset.univ.filter (fun _ : Fin 1 => good P X B (fun l => A l.length) say)) = Finset.univ := by
    simp [hgood]
  simp [all]

end
end PEqualNP.Outside.L_lib_2874

namespace PEqualNP.Outside.L_lib_2874
noncomputable section
open scoped Classical

theorem seed_count {B s : Nat} (Q : Fin s → Prop) (f : Fin B → Fin s)
    (inj : Function.Injective f) (ok : ∀ i, Q (f i)) :
    B ≤ (Finset.univ.filter Q).card := by
  simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin B)))
    (t := Finset.univ.filter Q) f (by intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok i⟩)
    inj.injOn

theorem coin {n m k a b : Nat} (P : Fin m → Input n) (h : Fin m) (ab : 2*a ≤ b) :
    Wins P (fun _ => True) k a b := by
  let A : List Bool → Fin m := fun _ => h
  let S : Fin 2 → List Bool → Bool := fun z _ => decide (z.val = 1)
  refine ⟨2,by decide,fun _ => A,S,?_⟩
  intro X _
  let z : Fin 2 := if Odd X.card then 1 else 0
  have hz : good P X k A (S z) := by
    rw [good_iff]
    by_cases p : Odd X.card <;> simp [S,z,p]
  have ne : (Finset.univ.filter fun z : Fin 2 => good P X k A (S z)).Nonempty :=
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have le : 1 ≤ (Finset.univ.filter fun z : Fin 2 => good P X k A (S z)).card := Finset.card_pos.mpr ne
  calc
    a*2 ≤ b*1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ le

theorem promised_lower {n m B k a b : Nat} (pos : 0 < B) (hk : k ≤ B)
    (P : Fin m → Input n) (parts : Fin B → Fin m)
    (cover : ∀ x : Fin n, ∃! j : Fin B, x ∈ P (parts j))
    (D : Input n → Prop) (promise : ∀ X, D X → X = ∅ ∨ Odd X.card)
    (bound : a*(2*B-k) ≤ b*B) : Wins P D k a b := by
  letI : NeZero B := ⟨Nat.ne_of_gt pos⟩
  let s := B+(B-k)
  let zero : Fin B := ⟨0,pos⟩
  let det (t : Fin B) : Fin s := ⟨t.val,by have := t.isLt; dsimp [s]; omega⟩
  let ask (z : Fin s) (i : Nat) := parts (safeIndex zero z.val + safeIndex zero i)
  let say (z : Fin s) (l : List Bool) := if z.val < B then decide (true ∈ l) else true
  have detInj : Function.Injective det := by
    intro i j e
    exact Fin.ext (congrArg (fun z : Fin s => z.val) e)
  refine ⟨s,by dsimp [s]; omega,fun z l => ask z l.length,say,?_⟩
  intro X hD
  let Q := fun z : Fin s => good P X k (fun l => ask z l.length) (say z)
  have enough : B ≤ (Finset.univ.filter Q).card := by
    rcases promise X hD with rfl|odd
    · apply seed_count Q det detInj
      intro i
      refine ⟨fun _ => false,zero_trace P _ k,?_⟩
      simp [say, det, i.isLt, List.mem_ofFn]
    · obtain ⟨hit,hh⟩ := some_hit P parts cover X odd
      let f (i : Fin B) : Fin s :=
        if hi : i.val < k then det (hit-i) else ⟨B+(i.val-k),by have := i.isLt; dsimp [s]; omega⟩
      have finj : Function.Injective f := by
        intro i j e
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · have eq : hit-i = hit-j := detInj (by simpa [f,hi,hj] using e)
          exact sub_right_injective eq
        · have eq := congrArg (fun w : Fin s => w.val) e
          simp only [f,dif_pos hi,dif_neg hj,det] at eq
          have lt := (hit-i).isLt
          omega
        · have eq := congrArg (fun w : Fin s => w.val) e
          simp only [f,dif_neg hi,dif_pos hj,det] at eq
          have lt := (hit-j).isLt
          omega
        · have eq := congrArg (fun w : Fin s => w.val) e
          simp only [f,dif_neg hi,dif_neg hj] at eq
          exact Fin.ext (by omega)
      apply seed_count Q f finj
      intro i
      let t := fun j : Fin k => answer P X (ask (f i) j.val)
      refine ⟨t,straight P X (ask (f i)),?_⟩
      by_cases hi : i.val < k
      · have hdet : (f i).val < B := by simpa [f,hi,det] using (hit-i).isLt
        have pick : ask (f i) i.val = parts hit := by
          simp [ask, f, hi, det, safeIndex, (hit-i).isLt, i.isLt]
        have ht : t ⟨i.val,hi⟩ = true := by simpa [t,pick] using hh
        have member : true ∈ List.ofFn t := List.mem_ofFn.mpr ⟨⟨i.val,hi⟩,ht⟩
        simp [say,hdet,member,odd]
      · have hdet : ¬ (f i).val < B := by simp [f,hi]
        simp [say,hdet,odd]
  have eq : s = 2*B-k := by dsimp [s]; omega
  calc
    a*s ≤ b*B := eq ▸ bound
    _ ≤ _ := Nat.mul_le_mul_left _ enough

end
end PEqualNP.Outside.L_lib_2874

namespace PEqualNP.Outside.L_lib_2874
noncomputable section
open scoped Classical

theorem combine_prices {s r B k a b q : Nat} (hs : 0 < s) (hr : 0 < r) (hk : k ≤ B) (hq : q ≤ s)
    (empty : a*s ≤ b*q)
    (hard : (B*r)*(a*s) ≤ b*(q*(k*r)+(s-q)*(B*r))) :
    a*(2*B-k) ≤ b*B := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hs hr)
  calc
    (a*(2*B-k))*(s*r) = (B*r)*(a*s) + ((B-k)*r)*(a*s) := by
      rw [show 2*B-k=B+(B-k) by omega]
      ring
    _ ≤ b*(q*(k*r)+(s-q)*(B*r)) + ((B-k)*r)*(b*q) :=
      Nat.add_le_add hard (Nat.mul_le_mul_left _ empty)
    _ = b*r*(q*(k+(B-k))+(s-q)*B) := by ring
    _ = (b*B)*(s*r) := by
      rw [show k+(B-k)=B by omega, ← Nat.add_mul, show q+(s-q)=s by omega]
      ring

theorem promised_upper {n m r B k a b : Nat} (hr : 0 < r) (hk : k ≤ B)
    (P : Fin m → Input n) (H : Fin r → Input n) (odd : ∀ j, Odd (H j).card)
    (light : ∀ h, B*(Finset.univ.filter (fun j => Odd (H j ∩ P h).card)).card ≤ r)
    (D : Input n → Prop) (dem : D ∅) (dh : ∀ j, D (H j)) (win : Wins P D k a b) :
    a*(2*B-k) ≤ b*B := by
  classical
  obtain ⟨s,hs,A,S,success⟩ := win
  let zero : Fin k → Bool := fun _ => false
  let Z := fun z : Fin s => S z (List.ofFn zero) = false
  let q := (Finset.univ.filter Z).card
  have hq : q ≤ s := by simpa [q] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin s))) Z)
  have zeroGood (z : Fin s) : good P ∅ k (A z) (S z) ↔ Z z := by
    rw [good_iff]
    have tr : zero = transcript P ∅ (A z) k := trace_unique (zero_trace P (A z) k)
    simp [← tr, Z]
  have lo : a*s ≤ b*q := by
    have h := success ∅ dem
    simpa only [q,zeroGood] using h
  let hit := fun (h : Fin m) (j : Fin r) => Odd (H j ∩ P h).card
  let R := fun (j : Fin r) (z : Fin s) => good P (H j) k (A z) (S z)
  let c := fun z : Fin s => (Finset.univ.filter (fun j => R j z)).card
  have row (z : Fin s) : B*c z ≤ if Z z then k*r else B*r := by
    by_cases hz : Z z
    · rw [if_pos hz]
      let ask := fun i : Fin k => A z ((List.ofFn zero).take i.val)
      have sub : (Finset.univ.filter (fun j => R j z)) ⊆ caught hit ask := by
        intro j hj
        by_contra hm
        have miss : ∀ i : Fin k, ¬ hit (ask i) j :=
          fun i h => hm ((caught_mem hit ask j).mpr ⟨i,h⟩)
        have zeroOK : traceOK P (H j) (A z) zero := by
          intro i
          change false = decide (hit (ask i) j)
          simp [miss i]
        have hg := (good_iff P (H j) (A z) (S z)).mp (Finset.mem_filter.mp hj).2
        rw [← trace_unique zeroOK] at hg
        have zz : S z (List.ofFn zero) = false := hz
        simp [zz,odd] at hg
      exact (Nat.mul_le_mul_left B (Finset.card_le_card sub)).trans (mass_bound hit (fun h => by
        convert light h using 1 <;> congr 3 <;> apply Subsingleton.elim) ask)
    · rw [if_neg hz]
      apply Nat.mul_le_mul_left
      simpa [c] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin r))) (fun j => R j z))
  have cnt : ((Finset.univ : Finset (Fin s)).filter (fun z => ¬Z z)).card = s-q := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s))) Z
    simp only [Finset.card_univ, Fintype.card_fin] at h
    change q + _ = s at h
    omega
  have upper : B*(∑ z : Fin s, c z) ≤ q*(k*r)+(s-q)*(B*r) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ z : Fin s, if Z z then k*r else B*r := Finset.sum_le_sum (fun z _ => row z)
      _ = _ := by rw [Finset.sum_ite]; simp [q,cnt]
  have lower : r*(a*s) ≤ b*∑ z : Fin s, c z := by
    change r*(a*s) ≤ b*∑ z : Fin s, (Finset.univ.filter fun j => R j z).card
    rw [← double_count R, Finset.mul_sum]
    simpa [R] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun j _ => success (H j) (dh j))
  apply combine_prices hs hr hk hq lo
  calc
    (B*r)*(a*s) = B*(r*(a*s)) := by ring
    _ ≤ B*(b*∑ z : Fin s, c z) := Nat.mul_le_mul_left _ lower
    _ = b*(B*∑ z : Fin s, c z) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ upper

end
end PEqualNP.Outside.L_lib_2874

namespace PEqualNP.Outside.L_lib_2874
noncomputable section
open scoped Classical symmDiff

theorem balanced_leaf {n m r B k : Nat} (hr : 0 < r) (hk : k < B)
    (P : Fin m → Input n) (H : Fin r → Input n) (odd : ∀ j, Odd (H j).card)
    (light : ∀ h, B*(Finset.univ.filter (fun j => Odd (H j ∩ P h).card)).card ≤ r)
    (A : List Bool → Fin m) (S : List Bool → Bool) :
    2*(Finset.univ.filter (fun X : Input n => good P X k A S)).card ≤ Fintype.card (Input n) := by
  classical
  let asks (t : Fin k → Bool) := fun i : Fin k => A ((List.ofFn t).take i.val)
  have miss (t : Fin k → Bool) := missed hr hk (fun h j => Odd (H j ∩ P h).card) (fun h => by
    convert light h using 1 <;> congr 3 <;> apply Subsingleton.elim) (asks t)
  let mask (t : Fin k → Bool) := H (Classical.choose (miss t))
  have evenAt (t : Fin k → Bool) (i : Fin k) : ¬ Odd (mask t ∩ P (asks t i)).card :=
    Classical.choose_spec (miss t) i
  let T (X : Input n) := transcript P X A k
  let flip (X : Input n) := X ∆ mask (T X)
  have fixed (X : Input n) : T (flip X) = T X := by
    symm
    apply trace_unique
    intro i
    change transcript P X A k i = _
    rw [trace_ok P X A k i]
    change decide (Odd (X ∩ P (asks (T X) i)).card) =
      decide (Odd ((X ∆ mask (T X)) ∩ P (asks (T X) i)).card)
    apply decide_eq_decide.mpr
    rw [xor_inter, xor_parity]
    simp [evenAt]
  have inv : Function.Involutive flip := by
    intro X
    change (X ∆ mask (T X)) ∆ mask (T (flip X)) = X
    rw [fixed, xor_cancel]
  have parity (X : Input n) : Odd (flip X).card ↔ ¬ Odd X.card := by
    change Odd (X ∆ mask (T X)).card ↔ _
    rw [xor_parity]
    simp [mask, odd]
  have swap (X : Input n) : good P (flip X) k A S ↔ ¬ good P X k A S := by
    rw [good_iff,good_iff]
    change S (List.ofFn (T (flip X))) = decide (Odd (flip X).card) ↔
      ¬ S (List.ofFn (T X)) = decide (Odd X.card)
    rw [fixed]
    cases hs : S (List.ofFn (T X)) <;> by_cases p : Odd X.card <;> simp [parity, p]
  let yes : Input n → Prop := fun X => good P X k A S
  have le : (Finset.univ.filter yes).card ≤ (Finset.univ.filter (fun X => ¬yes X)).card := by
    apply Finset.card_le_card_of_injOn flip
    · intro X hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact fun h => (swap X).mp h (Finset.mem_filter.mp hx).2
    · exact inv.injective.injOn
  have sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) yes
  change 2*(Finset.univ.filter yes).card ≤ _
  rw [Finset.card_univ] at sum
  omega

theorem uniform_upper {n m r B k a b : Nat} (hr : 0 < r) (hk : k < B)
    (P : Fin m → Input n) (H : Fin r → Input n) (odd : ∀ j, Odd (H j).card)
    (light : ∀ h, B*(Finset.univ.filter (fun j => Odd (H j ∩ P h).card)).card ≤ r)
    (win : Wins P (fun _ => True) k a b) : 2*a ≤ b := by
  classical
  obtain ⟨s,hs,A,S,h⟩ := win
  let R := fun (X : Input n) (z : Fin s) => good P X k (A z) (S z)
  let N := Fintype.card (Input n)
  have hn : 0 < N := Fintype.card_pos
  have lo : N*(a*s) ≤ b*∑ X : Input n, (Finset.univ.filter (R X)).card := by
    rw [Finset.mul_sum]
    simpa [N] using Finset.sum_le_sum (s := (Finset.univ : Finset (Input n))) (fun X _ => h X trivial)
  have hi : 2*(∑ z : Fin s, (Finset.univ.filter (fun X => R X z)).card) ≤ s*N := by
    rw [Finset.mul_sum]
    simpa [N,R] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s)))
      (fun z _ => balanced_leaf hr hk P H odd light (A z) (S z))
  rw [double_count R] at lo
  have key : (2*a)*(s*N) ≤ b*(s*N) := by
    calc
      (2*a)*(s*N) = 2*(N*(a*s)) := by ring
      _ ≤ 2*(b*_) := Nat.mul_le_mul_left _ lo
      _ = b*(2*_) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hs hn)

end
end PEqualNP.Outside.L_lib_2874

theorem PEqualNP.Outside.L_lib_2874 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n m B r : Nat), 0 < B → 0 < r →
    ∀ (probes : Fin m → Finset (Fin n)) (parts : Fin B → Fin m)
      (hard : Fin r → Finset (Fin n)),
    (∀ x : Fin n, ∃! j : Fin B, x ∈ probes (parts j)) →
    (∀ j, Odd (hard j).card) →
    (∀ h : Fin m, B * ((Finset.univ : Finset (Fin r)).filter
      (fun j => Odd ((hard j ∩ probes h).card))).card ≤ r) →
    let wins := fun (D : Finset (Fin n) → Prop) (k a b : Nat) =>
      ∃ s : Nat, 0 < s ∧
        ∃ (ask : Fin s → List Bool → Fin m) (say : Fin s → List Bool → Bool),
        ∀ X : Finset (Fin n), D X →
          a*s ≤ b*((Finset.univ : Finset (Fin s)).filter (fun seed =>
            ∃ tr : Fin k → Bool,
              (∀ j : Fin k, tr j = decide (Odd ((X ∩ probes
                (ask seed ((List.ofFn tr).take j.val))).card))) ∧
              say seed (List.ofFn tr) = decide (Odd X.card))).card
    (∀ D : Finset (Fin n) → Prop, D ∅ → (∀ j, D (hard j)) →
      (∀ X, D X → X = ∅ ∨ Odd X.card) →
      ∀ k a b : Nat, k ≤ B → 0 < b →
        (wins D k a b ↔ a*(2*B-k) ≤ b*B)) ∧
    (∀ k a b : Nat, k < B → 0 < b →
      (wins (fun _ => True) k a b ↔ 2*a ≤ b)) ∧
    wins (fun _ => True) B 1 1) := by
  classical
  intro n m B r hB hr P parts H cover odd light
  intro wins
  have bridge (D : Finset (Fin n) → Prop) (k a b : Nat) :
      wins D k a b = PEqualNP.Outside.L_lib_2874.Wins P D k a b := by
    unfold wins PEqualNP.Outside.L_lib_2874.Wins PEqualNP.Outside.L_lib_2874.good PEqualNP.Outside.L_lib_2874.traceOK PEqualNP.Outside.L_lib_2874.answer
    congr! 30
  have sparse (h : Fin m) : B*(Finset.univ.filter (fun j => Odd (H j ∩ P h).card)).card ≤ r := by
    convert light h using 1 <;> congr! 12
  refine ⟨?_, ?_, ?_⟩
  · intro D de dh promise k a b hk hb
    rw [bridge]
    exact ⟨PEqualNP.Outside.L_lib_2874.promised_upper hr hk P H odd sparse D de dh,
      PEqualNP.Outside.L_lib_2874.promised_lower hB hk P parts cover D promise⟩
  · intro k a b hk hb
    rw [bridge]
    exact ⟨PEqualNP.Outside.L_lib_2874.uniform_upper hr hk P H odd sparse,
      PEqualNP.Outside.L_lib_2874.coin P (parts ⟨0,hB⟩)⟩
  · rw [bridge]
    exact PEqualNP.Outside.L_lib_2874.perfect hB P parts cover
