import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1803_aux

open scoped Classical

noncomputable def supp {α R : Type} [Fintype α] [Zero R] (f : α→R) : Finset α := by
  classical exact Finset.univ.filter (fun X => f X≠0)

theorem mem_supp {α R : Type} [Fintype α] [Zero R] (f : α→R) (X : α) :
      X∈supp f ↔ f X≠0 := by simp [supp]

  noncomputable def moment {α : Type} [Fintype α] [DecidableEq α] (f : Finset α→ℚ) (A : Finset α) : ℚ :=
  ∑ X : Finset α, if A⊆X then f X else 0

theorem support_nonempty {α R : Type} [Fintype α] [Zero R] (f : α→R) (h : f≠0) :
    (supp f).Nonempty := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  exact ⟨a,(mem_supp f a).mpr ha⟩

theorem moment_support {α : Type} [Fintype α] [DecidableEq α] (d : Nat) (f : Finset α→ℚ) (hf : f≠0)
    (hm : ∀ A : Finset α,A.card < d → moment f A=0) : 2^d≤(supp f).card := by
  classical
  induction d generalizing f with
  | zero => exact Finset.card_pos.mpr (support_nonempty f hf)
  | succ d ih =>
    have hEmpty : moment f ∅=0 := hm _ (by simp)
    have hTotal : ∑ X : Finset α,f X=0 := by simpa [moment] using hEmpty
    have hMore : 1 < (supp f).card := by
      by_contra! he
      have hNE := Finset.card_pos.mpr (support_nonempty f hf)
      obtain ⟨A,hA⟩ := Finset.card_eq_one.mp (show (supp f).card=1 by omega)
      have hN : f A≠0 := (mem_supp f A).mp (hA.symm ▸ Finset.mem_singleton_self _)
      rw [Finset.sum_eq_single A] at hTotal
      · exact hN hTotal
      · intro X _ hX
        by_contra hn
        have ht := (mem_supp f X).mpr hn
        rw [hA,Finset.mem_singleton] at ht
        exact hX ht
      · simp
    obtain ⟨X,Y,hX,hY,hXY⟩ := Finset.one_lt_card_iff.mp hMore
    have hDiff : ∃ a : α, (a∈X ∧ a∉Y) ∨ (a∈Y ∧ a∉X) := by
      by_contra! he
      apply hXY
      ext a
      exact ⟨(he a).1,(he a).2⟩
    obtain ⟨a,ha⟩ := hDiff
    let g (Z : Finset α) := if a∈Z then f Z else 0
    let h (Z : Finset α) := if a∈Z then 0 else f Z
    have hg : g≠0 := by
      rcases ha with ⟨ha,_⟩|⟨ha',ha⟩
      · exact Function.ne_iff.mpr ⟨X,by simpa [g,ha] using (mem_supp f X).mp hX⟩
      · exact Function.ne_iff.mpr ⟨Y,by simpa [g,ha'] using (mem_supp f Y).mp hY⟩
    have hh : h≠0 := by
      rcases ha with ⟨_,ha⟩|⟨_,ha⟩
      · exact Function.ne_iff.mpr ⟨Y,by simpa [h,ha] using (mem_supp f Y).mp hY⟩
      · exact Function.ne_iff.mpr ⟨X,by simpa [h,ha] using (mem_supp f X).mp hX⟩
    have hgM (A : Finset α) : moment g A=moment f (insert a A) := by
      unfold moment
      apply Finset.sum_congr rfl
      intro Z _
      by_cases he : a∈Z <;> by_cases he' : A⊆Z <;> simp [g,he,he',Finset.insert_subset_iff]
    have hSum (A : Finset α) : moment g A+moment h A=moment f A := by
      unfold moment
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Z _
      by_cases he : a∈Z <;> by_cases he' : A⊆Z <;> simp [g,h,he,he']
    have hG (A : Finset α) (hA : A.card<d) : moment g A=0 := by
      rw [hgM]
      have hC := Finset.card_insert_le a A
      exact hm _ (by omega)
    have hH (A : Finset α) (hA : A.card<d) : moment h A=0 := by
      have he := hSum A
      rw [hG A hA,zero_add,hm A (by omega)] at he
      exact he
    have hp := ih g hg hG
    have hq := ih h hh hH
    have hd : Disjoint (supp g) (supp h) := by
      apply Finset.disjoint_left.mpr
      intro Z hZ hZ'
      rw [mem_supp] at hZ hZ'
      by_cases he : a∈Z <;> simp [g,h,he] at *
    have hu : supp g∪supp h=supp f := by
      ext Z
      rw [Finset.mem_union,mem_supp,mem_supp,mem_supp]
      by_cases he : a∈Z <;> simp [g,h,he]
    rw [←hu,Finset.card_union_of_disjoint hd,pow_succ]
    omega

theorem power_bound {s : Nat} (hs : 0 < s) : s<2^(1+Nat.log2 s) := by
  rw [Nat.add_comm]
  exact Nat.lt_log2_self


abbrev Word (d : ℕ) (len : Fin d → ℕ) := (j : Fin d) → Fin (len j+1)
abbrev Pins (d : ℕ) := Finset (Fin d × ℕ)
abbrev Split (d : ℕ) := Pins d × Pins d

abbrev Input {d : ℕ} (len : Fin d → ℕ) := Word d len → ℕ

abbrev unionPins {d : ℕ} (a : Split d) : Pins d := a.1 ∪ a.2

def legal {d : ℕ} (len : Fin d → ℕ) (a : Split d) : Prop :=
  Disjoint a.1 a.2 ∧ ∀ u ∈ unionPins a, 0 < u.2 ∧ u.2 ≤ len u.1

def hit {d : ℕ} {len : Fin d → ℕ} (a : Split d) (x : Word d len) : Prop :=
  (∀ u ∈ a.1, u.2 ≤ (x u.1).val) ∧ (∀ u ∈ a.2, (x u.1).val < u.2)

noncomputable def answer {d : ℕ} {len : Fin d → ℕ} (f : Input len) (a : Split d) : ℕ :=
  (Finset.univ.filter (hit a)).sum f

def valid {d : ℕ} (len : Fin d → ℕ) (w : ℕ) (positive : Bool) (a : Split d) : Prop :=
  legal len a ∧ (unionPins a).card ≤ w ∧ (positive = true → a.2 = ∅)

inductive Tree (Q : Type) where
  | stop
  | node (q : Q) (continuation : ℕ → Tree Q)

def Tree.depth {Q : Type} (P : Q → Prop) : ℕ → Tree Q → Prop
  | _, .stop => True
  | 0, .node _ _ => False
  | n+1, .node q f => P q ∧ ∀ a, Tree.depth P n (f a)

def Tree.eval {Q : Type} (f : Q → ℕ) : Tree Q → List ℕ
  | .stop => []
  | .node q d => f q :: Tree.eval f (d (f q))

def Tree.ask {Q : Type} (deflt : Q) : Tree Q → List ℕ → Q
  | .stop, _ => deflt
  | .node q _, [] => q
  | .node _ f, a::l => (f a).ask deflt l

theorem depth_mono {Q : Type} (P : Q → Prop) {n m : ℕ} (h : n ≤ m)
    (T : Tree Q) (ht : T.depth P n) : T.depth P m := by
  induction n generalizing m T with
  | zero =>
    cases T with
    | stop => simp [Tree.depth]
    | node q f => exact ht.elim
  | succ n ih =>
    cases T with
    | stop => simp [Tree.depth]
    | node q f =>
      cases m with
      | zero => omega
      | succ m =>
        exact ⟨ht.1,fun a => ih (by omega) (f a) (ht.2 a)⟩

theorem ask_valid {Q : Type} (P : Q → Prop) (q₀ : Q) (h₀ : P q₀) (n : ℕ)
    (T : Tree Q) (ht : T.depth P n) (z : List ℕ) : P (T.ask q₀ z) := by
  induction n generalizing T z with
  | zero =>
    cases T with
    | stop => exact h₀
    | node _ _ => exact ht.elim
  | succ n ih =>
    cases T with
    | stop => exact h₀
    | node q f =>
      cases z with
      | nil => exact ht.1
      | cons a z => exact ih (f a) (ht.2 a) z

def IsTrace {Q : Type} (ask : List ℕ → Q) (f : Q → ℕ) (z : List ℕ) : Prop :=
  ∀ i : Fin z.length, z.get i = f (ask (z.take i.val))

theorem trace_cons {Q : Type} (ask : List ℕ → Q) (f : Q → ℕ) (a : ℕ) (z : List ℕ) :
    IsTrace ask f (a::z) ↔ a = f (ask []) ∧ IsTrace (fun l => ask (a::l)) f z := by
  constructor
  · intro h
    exact ⟨h ⟨0,by simp⟩,fun i => h ⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩⟩
  · rintro ⟨h₀,h⟩ ⟨i,hi⟩
    cases i with
    | zero => exact h₀
    | succ i => exact h ⟨i,by simpa using hi⟩

theorem trace_exists {Q : Type} (ask : List ℕ → Q) (f : Q → ℕ) (n : ℕ) :
    ∃ z, z.length=n ∧ IsTrace ask f z := by
  induction n generalizing ask with
  | zero => exact ⟨[],rfl,fun i => i.elim0⟩
  | succ n ih =>
    let a := f (ask [])
    obtain ⟨z,hz,ht⟩ := ih (fun l => ask (a::l))
    exact ⟨a::z,by simp [hz],(trace_cons _ _ _ _).mpr ⟨rfl,ht⟩⟩

theorem eval_prefix {Q : Type} (P : Q → Prop) (q₀ : Q) (n : ℕ) (T : Tree Q)
    (hT : T.depth P n) (f : Q → ℕ) (z : List ℕ) (hn : n ≤ z.length)
    (hz : IsTrace (T.ask q₀) f z) :
    z.take (T.eval f).length = T.eval f := by
  induction n generalizing T z with
  | zero =>
    cases T with
    | stop => simp [Tree.eval]
    | node _ _ => exact hT.elim
  | succ n ih =>
    cases T with
    | stop => simp [Tree.eval]
    | node q c =>
      cases z with
      | nil => simp at hn
      | cons b z =>
        obtain ⟨hb,hz⟩ := (trace_cons _ _ _ _).mp hz
        change b = f q at hb
        subst b
        have htail := ih (c (f q)) ((show P q ∧ ∀ b, (c b).depth P n from hT).2 _)
          z (by simpa using hn) hz
        simp [Tree.eval,htail]

theorem eval_unique {Q : Type} (P : Q → Prop) (q₀ : Q) (n : ℕ) (T : Tree Q)
    (hT : T.depth P n) (f g : Q → ℕ) (z : List ℕ) (hn : n ≤ z.length)
    (hf : IsTrace (T.ask q₀) f z) (hg : IsTrace (T.ask q₀) g z) :
    T.eval f = T.eval g := by
  induction n generalizing T z with
  | zero =>
    cases T with
    | stop => rfl
    | node _ _ => exact hT.elim
  | succ n ih =>
    cases T with
    | stop => rfl
    | node q c =>
      cases z with
      | nil => simp at hn
      | cons b z =>
        obtain ⟨hf0,hf⟩ := (trace_cons _ _ _ _).mp hf
        obtain ⟨hg0,hg⟩ := (trace_cons _ _ _ _).mp hg
        change b=f q at hf0
        change b=g q at hg0
        change f q :: (c (f q)).eval f = g q :: (c (g q)).eval g
        rw [←hf0,←hg0]
        congr 1
        exact ih _ ((show P q ∧ ∀ a, (c a).depth P n from hT).2 _) _ (by simpa using hn) hf hg

def Tree.bind {Q : Type} : Tree Q → (List ℕ → Tree Q) → Tree Q
  | .stop, k => k []
  | .node q f, k => .node q (fun a => (f a).bind (fun h => k (a::h)))

theorem depth_bind {Q : Type} (P : Q → Prop) (n m : ℕ) (T : Tree Q)
    (hT : T.depth P n) (f : List ℕ → Tree Q) (hf : ∀ z, (f z).depth P m) :
    (T.bind f).depth P (n+m) := by
  induction n generalizing T f with
  | zero =>
    cases T with
    | stop => simpa [Tree.bind] using hf []
    | node _ _ => exact hT.elim
  | succ n ih =>
    cases T with
    | stop => exact depth_mono P (by omega) _ (hf [])
    | node q c =>
      rw [Nat.succ_add]
      exact ⟨hT.1,fun a => ih _ (hT.2 a) _ (fun _ => hf _)⟩

theorem eval_bind {Q : Type} (f : Q → ℕ) (T : Tree Q) (g : List ℕ → Tree Q) :
    (T.bind g).eval f = T.eval f ++ (g (T.eval f)).eval f := by
  induction T generalizing g with
  | stop => rfl
  | node q c ih =>
    change f q :: ((c (f q)).bind (fun h => g (f q::h))).eval f = _
    rw [ih]
    rfl

theorem eval_length {Q : Type} (P : Q → Prop) (n : ℕ) (T : Tree Q)
    (ht : T.depth P n) (f : Q → ℕ) : (T.eval f).length ≤ n := by
  induction n generalizing T with
  | zero =>
    cases T with
    | stop => simp [Tree.eval]
    | node _ _ => exact ht.elim
  | succ n ih =>
    cases T with
    | stop => simp [Tree.eval]
    | node q c =>
      simpa [Tree.eval] using Nat.succ_le_succ (ih _ (ht.2 _))

theorem trace_decode {A Q : Type} (fits : A → Prop) (val : A → Q → ℕ)
    (P : Q → Prop) (d : Q) (hd : P d) (K : ℕ) (T : Tree Q)
    (hT : T.depth P K) (deflt : A)
    (he : ∀ f g, fits f → fits g → T.eval (val f) = T.eval (val g) → f=g) :
    ∃ (ask : List ℕ → Q) (out : List ℕ → A), (∀ z, P (ask z)) ∧
      ∀ f, fits f → (∃ z, z.length=K ∧ IsTrace ask (val f) z) ∧
        (∀ z, z.length=K → IsTrace ask (val f) z → out z=f) := by
  classical
  let ask := T.ask d
  let out := fun z : List ℕ => if h : ∃ f, fits f ∧ IsTrace ask (val f) z then Classical.choose h
    else deflt
  refine ⟨ask,out,ask_valid _ _ hd _ _ hT,fun f hf => ⟨trace_exists ask (val f) K,?_⟩⟩
  intro z hz ht
  have h : ∃ f, fits f ∧ IsTrace ask (val f) z := ⟨f,hf,ht⟩
  have hspec := Classical.choose_spec h
  unfold out
  rw [dif_pos h]
  exact he _ _ hspec.1 hf (eval_unique _ _ _ _ hT _ _ z hz.ge hspec.2 ht)

def serial {Q : Type} : List Q → Tree Q
  | [] => .stop
  | q::l => .node q (fun _ => serial l)

theorem serial_depth {Q : Type} (P : Q → Prop) (l : List Q)
    (h : ∀ q∈l, P q) : (serial l).depth P l.length := by
  induction l with
  | nil => exact True.intro
  | cons q l ih =>
    exact ⟨h _ (List.mem_cons_self),fun _ => ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem eval_serial {Q : Type} (f : Q → ℕ) (l : List Q) :
    (serial l).eval f = l.map f := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [serial,Tree.eval,ih]

theorem bind_serial_agree {Q : Type} (q : List Q) (K : List ℕ → Tree Q) (f g : Q → ℕ)
    (h : ((serial q).bind K).eval f = ((serial q).bind K).eval g) :
    ∃ z, q.map f=z ∧ q.map g=z ∧ (K z).eval f=(K z).eval g := by
  simp only [eval_bind,eval_serial] at h
  have hfg : q.map f=q.map g := by
    have hh := congrArg (List.take q.length) h
    simpa [List.take_append_of_le_length] using hh
  rw [hfg] at h
  exact ⟨q.map g,hfg,rfl,List.append_cancel_left h⟩

theorem map_agree {Q : Type} (q : List Q) (f g : Q → ℕ) (h : q.map f=q.map g) :
    ∀ a∈q, f a=g a := by
  induction q with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.cons.injEq] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    · exact ih h.2 _ ha

noncomputable def capW (d s : ℕ) : ℕ := min d (1+Nat.log2 s)

def base {d : ℕ} : Split d := (∅,∅)

noncomputable abbrev tableSupp {d : ℕ} {len : Fin d → ℕ} (f : Input len) : Finset (Word d len) := supp f

def fit {d : ℕ} {len : Fin d → ℕ} (W : Finset (Word d len)) (s : ℕ) (f : Input len) : Prop :=
  tableSupp f ⊆ W ∧ (tableSupp f).card ≤ s

theorem base_valid {d : ℕ} (len : Fin d → ℕ) (w : ℕ) :
    valid len w true base := by simp [valid,legal,base,unionPins]

theorem total_answer {d : ℕ} {len : Fin d → ℕ} (f : Input len) :
    answer f base = ∑ x, f x := by
  unfold answer
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp [hit,base]

abbrev pinIx {d : ℕ} (len : Fin d → ℕ) := Σ j : Fin d, Fin (len j)

noncomputable def compressed {d : ℕ} (q : Pins d) : Pins d :=
  (q.image Prod.fst).image (fun j => (j,(q.filter (fun u => u.1=j)).sup Prod.snd))

theorem compress_valid {d : ℕ} {len : Fin d → ℕ} (q : Pins d) (s : ℕ)
    (hq : q.card≤1+Nat.log2 s) (hl : ∀ u∈q, 0<u.2 ∧ u.2≤len u.1) :
    valid len (capW d s) true (compressed q,∅) := by
  classical
  unfold valid legal
  simp only [unionPins,Prod.fst,Prod.snd,Finset.union_empty]
  refine ⟨⟨by simp,?_⟩,?_,by simp⟩
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v,hv,hvj⟩ := Finset.mem_image.mp hj
    change 0 < (q.filter fun u => u.1=j).sup Prod.snd ∧
      (q.filter fun u => u.1=j).sup Prod.snd ≤ len j
    have hm : v ∈ q.filter (fun u => u.1=j) := Finset.mem_filter.mpr ⟨hv,hvj⟩
    refine ⟨lt_of_lt_of_le (hl _ hv).1 (Finset.le_sup (f:=Prod.snd) hm),?_⟩
    exact Finset.sup_le (fun a ha => by
      have ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
      rw [←ha']
      exact (hl _ ha).2)
  · apply le_min
    · exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))
    · exact Finset.card_image_le.trans (Finset.card_image_le.trans hq)

theorem compress_hit {d : ℕ} {len : Fin d → ℕ} (q : Pins d) (x : Word d len) :
    hit (compressed q,∅) x ↔ ∀ u∈q, u.2≤(x u.1).val := by
  classical
  simp only [hit,Finset.notMem_empty, false_implies, implies_true,and_true]
  constructor
  · intro h u hu
    let j := u.1
    have hj : j ∈ q.image Prod.fst := Finset.mem_image_of_mem _ hu
    have hm : u ∈ q.filter (fun v => v.1=j) := Finset.mem_filter.mpr ⟨hu,rfl⟩
    exact (Finset.le_sup (f:=Prod.snd) hm).trans (h _ (Finset.mem_image_of_mem _ hj))
  · intro h u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    change (q.filter fun u => u.1=j).sup Prod.snd ≤ (x j).val
    apply Finset.sup_le
    intro v hv
    obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
    rw [←he]
    exact h _ hv

def bucket {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (x : Word d len) : Word d len :=
  fun j => ⟨(x j).val / 2^(e j),lt_of_le_of_lt (Nat.div_le_self ..) (x j).isLt⟩

noncomputable def freq {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (f : Input len) : Input len :=
  fun i => ∑ x, if bucket e x=i then f x else 0

theorem freq_card {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (f : Input len) :
    (supp (freq e f)).card ≤ (supp f).card := by
  classical
  apply le_trans (Finset.card_le_card (t:=(supp f).image (bucket e)) ?_) Finset.card_image_le
  intro i hi
  by_contra hn
  apply (mem_supp _ _).mp hi
  apply Finset.sum_eq_zero
  intro x _
  by_cases he : bucket e x=i
  · have h0 : f x=0 := by
      by_contra h
      exact hn (Finset.mem_image.mpr ⟨x,(mem_supp _ _).mpr h,he⟩)
    simp [he,h0]
  · simp [he]

def cutBit {d : ℕ} {len : Fin d → ℕ} (j : Fin d) (m : ℕ) (x : Word d len) : Prop :=
  (x j).val / 2^m % 2 = 1

noncomputable def upper {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d) (m : ℕ)
    (f : Input len) (i : Word d len) : ℕ :=
  ∑ x, if bucket e x=i ∧ cutBit j m x then f x else 0

theorem upper_le {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d) (m : ℕ)
    (f : Input len) (i : Word d len) : upper e j m f i ≤ freq e f i := by
  apply Finset.sum_le_sum
  intro x _
  by_cases h : bucket e x=i <;> by_cases k : cutBit j m x <;> simp [h,k]

theorem bucket_j_next {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d) (m : ℕ)
    (he : e j=m+1) (x : Word d len) :
    (bucket (Function.update e j m) x j).val = 2*(bucket e x j).val +
      (x j).val / 2^m % 2 := by
  simp only [bucket,Function.update_self,he,pow_succ,←Nat.div_div_eq_div_mul]
  have hh := Nat.mod_add_div ((x j).val / 2^m) 2
  omega

theorem bucket_refine {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d) (m : ℕ)
    (he : e j=m+1) (x y : Word d len) :
    bucket (Function.update e j m) x=bucket (Function.update e j m) y ↔
    bucket e x=bucket e y ∧ (cutBit j m x ↔ cutBit j m y) := by
  constructor
  · intro h
    have hj := congrArg (fun x : Word d len => (x j).val) h
    rw [bucket_j_next e j m he,bucket_j_next e j m he] at hj
    have hX := Nat.mod_lt ((x j).val / 2^m) (by decide : 0<2)
    have hY := Nat.mod_lt ((y j).val / 2^m) (by decide : 0<2)
    refine ⟨funext (fun i => ?_),?_⟩
    · apply Fin.ext
      by_cases hi : i=j
      · subst i; omega
      · have hi' := congrArg (fun x : Word d len => (x i).val) h
        simpa [bucket, Function.update_of_ne hi] using hi'
    · unfold cutBit
      omega
  · rintro ⟨h,hb⟩
    funext i
    apply Fin.ext
    by_cases hi : i=j
    · subst i
      rw [bucket_j_next e j m he,bucket_j_next e j m he]
      have hj := congrArg (fun x : Word d len => (x j).val) h
      unfold cutBit at hb
      have hX := Nat.mod_lt ((x j).val / 2^m) (by decide : 0<2)
      have hY := Nat.mod_lt ((y j).val / 2^m) (by decide : 0<2)
      omega
    · have hi' := congrArg (fun x : Word d len => (x i).val) h
      simpa [bucket, Function.update_of_ne hi] using hi'

theorem freq_refine {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d) (m : ℕ)
    (he : e j=m+1) (f g : Input len) (hfg : freq e f=freq e g)
    (hu : upper e j m f=upper e j m g) :
    freq (Function.update e j m) f=freq (Function.update e j m) g := by
  classical
  let E := Function.update e j m
  funext i
  by_cases h : ∃ x, bucket E x=i
  · obtain ⟨x,rfl⟩ := h
    have hbit (a : Input len) :
        freq E a (bucket E x) =
          ∑ y, if bucket e y=bucket e x ∧ (cutBit j m y ↔ cutBit j m x) then a y else 0 := by
      unfold freq
      apply Finset.sum_congr rfl
      intro y _
      exact ite_cond_congr (propext (bucket_refine e j m he y x))
    change freq E f (bucket E x)=freq E g (bucket E x)
    by_cases hx : cutBit j m x
    · rw [hbit f,hbit g]
      simpa [hx,upper] using congrFun hu (bucket e x)
    · have hm (a : Input len) :
          freq E a (bucket E x)+ upper e j m a (bucket e x) = freq e a (bucket e x) := by
        rw [hbit,upper,freq,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : bucket e y=bucket e x <;> by_cases hy' : cutBit j m y <;> simp [hx,hy,hy']
      have h₀ := hm f
      have h₁ := hm g
      rw [congrFun hu _,congrFun hfg _] at h₀
      omega
  · change freq E f i=freq E g i
    have hn : ∀ x, bucket E x≠i := fun x hx => h ⟨x,hx⟩
    simp [freq,hn]

noncomputable def marks {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d)
    (i : Word d len) : Finset (pinIx len) :=
  Finset.univ.filter (fun u => u.1≠j ∧ u.2.val+1≤(i u.1).val ∧ (u.2.val+1)*2^(e u.1)≤len u.1)

theorem mem_marks {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d)
    (i : Word d len) (u : pinIx len) :
    u ∈ marks e j i ↔ u.1≠j ∧ u.2.val+1≤(i u.1).val ∧ (u.2.val+1)*2^(e u.1)≤len u.1 := by
  simp [marks]

theorem active_bucket {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (f : Input len)
    (i : Word d len) (hi : i∈supp (freq e f)) (k : Fin d) :
    (i k).val*2^(e k)≤len k := by
  obtain ⟨x,hx⟩ : ∃ x, bucket e x=i := by
    by_contra! hn
    exact (mem_supp _ _).mp hi (by simp [freq,hn])
  rw [←hx]
  exact (Nat.div_mul_le_self ..).trans (Nat.le_of_lt_succ (x k).isLt)

theorem marks_inj {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d) (f : Input len)
    (i k : Word d len) (hi : i∈supp (freq e f)) (hk : k∈supp (freq e f))
    (hj : i j=k j) (hm : marks e j i=marks e j k) : i=k := by
  funext a
  by_cases h : a=j
  · subst a
    exact hj
  apply Fin.ext
  have le_of_m {x y : Word d len} (hx : x∈supp (freq e f)) (he : marks e j x=marks e j y) :
      (x a).val≤(y a).val := by
    by_contra! hn
    let u : pinIx len := ⟨a,⟨(y a).val,by have h' := (x a).isLt; omega⟩⟩
    have hmark : u ∈ marks e j x := (mem_marks ..).mpr
      ⟨h,hn,le_trans (Nat.mul_le_mul_right _ hn) (active_bucket e f x hx a)⟩
    have hh := ((mem_marks e j y u).mp (he ▸ hmark)).2.1
    change (y a).val+1≤(y a).val at hh
    omega
  exact Nat.le_antisymm (le_of_m hi hm) (le_of_m hk hm.symm)

abbrev Query {d : ℕ} (len : Fin d → ℕ) := ℕ × Finset (pinIx len)

def level {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (u : pinIx len) : Fin d × ℕ :=
  (u.1,(u.2.val+1)*2^(e u.1))

def thresh (m b : ℕ) : ℕ := (2*b+1)*2^m

def allowed {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m s : ℕ) (q : Query len) : Prop :=
  thresh m q.1 ≤ len j ∧ q.2.card ≤ Nat.log2 s ∧
    ∀ u∈q.2, u.1≠j ∧ (level e u).2≤len u.1

noncomputable def candidate {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m : ℕ) (q : Query len) : Split d :=
  (compressed (insert (j,thresh m q.1) (q.2.image (level e))), ∅)

theorem candidate_valid {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m s : ℕ) (q : Query len) (hq : allowed e j m s q) :
    valid len (capW d s) true (candidate e j m q) := by
  classical
  apply compress_valid
  · have h₀ := Finset.card_insert_le (j,thresh m q.1) (q.2.image (level e))
    have h₁ : (q.2.image (level e)).card≤q.2.card := Finset.card_image_le
    have h₂ := hq.2.1
    omega
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact ⟨Nat.mul_pos (by omega) (by positivity),hq.1⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨Nat.mul_pos (by omega) (by positivity),(hq.2.2 _ hv).2⟩

noncomputable def active {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m : ℕ) (f : Input len) : Finset (Word d len) :=
  (supp (freq e f)).filter (fun i => thresh m (i j).val≤len j)

def coeff {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (q : Query len) (i : Word d len) : Prop :=
  (i j).val=q.1 ∧ q.2⊆marks e j i

noncomputable def row {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d)
    (S : Finset (Word d len)) (q : Query len) : (↥S → ℚ) →ₗ[ℚ] ℚ := by
  classical
  exact ∑ i : S, if coeff e j q i.val then LinearMap.proj (R:=ℚ) (φ:=fun _ : S=>ℚ) i else 0

theorem row_eval {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ) (j : Fin d)
    (S : Finset (Word d len)) (q : Query len) (z : ↥S → ℚ) :
    row e j S q z = ∑ i : S, if coeff e j q i.val then z i else 0 := by
  rw [row,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

theorem select_rows {α Q : Type} [Fintype α] (P : Q → Prop)
    (L : Q → (α → ℚ) →ₗ[ℚ] ℚ)
    (hsep : ∀ z, z≠0 → ∃ q, P q ∧ L q z≠0) :
    ∃ Qs : Finset Q, Qs.card≤Fintype.card α ∧ (∀ q∈Qs,P q) ∧
      ∀ z, (∀ q∈Qs,L q z=0) → z=0 := by
  classical
  let V := α→ℚ
  have h (n : ℕ) (U : Submodule ℚ V) (hU : Module.finrank ℚ U=n) :
      ∃ Qs : Finset Q, Qs.card≤n ∧ (∀ q∈Qs,P q) ∧
        ∀ z∈U, (∀ q∈Qs,L q z=0) → z=0 := by
    induction n using Nat.strong_induction_on generalizing U with
    | ind n ih =>
      by_cases hu : U=⊥
      · refine ⟨∅,by simp,by simp,fun z hz _ => ?_⟩
        rw [hu] at hz
        simpa using hz
      · obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
        obtain ⟨q,hq,hn⟩ := hsep z hz0
        let W := U ⊓ LinearMap.ker (L q)
        have hlt : W<U := lt_of_le_of_ne inf_le_left fun he => hn
          (show z∈LinearMap.ker (L q) from (Submodule.mem_inf.mp (he.symm ▸ hz)).2)
        have hDim := Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨Qs,hQs,hP,hSep⟩ := ih _ (hU ▸ hDim) W rfl
        refine ⟨insert q Qs,(Finset.card_insert_le _ _).trans (by omega),?_,?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl|ha
          · exact hq
          · exact hP _ ha
        · exact fun z hz hs => hSep z ⟨hz,hs q (Finset.mem_insert_self ..)⟩
            (fun a ha => hs a (Finset.mem_insert_of_mem ha))
  obtain ⟨Qs,hn,hP,hSep⟩ := h _ ⊤ rfl
  have hd : Module.finrank ℚ (⊤ : Submodule ℚ V)=Fintype.card α := by
    rw [finrank_top,Module.finrank_fintype_fun_eq_card]
  exact ⟨Qs,hn.trans_eq hd,hP,fun z hz => hSep z Submodule.mem_top hz⟩

theorem row_separates {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m s : ℕ) (hs : 0<s) (f : Input len) (hf : (supp f).card ≤ s)
    (z : ↥(active e j m f)→ℚ) (hz : z≠0) :
    ∃ q, allowed e j m s q ∧ row e j (active e j m f) q z≠0 := by
  classical
  let S := active e j m f
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  let b := (i.val j).val
  let V (M : Finset (pinIx len)) : ℚ :=
    ∑ k : S, if (k.val j).val=b ∧ marks e j k.val=M then z k else 0
  have hV : V≠0 := by
    apply Function.ne_iff.mpr
    refine ⟨marks e j i.val,?_⟩
    unfold V
    rw [Finset.sum_eq_single i]
    · simpa [b] using hi
    · intro k _ hk
      apply if_neg
      rintro ⟨hj,hm⟩
      apply hk
      apply Subtype.ext
      exact marks_inj e j f _ _
        (Finset.mem_filter.mp k.property).1 (Finset.mem_filter.mp i.property).1 (Fin.ext hj) hm
    · simp
  let B := S.image (marks e j)
  have hB : supp V ⊆ B := by
    intro M hM
    by_contra hn
    apply (mem_supp V M).mp hM
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    rintro ⟨_,rfl⟩
    exact hn (Finset.mem_image_of_mem _ k.property)
  have hr (A : Finset (pinIx len)) : moment V A = row e j S (b,A) z := by
    rw [row_eval,moment]
    calc
      _ = ∑ M : Finset (pinIx len), ∑ k : S,
        if A⊆M then (if (k.val j).val=b ∧ marks e j k.val=M then z k else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro M _
          by_cases h : A⊆M <;> simp [h,V]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_eq_single (marks e j k.val)]
        · by_cases h : A⊆marks e j k.val <;> by_cases h' : (k.val j).val=b <;> simp [coeff,h,h']
        · intro M _ hM
          simp [hM.symm]
        · simp
  have hsupp : (supp V).card ≤ s :=
    (Finset.card_le_card hB).trans (Finset.card_image_le.trans
      ((Finset.card_filter_le ..).trans ((freq_card e f).trans hf)))
  by_contra! hn
  have hm (A : Finset (pinIx len)) (hA : A.card<1+Nat.log2 s) : moment V A=0 := by
    by_cases ha : ∀ u∈A, u.1≠j ∧ (level e u).2≤len u.1
    · rw [hr]
      have hA' : A.card ≤ Nat.log2 s := by omega
      exact hn (b,A) ⟨(Finset.mem_filter.mp i.property).2,hA',ha⟩
    · unfold moment
      apply Finset.sum_eq_zero
      intro M _
      by_cases hAM : A⊆M
      · rw [if_pos hAM]
        by_contra hnm
        obtain ⟨k,_,hkm⟩ := Finset.mem_image.mp (hB ((mem_supp _ _).mpr hnm))
        apply ha
        intro u hu
        have he := (mem_marks e j k u).mp (hkm ▸ hAM hu)
        exact ⟨he.1,he.2.2⟩
      · rw [if_neg hAM]
  exact (not_le_of_gt (power_bound hs)) ((moment_support _ V hV hm).trans hsupp)

theorem candidate_hit {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m s : ℕ) (he : e j=m+1) (q : Query len) (hq : allowed e j m s q)
    (x : Word d len) :
    hit (candidate e j m q) x ↔
      (q.1 < (bucket e x j).val ∨ ((bucket e x j).val=q.1 ∧ cutBit j m x)) ∧
        q.2⊆marks e j (bucket e x) := by
  classical
  rw [candidate,compress_hit]
  have hin :
      (∀ u∈insert (j,thresh m q.1) (q.2.image (level e)), u.2≤(x u.1).val) ↔
      thresh m q.1≤(x j).val ∧ ∀ u∈q.2, (level e u).2≤(x u.1).val := by
    constructor
    · intro h
      exact ⟨h _ (Finset.mem_insert_self ..),
        fun u hu => h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))⟩
    · rintro ⟨h₀,h₁⟩ u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact h₀
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        exact h₁ _ hv
  rw [hin]
  have hcut : thresh m q.1≤(x j).val ↔
      q.1<(bucket e x j).val ∨ ((bucket e x j).val=q.1 ∧ cutBit j m x) := by
    have hh := bucket_j_next e j m he x
    change (x j).val / 2^(Function.update e j m j) = _ at hh
    rw [Function.update_self] at hh
    have hbit := Nat.mod_lt ((x j).val/2^m) (by decide : 0<2)
    unfold cutBit thresh
    rw [←Nat.le_div_iff_mul_le (by positivity : 0<2^m)]
    omega
  apply and_congr hcut
  constructor
  · intro h u hu
    exact (mem_marks ..).mpr
      ⟨(hq.2.2 _ hu).1,(Nat.le_div_iff_mul_le (by positivity)).mpr (h _ hu),(hq.2.2 _ hu).2⟩
  · intro h u hu
    exact (Nat.le_div_iff_mul_le (by positivity)).mp ((mem_marks ..).mp (h hu)).2.1

theorem sum_cells {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α→ℕ) (c : α→β)
    (P : β→Prop) [DecidablePred P] :
    (∑ x, if P (c x) then f x else 0) =
       ∑ i, if P i then (∑ x, if c x=i then f x else 0) else 0 := by
  classical
  calc
    _ = ∑ x, ∑ i, if P i then (if c x=i then f x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (c x)]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : P i <;> simp [h]

theorem candidate_answer {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m s : ℕ) (he : e j=m+1) (q : Query len) (hq : allowed e j m s q)
    (f : Input len) :
    answer f (candidate e j m q) =
      (∑ i, if q.1 < (i j).val ∧ q.2⊆marks e j i then freq e f i else 0) +
      (∑ i, if coeff e j q i then upper e j m f i else 0) := by
  classical
  have hF := sum_cells f (bucket e) (fun i => q.1 < (i j).val ∧ q.2⊆marks e j i)
  have hU' (i : Word d len) :
      (∑ x, if bucket e x=i then (if cutBit j m x then f x else 0) else 0) = upper e j m f i := by
    unfold upper
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : bucket e x=i <;> by_cases hb : cutBit j m x <;> simp [hx,hb]
  have hU : (∑ x, if coeff e j q (bucket e x) then
      (if cutBit j m x then f x else 0) else 0) =
      ∑ i, if coeff e j q i then upper e j m f i else 0 := by
    refine (sum_cells (fun x => if cutBit j m x then f x else 0) (bucket e) (coeff e j q)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : coeff e j q i
    · simpa only [ite_eq_left hi] using hU' i
    · simp [hi]
  change _ = (∑ i, if q.1 < (i j).val ∧ q.2⊆marks e j i then
    (∑ x, if bucket e x=i then f x else 0) else 0) + _
  rw [←hF,←hU]
  unfold answer
  rw [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [candidate_hit e j m s he q hq,coeff]
  by_cases h : q.2⊆marks e j (bucket e x) <;>
    by_cases h₁ : q.1<(bucket e x j).val <;> by_cases h₂ : (bucket e x j).val=q.1 <;>
    by_cases h₃ : cutBit j m x <;> simp_all <;> omega

theorem upper_off {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m : ℕ) (he : e j=m+1) (f : Input len) (i : Word d len)
    (hn : i∉active e j m f) : upper e j m f i = 0 := by
  by_cases hf : freq e f i=0
  · exact Nat.eq_zero_of_le_zero ((upper_le e j m f i).trans hf.le)
  · have hT : ¬ thresh m (i j).val≤len j := fun h => hn
      (Finset.mem_filter.mpr ⟨(mem_supp ..).mpr hf,h⟩)
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    rintro ⟨hx,hb⟩
    have hq := bucket_j_next e j m he x
    rw [hx] at hq
    change (x j).val / 2^(Function.update e j m j) = _ at hq
    rw [Function.update_self] at hq
    unfold cutBit at hb
    rw [hb] at hq
    have hh := (Nat.le_div_iff_mul_le (by positivity : 0<2^m)).mp hq.ge
    exact hT (hh.trans (Nat.le_of_lt_succ (x j).isLt))

theorem plan_step {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (j : Fin d) (m s : ℕ) (he : e j=m+1) (hs : 0<s)
    (f₀ : Input len) (h₀ : (supp f₀).card ≤ s) :
    ∃ l : List (Split d), l.length ≤ s ∧ (∀ q∈l, valid len (capW d s) true q) ∧
      ∀ f g : Input len, freq e f=freq e f₀ → freq e g=freq e f₀ →
        l.map (answer f)=l.map (answer g) →
        freq (Function.update e j m) f=freq (Function.update e j m) g := by
  classical
  let S := active e j m f₀
  obtain ⟨Q,hQ,hgood,hId⟩ := select_rows (allowed e j m s)
    (row e j S) (fun z hz => row_separates e j m s hs f₀ h₀ z hz)
  let l := Q.toList
  have hcard : Fintype.card ↥S ≤ s := by
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le ..).trans ((freq_card ..).trans h₀)
  refine ⟨l.map (candidate e j m),by simpa [l] using hQ.trans hcard,?_,?_⟩
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact candidate_valid e j m s q (hgood q (Finset.mem_toList.mp hq))
  · intro f g hf hg hr
    let Z : ↥S→ℚ := fun i => (upper e j m f i.val : ℚ)-(upper e j m g i.val : ℚ)
    have hunused (a : Input len) (ha : freq e a=freq e f₀) (i : Word d len) (hi : i∉S) :
        upper e j m a i=0 := upper_off e j m he a i (by
          change i ∉ active e j m f₀ at hi
          simpa [active,ha] using hi)
    have hsum (a : Input len) (ha : freq e a=freq e f₀) (q : Query len) :
        (∑ i, if coeff e j q i then upper e j m a i else 0) =
        ∑ i : S, if coeff e j q i.val then upper e j m a i.val else 0 := by
      calc
        _ = ∑ i∈S, if coeff e j q i then upper e j m a i else 0 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          simp [hunused a ha i hi]
        _ = _ := Finset.sum_subtype _ (fun _ => Iff.rfl) _
    have eqZ : Z=0 := by
      apply hId
      intro q hq
      have hq' : q∈l := Finset.mem_toList.mpr hq
      have hmem : candidate e j m q ∈ l.map (candidate e j m) := List.mem_map_of_mem hq'
      have haa' := map_agree _ _ _ hr _ hmem
      rw [candidate_answer e j m s he q (hgood _ hq),
        candidate_answer e j m s he q (hgood _ hq),hf,hg,hsum f hf,hsum g hg] at haa'
      have hnat := Nat.add_left_cancel haa'
      rw [row_eval,show (∑ i : S, if coeff e j q i.val then Z i else 0) =
          (∑ i : S, if coeff e j q i.val then (upper e j m f i.val : ℚ) else 0) -
          (∑ i : S, if coeff e j q i.val then (upper e j m g i.val : ℚ) else 0) from ?_]
      · apply sub_eq_zero.mpr
        have hc := congrArg (fun n : ℕ => (n : ℚ)) hnat
        simpa only [Nat.cast_sum,apply_ite (fun n : ℕ => (n : ℚ)),Nat.cast_zero] using hc
      · rw [←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : coeff e j q i.val <;> simp [Z,h]
    apply freq_refine e j m he f g (hf.trans hg.symm)
    funext i
    by_cases hi : i∈S
    · have h := congrFun eqZ ⟨i,hi⟩
      change (upper e j m f i : ℚ)-(upper e j m g i : ℚ)=0 at h
      exact_mod_cast (sub_eq_zero.mp h)
    · rw [hunused f hf _ hi,hunused g hg _ hi]

theorem freq_zero {d : ℕ} {len : Fin d → ℕ} (e : Fin d → ℕ)
    (h : ∀ j, e j=0) (f : Input len) : freq e f=f := by
  classical
  have hb (x : Word d len) : bucket e x=x := by
    funext j
    apply Fin.ext
    simp [bucket,h j]
  funext i
  unfold freq
  simp [hb]

theorem freq_update_count {d : ℕ} (e : Fin d → ℕ) (j : Fin d) (m : ℕ)
    (h : e j=m+1) :
    (∑ i, Function.update e j m i)+1 = ∑ i, e i := by
  classical
  let E := Function.update e j m
  have h₀ := Finset.sum_erase_add (s:=Finset.univ) e (Finset.mem_univ j)
  have h₁ := Finset.sum_erase_add (s:=Finset.univ) E (Finset.mem_univ j)
  have h₂ : (∑ i ∈ Finset.univ.erase j, E i)=∑ i ∈ Finset.univ.erase j, e i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) ..
  rw [h₂,show E j=m from Function.update_self ..] at h₁
  rw [h] at h₀
  change (∑ i, E i)+1=_
  omega

theorem adaptive {d : ℕ} {len : Fin d → ℕ} (W : Finset (Word d len)) (s : ℕ) (hs : 0<s)
    (K : ℕ) (e : Fin d → ℕ) (he : (∑ j, e j)=K) (f₀ : Input len) (hf₀ : fit W s f₀) :
    ∃ T : Tree (Split d), T.depth (valid len (capW d s) true) (s*K) ∧
      ∀ f g : Input len, fit W s f → fit W s g →
        freq e f=freq e f₀ → freq e g=freq e f₀ →
        T.eval (answer f)=T.eval (answer g) → f=g := by
  classical
  induction K using Nat.strong_induction_on generalizing e f₀ with
  | ind K ih =>
    by_cases hzero : ∀ j, e j=0
    · exact ⟨.stop,by simp [Tree.depth],fun f g _ _ hf hg _ => by
        rw [freq_zero e hzero, freq_zero e hzero] at hf hg
        exact hf.trans hg.symm⟩
    · push_neg at hzero
      obtain ⟨j,hj⟩ := hzero
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
      let E := Function.update e j m
      let N := ∑ i, E i
      have hN : N+1=K := (freq_update_count e j m hm).trans he
      obtain ⟨l,hl,hlegal,hstep⟩ := plan_step e j m s hm hs f₀ hf₀.2
      let P := valid len (capW d s) true
      have hserial : (serial l).depth P s := depth_mono P hl _ (serial_depth P l hlegal)
      have hbranches (z : List ℕ) : ∃ T : Tree (Split d), T.depth P (s*N) ∧
          ∀ f g : Input len, fit W s f → fit W s g →
            freq e f=freq e f₀ → freq e g=freq e f₀ →
            l.map (answer f)=z → l.map (answer g)=z →
            T.eval (answer f)=T.eval (answer g) → f=g := by
        by_cases hex : ∃ f, fit W s f ∧ freq e f=freq e f₀ ∧ l.map (answer f)=z
        · obtain ⟨f₁,hf₁,hf₁',hz₁⟩ := hex
          obtain ⟨T,hT,hdec⟩ := ih N (by omega) E rfl f₁ hf₁
          exact ⟨T,hT,fun f g hf hg hf' hg' hz hz' ht => hdec f g hf hg
            (hstep f f₁ hf' hf₁' (hz.trans hz₁.symm))
            (hstep g f₁ hg' hf₁' (hz'.trans hz₁.symm)) ht⟩
        · exact ⟨.stop,by simp [Tree.depth],fun f _ hf _ hf' _ hz _ _ => (hex ⟨f,hf,hf',hz⟩).elim⟩
      let k := fun z => Classical.choose (hbranches z)
      have hK := depth_bind P s (s*N) _ hserial k (fun z => (Classical.choose_spec (hbranches z)).1)
      have hsum : s+s*N=s*K := by rw [←hN,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      refine ⟨(serial l).bind k,hsum ▸ hK,?_⟩
      intro f g hf hg hf' hg' ht
      obtain ⟨z,hz,hz',hk⟩ := bind_serial_agree l k _ _ ht
      exact (Classical.choose_spec (hbranches z)).2 f g hf hg hf' hg' hz hz' hk

def bits (n : ℕ) : ℕ := if n=0 then 0 else 1+Nat.log2 n

theorem bits_bound (n : ℕ) : n<2^(bits n) := by
  by_cases h : n=0
  · simp [bits,h]
  · simpa [bits,h] using power_bound (Nat.pos_of_ne_zero h)

theorem init_eq {d : ℕ} {len : Fin d → ℕ} (f g : Input len) (h : answer f base=answer g base) :
    freq (fun j => bits (len j)) f = freq (fun j => bits (len j)) g := by
  classical
  let zeroW : Word d len := fun j => 0
  have hb (x : Word d len) : bucket (fun j => bits (len j)) x=zeroW := by
    funext j
    apply Fin.ext
    change (x j).val / 2^(bits (len j))=0
    exact Nat.div_eq_of_lt ((Nat.le_of_lt_succ (x j).isLt).trans_lt (bits_bound (len j)))
  simp only [total_answer] at h
  funext i
  unfold freq
  simp only [hb]
  by_cases hi : zeroW=i <;> simp [hi,h]

theorem construct {d : ℕ} {len : Fin d → ℕ} (W : Finset (Word d len)) (s : ℕ) (hs : 0<s) :
    ∃ T : Tree (Split d), T.depth (valid len (capW d s) true) (1+s*(∑ j, bits (len j))) ∧
      ∀ f g : Input len, fit W s f → fit W s g →
        T.eval (answer f)=T.eval (answer g) → f=g := by
  classical
  let e := fun j : Fin d => bits (len j)
  let D := s*(∑ j, e j)
  let P := valid len (capW d s) true
  have hb (a : ℕ) : ∃ T : Tree (Split d), T.depth P D ∧
      ∀ f g : Input len, fit W s f → fit W s g → answer f base=a → answer g base=a →
        T.eval (answer f)=T.eval (answer g) → f=g := by
    by_cases h : ∃ f, fit W s f ∧ answer f base=a
    · obtain ⟨f₀,hf₀,ha₀⟩ := h
      obtain ⟨T,hT,hdec⟩ := adaptive W s hs _ e rfl f₀ hf₀
      exact ⟨T,hT,fun f g hf hg ha ha' => hdec f g hf hg
        (init_eq f f₀ (ha.trans ha₀.symm)) (init_eq g f₀ (ha'.trans ha₀.symm))⟩
    · exact ⟨.stop,by simp [Tree.depth],fun f _ hf _ ha _ _ => (h ⟨f,hf,ha⟩).elim⟩
  let c := fun a => Classical.choose (hb a)
  refine ⟨.node base c,?_,?_⟩
  · change (.node base c : Tree (Split d)).depth P (1+D)
    rw [Nat.add_comm]
    exact ⟨base_valid _ _,fun a => (Classical.choose_spec (hb a)).1⟩
  · intro f g hf hg ht
    change answer f base :: (c (answer f base)).eval (answer f) =
      answer g base :: (c (answer g base)).eval (answer g) at ht
    obtain ⟨ha,ht⟩ := List.cons.inj ht
    rw [ha] at ht
    exact (Classical.choose_spec (hb (answer g base))).2 f g hf hg ha rfl ht

noncomputable def indic {d : ℕ} {len : Fin d → ℕ} (C : Finset (Word d len)) : Input len :=
  fun x => if x∈C then 1 else 0

theorem indic_supp {d : ℕ} {len : Fin d → ℕ} (C : Finset (Word d len)) :
    supp (indic C) = C := by
  ext x
  rw [mem_supp]
  by_cases h : x∈C <;> simp [indic,h]

theorem indic_answer {d : ℕ} {len : Fin d → ℕ} (C : Finset (Word d len)) (q : Split d) :
    answer (indic C) q ≤ C.card := by
  classical
  unfold answer
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))
  unfold indic
  rw [Finset.sum_ite,Finset.filter_univ_mem]
  simp

theorem counting {d : ℕ} {len : Fin d → ℕ} (W : Finset (Word d len)) (s K : ℕ)
    (ask : List ℕ → Split d) (out : List ℕ → Input len)
    (hrec : ∀ f, fit W s f →
      (∃ z, z.length=K ∧ IsTrace ask (answer f) z) ∧
      (∀ z, z.length=K → IsTrace ask (answer f) z → out z=f))
    (a : ℕ) (ha : a ≤ s) : Nat.choose W.card a ≤ (a+1)^K := by
  classical
  let S := W.powersetCard a
  have hS (C : S) : fit W s (indic C.val) := by
    have hc := Finset.mem_powersetCard.mp C.property
    change supp (indic C.val) ⊆ W ∧ (supp (indic C.val)).card ≤ s
    rw [indic_supp,hc.2]
    exact ⟨hc.1,ha⟩
  let z (C : S) := Classical.choose (hrec (indic C.val) (hS C)).1
  have hz (C : S) : (z C).length=K ∧ IsTrace ask (answer (indic C.val)) (z C) :=
    Classical.choose_spec (hrec _ (hS C)).1
  let enc (C : S) (i : Fin K) : Fin (a+1) :=
    let i' := i.cast (hz C).1.symm
    ⟨(z C).get i',Nat.lt_succ_of_le (by
      rw [(hz C).2 i',←(Finset.mem_powersetCard.mp C.property).2]
      exact indic_answer ..)⟩
  have hInj : Function.Injective enc := by
    intro C D h
    have hLists : z C=z D := by
      apply List.ext_get ((hz C).1.trans (hz D).1.symm)
      intro i hi hj
      exact congrArg Fin.val (congrFun h ⟨i,by simpa [(hz C).1] using hi⟩)
    have he : indic C.val=indic D.val :=
      ((hrec _ (hS C)).2 _ (hz C).1 (hz C).2).symm.trans
        (hLists.symm ▸ (hrec _ (hS D)).2 _ (hz D).1 (hz D).2)
    apply Subtype.ext
    simpa only [indic_supp] using congrArg supp he
  have hCard := Fintype.card_le_of_injective enc hInj
  calc
    Nat.choose W.card a = S.card := (Finset.card_powersetCard a W).symm
    _ = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin K → Fin (a+1)) := hCard
    _ = (a+1)^K := by simp [Fintype.card_fun]

end PEqualNP.Outside.L_lib_1803_aux

theorem PEqualNP.Outside.L_lib_1803 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (h s : Nat), 0 < s → ∀ len : Fin h → Nat,
  let Word := (j : Fin h) → Fin (len j + 1)
  let Pins := Finset (Fin h × Nat)
  let Probe := Pins × Pins
  ∀ W : Finset Word,
  let fits := fun (f : Word → Nat) =>
    let supp := Finset.univ.filter (fun x => f x ≠ 0)
    supp ⊆ W ∧ supp.card ≤ s
  let legal := fun (a : Probe) =>
    Disjoint a.1 a.2 ∧ ∀ u ∈ a.1 ∪ a.2, 0 < u.2 ∧ u.2 ≤ len u.1
  let hit := fun (a : Probe) (x : Word) =>
    (∀ u ∈ a.1, u.2 ≤ (x u.1).val) ∧ (∀ u ∈ a.2, (x u.1).val < u.2)
  let ans := fun (f : Word → Nat) (a : Probe) => (Finset.univ.filter (hit a)).sum f
  let trace := fun (ask : List Nat → Probe) (f : Word → Nat) (z : List Nat) =>
    ∀ i : Fin z.length, z.get i = ans f (ask (z.take i.val))
  let recovers := fun (K : Nat) (ask : List Nat → Probe) (out : List Nat → Word → Nat) =>
    ∀ f, fits f →
      (∃ z : List Nat, z.length = K ∧ trace ask f z) ∧
      (∀ z : List Nat, z.length = K → trace ask f z → out z = f)
  let w := min h (1 + Nat.log2 s)
  let L := (Finset.univ : Finset (Fin h)).sum
    (fun j => if len j = 0 then 0 else 1 + Nat.log2 (len j))
  let D := s*L
  (∃ ask out, (∀ z, legal (ask z) ∧ ((ask z).1 ∪ (ask z).2).card ≤ w) ∧
    recovers (1+D) ask out) ∧
  (∃ ask out, (∀ z, legal (ask z) ∧ (ask z).2 = ∅ ∧ (ask z).1.card ≤ w) ∧
    recovers (1+2^(min (h-1) (Nat.log2 s))*D) ask out) ∧
  (∀ (K : Nat) ask out, recovers K ask out → ∀ a : Nat,
    a ≤ s → Nat.choose W.card a ≤ (a+1)^K) := by
  intro h s hs len
  dsimp only
  intro W
  obtain ⟨T,hT,huniq⟩ := PEqualNP.Outside.L_lib_1803_aux.construct W s hs
  let D := s*(∑ j, PEqualNP.Outside.L_lib_1803_aux.bits (len j))
  let P := PEqualNP.Outside.L_lib_1803_aux.valid len (PEqualNP.Outside.L_lib_1803_aux.capW h s) true
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hBits (n : ℕ) : PEqualNP.Outside.L_lib_1803_aux.bits n =
      if n=0 then 0 else 1+Nat.log2 n := by
    by_cases he : n=0 <;> simp only [PEqualNP.Outside.L_lib_1803_aux.bits,he,ite_true,ite_false]
  have hD : D = s*(∑ j, if len j=0 then 0 else 1+Nat.log2 (len j)) := by
    unfold D
    exact congrArg (s*·) (Finset.sum_congr rfl (fun j _ => hBits (len j)))
  have hU (a : PEqualNP.Outside.L_lib_1803_aux.Split h) :
      PEqualNP.Outside.L_lib_1803_aux.unionPins a = a.1 ∪ a.2 := by
    ext u
    simp only [PEqualNP.Outside.L_lib_1803_aux.unionPins,Finset.mem_union]
  have hOK (a : PEqualNP.Outside.L_lib_1803_aux.Split h) (ha : P a) :
      (Disjoint a.1 a.2 ∧ ∀ u ∈ a.1 ∪ a.2, 0<u.2 ∧ u.2≤len u.1) ∧
      (a.1 ∪ a.2).card ≤ min h (1+Nat.log2 s) := by
    have hl := ha.1
    have hw : (PEqualNP.Outside.L_lib_1803_aux.unionPins a).card ≤ min h (1+Nat.log2 s) := ha.2.1
    unfold PEqualNP.Outside.L_lib_1803_aux.legal at hl
    rw [hU] at hl hw
    exact ⟨hl,hw⟩
  have hS (f : PEqualNP.Outside.L_lib_1803_aux.Input len) :
      PEqualNP.Outside.L_lib_1803_aux.tableSupp f = Finset.univ.filter (fun x => f x≠0) := by
    ext x
    simp only [PEqualNP.Outside.L_lib_1803_aux.tableSupp,PEqualNP.Outside.L_lib_1803_aux.mem_supp,
      Finset.mem_filter,Finset.mem_univ,true_and]
  have hA (f : PEqualNP.Outside.L_lib_1803_aux.Input len) (a : PEqualNP.Outside.L_lib_1803_aux.Split h) :
      PEqualNP.Outside.L_lib_1803_aux.answer f a =
      (Finset.univ.filter (fun x => (∀ u∈a.1,u.2≤(x u.1).val) ∧
        (∀ u∈a.2,(x u.1).val<u.2))).sum f := by
    unfold PEqualNP.Outside.L_lib_1803_aux.answer
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and, PEqualNP.Outside.L_lib_1803_aux.hit]
  have hp : D ≤ 2^(min (h-1) (Nat.log2 s))*D := by
    calc
      D = 1*D := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (Nat.succ_pos 1))
  have hT' := PEqualNP.Outside.L_lib_1803_aux.depth_mono P (Nat.add_le_add_left hp 1) T hT
  refine ⟨?_,?_,?_⟩
  · obtain ⟨ask,out,hask,hrec⟩ := PEqualNP.Outside.L_lib_1803_aux.trace_decode
      (PEqualNP.Outside.L_lib_1803_aux.fit W s) PEqualNP.Outside.L_lib_1803_aux.answer P
      PEqualNP.Outside.L_lib_1803_aux.base (PEqualNP.Outside.L_lib_1803_aux.base_valid _ _) (1+D) T hT (fun _ => 0) huniq
    refine ⟨ask,out,fun z => hOK (ask z) (hask z),?_⟩
    simpa only [PEqualNP.Outside.L_lib_1803_aux.fit,hS,
      PEqualNP.Outside.L_lib_1803_aux.IsTrace,hA,hD] using hrec
  · obtain ⟨ask,out,hask,hrec⟩ := PEqualNP.Outside.L_lib_1803_aux.trace_decode
      (PEqualNP.Outside.L_lib_1803_aux.fit W s) PEqualNP.Outside.L_lib_1803_aux.answer P
      PEqualNP.Outside.L_lib_1803_aux.base (PEqualNP.Outside.L_lib_1803_aux.base_valid _ _)
      (1+2^(min (h-1) (Nat.log2 s))*D) T hT' (fun _ => 0) huniq
    refine ⟨ask,out,?_,?_⟩
    · intro z
      have he := (hask z).2.2 rfl
      refine ⟨(hOK (ask z) (hask z)).1, he,?_⟩
      simpa only [he,Finset.union_empty] using (hOK (ask z) (hask z)).2
    · simpa only [PEqualNP.Outside.L_lib_1803_aux.fit,hS,
        PEqualNP.Outside.L_lib_1803_aux.IsTrace,hA,hD] using hrec
  · intro K ask out hrec a ha
    refine PEqualNP.Outside.L_lib_1803_aux.counting W s K ask out ?_ a ha
    simpa only [PEqualNP.Outside.L_lib_1803_aux.fit,hS,
      PEqualNP.Outside.L_lib_1803_aux.IsTrace,hA] using hrec
